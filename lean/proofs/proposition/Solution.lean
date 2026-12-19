import Mathlib
import Target

open Matrix

noncomputable instance : PartialOrder ℂ := Complex.partialOrder
noncomputable instance : StarOrderedRing ℂ := RCLike.toStarOrderedRing

def UQ : Matrix (Fin 4) (Fin 4) ℚ := (1/2 : ℚ) • !![1, 1, 1, 1; 1, -1, -1, 1; 1, -1, 1, -1; 1, 1, -1, -1]

def PQ : Fin 4 → Matrix (Fin 4) (Fin 4) ℚ := fun i => Matrix.vecMulVec (fun x => UQ x i) (fun x => UQ x i)

def WQ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ :=
  (((4 : ℚ) + 1) / (4 : ℚ)) • 1 -
    (∑ l : Fin 4, Matrix.single (l, l + 1) (l, l + 1) (1 : ℚ)) -
    (∑ i : Fin 4, Matrix.kronecker (PQ i) (PQ i))

def vQ : Fin 8 → Fin 16 → ℚ := ![
  ![1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1],
  ![0,0,1,0, 0,0,0,1, 1,0,0,0, 0,1,0,0],
  ![0,1,0,0, 0,0,0,0, 0,0,0,-1, 0,0,0,0],
  ![0,3,0,0, 1,0,0,0, 0,0,0,3, 0,0,1,0],
  ![0,2,0,0, 1,0,0,0, 0,0,0,2, 0,0,1,0],
  ![0,0,0,0, 0,0,1,0, 0,0,0,0, -1,0,0,0],
  ![0,0,0,1, 0,0,3,0, 0,1,0,0, 3,0,0,0],
  ![0,0,0,1, 0,0,2,0, 0,1,0,0, 2,0,0,0]]

def wQ : Fin 8 → ℚ := ![7/192, 7/192, 14/192, 1/192, 2/192, 14/192, 1/192, 2/192]

def rho16 : Matrix (Fin 16) (Fin 16) ℚ :=
  fun a b => ∑ k : Fin 8, wQ k * vQ k a * vQ k b

def e16 : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv

def rhoQ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := rho16.submatrix e16 e16

lemma rhoQ_pt : ∀ i j k l : Fin 4, rhoQ (i, j) (k, l) = rhoQ (i, l) (k, j) := by decide +kernel

lemma rhoQ_tr : (∑ a : Fin 4 × Fin 4, rhoQ a a) = 1 := by decide +kernel

lemma UQ_orth : UQ * UQᵀ = 1 := by decide +kernel

lemma UQ_sq : ∀ x i : Fin 4, (UQ x i) ^ 2 = 1 / 4 := by decide +kernel

lemma Wrho : (∑ a : Fin 4 × Fin 4, ∑ b : Fin 4 × Fin 4, WQ a b * rhoQ b a) = -1/24 := by
  decide +kernel

lemma wQ_nonneg : ∀ k, 0 ≤ wQ k := by decide +kernel

def qq (q : ℚ) : ℂ := (q : ℂ)

def rho : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := rhoQ.map qq

def UC : Matrix (Fin 4) (Fin 4) ℂ := UQ.map qq

noncomputable def MF : Matrix (Fin 8) (Fin 4 × Fin 4) ℂ :=
  fun k a => (Real.sqrt (wQ k) : ℂ) * qq (vQ k (e16 a))

lemma qq_mul (a b : ℚ) : qq (a * b) = qq a * qq b := by simp [qq]

lemma qq_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) : qq (∑ i ∈ s, f i) = ∑ i ∈ s, qq (f i) := by
  simp [qq]

lemma qq_re (q : ℚ) : (qq q).re = q := by simp [qq]

lemma sqrt_w (k : Fin 8) : (Real.sqrt (wQ k) : ℂ) * (Real.sqrt (wQ k) : ℂ) = qq (wQ k) := by
  have h : Real.sqrt ((wQ k : ℚ) : ℝ) * Real.sqrt ((wQ k : ℚ) : ℝ) = ((wQ k : ℚ) : ℝ) :=
    Real.mul_self_sqrt (by exact_mod_cast wQ_nonneg k)
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h2
  simpa [qq] using h2

lemma rho_factor : rho = MFᴴ * MF := by
  ext a b
  simp only [rho, Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply, MF, rhoQ,
    Matrix.submatrix_apply, rho16, star_mul', qq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : star ((Real.sqrt ((wQ k : ℚ) : ℝ) : ℂ)) = (Real.sqrt ((wQ k : ℚ) : ℝ) : ℂ) := by
    exact Complex.conj_ofReal _
  have hv : star (qq (vQ k (e16 a))) = qq (vQ k (e16 a)) := by
    simp [qq]
  rw [hs, hv]
  calc qq (wQ k * vQ k (e16 a) * vQ k (e16 b))
      = qq (wQ k) * qq (vQ k (e16 a)) * qq (vQ k (e16 b)) := by rw [qq_mul, qq_mul]
    _ = ((Real.sqrt ((wQ k : ℚ) : ℝ) : ℂ) * (Real.sqrt ((wQ k : ℚ) : ℝ) : ℂ)) *
          qq (vQ k (e16 a)) * qq (vQ k (e16 b)) := by rw [sqrt_w]
    _ = _ := by ring

lemma rho_psd : rho.PosSemidef := by
  rw [rho_factor]
  exact Matrix.posSemidef_conjTranspose_mul_self MF

lemma rho_pt : (fun (x : Fin 4 × Fin 4) (y : Fin 4 × Fin 4) => rho (x.1, y.2) (y.1, x.2)) = rho := by
  ext x y
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  simp only [rho, Matrix.map_apply]
  rw [rhoQ_pt]

lemma rho_tr : rho.trace = 1 := by
  have h : rho.trace = qq (∑ a : Fin 4 × Fin 4, rhoQ a a) := by
    simp [Matrix.trace, rho, Matrix.diag, qq_sum]
  rw [h, rhoQ_tr]
  simp [qq]

lemma UC_star : UCᴴ = UCᵀ := by
  ext i j
  simp [UC, conjTranspose_apply, transpose_apply, qq]

lemma map_mul_qq (A B : Matrix (Fin 4) (Fin 4) ℚ) : (A * B).map qq = A.map qq * B.map qq := by
  ext i j
  simp [Matrix.mul_apply, qq_sum, qq_mul]

lemma UC_unitary : UC ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, UC_star]
  have h : (UQ * UQᵀ).map qq = (1 : Matrix (Fin 4) (Fin 4) ℚ).map qq :=
    congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M.map qq) UQ_orth
  rw [map_mul_qq] at h
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℚ).map qq = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, qq]
  have h2 : UQᵀ.map qq = UCᵀ := by
    ext i j
    simp [UC, transpose_apply]
  rw [h1, h2] at h
  exact h

lemma UC_norm : ∀ x i, ‖UC x i‖ ^ 2 = 1 / (4 : ℝ) := by
  intro x i
  have h := UQ_sq x i
  have : ‖UC x i‖ ^ 2 = ((UQ x i : ℚ) : ℝ) ^ 2 := by
    simp [UC, qq, Complex.norm_ratCast, sq_abs]
  rw [this, ← Rat.cast_pow, h]
  norm_num

def WC : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := WQ.map qq

lemma qq_sub (a b : ℚ) : qq (a - b) = qq a - qq b := by simp [qq]
lemma qq_div (a b : ℚ) : qq (a / b) = qq a / qq b := by simp [qq]
lemma qq_add (a b : ℚ) : qq (a + b) = qq a + qq b := by simp [qq]

lemma map_sum_qq {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ) :
    (∑ i ∈ s, f i).map qq = ∑ i ∈ s, (f i).map qq := by
  ext a b
  simp [Matrix.sum_apply, qq_sum]

lemma witness_eq :
    ((((4 : ℕ) : ℂ) + 1) / ((4 : ℕ) : ℂ)) • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) -
      (∑ l : Fin 4, Matrix.single (l, l + 1) (l, l + 1) (1 : ℂ)) -
      (∑ i : Fin 4, Matrix.kronecker
        (Matrix.vecMulVec (fun x => UC x i) (star (fun x => UC x i)))
        ((Matrix.vecMulVec (fun x => UC x i) (star (fun x => UC x i))).map (star : ℂ → ℂ)))
    = WC := by
  ext a b
  simp only [WC, WQ, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, PQ, Matrix.vecMulVec_apply, UC, Pi.star_apply,
    smul_eq_mul]
  have hstar : ∀ x i : Fin 4, star (qq (UQ x i)) = qq (UQ x i) := by
    intro x i; simp [qq]
  simp only [hstar]
  simp only [qq, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_add, Matrix.single]
  push_cast
  ring_nf
  simp [Matrix.one_apply]
  have hS : (∑ x : Fin 4, ((if (x, x + 1) = a ∧ (x, x + 1) = b then 1 else 0) : ℚ) : ℂ) =
      ((({x | (x, x + 1) = a ∧ (x, x + 1) = b} : Finset (Fin 4)).card : ℕ) : ℂ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hS]
  congr 1
  · congr 1
    · split_ifs <;> norm_num
  · exact Finset.sum_congr rfl fun x _ => by ring

lemma trace_WC_rho : (Matrix.trace (WC * rho)).re = -1/24 := by
  have h : Matrix.trace (WC * rho) = qq (∑ a : Fin 4 × Fin 4, ∑ b : Fin 4 × Fin 4, WQ a b * rhoQ b a) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, WC, rho, Matrix.map_apply, qq_sum, qq_mul]
  rw [h, Wrho]
  simp [qq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have hbad := h 4 (by norm_num) UC UC_unitary (by simpa using UC_norm) 1 rho
  simp only at hbad
  have hgamma : Matrix.PosSemidef (fun (x y : Fin 4 × Fin 4) => rho (x.1, y.2) (y.1, x.2)) := by
    rw [rho_pt]
    exact rho_psd
  have := hbad rho_psd rho_tr hgamma
  rw [witness_eq, trace_WC_rho] at this
  norm_num at this
