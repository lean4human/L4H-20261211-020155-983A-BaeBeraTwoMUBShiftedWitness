import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ U : Matrix (Fin d) (Fin d) ℂ,
      U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      (∀ x i, ‖U x i‖ ^ 2 = 1 / (d : ℝ)) →
      ∀ s : Fin d,
        let P : Fin d → Matrix (Fin d) (Fin d) ℂ :=
          fun i => Matrix.vecMulVec (fun x => U x i) (star (fun x => U x i))
        let witness : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
          (((d : ℂ) + 1) / (d : ℂ)) • 1 -
            (∑ l : Fin d, Matrix.single (l, l + s) (l, l + s) (1 : ℂ)) -
            (∑ i : Fin d, Matrix.kronecker (P i) ((P i).map (star : ℂ → ℂ)))
        ∀ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
          let ρGamma : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
            fun (x, y) (k, l) => ρ (x, l) (k, y)
          ρ.PosSemidef → ρ.trace = 1 → ρGamma.PosSemidef →
            0 ≤ (Matrix.trace (witness * ρ)).re
