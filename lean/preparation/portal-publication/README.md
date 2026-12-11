# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do all pairs of mutually unbiased bases fail to detect PPT entanglement with the shifted witness?

## Original statement

    For every positive integer $d$, let $\mathcal M_2=(\mathcal B_0,\mathcal B_1)$ be any pair of mutually unbiased orthonormal bases of $\mathbb C^d$, with $\mathcal B_0$ the ordered computational basis. For every shift $s\in\{0,\ldots,d-1\}$, use the shifted witness $W^\Gamma(\mathcal M_2,s)$ defined below. Is its expectation nonnegative for every density matrix that is positive under partial transposition (PPT)? In other words, do all these choices satisfy $\operatorname{Re}\operatorname{Tr}\bigl(W^\Gamma(\mathcal M_2,s)\rho\bigr)\ge 0$ for all PPT density matrices $\rho$?

## Source or original work

    Joonwoo Bae, Anindita Bera, Dariusz Chruściński, Beatrix C. Hiesmayr and Daniel McNulty, How many mutually unbiased bases are needed to detect bound entangled states?, Journal of Physics A: Mathematical and Theoretical 55 (2022), 505303. DOI 10.1088/1751-8121/acaa16. ArXiv version two, Section IX, the final paragraph of the conclusions, page eight.

## Definitions and assumptions

    Write $\mathcal B_0=(e_\ell)_{\ell=0}^{d-1}$ and $\mathcal B_1=(u_i)_{i=0}^{d-1}$. Mutual unbiasedness means $|\langle e_\ell,u_i\rangle|^2=1/d$ for every $\ell,i$. Write $E_\ell=e_\ell e_\ell^\dagger$ and $P_i=u_i u_i^\dagger$ for the rank-one projectors. The index $\ell+s$ is taken modulo $d$ and the bar denotes entrywise conjugation in the computational basis. The partial transpose of equation four of the paper is
    
    $$
    W^\Gamma(\mathcal M_2,s)
    =\frac{d+1}{d}I_{d^2}
    -\sum_{\ell=0}^{d-1} E_\ell\otimes E_{\ell+s}
    -\sum_{i=0}^{d-1} P_i\otimes\overline{P_i}.
    $$
    
    A PPT density matrix satisfies $\rho\succeq 0$, $\operatorname{Tr}(\rho)=1$, and $\rho^\Gamma\succeq 0$. Partial transposition acts on the second subsystem, so $(\rho^\Gamma)_{(x,y),(k,l)}=\rho_{(x,l),(k,y)}$. The separable-state bound in equation three ensures that a strictly negative expectation on a PPT density matrix certifies PPT entanglement.
