import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open Polynomial TensorProduct

namespace LinearMap

variable {R M Ω : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup Ω] [Module R Ω]

/-- The Higgs field `φ : M → M ⊗ Ω` contracted with every section of `Ω^∨` at once: the
`Sym Ω`-linear endomorphism `s ⊗ m ↦ s · ι(φ m)` of `Sym Ω ⊗ M` (in coordinates the matrix
`Σⱼ xⱼ φⱼ` over `R[x₁, …, x_d]`). Its invariants are the `σᵢ(φ) ∈ Sym^i Ω`.
See more: simpson-moduli-ii, p. 20-21, prose (§6, ⸢Hitchin's proper map⸣).
Catalogue: rt-con-hitchin-map-5. -/
def higgsEnd (φ : M →ₗ[R] M ⊗[R] Ω) :
    Module.End (SymmetricAlgebra R Ω) (SymmetricAlgebra R Ω ⊗[R] M) :=
  LinearMap.liftBaseChange (SymmetricAlgebra R Ω)
    ((TensorProduct.comm R M (SymmetricAlgebra R Ω)).toLinearMap ∘ₗ
      LinearMap.lTensor M (SymmetricAlgebra.ι R Ω) ∘ₗ φ)

variable [Module.Free R M] [Module.Finite R M]

/-- The power trace `tr(f^i) ∈ Sym^i Ω` of a Higgs field `f : M → M ⊗ Ω`: the trace of the
composite `M → M ⊗ Ω → ⋯ → M ⊗ Ω^{⊗i}`, computed as the trace of `(higgsEnd f)^i` over `Sym Ω`.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-con-hitchin-map-3. -/
def higgsPowerTrace (φ : M →ₗ[R] M ⊗[R] Ω) (i : ℕ) : SymmetricAlgebra R Ω :=
  LinearMap.trace (SymmetricAlgebra R Ω) _ (higgsEnd φ ^ i)

/-- The explicit Hitchin map for `GL_n` on a Higgs pair `(M, f)` of rank `n`: the point
`(tr f, tr f², …, tr fⁿ)` of `Hitch(X) = ⊕_{i=1}^n Γ(Ω^{⊗i})`; component `i : Fin n` is
`tr(f^{i+1})`.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
Catalogue: rt-con-hitchin-map-3. -/
def traceHitchinPoint (φ : M →ₗ[R] M ⊗[R] Ω) :
    Fin (Module.finrank R M) → SymmetricAlgebra R Ω :=
  fun i => higgsPowerTrace φ ((i : ℕ) + 1)

/-- Simpson's characteristic polynomial `σ(E, φ) = det(t - φ) ∈ (Sym Ω)[t]` of a Higgs field
`φ : M → M ⊗ Ω`: the characteristic polynomial of `higgsEnd φ` over `Sym Ω`.
See more: simpson-moduli-ii, p. 20-21, prose (§6, ⸢Hitchin's proper map⸣).
Catalogue: rt-con-hitchin-map-5. -/
def higgsCharpoly (φ : M →ₗ[R] M ⊗[R] Ω) : (SymmetricAlgebra R Ω)[X] :=
  LinearMap.charpoly (higgsEnd φ)

/-- Simpson's Hitchin point `σ(E, φ) = (σ₁(φ), …, σₙ(φ))`, `σᵢ(φ) ∈ Sym^i Ω`: the signed
coefficients `σᵢ = (-1)^i · coeff_{n-i}` of `det(t - φ) = tⁿ - σ₁ tⁿ⁻¹ + ⋯ + (-1)ⁿ σₙ`.
Component `i : Fin n` is `σ_{i+1}`.
See more: simpson-moduli-ii, p. 20-21, prose (§6, ⸢Hitchin's proper map⸣).
Catalogue: rt-con-hitchin-map-5. -/
def charHitchinPoint (φ : M →ₗ[R] M ⊗[R] Ω) :
    Fin (Module.finrank R M) → SymmetricAlgebra R Ω :=
  fun i => (-1) ^ ((i : ℕ) + 1) * (higgsCharpoly φ).coeff (Module.finrank R M - ((i : ℕ) + 1))

end LinearMap
