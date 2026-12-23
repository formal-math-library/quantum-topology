import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Canon.AlgebraicTopology.SteenrodAlgebra.Basic

open TensorProduct

namespace SteenrodAlgebra

variable (p : ℕ) [Fact p.Prime]

/-- The odd-primary dual Steenrod algebra in the printed form: for `p ≠ 2`, `DualOdd p σ` is
isomorphic as an `𝔽_p`-algebra to `𝔽_p[ξ_s | s ∈ σ] ⊗ E(τ_s | s ∈ σ)`, with `X s ↦ X s ⊗ 1` and
`DualOdd.tau p s ↦ 1 ⊗ τ_s`; at `σ = ℕ`, `𝔽_p[ξ₁, ξ₂, …] ⊗ E(τ₀, τ₁, …)` (`n` is `ξₙ₊₁`, `τₙ`).
It is base change of the exterior algebra; Mathlib's `CliffordAlgebra.equivBaseChange` asks for `2`
invertible, whence `p ≠ 2`; the mathematics needs no such hypothesis. No grading is carried.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, displayed formulas.
Catalogue: ht-def-dual-steenrod-algebra-2. -/
noncomputable def DualOdd.equivTensor (σ : Type) [DecidableEq σ] (hp : p ≠ 2) :
    DualOdd p σ ≃ₐ[ZMod p]
      MvPolynomial σ (ZMod p) ⊗[ZMod p] ExteriorAlgebra (ZMod p) (σ →₀ ZMod p) :=
  haveI : Invertible (2 : ZMod p) := invertibleOfNonzero (a := (2 : ZMod p)) (by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h2))
  have hQ : (0 : QuadraticForm (ZMod p) (σ →₀ ZMod p)).baseChange (MvPolynomial σ (ZMod p)) = 0 :=
    _root_.baseChange_ext fun m => by
      rw [QuadraticForm.baseChange_tmul, zero_apply, zero_smul, zero_apply]
  ((CliffordAlgebra.equivOfIsometry (QuadraticMap.IsometryEquiv.mk
      (TensorProduct.finsuppScalarRight (ZMod p) (MvPolynomial σ (ZMod p))
        (MvPolynomial σ (ZMod p)) σ).symm fun x => by rw [hQ]; rfl)).trans
    (CliffordAlgebra.equivBaseChange (MvPolynomial σ (ZMod p))
      (0 : QuadraticForm (ZMod p) (σ →₀ ZMod p)))).restrictScalars (ZMod p)

/-- The tensor square `A_* ⊗ A_*` at odd `p`: for `p ≠ 2`, `DualOdd p (ℕ ⊕ ℕ)` is isomorphic as a
`𝔽_p`-algebra to the tensor product of two polynomial algebras `MvPolynomial ℕ 𝔽_p` with the
graded tensor product `ᵍ⊗` of two exterior algebras (Clifford algebras of the zero form on
`ℕ →₀ 𝔽_p`), where `ᵍ⊗` is the Koszul-signed tensor product of the `ℤ/2`-graded exterior
algebras, with `X (inl n) ↦ (X n ⊗ 1) ⊗ 1`, `X (inr n) ↦ (1 ⊗ X n) ⊗ 1`,
`τ (inl n) ↦ 1 ⊗ (τₙ ⊗ 1)` and `τ (inr n) ↦ 1 ⊗ (1 ⊗ τₙ)`. The `ξ` are even, so this is
`A_* ⊗ A_*` with the sign. Not claimed: a graded tensor product of `DualOdd p ℕ` with itself as a
whole (no grading of `DualOdd p ℕ` is carried).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, displayed formulas.
Catalogue: ht-def-dual-steenrod-algebra-2. -/
noncomputable def DualOdd.equivTensorSquare (hp : p ≠ 2) :
    DualOdd p (ℕ ⊕ ℕ) ≃ₐ[ZMod p]
      (MvPolynomial ℕ (ZMod p) ⊗[ZMod p] MvPolynomial ℕ (ZMod p)) ⊗[ZMod p]
        (CliffordAlgebra.evenOdd (0 : QuadraticForm (ZMod p) (ℕ →₀ ZMod p)) ᵍ⊗[ZMod p]
          CliffordAlgebra.evenOdd (0 : QuadraticForm (ZMod p) (ℕ →₀ ZMod p))) :=
  (DualOdd.equivTensor p (ℕ ⊕ ℕ) hp).trans (Algebra.TensorProduct.congr
    (((MvPolynomial.sumAlgEquiv (ZMod p) ℕ ℕ).trans
      ((MvPolynomial.algebraTensorAlgEquiv (ZMod p) (MvPolynomial ℕ (ZMod p))).symm.restrictScalars
        (ZMod p))).trans (Algebra.TensorProduct.comm (ZMod p) _ _))
    ((CliffordAlgebra.equivOfIsometry (QuadraticMap.IsometryEquiv.mk
      (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod p)) fun x => by
        rw [QuadraticMap.prod_apply, zero_apply, zero_apply, zero_apply, add_zero])).trans
      (CliffordAlgebra.prodEquiv _ _)))

end SteenrodAlgebra
