/-
Extension of scalars for an abelian group that is isomorphic to the integers.
-/
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of scalars of an infinite cyclic group

An isomorphism of an abelian group `G` with the integers gives, for every commutative ring `k`,
an isomorphism of `k ⊗ G` with `k`.

* `AddEquiv.intBaseChange`: the isomorphism `k ⊗ G ≃ k`.
* `AddEquiv.intBaseChange_tmul`: it takes `c ⊗ x` to the integer of `x` times `c`.
-/

open TensorProduct

/-- An isomorphism `e` of an abelian group `G` with the integers gives an isomorphism of
`k ⊗ G` with `k`, which takes `c ⊗ x` to `e x` times `c`. -/
noncomputable def AddEquiv.intBaseChange {G : Type*} [AddCommGroup G] (e : G ≃+ ℤ) (k : Type*)
    [CommRing k] : k ⊗[ℤ] G ≃ₗ[k] k :=
  (e.toIntLinearEquiv.baseChange ℤ k _ _).trans (TensorProduct.AlgebraTensorModule.rid ℤ k k)

/-- The isomorphism of `k ⊗ G` with `k` given by an isomorphism `e` of `G` with the integers
takes `c ⊗ x` to `e x` times `c`. -/
theorem AddEquiv.intBaseChange_tmul {G : Type*} [AddCommGroup G] (e : G ≃+ ℤ) (k : Type*)
    [CommRing k] (c : k) (x : G) : e.intBaseChange k (c ⊗ₜ[ℤ] x) = (e x : k) * c := by
  change (e x : ℤ) • c = _
  rw [zsmul_eq_mul]
