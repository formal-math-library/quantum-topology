/-
Modules over Harish-Chandra pairs with a connected group.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Determined
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Tensor
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# Modules over pairs with a connected group

Let `(𝔤, K)` be a Harish-Chandra pair over a field of characteristic zero with `K` connected and `𝔤`
finite-dimensional.  An algebraic action of `K` on a `𝔤`-module whose derivative is the action of
the Lie algebra `𝔨` of `K` is compatible with the action of `𝔤`, and there is at most one.

## Main definitions

* `ComplementaryLemmas.gkModuleOfIsAlgebraic`: the `(𝔤, K)`-module.
-/

noncomputable section

open LieAlgebra TensorProduct

namespace ComplementaryLemmas

variable {k g K : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [FiniteDimensional k g]
  [Group K] {P : HarishChandraPair k g K} [Algebra.FiniteType k P.regular.Ring]
  [IsDomain P.regular.Ring] {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule g V]
  [LieModule k g V]

/-- A `𝔤`-module with an algebraic action of `K` whose derivative is the action of `𝔨` is a
`(𝔤, K)`-module, for a connected group `K`. -/
def gkModuleOfIsAlgebraic {ρ : Representation k K V}
    (hρ : P.regular.IsAlgebraic ρ fun ξ ↦ LieModule.toEnd k g V (P.lieEquiv ξ)) : P.GKModule V where
  rep := ρ
  locallyFinite := hρ.locallyFinite
  hasDerivative := hρ.hasDerivative
  rep_lie κ x v := by
    refine (P.isAlgebraic_Ad.tprod hρ).map_apply hρ
      (f := (LieModule.toModuleHom k g V : g ⊗[k] V →ₗ[k] V)) (fun ξ t ↦ ?_) κ (x ⊗ₜ v) |>.symm
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x v =>
      change ⁅⁅(P.lieEquiv ξ : g), x⁆, v⁆ + ⁅x, ⁅(P.lieEquiv ξ : g), v⁆⁆ = _
      exact (leibniz_lie _ _ _).symm

end ComplementaryLemmas
