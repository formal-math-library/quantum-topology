import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismSingularities.Proofs.Structured.Assembly.Constancy
import Canon.CobordismSingularities.Proofs.Structured.Assembly.EvalPairs
import Canon.CobordismSingularities.Structured.Proofs.Looping.LoopTheories
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.ForgetSmoothing
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete

/-!
# The deduction of the cobordism hypothesis with structured singularities

For a target with duals, the assertions of the theorem follow from one input: that the square of
orbit diagrams given by the products with the links is cocartesian for the target.

## Main results

* `CobordismSingularities.Structured.cobordism_hypothesis_singularities_of_square`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open CobordismLow (PairOrbit.desc PairOrbit.map)

noncomputable section

namespace CobordismSingularities.Structured

/-- The field theories of the bordisms of a datum with singularities form an `∞`-groupoid. -/
theorem isEssentiallyConstant_symmMonoidalFun_datum {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun X.bord C) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := X.length_le; omega⟩
  exact isEssentiallyConstant_symmMonoidalFun_bord X.toStructuredShape X.isDatumShape C hC

/-- **The cobordism hypothesis with singularities from its square.**  For a target with duals
for which the square of orbit diagrams given by the products with the links is cocartesian, the
theories with values in the looping are its objects and its arrows out of the unit, the functors
out of the bordisms form an `∞`-groupoid, and the zigzag onto the pairs is one of weak homotopy
equivalences. -/
theorem cobordism_hypothesis_singularities_of_square {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1)) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hsq : IsCocartesianFor C
      (PairOrbit.desc (F := framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
        (F' := Functor.uncurry.obj X.below.bord) X.product.1.app X.product_natural
        X.product_invariant)
      (PairOrbit.map (G := orthogonalSing (n - (k + 1))) (suspendedInclusion X)
        (𝟙 X.smoothFrames))
      (Functor.uncurry.map X.inclusion)
      (PairOrbit.desc (F := boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
        (F' := Functor.uncurry.obj X.bord) X.productBdry X.productBdry_natural
        X.productBdry_invariant)) :
    (IsWeakEquivalence (evalLoopPoint k (n - (k + 1)) X.length_eq C) ∧
      IsWeakEquivalence (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C)) ∧
    IsEssentiallyConstant (symmMonoidalFun X.bord C) ∧
    IsWeakEquivalence X.forgetSmoothing ∧
    IsWeakEquivalence (X.forgetFramed C) ∧
    IsWeakEquivalence (X.forgetBoundary C) ∧
    IsWeakEquivalence (X.forgetPairs C) ∧
    IsWeakEquivalence (X.evalPairs C) :=
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have := StrataSmoothing.kanComplex_smoothFrames X
  have hw := (Bridge.isWeakEquivalence_iff _).1
    (StrataSmoothing.isWeakEquivalence_forgetSmoothing X)
  ⟨⟨Looping.isWeakEquivalence_evalLoopPoint k (n - (k + 1)) X.length_eq hC hD,
      Looping.isWeakEquivalence_evalLoopHalfInterval k (n - (k + 1)) X.length_eq hC hD⟩,
    isEssentiallyConstant_symmMonoidalFun_datum X C hC, hw, isWeakEquivalence_forgetFramed hw,
    isWeakEquivalence_forgetBoundary hw, isWeakEquivalence_forgetPairs hT hw,
    isWeakEquivalence_evalPairs X hT hsq⟩

end CobordismSingularities.Structured
