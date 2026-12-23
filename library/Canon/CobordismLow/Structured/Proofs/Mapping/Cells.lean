import Canon.CobordismLow.Structured.Proofs.EssentiallyConstant
import Canon.CobordismLow.Structured.Proofs.Local.Power

/-!
# Restriction along the frames at every walking cell

When the map from the orbits of framed bordisms and frames is local, restriction along the frames
is a weak equivalence at every multi-index, since powers of the targets are targets again.  So
the structured theories form an `∞`-groupoid as soon as the framed ones do.

## Main results

* `CobordismLow.isWeakEquivalence_restrictionAt_of_isLocal`
* `CobordismLow.isEssentiallyConstant_structured_of_isLocal`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismLow

open HigherCat HigherBord

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Restriction along the frames is a weak equivalence at every multi-index when the map of
orbits is local. -/
theorem isWeakEquivalence_restrictionAt_of_isLocal
    (h : Local.IsLocal (frameOrbitsToBord (n := n) E)) (hC : IsSymmetricMonoidalComplete C)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (restrictionAt E C k) :=
  (isWeakEquivalence_restrictionAt_iff E C k).2
    (h.isWeakEquivalence_precomp_whiskerRight hC ((NUpleSimplicialSpace.cell.{0} n).obj k.unop))

/-- The structured theories form an `∞`-groupoid when the map of orbits is local and the framed
theories form one. -/
theorem isEssentiallyConstant_structured_of_isLocal
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (h : Local.IsLocal (frameOrbitsToBord (n := n) E)) (hC : IsSymmetricMonoidalComplete C)
    (hfr : IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C)) :
    IsEssentiallyConstant
      (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) :=
  isEssentiallyConstant_of_restrictionAt C E hC
    (isWeakEquivalence_restrictionAt_of_isLocal E h hC) hfr

end CobordismLow
