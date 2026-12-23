import Canon.CobordismLow.Powers.Proofs.Continuous

/-!
# Essential constancy of framed field theories from the equivalence for all targets

Framed bordisms are globular, as their continuous model is.  So the framed field theories with
values in every target form an `∞`-groupoid as soon as evaluation at the point identifies them,
for every target, with the fully dualizable objects.

## Main results

* `CobordismLow.isEssentiallyConstant_freeze_pBordFrGamma`
* `CobordismLow.isEssentiallyConstant_symmMonoidalFun_pBordFrGamma`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismLow

variable (n : ℕ)

/-- The framed bordisms are globular. -/
theorem isEssentiallyConstant_freeze_pBordFrGamma (m : SegalGamma) (i : Fin n)
    (k : Fin n → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ (PBordFrGamma n n).obj m) := by
  intro l
  let u := ((freezeFunctor i k).map (toZero l)).op
  let t := fun a : (Fin n → SimplexCategory)ᵒᵖ => ((framedComparison n).app m).app a
  have hw : ∀ a, Canon.IsWeakEquivalence (t a) := fun a =>
    (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toContinuousBord_app n (m, a))
  have hv : Canon.IsWeakEquivalence (((continuousBord n).obj m).map u) :=
    (Bridge.isWeakEquivalence_iff _).2 (((isSymmetricMonoidal_continuousBord n).1 m).2 i k l)
  change HigherCat.IsWeakEquivalence (((PBordFrGamma n n).obj m).map u)
  rw [← Bridge.isWeakEquivalence_iff]
  refine (Canon.IsWeakEquivalence.comp_iff_left (hw _)).1 ?_
  rw [((framedComparison n).app m).naturality u, Canon.IsWeakEquivalence.comp_iff_right (hw _)]
  exact hv

/-- If evaluation at the point identifies the framed field theories with values in every target
with its fully dualizable objects, then they form an `∞`-groupoid for every target. -/
theorem isEssentiallyConstant_symmMonoidalFun_pBordFrGamma
    (h : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C),
      ∃ φ : (symmMonoidalFun (PBordFrGamma n n) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint n C ∧
          HigherCat.IsWeakEquivalence φ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) :=
  Powers.isEssentiallyConstant_symmMonoidalFun (isEssentiallyConstant_freeze_pBordFrGamma n)
    (PBordFrGamma.point n) h C hC

end CobordismLow
