import Canon.CobordismLow.Structured.Proofs.Local.Basic

/-!
# Local maps between targets

A map between the diagrams of two targets that coherent transformations into both see as an
equivalence is a levelwise weak equivalence.

## Main results

* `CobordismProgram.Excision.isWeakEquivalence_app_of_precomp`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow

namespace CobordismProgram.Excision

variable {N : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

/-- A map between targets along which the restriction into both of them is a weak equivalence
is a levelwise weak equivalence. -/
theorem isWeakEquivalence_app_of_precomp (hA : Local.IsTarget A) (hB : Local.IsTarget B)
    {α : Functor.uncurry.obj A ⟶ Functor.uncurry.obj B}
    (hαA : HigherCat.IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj A)))
    (hαB : HigherCat.IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj B)))
    (d : Local.Index N) : HigherCat.IsWeakEquivalence (α.app d) := by
  let f := Canon.InjectiveReplacement.map α
  let uA := Canon.InjectiveReplacement.unit (Functor.uncurry.obj A)
  let uB := Canon.InjectiveReplacement.unit (Functor.uncurry.obj B)
  have hu : uA ≫ f = α ≫ uB := Canon.InjectiveReplacement.unit_map α
  have hpre : ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}, Local.IsTarget C →
      HigherCat.IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj C)) →
      Canon.IsWeakEquivalence (Canon.mapSpace.precomp f (Local.model C)) := fun {C} hC h => by
    have hZ := Local.isInjectivelyFibrant_model hC
    rw [← HigherCat.Bridge.isWeakEquivalence_iff, HigherCat.Bridge.precomp_eq,
      Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
      Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)] at h
    refine (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _) hZ)).1 ?_
    rw [← Canon.mapSpace.precomp_comp, hu, Canon.mapSpace.precomp_comp]
    exact (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _) hZ).comp h
  have hf := Canon.mapSpace.isLevelwiseWeakEquivalence_of_precomp f
    (Local.isInjectivelyFibrant_model hA) (Local.isInjectivelyFibrant_model hB) (hpre hA hαA)
    (hpre hB hαB)
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 ((Canon.IsWeakEquivalence.comp_iff_left
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit (Functor.uncurry.obj B) d)).1 ?_)
  rw [← NatTrans.comp_app, ← hu, NatTrans.comp_app]
  exact (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ d).comp (hf d)

end CobordismProgram.Excision
