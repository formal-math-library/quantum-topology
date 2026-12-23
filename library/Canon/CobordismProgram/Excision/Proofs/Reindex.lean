import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Reindex

/-!
# Coherent transformations along an equivalence of indices

A map of diagrams that is seen as an equivalence by the coherent transformations into a diagram
of Kan complexes is still seen as one after both are restricted along an equivalence of indices.

## Main results

* `CobordismProgram.isWeakEquivalence_precomp_whiskerLeft`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow

namespace CobordismProgram

variable {I J : Type} [SmallCategory I] [SmallCategory J]

/-- Restriction along an equivalence of indices keeps the maps that coherent transformations
into a diagram of Kan complexes see as equivalences. -/
theorem isWeakEquivalence_precomp_whiskerLeft (e : I ≌ J) {F F' : J ⥤ SSet.{0}} {α : F' ⟶ F}
    {G : J ⥤ SSet.{0}} (hG : ∀ j, SSet.KanComplex (G.obj j))
    (h : HigherCat.IsWeakEquivalence (coherentNat.precomp α G)) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerLeft e.functor α) (e.functor ⋙ G)) := by
  let Z := Canon.InjectiveReplacement.obj G
  let Z' := Canon.InjectiveReplacement.obj (e.functor ⋙ G)
  let r : e.functor ⋙ Z ⟶ Z' := Canon.InjectiveReplacement.reindex e.functor G
  have hZ : Canon.IsInjectivelyFibrant (e.functor ⋙ Z) :=
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG).comp_equivalence e
  have hr : Canon.IsLevelwiseWeakEquivalence r := fun i => by
    have hu := NatTrans.congr_app
      (Canon.InjectiveReplacement.whiskerLeft_unit_reindex e.functor G) i
    rw [NatTrans.comp_app, Functor.whiskerLeft_app] at hu
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G (e.functor.obj i))).1 ?_
    rw [hu]
    exact Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ i
  have hpost : ∀ W, Canon.IsWeakEquivalence (Canon.mapSpace.postcomp W r) := fun W =>
    Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hr hZ
      (Canon.InjectiveReplacement.isInjectivelyFibrant fun i => hG _) W
  rw [← HigherCat.Bridge.isWeakEquivalence_iff, HigherCat.Bridge.precomp_eq,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
    Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)] at h ⊢
  refine (Canon.IsWeakEquivalence.comp_iff_right (hpost (e.functor ⋙ F))).1 ?_
  have hcomm : Canon.mapSpace.postcomp _ r ≫
      Canon.mapSpace.precomp (Functor.whiskerLeft e.functor α) Z' =
      Canon.mapSpace.precomp (Functor.whiskerLeft e.functor α) (e.functor ⋙ Z) ≫
        Canon.mapSpace.postcomp _ r := rfl
  rw [hcomm, Canon.IsWeakEquivalence.comp_iff_left (hpost _)]
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (Powers.reindexMap e.functor F Z))).1 ?_
  rw [← Powers.precomp_comp_reindexMap, Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso _)]
  exact h

end CobordismProgram
