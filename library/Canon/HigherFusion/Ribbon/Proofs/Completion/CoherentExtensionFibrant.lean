import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Strict
import Canon.HigherFusion.Ribbon.Proofs.CalculusReduction
import Canon.HigherFusion.Ribbon.Proofs.Completion.Homotopy

/-!
# Coherent right Kan extensions are fibrant

Strict maps into a coherent right Kan extension are coherent transformations out of restrictions,
so for Kan values it is injectively fibrant, and its maps invert what the extended diagram inverts
after restriction.

## Main results

* `StatementNotions.RibbonCompletion.isInjectivelyFibrant_coherentRan`
* `StatementNotions.RibbonCompletion.isWeakEquivalence_precomp_coherentRan_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

universe u

noncomputable section

namespace StatementNotions.RibbonCompletion

variable {D E : Type} [SmallCategory D] [SmallCategory E] (Φ : E ⥤ D) {H : E ⥤ SSet.{u}}

/-- Strict maps into the extension invert a map exactly when coherent transformations into the
diagram invert its restriction. -/
theorem isWeakEquivalence_precomp_coherentRan_iff {P P' : D ⥤ SSet.{u}} (f : P ⟶ P') :
    Canon.IsWeakEquivalence (mapSpace.precomp f (coherentRan Φ H)) ↔
      HigherCat.IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft Φ f) H) := by
  rw [← Bridge.isWeakEquivalence_iff,
    ← Canon.IsWeakEquivalence.comp_iff_left (f := mapSpace.precomp f (coherentRan Φ H))
      (Canon.IsWeakEquivalence.of_isIso (Bridge.ranMapIso Φ P H).hom),
    HigherFusion.RightExtension.precomp_ranMapIso,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)]

/-- **A coherent right Kan extension of Kan complexes is injectively fibrant.** -/
theorem isInjectivelyFibrant_coherentRan (hH : ∀ e, SSet.KanComplex (H.obj e)) :
    Canon.IsInjectivelyFibrant (coherentRan Φ H) := fun A B i hi hiw v => by
  have := hi
  have : Mono (Functor.whiskerLeft Φ i) :=
    (NatTrans.mono_iff_mono_app _).2 fun e => (NatTrans.mono_iff_mono_app _).1 hi (Φ.obj e)
  have := Bridge.fibration_precomp (Functor.whiskerLeft Φ i) hH
  have hw : Canon.IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft Φ i) H) :=
    (Bridge.isWeakEquivalence_iff _).2 (Bridge.isWeakEquivalence_precomp
      (α := Functor.whiskerLeft Φ i) (fun e => (Bridge.isWeakEquivalence_iff _).1 (hiw _)) hH)
  have := Bridge.kanComplex_coherentNat (G := H) (Φ ⋙ A) hH
  have hr := Canon.IsWeakEquivalence.rlp_of_fibration hw
  let e : Arrow.mk (mapSpace.precomp i (coherentRan Φ H)) ≅
      Arrow.mk (coherentNat.precomp (Functor.whiskerLeft Φ i) H) :=
    Arrow.isoMk (Bridge.ranMapIso Φ B H) (Bridge.ranMapIso Φ A H)
      (HigherFusion.RightExtension.precomp_ranMapIso Φ (H := H) i).symm
  obtain ⟨b, hb⟩ := Canon.surjective_app_zero_of_rlp
    ((MorphismProperty.rlp _).arrow_mk_iso_iff e |>.2 hr) (mapSpace.ofHom v)
  obtain ⟨w, rfl⟩ := Canon.mapSpace.ofHom_surjective b
  rw [Canon.mapSpace.precomp_ofHom] at hb
  exact ⟨w, Canon.mapSpace.ofHom_injective hb⟩

end StatementNotions.RibbonCompletion

end
