/-
Injectively fibrant diagrams on equivalent categories.
-/
import Canon.Lemmas.HigherFusion.Pants.FibrantDiagrams

/-!
# Injectively fibrant diagrams on equivalent categories

## Main results

* `AdditionalLemmas.CircleCore.isInjectivelyFibrant_comp`: pull back along an equivalence.
* `AdditionalLemmas.CircleCore.isInjectivelyFibrant_obj`: values of a diagram of diagrams.
-/

universe u

open CategoryTheory HigherCat
open Published3 (IsInjectivelyFibrant)

namespace AdditionalLemmas.CircleCore

variable {J J' : Type*} [Category* J] [Category* J'] {X : J ⥤ SSet.{u}}

/-- **Injectively fibrant diagrams pull back along equivalences.** -/
theorem isInjectivelyFibrant_comp (hX : IsInjectivelyFibrant X) (e : J' ≌ J) :
    IsInjectivelyFibrant (e.functor ⋙ X) := by
  intro A B i _ hi f
  have : Mono (Functor.whiskerLeft e.inverse i) :=
    have (j : J) : Mono ((Functor.whiskerLeft e.inverse i).app j) :=
      inferInstanceAs (Mono (i.app _))
    NatTrans.mono_of_mono_app _
  obtain ⟨g, hg⟩ := hX (Functor.whiskerLeft e.inverse i) (fun j => hi _)
    (Functor.whiskerLeft e.inverse f ≫ Functor.whiskerRight e.counitIso.hom X)
  refine ⟨Functor.whiskerRight e.unitIso.hom B ≫ Functor.whiskerLeft e.functor g, ?_⟩
  ext j : 2
  have h₁ : i.app _ ≫ g.app (e.functor.obj j) =
      f.app _ ≫ X.map (e.counitIso.hom.app (e.functor.obj j)) :=
    congrArg (fun t => t.app (e.functor.obj j)) hg
  have h₂ : A.map (e.unitIso.hom.app j) ≫ f.app _ =
      f.app j ≫ X.map (e.functor.map (e.unitIso.hom.app j)) := f.naturality _
  change i.app j ≫ B.map (e.unitIso.hom.app j) ≫ g.app (e.functor.obj j) = f.app j
  rw [← reassoc_of% i.naturality (e.unitIso.hom.app j), h₁, reassoc_of% h₂, ← X.map_comp,
    e.functor_unitIso_comp, X.map_id]
  exact Category.comp_id _

/-- Injective fibrancy is invariant under isomorphisms. -/
theorem isInjectivelyFibrant_of_iso (hX : IsInjectivelyFibrant X) {Y : J ⥤ SSet.{u}} (e : X ≅ Y) :
    IsInjectivelyFibrant Y := by
  intro A B i _ hi f
  obtain ⟨g, hg⟩ := hX i hi (f ≫ e.inv)
  exact ⟨g ≫ e.hom, by rw [reassoc_of% hg, e.inv_hom_id, Category.comp_id]⟩

/-- The values of an injectively fibrant diagram of diagrams. -/
theorem isInjectivelyFibrant_obj {C : Type*} [Category.{0} C] {E : Type*} [Category* E]
    {Z : C ⥤ E ⥤ SSet.{u}} (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z)) (c : C) :
    IsInjectivelyFibrant (Z.obj c) := fun A B i _ hi f => by
  obtain ⟨g, hg, -⟩ := HigherFusion.Pants.exists_extension_rel hZ i hi (fun _ => False)
    (fun _ _ h => h) f (fun _ h => h.elim) (fun _ _ h => h.elim) (fun _ h => h.elim)
  exact ⟨g, hg⟩

end AdditionalLemmas.CircleCore
