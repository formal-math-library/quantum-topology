import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.UniverseDescent

/-!
# Collapse of a diagram onto a small injectively fibrant one

A diagram of homotopically small Kan complexes maps by a levelwise weak equivalence to the lift of
an injectively fibrant diagram of the smaller universe.

## Main results

* `ComparisonTheorems.TCPresentation.isInjectivelyFibrant_of_ulift`
* `ComparisonTheorems.TCPresentation.exists_fibrantCollapse`
-/

universe w v

open CategoryTheory HigherCat BraidedDualizability.BrTensModel.Small

namespace ComparisonTheorems.TCPresentation

variable {J : Type} [SmallCategory J]

/-- An isomorphism of diagrams preserves injective fibrancy. -/
theorem isInjectivelyFibrant_of_iso {E F : J ⥤ SSet.{w}} (e : E ≅ F)
    (hE : Canon.IsInjectivelyFibrant E) : Canon.IsInjectivelyFibrant F := fun A B i hi hi' u ↦ by
  obtain ⟨v, hv⟩ := hE i hi hi' (u ≫ e.inv)
  exact ⟨v ≫ e.hom, by rw [reassoc_of% hv, e.inv_hom_id, Category.comp_id]⟩

/-- A diagram is injectively fibrant when its lift to a larger universe is. -/
theorem isInjectivelyFibrant_of_ulift {B : J ⥤ SSet.{w}}
    (h : Canon.IsInjectivelyFibrant (B ⋙ SSet.uliftFunctor.{v})) :
    Canon.IsInjectivelyFibrant B := fun A A' i hi hi' u ↦ by
  have hm : Mono (Functor.whiskerRight i SSet.uliftFunctor.{v}) := by
    have (j : J) : Mono ((Functor.whiskerRight i SSet.uliftFunctor.{v}).app j) := by
      have (m : SimplexCategoryᵒᵖ) :
          Mono (((Functor.whiskerRight i SSet.uliftFunctor.{v}).app j).app m) := by
        have := (NatTrans.mono_iff_mono_app (i.app j)).1 ((NatTrans.mono_iff_mono_app i).1 hi j) m
        exact (mono_iff_injective _).2 (Equiv.ulift.symm.injective.comp
          (((mono_iff_injective _).1 this).comp Equiv.ulift.injective))
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have hw : Canon.IsLevelwiseWeakEquivalence (Functor.whiskerRight i SSet.uliftFunctor.{v}) :=
    fun j ↦ by
      have := (Bridge.isWeakEquivalence_iff _).1 (hi' j)
      rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat] at this
      exact (Bridge.isWeakEquivalence_iff _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
        ((SSet.Ulift.isWeakEquivalence_map_iff.{v} _).2 this))
  obtain ⟨v, hv⟩ := h _ hm hw (Functor.whiskerRight u SSet.uliftFunctor.{v})
  obtain ⟨v, rfl⟩ := (SSet.Ulift.fullyFaithful.{v}.whiskeringRight J).map_surjective v
  exact ⟨v, (SSet.Ulift.fullyFaithful.{v}.whiskeringRight J).map_injective hv⟩

/-- A diagram of homotopically small Kan complexes maps by a levelwise weak equivalence to the lift
of an injectively fibrant diagram of the smaller universe. -/
theorem exists_fibrantCollapse (D : J ⥤ SSet.{max w v}) (hK : ∀ j, SSet.KanComplex (D.obj j))
    (hD : ∀ j, IsHoSmall.{w} (D.obj j)) :
    ∃ (B : J ⥤ SSet.{w}) (r : D ⟶ B ⋙ SSet.uliftFunctor.{v}),
      Canon.IsInjectivelyFibrant B ∧ Canon.IsInjectivelyFibrant (B ⋙ SSet.uliftFunctor.{v}) ∧
        ∀ j, IsWeakEquivalence (r.app j) := by
  obtain ⟨B, r, hB, hB', hr⟩ := exists_collapse.{w, v} D hK hD
  let R := Canon.InjectiveReplacement.obj (B ⋙ SSet.uliftFunctor.{v})
  have hR : Canon.IsInjectivelyFibrant R := Canon.InjectiveReplacement.isInjectivelyFibrant hB'
  obtain ⟨B', e, -⟩ := exists_shrink.{w, v} R fun j m ↦ small_injectiveReplacement _
    (fun _ _ ↦ inferInstanceAs (_root_.Small.{w} (ULift.{v} _))) j m
  have hB'' := isInjectivelyFibrant_of_iso e.symm hR
  refine ⟨B', r ≫ Canon.InjectiveReplacement.unit _ ≫ e.inv,
    isInjectivelyFibrant_of_ulift hB'', hB'', fun j ↦ (hr j).comp ?_⟩
  exact ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ j)).comp
      (isWeakEquivalence_of_isIso _)

end ComparisonTheorems.TCPresentation
