/-
Functors that preserve compact objects are the left adjoints of functors that preserve filtered
colimits.
-/
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.PrTensor.IndObjects
import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Compact functors between compactly generated categories

The compact objects of a compactly generated category determine it, as their ind-completion. For a
functor out of such a category this file compares preservation of compact objects with properties of
the right adjoint and of the restriction to the compact objects.

## Main statements

* `Checks.CompactFunctors.isIndCompletion_ι`: a locally finitely presentable category is the
  ind-completion of its compact objects.
* `Checks.CompactFunctors.preservesCompactObjects_iff`: a left adjoint out of an ind-completion
  preserves compact objects exactly when its right adjoint preserves filtered colimits.
* `Checks.CompactFunctors.preservesColimits_and_preservesCompactObjects_iff`: a functor out of a
  locally finitely presentable category is cocontinuous and preserves compact objects exactly
  when it has a right adjoint that preserves filtered colimits.
* `Checks.CompactFunctors.preservesCompactObjects_iff_exists_restriction`: a functor between
  ind-completions preserves compact objects exactly when it restricts to a functor between the
  completed categories, the second of which has split idempotents.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 3.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite PrTensor PrTensorLemmas

namespace Checks.CompactFunctors

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
variable {M₀ : Type (u + 1)} [Category.{u} M₀] {I : M₀ ⥤ C}

/-! ### Compactly generated categories -/

/-- A locally finitely presentable category is the ind-completion of the full subcategory of its
compact objects. -/
theorem isIndCompletion_ι [IsLocallyFinitelyPresentable.{u} C] :
    IsIndCompletion (ObjectProperty.isFinitelyPresentable.{u} C).ι where
  full := inferInstance
  faithful := inferInstance
  isFinitelyPresentable_obj X := X.property
  hasFilteredColimits := ⟨fun _ _ _ => inferInstance⟩
  exists_isColimit Y := by
    have := Cardinal.fact_isRegular_aleph0.{u}
    obtain ⟨J, _, _, ⟨p⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable C
      Cardinal.aleph0.{u}).exists_colimitsOfShape Y
    have hp : ∀ j, ObjectProperty.isFinitelyPresentable.{u} C (p.diag.obj j) := p.prop_diag_obj
    exact ⟨J, inferInstance, isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u},
      ObjectProperty.lift _ p.diag hp, _, ⟨p.isColimit⟩, ⟨Iso.refl _⟩⟩

/-! ### The right adjoint -/

/-- **The right adjoint of a functor that preserves compact objects preserves filtered
colimits**, when the source is an ind-completion: an object `Y` of the source is determined by
the sets `Hom(I X, Y)`, and `Hom(I X, G -)` is `Hom(F (I X), -)`. -/
theorem preservesFilteredColimits (hI : IsIndCompletion I) {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (hF : PreservesCompactObjects F) : PreservesFilteredColimitsOfSize.{u, u} G where
  preserves_filtered_colimits J _ _ := by
    have := hI.full
    have := hI.faithful
    have := full_restrictedYoneda hI.isFinitelyPresentable_obj hI.exists_isColimit
    have := faithful_restrictedYoneda hI.exists_isColimit
    refine ⟨fun {K} => ⟨fun {c} hc => ⟨isColimitOfReflects (restrictedYoneda I)
      (evaluationJointlyReflectsColimits _ fun X => ?_)⟩⟩⟩
    have hX := hF _ (hI.isFinitelyPresentable_obj X.unop)
    have h : PreservesColimitsOfShape J (coyoneda.obj (op (F.obj (I.obj X.unop)))) :=
      inferInstance
    have : PreservesColimitsOfShape J (G ⋙ coyoneda.obj (op (I.obj X.unop))) :=
      preservesColimitsOfShape_of_natIso (F := coyoneda.obj (op (F.obj (I.obj X.unop))))
        (adj.compCoyonedaIso.app (op (I.obj X.unop)))
    exact isColimitOfPreserves (G ⋙ coyoneda.obj (op (I.obj X.unop))) hc

/-- A left adjoint out of an ind-completion preserves compact objects exactly when its right
adjoint preserves filtered colimits. -/
theorem preservesCompactObjects_iff (hI : IsIndCompletion I) {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) : PreservesCompactObjects F ↔ PreservesFilteredColimitsOfSize.{u, u} G := by
  refine ⟨preservesFilteredColimits hI adj, fun hG X hX => ?_⟩
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : G.IsCardinalAccessible Cardinal.aleph0.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2 inferInstance
  exact adj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u} X

/-- **The compact functors out of a compactly generated category.** A functor out of a locally
finitely presentable category is cocontinuous and preserves compact objects exactly when it has
a right adjoint that preserves filtered colimits. -/
theorem preservesColimits_and_preservesCompactObjects_iff [IsLocallyFinitelyPresentable.{u} C]
    (F : C ⥤ D) :
    PreservesColimitsOfSize.{u, u} F ∧ PreservesCompactObjects F ↔
      ∃ G : D ⥤ C, Nonempty (F ⊣ G) ∧ PreservesFilteredColimitsOfSize.{u, u} G := by
  constructor
  · rintro ⟨_, hF⟩
    have : IsLocallyPresentable.{u} C :=
      ⟨Cardinal.aleph0.{u}, Cardinal.fact_isRegular_aleph0.{u}, inferInstance⟩
    have := F.isLeftAdjoint_of_isLocallyPresentable
    exact ⟨F.rightAdjoint, ⟨Adjunction.ofIsLeftAdjoint F⟩,
      preservesFilteredColimits isIndCompletion_ι (Adjunction.ofIsLeftAdjoint F) hF⟩
  · rintro ⟨G, ⟨adj⟩, hG⟩
    exact ⟨adj.leftAdjoint_preservesColimits,
      (preservesCompactObjects_iff isIndCompletion_ι adj).2 hG⟩

/-! ### The restriction to compact objects -/

/-- A retract of a value of a fully faithful functor out of a category with split idempotents is
isomorphic to a value. -/
theorem essImage_of_retract [I.Full] [I.Faithful] [IsIdempotentComplete M₀] {X : M₀} {Y : C}
    (s : Retract Y (I.obj X)) : I.essImage Y := by
  obtain ⟨q, hq⟩ := I.map_surjective (s.r ≫ s.i)
  have hqq : q ≫ q = q := I.map_injective (by simp [hq])
  obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X q hqq
  refine ⟨Z, ⟨⟨I.map i ≫ s.r, s.i ≫ I.map p, ?_, ?_⟩⟩⟩
  · have h : I.map i ≫ I.map q ≫ I.map p = 𝟙 (I.obj Z) := by
      rw [← I.map_comp, ← I.map_comp, ← hpi, Category.assoc, hip, Category.comp_id, hip, I.map_id]
    rw [hq] at h
    simpa using h
  · have h : s.i ≫ I.map q ≫ s.r = 𝟙 Y := by simp [hq]
    rw [← hpi, I.map_comp] at h
    simpa using h

/-- **Compact functors are extensions of functors between the compact objects.** A functor
between ind-completions preserves compact objects exactly when it restricts, up to isomorphism,
to a functor between the completed categories, the second of which has split idempotents. -/
theorem preservesCompactObjects_iff_exists_restriction {N₀ : Type (u + 1)} [Category.{u} N₀]
    [IsIdempotentComplete N₀] {J : N₀ ⥤ D} (hI : IsIndCompletion I) (hJ : IsIndCompletion J)
    (F : C ⥤ D) : PreservesCompactObjects F ↔ ∃ F₀ : M₀ ⥤ N₀, Nonempty (I ⋙ F ≅ F₀ ⋙ J) := by
  have := hJ.full
  have := hJ.faithful
  have := Cardinal.fact_isRegular_aleph0.{u}
  constructor
  · intro hF
    have h (X : M₀) : J.essImage (F.obj (I.obj X)) := by
      have hX := hF _ (hI.isFinitelyPresentable_obj X)
      obtain ⟨K, _, _, G, c, ⟨hc⟩, ⟨e⟩⟩ := hJ.exists_isColimit (F.obj (I.obj X))
      obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc e.inv
      exact essImage_of_retract (X := G.obj j)
        ⟨p, c.ι.app j ≫ e.hom, by rw [reassoc_of% hp, e.inv_hom_id]⟩
    exact ⟨J.essImage.lift (I ⋙ F) h ⋙ J.toEssImage.inv, ⟨
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (J.essImage.lift (I ⋙ F) h)
        J.toEssImage.asEquivalence.counitIso.symm) J.essImage.ι⟩⟩
  · rintro ⟨F₀, ⟨e⟩⟩ Y hY
    obtain ⟨K, _, _, G, c, ⟨hc⟩, ⟨i⟩⟩ := hI.exists_isColimit Y
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc i.inv
    have s : Retract Y (I.obj (G.obj j)) :=
      ⟨p, c.ι.app j ≫ i.hom, by rw [reassoc_of% hp, i.inv_hom_id]⟩
    have : IsFinitelyPresentable.{u} ((F₀ ⋙ J).obj (G.obj j)) := hJ.isFinitelyPresentable_obj _
    have : IsFinitelyPresentable.{u} (F.obj (I.obj (G.obj j))) :=
      isCardinalPresentable_of_iso (e.app (G.obj j)).symm _
    exact (s.map F).isCardinalPresentable _

end Checks.CompactFunctors
