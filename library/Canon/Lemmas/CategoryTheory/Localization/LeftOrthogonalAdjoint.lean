import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedAdjoint

/-!
# The left adjoint of a localisation functor

If every object receives a morphism of `W` from an object that is left orthogonal to `W`, then the
localisation functor at `W` has a left adjoint
(`CategoryTheory.MorphismProperty.isRightAdjoint_of_leftOrthogonal`).  The values of a left adjoint
are left orthogonal, and its counit becomes invertible in the localisation
(`CategoryTheory.Adjunction.isIso_map_counit`).
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {W : MorphismProperty C}

/-- A localisation functor has a left adjoint if there are enough left orthogonal objects. -/
theorem MorphismProperty.isRightAdjoint_of_leftOrthogonal (L : C ⥤ D) [L.IsLocalization W]
    (h : ∀ X : C, ∃ (Y : C) (e : Y ⟶ X), W e ∧ W.LeftOrthogonal Y) : L.IsRightAdjoint := by
  have := Localization.essSurj L W
  choose R e he hR using h
  let α (d : D) : d ≅ L.obj (R (L.objPreimage d)) :=
    (L.objObjPreimageIso d).symm ≪≫ (Localization.isoOfHom L W (e _) (he _)).symm
  have hα (d : D) (N : C) :
      Function.Bijective fun g : R (L.objPreimage d) ⟶ N => (α d).hom ≫ L.map g :=
    ((α d).homFromEquiv.symm.bijective).comp (bijective_map_of_leftOrthogonal L (hR _) N)
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (fun d N => Equiv.ofBijective _ (hα d N))
    fun d N N' g f => by simp⟩⟩

namespace Adjunction

variable (W) {L : C ⥤ D} [L.IsLocalization W] {F : D ⥤ C} (adj : F ⊣ L)

include adj in
/-- The values of a left adjoint of the localisation functor are left orthogonal. -/
theorem leftOrthogonal_obj_of_isLocalization (d : D) : W.LeftOrthogonal (F.obj d) :=
  adj.leftOrthogonal_obj (W₁ := .isomorphisms D) (fun _ _ f hf => Localization.inverts L W f hf)
    fun _ _ f (_ : IsIso f) => (asIso f).homToEquiv.bijective

include W in
/-- The counit becomes invertible in the localisation. -/
theorem isIso_map_counit (X : C) : IsIso (L.map (adj.counit.app X)) := by
  refine ⟨adj.unit.app (L.obj X), ?_, adj.right_triangle_components X⟩
  obtain ⟨g, hg⟩ := (MorphismProperty.bijective_map_of_leftOrthogonal L
    (adj.leftOrthogonal_obj_of_isLocalization W (L.obj X)) (F.obj (L.obj X))).2
      (L.map (adj.counit.app X) ≫ adj.unit.app (L.obj X))
  have h : g = 𝟙 _ := (adj.homEquiv _ _).injective (by
    rw [homEquiv_unit, homEquiv_unit]
    dsimp only at hg
    rw [hg, L.map_id]
    simp)
  rw [← hg, h]
  exact L.map_id _

end Adjunction

end CategoryTheory
