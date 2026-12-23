import Canon.AlgebraicTopology.Quasicategory.Correspondence

universe v u

open CategoryTheory

namespace CategoryTheory

namespace Correspondence.Agreement

variable {A : Type u} [Category.{v} A] {B : Type u} [Category.{v} B]

/-- A functor that is full, faithful and bijective on objects is an isomorphism of
categories (an isomorphism in `Cat`). -/
theorem isIso_toCatHom_of_bijective_obj (F : A ⥤ B) [F.Full] [F.Faithful]
    (hF : Function.Bijective F.obj) : IsIso F.toCatHom := by
  let e := Equiv.ofBijective F.obj hF
  have h (y : B) : F.obj (e.symm y) = y := e.apply_symm_apply y
  let G : B ⥤ A :=
    { obj := e.symm
      map := fun {y y'} g => F.preimage (eqToHom (h y) ≫ g ≫ eqToHom (h y').symm)
      map_id := fun y => F.map_injective (by
        simp only [Functor.map_preimage, Functor.map_id, Category.id_comp, eqToHom_trans,
          eqToHom_refl])
      map_comp := fun f g => F.map_injective (by
        simp only [Functor.map_preimage, Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]) }
  have hFG : F ⋙ G = 𝟭 A := by
    refine Functor.ext (fun x => e.symm_apply_apply x) (fun x x' f => F.map_injective ?_)
    refine (F.map_preimage _).trans ?_
    simp only [Functor.id_map, Functor.map_comp, eqToHom_map]
    exact congrArg (· ≫ _) (eqToHom_map F _).symm
  have hGF : G ⋙ F = 𝟭 B :=
    Functor.ext (fun y => e.apply_symm_apply y) (fun y y' g => F.map_preimage _)
  exact ⟨⟨G.toCatHom, Cat.Hom.ext hFG, Cat.Hom.ext hGF⟩⟩

end Correspondence.Agreement

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- `D` is a full subcategory of a correspondence `M`: `M.inr` is bijective on morphisms,
`Hom_D(d, d') ≅ Hom_M(d, d')`.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.bijective_inr_map (M : Correspondence C D) (d d' : D) :
    Function.Bijective (M.inr.map : (d ⟶ d') → _) :=
  have := M.full_inr
  have := M.faithful_inr
  ⟨M.inr.map_injective, M.inr.map_surjective⟩

/-- `C = p⁻¹{0}`: for a correspondence `M`, the corestriction of `M.inl` to the full subcategory
of `M.carrier` on `{x | M.p.obj x = 0}` is an isomorphism of categories.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.isIso_lift_inl (M : Correspondence C D) :
    IsIso (ObjectProperty.lift (fun x : M.carrier => M.p.obj x = 0) M.inl M.inl_p).toCatHom := by
  have := M.full_inl
  have := M.faithful_inl
  refine Correspondence.Agreement.isIso_toCatHom_of_bijective_obj _
    ⟨fun c c' h => M.inl_obj_injective (congrArg ObjectProperty.FullSubcategory.obj h),
      fun x => ?_⟩
  obtain ⟨c, hc⟩ := M.exists_inl x.obj x.property
  exact ⟨c, ObjectProperty.FullSubcategory.ext hc⟩

/-- `D = p⁻¹{1}`: for a correspondence `M`, the corestriction of `M.inr` to the full subcategory
of `M.carrier` on `{x | M.p.obj x = 1}` is an isomorphism of categories.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.isIso_lift_inr (M : Correspondence C D) :
    IsIso (ObjectProperty.lift (fun x : M.carrier => M.p.obj x = 1) M.inr M.inr_p).toCatHom := by
  have := M.full_inr
  have := M.faithful_inr
  refine Correspondence.Agreement.isIso_toCatHom_of_bijective_obj _
    ⟨fun d d' h => M.inr_obj_injective (congrArg ObjectProperty.FullSubcategory.obj h),
      fun x => ?_⟩
  obtain ⟨d, hd⟩ := M.exists_inr x.obj x.property
  exact ⟨d, ObjectProperty.FullSubcategory.ext hd⟩

/-- `M.inl` is an isomorphism of categories from `C` onto the full subcategory of `M.carrier` on
`{x | M.p.obj x = 0}`: an isomorphism in `Cat` whose composite with the inclusion is `M.inl`.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.exists_iso_fibre_zero (M : Correspondence C D) :
    ∃ e : Cat.of C ≅ Cat.of (ObjectProperty.FullSubcategory fun x : M.carrier => M.p.obj x = 0),
      e.hom.toFunctor ⋙ ObjectProperty.ι _ = M.inl :=
  have := M.isIso_lift_inl
  ⟨asIso (ObjectProperty.lift (fun x : M.carrier => M.p.obj x = 0) M.inl M.inl_p).toCatHom, rfl⟩

/-- `M.inr` is an isomorphism of categories from `D` onto the full subcategory of `M.carrier` on
`{x | M.p.obj x = 1}`: an isomorphism in `Cat` whose composite with the inclusion is `M.inr`.
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
theorem Correspondence.exists_iso_fibre_one (M : Correspondence C D) :
    ∃ e : Cat.of D ≅ Cat.of (ObjectProperty.FullSubcategory fun x : M.carrier => M.p.obj x = 1),
      e.hom.toFunctor ⋙ ObjectProperty.ι _ = M.inr :=
  have := M.isIso_lift_inr
  ⟨asIso (ObjectProperty.lift (fun x : M.carrier => M.p.obj x = 1) M.inr M.inr_p).toCatHom, rfl⟩

end CategoryTheory
