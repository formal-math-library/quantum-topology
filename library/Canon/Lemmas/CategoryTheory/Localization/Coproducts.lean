import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Coproducts in a localisation with a left calculus of fractions

If a class of morphisms has a left calculus of fractions and is stable under coproducts indexed
by `J`, its localisation functor takes coproducts indexed by `J` to coproducts
(`CategoryTheory.Localization.nonempty_isColimit_cofan`), so the localised category has them
(`CategoryTheory.Localization.hasCoproductsOfShape_of_leftFractions`). No finiteness of `J` is
needed.
-/

noncomputable section

namespace CategoryTheory.Localization

open Limits MorphismProperty

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W] [W.HasLeftCalculusOfFractions] {J : Type*}
  [W.IsStableUnderCoproductsOfShape J] [HasCoproductsOfShape J C]

omit [L.IsLocalization W] [W.HasLeftCalculusOfFractions] in
/-- The coproduct of morphisms in `W` is in `W`. -/
theorem sigma_map_mem {X Y : J → C} (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, W (f j)) :
    W (Limits.Sigma.map f) :=
  MorphismProperty.colimMap _ fun j => hf j.as

include W

/-- Two morphisms out of a localised coproduct agree when they agree on every summand. -/
theorem sigma_hom_ext (X : J → C) {Z : C} {g g' : L.obj (∐ X) ⟶ L.obj Z}
    (h : ∀ j, L.map (Sigma.ι X j) ≫ g = L.map (Sigma.ι X j) ≫ g') : g = g' := by
  obtain ⟨φ, rfl, rfl⟩ := exists_leftFraction₂ L W g g'
  have := Localization.inverts L W _ φ.hs
  rw [← cancel_mono (L.map φ.s), LeftFraction.map_comp_map_s, LeftFraction.map_comp_map_s]
  have h' (j) : ∃ (P : C) (t : φ.Y' ⟶ P) (_ : W t),
      (Sigma.ι X j ≫ φ.f) ≫ t = (Sigma.ι X j ≫ φ.f') ≫ t := by
    rw [← MorphismProperty.map_eq_iff_postcomp L W, L.map_comp, L.map_comp]
    have := congrArg (· ≫ L.map φ.s) (h j)
    rw [Category.assoc, Category.assoc] at this
    erw [LeftFraction.map_comp_map_s, LeftFraction.map_comp_map_s] at this
    exact this
  choose P t ht hP using h'
  obtain ⟨ψ, hψ⟩ := (RightFraction.mk _ (sigma_map_mem W t ht)
    (Sigma.desc fun _ : J => 𝟙 φ.Y')).exists_leftFraction
  rw [MorphismProperty.map_eq_iff_postcomp L W]
  refine ⟨_, ψ.s, ψ.hs, Sigma.hom_ext _ _ fun j => ?_⟩
  have hj : ψ.s = t j ≫ Sigma.ι P j ≫ ψ.f := by
    simpa using congrArg (Sigma.ι (fun _ : J => φ.Y') j ≫ ·) hψ
  rw [hj]
  simpa [Category.assoc] using congrArg (· ≫ Sigma.ι P j ≫ ψ.f) (hP j)

/-- A family of morphisms out of localised objects comes from one out of the localised
coproduct. -/
theorem exists_sigma_desc (X : J → C) {Z : C} (g : ∀ j, L.obj (X j) ⟶ L.obj Z) :
    ∃ G : L.obj (∐ X) ⟶ L.obj Z, ∀ j, L.map (Sigma.ι X j) ≫ G = g j := by
  choose φ hφ using fun j => exists_leftFraction L W (g j)
  obtain ⟨ψ, hψ⟩ := (RightFraction.mk _ (sigma_map_mem W (fun j => (φ j).s) fun j => (φ j).hs)
    (Sigma.desc fun _ : J => 𝟙 Z)).exists_leftFraction
  refine ⟨(LeftFraction.mk (Limits.Sigma.map (fun j => (φ j).f) ≫ ψ.f) ψ.s ψ.hs).map L
    (inverts L W), fun j => ?_⟩
  have := inverts L W _ ψ.hs
  have hj : ψ.s = (φ j).s ≫ Sigma.ι (fun j => (φ j).Y') j ≫ ψ.f := by
    simpa using congrArg (Sigma.ι (fun _ : J => Z) j ≫ ·) hψ
  rw [← cancel_mono (L.map ψ.s), Category.assoc, LeftFraction.map_comp_map_s, ← L.map_comp,
    hφ j, congrArg L.map hj, L.map_comp (φ j).s, LeftFraction.map_comp_map_s_assoc,
    ← L.map_comp]
  simp

/-- The localisation functor takes a coproduct to a coproduct. -/
theorem nonempty_isColimit_cofan (X : J → C) :
    Nonempty (IsColimit (Cofan.mk (L.obj (∐ X)) fun j => L.map (Sigma.ι X j))) := by
  have := essSurj L W
  refine ⟨Cofan.IsColimit.mk _
    (fun c => (exists_sigma_desc L W X fun j => c.inj j ≫ (L.objObjPreimageIso c.pt).inv).choose ≫
      (L.objObjPreimageIso c.pt).hom) (fun c j => ?_) fun c m hm => ?_⟩
  · change L.map (Sigma.ι X j) ≫ _ ≫ _ = _
    rw [← Category.assoc,
      (exists_sigma_desc L W X fun j => c.inj j ≫ (L.objObjPreimageIso c.pt).inv).choose_spec j]
    simp
  · rw [← cancel_mono (L.objObjPreimageIso c.pt).inv]
    refine sigma_hom_ext L W X fun j => ?_
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      (exists_sigma_desc L W X fun j => c.inj j ≫ (L.objObjPreimageIso c.pt).inv).choose_spec j,
      ← Category.assoc]
    exact congrArg (· ≫ _) (hm j)

include L in
/-- The localised category has the coproducts. -/
theorem hasCoproductsOfShape_of_leftFractions : HasCoproductsOfShape J D := by
  have := essSurj L W
  refine ⟨fun F => ?_⟩
  obtain ⟨h⟩ := nonempty_isColimit_cofan L W fun j => L.objPreimage (F.obj ⟨j⟩)
  have : HasColimit (Discrete.functor fun j => L.obj (L.objPreimage (F.obj ⟨j⟩))) := ⟨⟨⟨_, h⟩⟩⟩
  exact hasColimit_of_iso (Discrete.natIso fun j => (L.objObjPreimageIso (F.obj j)).symm :
    F ≅ Discrete.functor fun j => L.obj (L.objPreimage (F.obj ⟨j⟩)))

end CategoryTheory.Localization
