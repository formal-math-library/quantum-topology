/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/FiberedCategory/Grothendieck.lean
  Copyright (c) 2025 Calle Sönne. Authors: Calle Sönne, Fernando Chu, Christian Merten
-/
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Fibres of the covariant Grothendieck construction

For a pseudofunctor `F` from a category to `Cat`, the fibre of `∫ F` over `S` is equivalent to
`F S`. Hence a strong transformation that is an equivalence at `S` induces an equivalence of the
fibres over `S`.

## Main results

* `CategoryTheory.Pseudofunctor.Grothendieck.isEquivalence_inducedFunctor_fibreInclusion`.
* `CategoryTheory.Pseudofunctor.Grothendieck.isEquivalence_inducedFunctor_map`.
-/

universe v₂ u₂

namespace CategoryTheory.Pseudofunctor.Grothendieck

open CategoryTheory.Functor Bicategory Fiber StrongTrans

variable {𝒮 : Type*} [Category* 𝒮] {F G : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{v₂, u₂}} (S : 𝒮)

variable (F) in
set_option backward.isDefEq.respectTransparency false in
attribute [local simp] PrelaxFunctor.map₂_eqToHom in
/-- The inclusion of `F S` into `∫ F`. -/
@[simps]
def fibreInclusion : F.obj ⟨S⟩ ⥤ ∫ F where
  obj a := { base := S, fiber := a }
  map {a b} φ := { base := 𝟙 S, fiber := (F.mapId ⟨S⟩).hom.toNatTrans.app a ≫ φ }
  map_comp {a b c} φ ψ := by
    ext
    · simp
    · simp [F.mapComp_id_right_hom_app, Strict.rightUnitor_eqToIso]

variable (F) in
/-- The inclusion of `F S` lies over `S`. -/
theorem fibreInclusion_comp_forget :
    fibreInclusion F S ⋙ forget F = (const (F.obj ⟨S⟩)).obj S :=
  Functor.ext_of_iso (NatIso.ofComponents fun _ => Iso.refl S) (fun _ => rfl) fun _ => rfl

variable (F) in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The fibre of `∫ F` over `S` is equivalent to `F S`. -/
theorem isEquivalence_inducedFunctor_fibreInclusion :
    (Fiber.inducedFunctor (fibreInclusion_comp_forget F S)).IsEquivalence where
  faithful := ⟨fun {a b f g} h => by
    replace h := fiberInclusion.congr_map h
    simpa [cancel_epi, ← Cat.Hom.toNatIso_hom, ← Cat.Hom.toNatIso_inv] using
      ((Hom.ext_iff _ _).mp h).2⟩
  full := ⟨fun {a b} f => by
    have hf : (fiberInclusion.map f).base = 𝟙 S := by
      simpa using (IsHomLift.fac (forget F) (𝟙 S) (fiberInclusion.map f)).symm
    use (F.mapId ⟨S⟩).inv.toNatTrans.app a ≫ eqToHom (by simp [hf]) ≫
      (fiberInclusion.map f).fiber
    apply Fiber.hom_ext
    ext <;> simp [hf, ← Cat.Hom₂.comp_app_assoc]⟩
  essSurj := by
    apply essSurj_of_surj
    intro Y
    have hY : (fiberInclusion.obj Y).base = S := by simpa using! Y.2
    use hY ▸ (fiberInclusion.obj Y).fiber
    apply fiberInclusion_obj_inj
    ext <;> simp [hY]

/-- The morphism of categories of points of a strong transformation lies over the base. -/
theorem fiberInclusion_comp_map (α : F ⟶ G) :
    (Fiber.fiberInclusion (p := forget F) (S := S) ⋙ map α) ⋙ forget G =
      (const ((forget F).Fiber S)).obj S := by
  rw [Functor.assoc, map_comp_forget, Fiber.fiberInclusion_comp_eq_const]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A strong transformation that is an equivalence at `S` induces an equivalence of the fibres
over `S`. -/
theorem isEquivalence_inducedFunctor_map (α : F ⟶ G)
    [(α.app ⟨S⟩).toFunctor.IsEquivalence] :
    (Fiber.inducedFunctor (fiberInclusion_comp_map S α)).IsEquivalence := by
  have := isEquivalence_inducedFunctor_fibreInclusion F S
  have := isEquivalence_inducedFunctor_fibreInclusion G S
  have w {a b : F.obj ⟨S⟩} (φ : a ⟶ b) : (map α).map ((fibreInclusion F S).map φ) =
      (fibreInclusion G S).map ((α.app ⟨S⟩).toFunctor.map φ) := by
    ext
    · rfl
    · simp [StrongTrans.naturality_id_inv_app, ← Functor.map_comp, ← Cat.Hom₂.comp_app_assoc]
  let e : Fiber.inducedFunctor (fibreInclusion_comp_forget F S) ⋙
      Fiber.inducedFunctor (fiberInclusion_comp_map S α) ≅
      (α.app ⟨S⟩).toFunctor ⋙ Fiber.inducedFunctor (fibreInclusion_comp_forget G S) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} φ => Fiber.hom_ext (by
      simpa using w φ)
  have := isEquivalence_of_iso e.symm
  exact isEquivalence_of_comp_left (Fiber.inducedFunctor (fibreInclusion_comp_forget F S)) _

end CategoryTheory.Pseudofunctor.Grothendieck
