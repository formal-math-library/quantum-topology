/-
The part over an object along an isomorphism of underlying ∞-categories.
-/
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp

/-!
# The part over an object along an isomorphism

An isomorphism of underlying ∞-categories that matches two simplicial subsets gives an
isomorphism of their parts over an object and over its image, compatible with the tautological
cocones.  So left Kan extensions at the image are colimit cocones on the part over the object.

* `subcomplexOverMapIso`, `subcomplexOverMapIso_cocone`: the isomorphism and its square.
* `isLeftKanExtendedAt_iff_of_iso`: the criterion for left Kan extensions at the image.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

section Slice

variable {W W' : SSet.{u}} (φ : W ⟶ W') (x : W _⦋0⦌)

/-- The map of fat slices of a map. -/
def overSliceMap :
    altSliceOver (yonedaEquiv.symm x) ⟶ altSliceOver (yonedaEquiv.symm (φ.app _ x)) :=
  altSliceOver.liftCocone (altSliceOver.cocone x ≫ φ) (by
    rw [← Category.assoc, altSliceOver.ι₁_cocone, const_comp])

theorem overSliceMap_cocone :
    (overSliceMap φ x ▷ Δ[1]) ≫ altSliceOver.cocone (φ.app _ x) = altSliceOver.cocone x ≫ φ :=
  altSliceOver.liftCocone_cocone _ _

theorem overSliceMap_forget :
    overSliceMap φ x ≫ altSliceOver.forget _ = altSliceOver.forget _ ≫ φ := by
  refine (altSliceOver.liftCocone_forget _ _).trans ?_
  rw [← Category.assoc, altSliceOver.ι₀_cocone]

variable [IsIso φ]

/-- The inverse map of fat slices of an isomorphism. -/
def overSliceMapInv :
    altSliceOver (yonedaEquiv.symm (φ.app _ x)) ⟶ altSliceOver (yonedaEquiv.symm x) :=
  altSliceOver.liftCocone (altSliceOver.cocone (φ.app _ x) ≫ inv φ) (by
    rw [← Category.assoc, altSliceOver.ι₁_cocone, const_comp]
    congr 1
    exact congrArg (fun f : W ⟶ W => f.app _ x) (IsIso.hom_inv_id φ))

theorem overSliceMapInv_cocone :
    (overSliceMapInv φ x ▷ Δ[1]) ≫ altSliceOver.cocone x =
      altSliceOver.cocone (φ.app _ x) ≫ inv φ :=
  altSliceOver.liftCocone_cocone _ _

/-- The isomorphism of fat slices of an isomorphism. -/
def overSliceMapIso :
    altSliceOver (yonedaEquiv.symm x) ≅ altSliceOver (yonedaEquiv.symm (φ.app _ x)) where
  hom := overSliceMap φ x
  inv := overSliceMapInv φ x
  hom_inv_id := altSliceOver.hom_ext_cocone (by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, overSliceMapInv_cocone,
      ← Category.assoc, overSliceMap_cocone, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp])
  inv_hom_id := altSliceOver.hom_ext_cocone (by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, overSliceMap_cocone,
      ← Category.assoc, overSliceMapInv_cocone, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp])

end Slice

variable {P P' : SSet.{u}} {p : P ⟶ NFin.{u}} {p' : P' ⟶ NFin.{u}} {D : P.Subcomplex}
  {D' : P'.Subcomplex} (φ : (underlying p : SSet.{u}) ⟶ (underlying p' : SSet.{u})) [IsIso φ]
  (hD : ∀ (Δ : SimplexCategoryᵒᵖ) (y : (underlying p : SSet.{u}).obj Δ),
    (φ.app Δ y).1 ∈ D'.obj Δ ↔ y.1 ∈ D.obj Δ)
  (m : (underlying p : SSet.{u}) _⦋0⦌)

omit [IsIso φ] in
include hD in
theorem overSliceMap_mem_subcomplexOver {Δ : SimplexCategoryᵒᵖ}
    (s : (altSliceOver (yonedaEquiv.symm m)).obj Δ) :
    (overSliceMap φ m).app Δ s ∈ (subcomplexOver p' D' (φ.app _ m)).obj Δ ↔
      s ∈ (subcomplexOver p D m).obj Δ := by
  refine Iff.trans ?_ (hD Δ ((altSliceOver.forget _).app Δ s))
  exact iff_of_eq (congrArg (fun f : altSliceOver (yonedaEquiv.symm m) ⟶
    (underlying p' : SSet.{u}) => (f.app Δ s).1 ∈ D'.obj Δ) (overSliceMap_forget φ m))

/-- The isomorphism of parts over an object and over its image. -/
def subcomplexOverMapIso :
    (subcomplexOver p D m : SSet.{u}) ≅ (subcomplexOver p' D' (φ.app _ m) : SSet.{u}) where
  hom := Subcomplex.lift ((subcomplexOver p D m).ι ≫ overSliceMap φ m) (by
    rintro Δ - ⟨s, rfl⟩
    exact (overSliceMap_mem_subcomplexOver φ hD m s.1).2 s.2)
  inv := Subcomplex.lift ((subcomplexOver p' D' (φ.app _ m)).ι ≫ overSliceMapInv φ m) (by
    rintro Δ - ⟨s, rfl⟩
    refine (overSliceMap_mem_subcomplexOver φ hD m _).1 ?_
    refine Set.mem_of_eq_of_mem ?_ s.2
    exact congrArg (fun f : altSliceOver (yonedaEquiv.symm (φ.app _ m)) ⟶ _ => f.app Δ s.1)
      (overSliceMapIso φ m).inv_hom_id)
  hom_inv_id := by
    ext Δ s
    exact Subtype.ext (congrArg (fun f : altSliceOver (yonedaEquiv.symm m) ⟶ _ => f.app Δ s.1)
      (overSliceMapIso φ m).hom_inv_id)
  inv_hom_id := by
    ext Δ s
    exact Subtype.ext (congrArg (fun f : altSliceOver (yonedaEquiv.symm (φ.app _ m)) ⟶ _ =>
      f.app Δ s.1) (overSliceMapIso φ m).inv_hom_id)

/-- The tautological cocones correspond. -/
@[reassoc]
theorem subcomplexOverMapIso_cocone :
    ((subcomplexOverMapIso φ hD m).hom ▷ Δ[1]) ≫ subcomplexOverCocone p' D' (φ.app _ m) =
      subcomplexOverCocone p D m ≫ φ := by
  unfold subcomplexOverCocone
  rw [Category.assoc, ← overSliceMap_cocone, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc]
  rfl

include hD in
/-- A map is a left Kan extension at the image exactly when its composite with the isomorphism
makes a colimit cocone on the part over the object. -/
theorem isLeftKanExtendedAt_iff_of_iso {V : SSet.{u}} (q : V ⟶ NFin.{u}) (F : P' ⟶ V) :
    IsLeftKanExtendedAt q p' D' F (φ.app _ m) ↔
      ∃ (h : (subcomplexOver p D m : SSet.{u}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u}))
        (y : (underlying q : SSet.{u}) _⦋0⦌),
        h ≫ (underlying q).ι = subcomplexOverCocone p D m ≫ φ ≫ (underlying p').ι ≫ F ∧
          y.1 = F.app _ (φ.app _ m).1 ∧ IsColimitCocone h y := by
  let e := subcomplexOverMapIso φ hD m
  constructor
  · rintro ⟨h, y, hh, hy, hc⟩
    refine ⟨(e.hom ▷ Δ[1]) ≫ h, y, ?_, hy, hc.iso_comp e⟩
    rw [Category.assoc, hh, ← Category.assoc, subcomplexOverMapIso_cocone, Category.assoc]
  · rintro ⟨h, y, hh, hy, hc⟩
    refine ⟨(e.inv ▷ Δ[1]) ≫ h, y, ?_, hy, hc.iso_comp e.symm⟩
    rw [Category.assoc, hh]
    rw [← subcomplexOverMapIso_cocone_assoc φ hD m]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]

end FactorizationHomology.Bridge

end
