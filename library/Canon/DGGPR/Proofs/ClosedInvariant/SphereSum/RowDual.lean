/-
The colours of the two coupons of a cut row, read in lines of signed objects.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.DGGPR.Proofs.Spanning.Neck.CouponFigure
import Canon.Lyubashenko.Proofs.Contraction.Slices
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Dual families on a row, with the coupons of a cut sphere

The coupons of the cuts along a sphere are coloured by morphisms between the unit and the
product of a row without a last unit, those of graphs in space by morphisms of lines of ends.
Dual families for the modified trace pass from the first to the second.

## Main results

* `DGGPR.SphereSum.exists_line_dualFamily`: dual families on a row give those on its line.
-/

open CategoryTheory MonoidalCategory TensorCat
open Canon Canon.SlicedTangle Lyubashenko.Contraction DGGPR.Spanning
open RibbonSkein.OtherBridge (labelArrow labelColour lineObjIso)

noncomputable section

universe w v u

namespace DGGPR.SphereSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of a row is the product of the objects of its ends. -/
theorem rowObj_eq_lineObj (row : List (C × Bool)) :
    rowObj row = RibbonSkein.OtherBridge.lineObj row :=
  congrArg RibbonGraphB.tensorList <| List.map_congr_left fun a _ => by
    obtain ⟨X, o⟩ := a
    cases o <;> rfl

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]

/-- **Dual families on a row give dual families on its line**, with the same arrows as colours
of coupons. -/
theorem exists_line_dualFamily [Canon.RibbonCategory C]
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (hcyc : ∀ (P Q : (isProjective C).FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {row : List (C × Bool)} {hr : isProjective C (rowObj row)}
    (hl : isProjective C (lineObj row)) {A : Type*} [DecidableEq A]
    (x : Module.Basis A k (𝟙_ C ⟶ rowObj row)) (y : A → (rowObj row ⟶ 𝟙_ C))
    (hxy : ∀ a b, t ⟨rowObj row, hr⟩ (y a ≫ x b) = if a = b then 1 else 0) :
    ∃ (x' : Module.Basis A k (𝟙_ C ⟶ lineObj row)) (y' : A → (lineObj row ⟶ 𝟙_ C)),
      (∀ a b, t ⟨lineObj row, hl⟩ (y' a ≫ x' b) = if a = b then 1 else 0) ∧
      (∀ a, labelArrow (⟨row, [], y' a⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (y a)) ∧
      ∀ a, labelArrow (⟨[], row, x' a⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (x a) := by
  set e : rowObj row ≅ lineObj row := eqToIso (rowObj_eq_lineObj row) ≪≫ lineObjIso row with he
  refine ⟨x.map (Linear.homCongr k (Iso.refl (𝟙_ C)) e), fun a => e.inv ≫ y a,
    fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · have h := hcyc ⟨rowObj row, hr⟩ ⟨lineObj row, hl⟩ ((y a ≫ x b) ≫ e.hom) e.inv
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    rw [← hxy a b, h]
    simp [Linear.homCongr_apply]
  · refine Arrow.ext (rowObj_eq_lineObj row).symm rfl ?_
    change (lineObjIso row).hom ≫ (e.inv ≫ y a) ≫ 𝟙 _ = eqToHom _ ≫ y a ≫ 𝟙 _
    simp [he]
  · refine Arrow.ext rfl (rowObj_eq_lineObj row).symm ?_
    change 𝟙 _ ≫ (x.map (Linear.homCongr k (Iso.refl (𝟙_ C)) e)) a ≫ (lineObjIso row).inv =
      𝟙 _ ≫ x a ≫ eqToHom _
    simp [he, Linear.homCongr_apply]

end DGGPR.SphereSum

end
