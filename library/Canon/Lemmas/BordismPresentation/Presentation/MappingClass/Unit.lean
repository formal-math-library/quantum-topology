/-
Cells of a module map determined at the unit.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TensorWhisker

/-!
# Cells determined at the unit

A 1-cell `p` with `p ≫ m ≅ 𝟙` brings automorphisms of `m ≫ t` down to `t` and undoes whiskering
by `m`.  If `m ≫ t` is `(1 ⊗ t) ≫ m` or `(t ⊗ 1) ≫ m`, a cell of `t` which these isomorphisms
carry to itself is therefore known from its value after the unit.

## Main definitions

* `BordismPresentation.MappingClass.unitIso`, `unitIso'`: the unit, to the right and to the left,
  as a section of the multiplication.
* `BordismPresentation.MappingClass.unitHom`: `Aut (m ≫ t) →* Aut t`.

## Main results

* `unitHom_beforeHom`: `unitHom` undoes `beforeHom m t`.
* `eq_of_unit_right`, `eq_of_unit_left`: a cell carried to itself is known at the unit.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Section_

variable {B : Type u₁} [Bicategory.{w, v} B] {a c e : B} {m : c ⟶ a} {p : a ⟶ c}
  (i : p ≫ m ≅ 𝟙 a)

/-- A section of `m` brings automorphisms of `m ≫ t` to automorphisms of `t`. -/
def unitHom (t : a ⟶ e) : Aut (m ≫ t) →* Aut t :=
  (carryHom ((α_ p m t).symm ≪≫ whiskerRightIso i t ≪≫ λ_ t)).comp (beforeHom p (m ≫ t))

/-- A section of `m` undoes whiskering by `m`. -/
theorem whiskerLeft_section {t : a ⟶ e} (x : t ⟶ t) :
    ((α_ p m t).symm ≪≫ whiskerRightIso i t ≪≫ λ_ t).inv ≫ p ◁ (m ◁ x) ≫
      ((α_ p m t).symm ≪≫ whiskerRightIso i t ≪≫ λ_ t).hom = x := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc]
  calc _ = (λ_ t).inv ≫ i.inv ▷ t ≫ ((p ≫ m) ◁ x ≫ i.hom ▷ t) ≫ (λ_ t).hom := by bicategory
    _ = _ := by
      rw [whisker_exchange, Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id]
      simp

@[simp]
theorem unitHom_beforeHom (t : a ⟶ e) (x : Aut t) : unitHom i t (beforeHom m t x) = x :=
  Iso.ext (whiskerLeft_section i x.hom)

end Section_

section Tensor

variable {B : Type u₁} [Bicategory.{w, v} B] {S : TensorAssociator B} {A I : B}
  {m : S.tensorObj A A ⟶ A} {u : I ⟶ A}

/-- A cell carried to itself on the second input is known after the unit. -/
theorem eq_of_unit_right {k : A ⟶ S.tensorObj A I}
    (i : (k ≫ S.tensorHom (𝟙 A) u) ≫ m ≅ 𝟙 A) {t : A ⟶ A}
    (ι : m ≫ t ≅ S.tensorHom (𝟙 A) t ≫ m) {x y : t ⟶ t}
    (hx : m ◁ x ≫ ι.hom = ι.hom ≫ tensorMap₂ S.tensor (𝟙 (𝟙 A)) x ▷ m)
    (hy : m ◁ y ≫ ι.hom = ι.hom ≫ tensorMap₂ S.tensor (𝟙 (𝟙 A)) y ▷ m)
    (hu : u ◁ x = u ◁ y) : x = y := by
  have hw : ∀ z : t ⟶ t, S.tensorHom (𝟙 A) u ◁ tensorMap₂ S.tensor (𝟙 (𝟙 A)) z =
      (S.tensorCompLeft A u t).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 A)) (u ◁ z) ≫
        (S.tensorCompLeft A u t).hom := fun z => by
    rw [tensorMap₂_whiskerLeft_right]; simp
  have hm : ∀ z : t ⟶ t, m ◁ z ≫ ι.hom = ι.hom ≫ tensorMap₂ S.tensor (𝟙 (𝟙 A)) z ▷ m →
      (k ≫ S.tensorHom (𝟙 A) u) ◁ (m ◁ z) =
        (k ≫ S.tensorHom (𝟙 A) u) ◁ ι.hom ⊗≫
          k ◁ (S.tensorHom (𝟙 A) u ◁ tensorMap₂ S.tensor (𝟙 (𝟙 A)) z) ▷ m ⊗≫
            (k ≫ S.tensorHom (𝟙 A) u) ◁ ι.inv := fun z hz => by
    rw [show m ◁ z = ι.hom ≫ tensorMap₂ S.tensor (𝟙 (𝟙 A)) z ▷ m ≫ ι.inv by
      rw [← reassoc_of% hz, Iso.hom_inv_id, Category.comp_id]]
    bicategory
  rw [← whiskerLeft_section i x, ← whiskerLeft_section i y, hm x hx, hm y hy, hw, hw, hu]

/-- A cell carried to itself on the first input is known after the unit. -/
theorem eq_of_unit_left {k : A ⟶ S.tensorObj I A}
    (i : (k ≫ S.tensorHom u (𝟙 A)) ≫ m ≅ 𝟙 A) {t : A ⟶ A}
    (ι : m ≫ t ≅ S.tensorHom t (𝟙 A) ≫ m) {x y : t ⟶ t}
    (hx : m ◁ x ≫ ι.hom = ι.hom ≫ tensorMap₂ S.tensor x (𝟙 (𝟙 A)) ▷ m)
    (hy : m ◁ y ≫ ι.hom = ι.hom ≫ tensorMap₂ S.tensor y (𝟙 (𝟙 A)) ▷ m)
    (hu : u ◁ x = u ◁ y) : x = y := by
  have hw : ∀ z : t ⟶ t, S.tensorHom u (𝟙 A) ◁ tensorMap₂ S.tensor z (𝟙 (𝟙 A)) =
      (S.tensorCompRight u t A).inv ≫ tensorMap₂ S.tensor (u ◁ z) (𝟙 (𝟙 A)) ≫
        (S.tensorCompRight u t A).hom := fun z => by
    rw [tensorMap₂_whiskerLeft_left]; simp
  have hm : ∀ z : t ⟶ t, m ◁ z ≫ ι.hom = ι.hom ≫ tensorMap₂ S.tensor z (𝟙 (𝟙 A)) ▷ m →
      (k ≫ S.tensorHom u (𝟙 A)) ◁ (m ◁ z) =
        (k ≫ S.tensorHom u (𝟙 A)) ◁ ι.hom ⊗≫
          k ◁ (S.tensorHom u (𝟙 A) ◁ tensorMap₂ S.tensor z (𝟙 (𝟙 A))) ▷ m ⊗≫
            (k ≫ S.tensorHom u (𝟙 A)) ◁ ι.inv := fun z hz => by
    rw [show m ◁ z = ι.hom ≫ tensorMap₂ S.tensor z (𝟙 (𝟙 A)) ▷ m ≫ ι.inv by
      rw [← reassoc_of% hz, Iso.hom_inv_id, Category.comp_id]]
    bicategory
  rw [← whiskerLeft_section i x, ← whiskerLeft_section i y, hm x hx, hm y hy, hw, hw, hu]

end Tensor

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The unit on the second input is a section of the multiplication. -/
def unitIso : (N.monoidal.tensorUnit.rightUnitor.inv.app D.obj ≫
    N.monoidal.tensorHom (𝟙 D.obj) D.unit) ≫ D.mul ≅ 𝟙 D.obj :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ D.rightUnit ≪≫
    { hom := N.monoidal.tensorUnit.rightUnitor.counit.hom.as.app D.obj
      inv := N.monoidal.tensorUnit.rightUnitor.counit.inv.as.app D.obj
      hom_inv_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.rightUnitor.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.rightUnitor.counit.inv_hom_id }

/-- The unit on the first input is a section of the multiplication. -/
def unitIso' : (N.monoidal.tensorUnit.leftUnitor.inv.app D.obj ≫
    N.monoidal.tensorHom D.unit (𝟙 D.obj)) ≫ D.mul ≅ 𝟙 D.obj :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ D.leftUnit ≪≫
    { hom := N.monoidal.tensorUnit.leftUnitor.counit.hom.as.app D.obj
      inv := N.monoidal.tensorUnit.leftUnitor.counit.inv.as.app D.obj
      hom_inv_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.leftUnitor.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.leftUnitor.counit.inv_hom_id }

end BordismPresentation.MappingClass
