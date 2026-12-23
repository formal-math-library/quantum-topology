/-
The centre of right half-braidings is strictly isomorphic to the centre.
-/
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Right half-braidings

A half-braiding of `mop X` in `Cᴹᵒᵖ` is a natural family of isomorphisms `U ⊗ X ≅ X ⊗ U`,
multiplicative in `U`. Inverting it gives a half-braiding of `X`, and conversely. This is a strict
isomorphism of categories between `(Center Cᴹᵒᵖ)ᴹᵒᵖ` and `Center C`.

* `CategoryTheory.Center.rightToLeft`, `CategoryTheory.Center.leftToRight`: the two functors;
* `CategoryTheory.Center.leftToRight_rightToLeft`, `CategoryTheory.Center.rightToLeft_leftToRight`:
  they are inverse to each other.
-/

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory MonoidalOpposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Inverting a half-braiding of `X` gives a right half-braiding: a half-braiding of `mop X` in
the monoidal opposite. -/
def HalfBraiding.toRight {X : C} (b : HalfBraiding X) : HalfBraiding (mop X) where
  β U := (b.β U.unmop).symm.mop
  monoidal U U' := by
    have h : (b.β (U'.unmop ⊗ U.unmop)).inv =
        (α_ U'.unmop U.unmop X).hom ≫ U'.unmop ◁ (b.β U.unmop).inv ≫
          (α_ U'.unmop X U.unmop).inv ≫ (b.β U'.unmop).inv ▷ U.unmop ≫
            (α_ X U'.unmop U.unmop).hom := by
      rw [← cancel_epi (b.β (U'.unmop ⊗ U.unmop)).hom, Iso.hom_inv_id, b.monoidal]
      simp
    exact Quiver.Hom.unmop_inj (h.trans (by simp))
  naturality {U U'} f := by
    have h : f.unmop ▷ X ≫ (b.β U'.unmop).inv = (b.β U.unmop).inv ≫ X ◁ f.unmop := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (b.naturality f.unmop).symm
    exact Quiver.Hom.unmop_inj h

/-- Inverting a right half-braiding of `X` gives a half-braiding. -/
def HalfBraiding.ofRight {X : Cᴹᵒᵖ} (b : HalfBraiding X) : HalfBraiding X.unmop where
  β U := (b.β (mop U)).unmop.symm
  monoidal U U' := by
    have h : ((b.β (mop U' ⊗ mop U)).hom).unmop =
        (α_ U U' X.unmop).hom ≫ U ◁ (b.β (mop U')).hom.unmop ≫ (α_ U X.unmop U').inv ≫
          (b.β (mop U)).hom.unmop ▷ U' ≫ (α_ X.unmop U U').hom := by
      rw [b.monoidal]
      simp
    change (b.β (mop U' ⊗ mop U)).inv.unmop = _
    rw [← cancel_epi (b.β (mop U' ⊗ mop U)).hom.unmop]
    refine (congrArg Quiver.Hom.unmop (b.β (mop U' ⊗ mop U)).hom_inv_id).trans ?_
    rw [h]
    let e : ∀ V : C, V ⊗ X.unmop ≅ X.unmop ⊗ V := fun V => (b.β (mop V)).unmop
    change 𝟙 ((U ⊗ U') ⊗ X.unmop) = ((α_ U U' X.unmop).hom ≫ U ◁ (e U').hom ≫
      (α_ U X.unmop U').inv ≫ (e U).hom ▷ U' ≫ (α_ X.unmop U U').hom) ≫
      (α_ X.unmop U U').inv ≫ (e U).inv ▷ U' ≫ (α_ U X.unmop U').hom ≫ U ◁ (e U').inv ≫
        (α_ U U' X.unmop).inv
    simp
  naturality {U U'} f := by
    have h : f ▷ X.unmop ≫ (b.β (mop U')).hom.unmop =
        (b.β (mop U)).hom.unmop ≫ X.unmop ◁ f :=
      congrArg Quiver.Hom.unmop (b.naturality f.mop)
    change X.unmop ◁ f ≫ (b.β (mop U')).unmop.inv = (b.β (mop U)).unmop.inv ≫ f ▷ X.unmop
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h.symm

/-- Inverting twice gives the half-braiding back. -/
theorem HalfBraiding.ofRight_toRight {X : C} (b : HalfBraiding X) : b.toRight.ofRight = b := by
  obtain ⟨β, _, _⟩ := b
  rfl

/-- Inverting twice gives the right half-braiding back. -/
theorem HalfBraiding.toRight_ofRight {X : Cᴹᵒᵖ} (b : HalfBraiding X) :
    b.ofRight.toRight = b := by
  obtain ⟨β, _, _⟩ := b
  rfl

namespace Center

variable (C)

/-- The functor that inverts half-braidings, from the centre to the centre of right
half-braidings. -/
def leftToRight : Center C ⥤ (Center Cᴹᵒᵖ)ᴹᵒᵖ where
  obj Z := mop ⟨mop Z.1, Z.2.toRight⟩
  map {Z W} f := Quiver.Hom.mop
    { f := f.f.mop
      comm := fun U => Quiver.Hom.unmop_inj <| by
        change U.unmop ◁ f.f ≫ (W.2.β U.unmop).inv = (Z.2.β U.unmop).inv ≫ f.f ▷ U.unmop
        rw [Iso.comp_inv_eq, Category.assoc, f.comm, Iso.inv_hom_id_assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor that inverts right half-braidings. -/
def rightToLeft : (Center Cᴹᵒᵖ)ᴹᵒᵖ ⥤ Center C where
  obj Z := ⟨Z.unmop.1.unmop, Z.unmop.2.ofRight⟩
  map {Z W} f :=
    { f := f.unmop.f.unmop
      comm := fun U => by
        have h : U ◁ f.unmop.f.unmop ≫ (W.unmop.2.β (mop U)).hom.unmop =
            (Z.unmop.2.β (mop U)).hom.unmop ≫ f.unmop.f.unmop ▷ U :=
          congrArg Quiver.Hom.unmop (f.unmop.comm (mop U))
        change f.unmop.f.unmop ▷ U ≫ (W.unmop.2.β (mop U)).unmop.inv =
          (Z.unmop.2.β (mop U)).unmop.inv ≫ U ◁ f.unmop.f.unmop
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact h.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inverting twice is the identity of the centre. -/
theorem leftToRight_rightToLeft : leftToRight C ⋙ rightToLeft C = 𝟭 (Center C) := by
  refine Functor.hext (fun Z => ?_) fun Z W f => ?_
  · exact congrArg (Sigma.mk Z.1) Z.2.ofRight_toRight
  · obtain ⟨X, b, _, _⟩ := Z
    obtain ⟨Y, c, _, _⟩ := W
    rfl

/-- Inverting twice is the identity of the centre of right half-braidings. -/
theorem rightToLeft_leftToRight :
    rightToLeft C ⋙ leftToRight C = 𝟭 (Center Cᴹᵒᵖ)ᴹᵒᵖ := by
  refine Functor.hext (fun Z => ?_) fun Z W f => ?_
  · exact congrArg (fun b => mop (Sigma.mk Z.unmop.1 b)) Z.unmop.2.toRight_ofRight
  · obtain ⟨⟨X, b, _, _⟩⟩ := Z
    obtain ⟨⟨Y, c, _, _⟩⟩ := W
    rfl

end Center

end CategoryTheory
