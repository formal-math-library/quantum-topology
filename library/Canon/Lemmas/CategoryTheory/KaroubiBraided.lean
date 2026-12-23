import Canon.Lemmas.CategoryTheory.KaroubiMonoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of the Karoubi envelope

The Karoubi envelope `Karoubi C` of a braided monoidal category `C` is braided, for the monoidal
structure `Karoubi.monoidalCategory`: the braiding of `(X, p)` and `(Y, q)` is the braiding of
`X` and `Y` cut down by `p ⊗ q`. It is symmetric when `C` is, and the embedding `toKaroubi C` is
a braided functor.

## Main definitions and results

* `CategoryTheory.Idempotents.Karoubi.braidedCategory`: the braiding of the envelope. As the
  monoidal structure, it is a definition, made an instance by `attribute [local instance]` in the
  files that use it.
* `CategoryTheory.Idempotents.Karoubi.symmetricCategory`: the envelope of a symmetric monoidal
  category is symmetric.
* `CategoryTheory.Idempotents.Karoubi.toKaroubiBraided`: the embedding `toKaroubi C` is braided.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.Idempotents.Karoubi

attribute [local instance] monoidalCategoryStruct monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The braiding isomorphism of two objects of the Karoubi envelope of a braided monoidal
category: the braiding of the underlying objects, cut down by the idempotents. -/
def braidingIso [BraidedCategory C] (P Q : Karoubi C) : P ⊗ Q ≅ Q ⊗ P where
  hom :=
    { f := (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom
      comm := by
        change (P.p ⊗ₘ Q.p) ≫ ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ (Q.p ⊗ₘ P.p) =
          (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom
        simp only [Category.assoc, ← BraidedCategory.braiding_naturality,
          tensorHom_comp_tensorHom_assoc, idem] }
  inv :=
    { f := (Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv
      comm := by
        change (Q.p ⊗ₘ P.p) ≫ ((Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv) ≫ (P.p ⊗ₘ Q.p) =
          (Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv
        simp only [Category.assoc, ← BraidedCategory.braiding_inv_naturality,
          tensorHom_comp_tensorHom_assoc, idem] }
  hom_inv_id := by
    apply Hom.ext
    change ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ (Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv = P.p ⊗ₘ Q.p
    simp only [Category.assoc, ← BraidedCategory.braiding_naturality_assoc, Iso.hom_inv_id,
      Category.comp_id, tensorHom_comp_tensorHom, idem]
  inv_hom_id := by
    apply Hom.ext
    change ((Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv) ≫ (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom = Q.p ⊗ₘ P.p
    simp only [Category.assoc, ← BraidedCategory.braiding_inv_naturality_assoc, Iso.inv_hom_id,
      Category.comp_id, tensorHom_comp_tensorHom, idem]

/-- The Karoubi envelope of a braided monoidal category is braided: the braiding of `(X, p)` and
`(Y, q)` is the braiding of `X` and `Y` cut down by `p ⊗ q`. -/
@[instance_reducible]
def braidedCategory [BraidedCategory C] : BraidedCategory (Karoubi C) where
  braiding := braidingIso
  braiding_naturality_right X {Y Z} f := by
    apply Hom.ext
    change (X.p ⊗ₘ f.f) ≫ (X.p ⊗ₘ Z.p) ≫ (β_ X.X Z.X).hom =
      ((X.p ⊗ₘ Y.p) ≫ (β_ X.X Y.X).hom) ≫ (f.f ⊗ₘ X.p)
    simp only [Category.assoc, ← BraidedCategory.braiding_naturality,
      tensorHom_comp_tensorHom_assoc, idem, comp_p, p_comp]
  braiding_naturality_left {X Y} f Z := by
    apply Hom.ext
    change (f.f ⊗ₘ Z.p) ≫ (Y.p ⊗ₘ Z.p) ≫ (β_ Y.X Z.X).hom =
      ((X.p ⊗ₘ Z.p) ≫ (β_ X.X Z.X).hom) ≫ (Z.p ⊗ₘ f.f)
    simp only [Category.assoc, ← BraidedCategory.braiding_naturality,
      tensorHom_comp_tensorHom_assoc, idem, comp_p, p_comp]
  hexagon_forward X Y Z := by
    apply Hom.ext
    change (((X.p ⊗ₘ Y.p) ⊗ₘ Z.p) ≫ (α_ X.X Y.X Z.X).hom) ≫
        ((X.p ⊗ₘ (Y.p ⊗ₘ Z.p)) ≫ (β_ X.X (Y.X ⊗ Z.X)).hom) ≫
          (((Y.p ⊗ₘ Z.p) ⊗ₘ X.p) ≫ (α_ Y.X Z.X X.X).hom) =
      (((X.p ⊗ₘ Y.p) ≫ (β_ X.X Y.X).hom) ⊗ₘ Z.p) ≫
        (((Y.p ⊗ₘ X.p) ⊗ₘ Z.p) ≫ (α_ Y.X X.X Z.X).hom) ≫
          (Y.p ⊗ₘ ((X.p ⊗ₘ Z.p) ≫ (β_ X.X Z.X).hom))
    have h : ((β_ X.X Y.X).hom ▷ Z.X) ≫ ((Y.p ⊗ₘ X.p) ⊗ₘ Z.p) =
        ((X.p ⊗ₘ Y.p) ⊗ₘ Z.p) ≫ ((β_ X.X Y.X).hom ▷ Z.X) := by
      rw [whiskerRight_comp_tensorHom, ← BraidedCategory.braiding_naturality,
        tensorHom_comp_whiskerRight]
    rw [← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
    simp only [Category.assoc, ← associator_naturality_assoc,
      ← BraidedCategory.braiding_naturality_assoc, reassoc_of% h, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, idem]
    rw [BraidedCategory.hexagon_forward]
  hexagon_reverse X Y Z := by
    apply Hom.ext
    change ((X.p ⊗ₘ (Y.p ⊗ₘ Z.p)) ≫ (α_ X.X Y.X Z.X).inv) ≫
        (((X.p ⊗ₘ Y.p) ⊗ₘ Z.p) ≫ (β_ (X.X ⊗ Y.X) Z.X).hom) ≫
          ((Z.p ⊗ₘ (X.p ⊗ₘ Y.p)) ≫ (α_ Z.X X.X Y.X).inv) =
      (X.p ⊗ₘ ((Y.p ⊗ₘ Z.p) ≫ (β_ Y.X Z.X).hom)) ≫
        ((X.p ⊗ₘ (Z.p ⊗ₘ Y.p)) ≫ (α_ X.X Z.X Y.X).inv) ≫
          (((X.p ⊗ₘ Z.p) ≫ (β_ X.X Z.X).hom) ⊗ₘ Y.p)
    have h : (X.X ◁ (β_ Y.X Z.X).hom) ≫ (X.p ⊗ₘ (Z.p ⊗ₘ Y.p)) =
        (X.p ⊗ₘ (Y.p ⊗ₘ Z.p)) ≫ (X.X ◁ (β_ Y.X Z.X).hom) := by
      rw [whiskerLeft_comp_tensorHom, ← BraidedCategory.braiding_naturality,
        tensorHom_comp_whiskerLeft]
    rw [← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
    simp only [Category.assoc, ← associator_inv_naturality_assoc,
      ← BraidedCategory.braiding_naturality_assoc, reassoc_of% h, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, idem]
    rw [BraidedCategory.hexagon_reverse]

attribute [local instance] braidedCategory

/-- The Karoubi envelope of a symmetric monoidal category is symmetric. -/
@[instance_reducible]
def symmetricCategory [SymmetricCategory C] : SymmetricCategory (Karoubi C) where
  symmetry P Q := by
    apply Hom.ext
    change ((P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom) ≫ (Q.p ⊗ₘ P.p) ≫ (β_ Q.X P.X).hom = P.p ⊗ₘ Q.p
    simp only [Category.assoc, ← BraidedCategory.braiding_naturality_assoc,
      SymmetricCategory.symmetry, Category.comp_id, tensorHom_comp_tensorHom, idem]

/-- The embedding into the Karoubi envelope of a braided category is braided. -/
@[instance_reducible]
def toKaroubiBraided [BraidedCategory C] : (toKaroubi C).Braided where
  braided X Y := by
    apply Hom.ext
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = ((𝟙 X ⊗ₘ 𝟙 Y) ≫ (β_ X Y).hom) ≫ 𝟙 (Y ⊗ X)
    simp

end CategoryTheory.Idempotents.Karoubi
