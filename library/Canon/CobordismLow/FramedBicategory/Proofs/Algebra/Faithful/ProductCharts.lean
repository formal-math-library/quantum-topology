/-
Charts of products by lists of circles.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.GeneratedTensor
import Canon.Other.Proofs.Category.TensorList

/-!
# Charts of products by lists of circles

Given comparisons of some objects with circles, a product of such objects has a chart by a list of
circles. Charts turn concatenation of products into that of lists, so a morphism which is a
composite of circle operations in the charts stays one beside further factors.

## Main definitions

* `CobordismLow.FramedFrobenius.product`, `productChart`: products and their charts.

## Main results

* `CobordismLow.FramedFrobenius.Generated.product_whiskerLeft`, `product_whiskerRight`.
-/

open CategoryTheory MonoidalCategory Canon

namespace CobordismLow.FramedFrobenius

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C) {α : Type w} (Y : α → C)

/-- The product of a list of objects. -/
abbrev product : List α → C := tensorList Y

/-- The product of two products is that of the concatenation. -/
abbrev productAppend (l l' : List α) : product Y l ⊗ product Y l' ≅ product Y (l ++ l') :=
  (tensorListAppendIso Y l l').symm

variable {Y} {d : α → ℤ} (c : ∀ a, Y a ≅ F.X (d a))

/-- A product of objects with comparisons is a list of circles. -/
def productChart : ∀ l : List α, product Y l ≅ F.legsObj (l.map d)
  | [] => Iso.refl _
  | a :: l => c a ⊗ᵢ productChart l

/-- The product of the circles of a list is the tensor product of the list. -/
theorem legsObj_eq_tensorList : ∀ ps : List ℤ, F.legsObj ps = tensorList F.X ps
  | [] => rfl
  | p :: ps => congrArg (F.X p ⊗ ·) (legsObj_eq_tensorList ps)

/-- The chart of a concatenation. -/
theorem productChart_append : ∀ l l' : List α,
    (productAppend Y l l').hom ≫ (F.productChart c (l ++ l')).hom =
      ((F.productChart c l).hom ⊗ₘ (F.productChart c l').hom) ≫
        (F.legsAppend (l.map d) (l'.map d)).hom ≫
          eqToHom (congrArg F.legsObj List.map_append.symm)
  | [], l' => by
    change (λ_ _).hom ≫ _ = (𝟙 (𝟙_ C) ⊗ₘ _) ≫ (λ_ _).hom ≫ 𝟙 _
    rw [Category.comp_id, id_tensorHom, leftUnitor_naturality]
    rfl
  | a :: l, l' => by
    have he : eqToHom (congrArg F.legsObj (List.map_append.symm :
        (a :: l).map d ++ l'.map d = (a :: l ++ l').map d)) =
        F.X (d a) ◁ eqToHom (congrArg F.legsObj (List.map_append.symm :
          l.map d ++ l'.map d = (l ++ l').map d)) := by
      rw [whiskerLeft_eqToHom]
    rw [he]
    change ((α_ _ _ _).hom ≫ Y a ◁ (productAppend Y l l').hom) ≫
        ((c a).hom ⊗ₘ (F.productChart c (l ++ l')).hom) =
      (((c a).hom ⊗ₘ (F.productChart c l).hom) ⊗ₘ _) ≫
        ((α_ _ _ _).hom ≫ F.X (d a) ◁ (F.legsAppend _ _).hom) ≫ _
    simp only [Category.assoc]
    rw [associator_naturality_assoc, ← whiskerLeft_comp, tensorHom_comp_whiskerLeft,
      whiskerLeft_comp_tensorHom, productChart_append l l']

variable {F}

/-- Equal lists of circles do not change composites of operations. -/
theorem Generated.congr {ps ps' qs qs' : List ℤ} (e : ps = ps') (e' : qs = qs') {g}
    (h : F.Generated ps qs g) :
    F.Generated ps' qs'
      (eqToHom (congrArg F.legsObj e.symm) ≫ g ≫ eqToHom (congrArg F.legsObj e')) := by
  subst e e'
  simpa using h

/-- The inverse chart of a concatenation. -/
theorem productChart_append_inv (l l' : List α) :
    (F.productChart c (l ++ l')).inv ≫ (productAppend Y l l').inv =
      eqToHom (congrArg F.legsObj List.map_append) ≫ (F.legsAppend (l.map d) (l'.map d)).inv ≫
        ((F.productChart c l).inv ⊗ₘ (F.productChart c l').inv) := by
  have h := congrArg (fun i => Iso.inv i)
    (Iso.ext (α := productAppend Y l l' ≪≫ F.productChart c (l ++ l'))
      (β := (F.productChart c l ⊗ᵢ F.productChart c l') ≪≫ F.legsAppend _ _ ≪≫
        eqToIso (congrArg F.legsObj List.map_append.symm)) (F.productChart_append c l l'))
  simpa using h

/-- A composite of operations in charts stays one behind further factors. -/
theorem Generated.product_whiskerLeft (u : List α) {v v' : List α}
    {g : product Y v ⟶ product Y v'}
    (h : F.Generated (v.map d) (v'.map d)
      ((F.productChart c v).inv ≫ g ≫ (F.productChart c v').hom)) :
    F.Generated ((u ++ v).map d) ((u ++ v').map d)
      ((F.productChart c (u ++ v)).inv ≫ ((productAppend Y u v).inv ≫ product Y u ◁ g ≫
        (productAppend Y u v').hom) ≫ (F.productChart c (u ++ v')).hom) := by
  simp only [Category.assoc]
  rw [reassoc_of% productChart_append_inv c u v, productChart_append]
  have e : ((F.productChart c u).inv ⊗ₘ (F.productChart c v).inv) ≫ product Y u ◁ g ≫
      ((F.productChart c u).hom ⊗ₘ (F.productChart c v').hom) =
      F.legsObj (u.map d) ◁ ((F.productChart c v).inv ≫ g ≫ (F.productChart c v').hom) := by
    simp [← id_tensorHom]
  simpa [reassoc_of% e] using
    ((h.append_left (u.map d)).congr List.map_append.symm List.map_append.symm)

/-- A composite of operations in charts stays one before further factors. -/
theorem Generated.product_whiskerRight {v v' : List α} {g : product Y v ⟶ product Y v'}
    (h : F.Generated (v.map d) (v'.map d)
      ((F.productChart c v).inv ≫ g ≫ (F.productChart c v').hom)) (u : List α) :
    F.Generated ((v ++ u).map d) ((v' ++ u).map d)
      ((F.productChart c (v ++ u)).inv ≫ ((productAppend Y v u).inv ≫ g ▷ product Y u ≫
        (productAppend Y v' u).hom) ≫ (F.productChart c (v' ++ u)).hom) := by
  simp only [Category.assoc]
  rw [reassoc_of% productChart_append_inv c v u, productChart_append]
  have e : ((F.productChart c v).inv ⊗ₘ (F.productChart c u).inv) ≫ g ▷ product Y u ≫
      ((F.productChart c v').hom ⊗ₘ (F.productChart c u).hom) =
      ((F.productChart c v).inv ≫ g ≫ (F.productChart c v').hom) ▷ F.legsObj (u.map d) := by
    simp [← tensorHom_id]
  simpa [reassoc_of% e] using
    ((h.append_right (u.map d)).congr List.map_append.symm List.map_append.symm)

end CobordismLow.FramedFrobenius
