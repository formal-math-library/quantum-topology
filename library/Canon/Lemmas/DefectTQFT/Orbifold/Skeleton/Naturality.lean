/-
Skeleta near a point of a foam and maps of the lines there.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Drawing

/-!
# Skeleta and maps of the lines

The skeleta of the discs at a point of a foam are drawn one after the other.  What is drawn later is
natural in maps of the lines that are linear for the actions it uses.

## Main definitions

* `DefectTQFT.withRightMap`, `DefectTQFT.withLeftMap`: maps of lines with strands.

## Main results

* `DefectTQFT.SkeletonPart.draw_natural`: a part of a skeleton is natural in linear maps.
* `DefectTQFT.SkeletonCorner.up_natural` and the same for the other five places.
* `DefectTQFT.SkeletonCorner.up_congr` and the same for the other five places: a skeleton drawn at
  two coupons that are related by linear maps.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N P : C}

/-- A map of lines with `n` strands on their right. -/
def withRightMap (A : C) (φ : M ⟶ N) (n : ℕ) : withRight A M n ⟶ withRight A N n :=
  (withRightIso A M n).hom ≫ φ ▷ strandRow A n ≫ (withRightIso A N n).inv

/-- The identity of a line with strands on its right. -/
theorem withRightMap_id (n : ℕ) : withRightMap A (𝟙 M) n = 𝟙 (withRight A M n) := by
  simp [withRightMap]

/-- Maps of lines with strands on their right one after the other. -/
theorem withRightMap_comp (φ : M ⟶ N) (ψ : N ⟶ P) (n : ℕ) :
    withRightMap A φ n ≫ withRightMap A ψ n = withRightMap A (φ ≫ ψ) n := by
  simp [withRightMap]

section Left

variable [RightRigidCategory C]

/-- A map of lines with `n` strands on their left. -/
def withLeftMap (A : C) (φ : M ⟶ N) (n : ℕ) : withLeft A M n ⟶ withLeft A N n :=
  (withLeftIso A M n).hom ≫ ((strandRow A n)ᘁ : C) ◁ φ ≫ (withLeftIso A N n).inv

/-- The identity of a line with strands on its left. -/
theorem withLeftMap_id (n : ℕ) : withLeftMap A (𝟙 M) n = 𝟙 (withLeft A M n) := by
  simp [withLeftMap]

/-- Maps of lines with strands on their left one after the other. -/
theorem withLeftMap_comp (φ : M ⟶ N) (ψ : N ⟶ P) (n : ℕ) :
    withLeftMap A φ n ≫ withLeftMap A ψ n = withLeftMap A (φ ≫ ψ) n := by
  simp [withLeftMap]

end Left

section Factors

variable {M₁ M₂ N₁ N₂ P₁ P₂ Q₁ Q₂ R Z : C}

/-- A map before the first factor, where two morphisms agree up to maps of the factors. -/
theorem comp_tensorHom_fst {a : P₁ ⟶ M₁} {b : P₂ ⟶ M₂} {f : M₁ ⊗ P₂ ⟶ Z} {f' : P₁ ⊗ M₂ ⟶ Z}
    (h : (a ⊗ₘ 𝟙 P₂) ≫ f = (𝟙 P₁ ⊗ₘ b) ≫ f') (φ : R ⟶ P₁) :
    (φ ≫ a ⊗ₘ 𝟙 P₂) ≫ f = (φ ⊗ₘ b) ≫ f' := by
  simpa only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp] using
    congr((φ ⊗ₘ 𝟙 P₂) ≫ $h)

/-- A map before the second factor, where two morphisms agree up to maps of the factors. -/
theorem comp_tensorHom_snd {a : P₁ ⟶ M₁} {b : P₂ ⟶ M₂} {f : P₁ ⊗ M₂ ⟶ Z} {f' : M₁ ⊗ P₂ ⟶ Z}
    (h : (𝟙 P₁ ⊗ₘ b) ≫ f = (a ⊗ₘ 𝟙 P₂) ≫ f') (φ : R ⟶ P₂) :
    (𝟙 P₁ ⊗ₘ φ ≫ b) ≫ f = (a ⊗ₘ φ) ≫ f' := by
  simpa only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp] using
    congr((𝟙 P₁ ⊗ₘ φ) ≫ $h)

/-- A map after the first factor, where two morphisms agree up to maps of the factors. -/
theorem tensorHom_fst_comp {a : N₁ ⟶ Q₁} {b : N₂ ⟶ Q₂} {g : Z ⟶ M₁} {f : M₁ ⟶ N₁ ⊗ Q₂}
    {g' : Z ⟶ M₂} {f' : M₂ ⟶ Q₁ ⊗ N₂} (h : g ≫ f ≫ (a ⊗ₘ 𝟙 Q₂) = g' ≫ f' ≫ (𝟙 Q₁ ⊗ₘ b))
    (ψ : Q₁ ⟶ R) : g ≫ f ≫ (a ≫ ψ ⊗ₘ 𝟙 Q₂) = g' ≫ f' ≫ (ψ ⊗ₘ b) := by
  simpa only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp] using
    congr($h ≫ (ψ ⊗ₘ 𝟙 Q₂))

/-- A map after the second factor, where two morphisms agree up to maps of the factors. -/
theorem tensorHom_snd_comp {a : N₁ ⟶ Q₁} {b : N₂ ⟶ Q₂} {g : Z ⟶ M₁} {f : M₁ ⟶ Q₁ ⊗ N₂}
    {g' : Z ⟶ M₂} {f' : M₂ ⟶ N₁ ⊗ Q₂} (h : g ≫ f ≫ (𝟙 Q₁ ⊗ₘ b) = g' ≫ f' ≫ (a ⊗ₘ 𝟙 Q₂))
    (ψ : Q₂ ⟶ R) : g ≫ f ≫ (𝟙 Q₁ ⊗ₘ b ≫ ψ) = g' ≫ f' ≫ (a ⊗ₘ ψ) := by
  simpa only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp] using
    congr($h ≫ (𝟙 Q₁ ⊗ₘ ψ))

end Factors

variable [FrobeniusObj A] {γ : A ⟶ A} {m n : ℕ}

namespace SkeletonPart

variable (P : SkeletonPart m n) {r : M ⊗ A ⟶ M} {r' : N ⊗ A ⟶ N} {l : A ⊗ M ⟶ M} {l' : A ⊗ N ⟶ N}
  {f : M ⟶ N}

/-- **A part of a skeleton is natural** in linear maps of the line. -/
theorem draw_natural (hf : r ≫ f = f ▷ A ≫ r') :
    P.draw γ r ≫ f ▷ strandRow A n = f ▷ strandRow A m ≫ P.draw γ r' := by
  induction P with
  | strands n => simp [draw]
  | start n =>
    simp only [draw, Category.assoc]
    rw [← associator_naturality_left, ← comp_whiskerRight_assoc, ← coRight_natural hf.symm,
      comp_whiskerRight_assoc]
  | stop n =>
    simp only [draw, Category.assoc]
    rw [← comp_whiskerRight, hf]
    simp
  | turn n => exact whisker_exchange f _
  | point n => exact whisker_exchange f _
  | beside P => exact whisker_exchange f _
  | comp P Q ihP ihQ => simp only [draw, Category.assoc, ihQ, reassoc_of% ihP]

/-- A part of a skeleton on the right before a point of the foam is natural. -/
theorem inRight_natural (hf : r ≫ f = f ▷ A ≫ r') :
    P.inRight γ r ≫ f ▷ strandRow A n = withRightMap A f m ≫ P.inRight γ r' := by
  simp [inRight, withRightMap, P.draw_natural hf]

/-- A part of a skeleton on the right after a point of the foam is natural. -/
theorem outRight_natural (hf : r ≫ f = f ▷ A ≫ r') :
    f ▷ strandRow A m ≫ P.outRight γ r' = P.outRight γ r ≫ withRightMap A f n := by
  simp [outRight, withRightMap, reassoc_of% P.draw_natural hf]

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A part of a skeleton on the left before a point of the foam is natural. -/
theorem inLeft_natural (hf : l ≫ f = A ◁ f ≫ l') :
    ((strandRow A n)ᘁ : C) ◁ f ≫ P.inLeft θ γ l' = P.inLeft θ γ l ≫ withLeftMap A f m := by
  simp [inLeft, withLeftMap, stripLeft_natural_assoc hf]

/-- A part of a skeleton on the left after a point of the foam is natural. -/
theorem outLeft_natural (hf : l ≫ f = A ◁ f ≫ l') :
    P.outLeft θ γ l ≫ ((strandRow A m)ᘁ : C) ◁ f = withLeftMap A f n ≫ P.outLeft θ γ l' := by
  simp [outLeft, withLeftMap, stripLeft_natural hf]

end SkeletonPart

namespace SkeletonCorner

section Natural

variable (K : SkeletonCorner m n) {M₁ M₂ N₁ N₂ M₁' M₂' N₁' N₂' Z Z' : C} {a : M₁' ⟶ M₁}
  {b : M₂' ⟶ M₂} {c : N₁ ⟶ N₁'} {d : N₂ ⟶ N₂'} (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂)

/-- A skeleton on the right of a coupon is natural. -/
theorem right_natural {r : M₂ ⊗ A ⟶ M₂} {r' : M₂' ⊗ A ⟶ M₂'} {s : N₂ ⊗ A ⟶ N₂}
    {s' : N₂' ⊗ A ⟶ N₂'} (hb : r' ≫ b = b ▷ A ≫ r) (hd : s ≫ d = d ▷ A ≫ s') :
    K.right γ r' s' ((a ⊗ₘ b) ≫ f ≫ (c ⊗ₘ d)) =
      (a ⊗ₘ withRightMap A b m) ≫ K.right γ r s f ≫ (c ⊗ₘ withRightMap A d n) := by
  simp only [right, passRight_natural, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom_assoc, K.first.inRight_natural hb, K.second.outRight_natural hd,
    Category.id_comp, Category.comp_id]

variable [BraidedCategory C] (ov : Bool)

/-- A skeleton from the first line below a coupon to the second line above is natural. -/
theorem up_natural {r : M₁ ⊗ A ⟶ M₁} {r' : M₁' ⊗ A ⟶ M₁'} {s : N₂ ⊗ A ⟶ N₂}
    {s' : N₂' ⊗ A ⟶ N₂'} (ha : r' ≫ a = a ▷ A ≫ r) (hd : s ≫ d = d ▷ A ≫ s') :
    K.up γ ov r' s' ((a ⊗ₘ b) ≫ f ≫ (c ⊗ₘ d)) =
      (withRightMap A a m ⊗ₘ b) ≫ K.up γ ov r s f ≫ (c ⊗ₘ withRightMap A d n) := by
  simp only [up, passUp_natural, ← id_tensorHom, ← tensorHom_id, Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc]
  simp only [tensorHom_id, K.first.inRight_natural ha, K.second.outRight_natural hd,
    Category.id_comp, Category.comp_id]

/-- A skeleton from the second line below a coupon to the first line above is natural. -/
theorem down_natural {r : M₂ ⊗ A ⟶ M₂} {r' : M₂' ⊗ A ⟶ M₂'} {s : N₁ ⊗ A ⟶ N₁}
    {s' : N₁' ⊗ A ⟶ N₁'} (hb : r' ≫ b = b ▷ A ≫ r) (hc : s ≫ c = c ▷ A ≫ s') :
    K.down γ ov r' s' ((a ⊗ₘ b) ≫ f ≫ (c ⊗ₘ d)) =
      (a ⊗ₘ withRightMap A b m) ≫ K.down γ ov r s f ≫ (withRightMap A c n ⊗ₘ d) := by
  simp only [down, passDown_natural, ← id_tensorHom, ← tensorHom_id, Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc]
  simp only [tensorHom_id, K.first.inRight_natural hb, K.second.outRight_natural hc,
    Category.id_comp, Category.comp_id]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A skeleton on the left of a coupon is natural. -/
theorem left_natural {l : A ⊗ M₁ ⟶ M₁} {l' : A ⊗ M₁' ⟶ M₁'} {s : A ⊗ N₁ ⟶ N₁}
    {s' : A ⊗ N₁' ⟶ N₁'} (ha : l' ≫ a = A ◁ a ≫ l) (hc : s ≫ c = A ◁ c ≫ s') :
    K.left θ γ s' l' ((a ⊗ₘ b) ≫ f ≫ (c ⊗ₘ d)) =
      (withLeftMap A a n ⊗ₘ b) ≫ K.left θ γ s l f ≫ (withLeftMap A c m ⊗ₘ d) := by
  simp only [left, passLeft_natural, ← id_tensorHom, ← tensorHom_id, Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc]
  simp only [id_tensorHom, K.first.inLeft_natural hc, K.second.outLeft_natural ha,
    Category.id_comp, Category.comp_id]

/-- A skeleton between the lines below a coupon is natural. -/
theorem below_natural {r : M₁ ⊗ A ⟶ M₁} {r' : M₁' ⊗ A ⟶ M₁'} {l : A ⊗ M₂ ⟶ M₂}
    {l' : A ⊗ M₂' ⟶ M₂'} (ha : r' ≫ a = a ▷ A ≫ r) (hb : l' ≫ b = A ◁ b ≫ l) (f : M₁ ⊗ M₂ ⟶ Z)
    (g : Z ⟶ Z') : K.below θ γ r' l' ((a ⊗ₘ b) ≫ f ≫ g) =
      (withRightMap A a m ⊗ₘ withLeftMap A b n) ≫ K.below θ γ r l f ≫ g := by
  simp only [below, passBelow_natural, Category.assoc, tensorHom_comp_tensorHom_assoc,
    K.first.inRight_natural ha, K.second.outLeft_natural hb]

/-- A skeleton between the lines above a coupon is natural. -/
theorem above_natural {r : N₁ ⊗ A ⟶ N₁} {r' : N₁' ⊗ A ⟶ N₁'} {l : A ⊗ N₂ ⟶ N₂}
    {l' : A ⊗ N₂' ⟶ N₂'} (hc : r ≫ c = c ▷ A ≫ r') (hd : l ≫ d = A ◁ d ≫ l') (g : Z' ⟶ Z)
    (f : Z ⟶ N₁ ⊗ N₂) : K.above θ γ l' r' (g ≫ f ≫ (c ⊗ₘ d)) =
      g ≫ K.above θ γ l r f ≫ (withRightMap A c n ⊗ₘ withLeftMap A d m) := by
  simp only [above, passAbove_natural, Category.assoc, tensorHom_comp_tensorHom,
    K.first.inLeft_natural hd, K.second.outRight_natural hc]

end Natural

section Congr

variable (K : SkeletonCorner m n) {P₁ P₂ Q₁ Q₂ M₁ M₂ N₁ N₂ M₁' M₂' N₁' N₂' : C}
  {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂} {f' : M₁' ⊗ M₂' ⟶ N₁' ⊗ N₂'} {a : P₁ ⟶ M₁} {b : P₂ ⟶ M₂} {c : N₁ ⟶ Q₁}
  {d : N₂ ⟶ Q₂} {a' : P₁ ⟶ M₁'} {b' : P₂ ⟶ M₂'} {c' : N₁' ⟶ Q₁} {d' : N₂' ⟶ Q₂}
  (h : (a ⊗ₘ b) ≫ f ≫ (c ⊗ₘ d) = (a' ⊗ₘ b') ≫ f' ≫ (c' ⊗ₘ d'))
include h

/-- A skeleton on the right of two coupons that are related by linear maps. -/
theorem right_congr {p : P₂ ⊗ A ⟶ P₂} {q : Q₂ ⊗ A ⟶ Q₂} {r : M₂ ⊗ A ⟶ M₂} {s : N₂ ⊗ A ⟶ N₂}
    {r' : M₂' ⊗ A ⟶ M₂'} {s' : N₂' ⊗ A ⟶ N₂'} (hb : p ≫ b = b ▷ A ≫ r) (hd : s ≫ d = d ▷ A ≫ q)
    (hb' : p ≫ b' = b' ▷ A ≫ r') (hd' : s' ≫ d' = d' ▷ A ≫ q) :
    (a ⊗ₘ withRightMap A b m) ≫ K.right γ r s f ≫ (c ⊗ₘ withRightMap A d n) =
      (a' ⊗ₘ withRightMap A b' m) ≫ K.right γ r' s' f' ≫ (c' ⊗ₘ withRightMap A d' n) := by
  rw [← K.right_natural f hb hd, ← K.right_natural f' hb' hd', h]

variable [BraidedCategory C] (ov : Bool)

/-- A skeleton from the first line below to the second line above, at two coupons that are related
by linear maps. -/
theorem up_congr {p : P₁ ⊗ A ⟶ P₁} {q : Q₂ ⊗ A ⟶ Q₂} {r : M₁ ⊗ A ⟶ M₁} {s : N₂ ⊗ A ⟶ N₂}
    {r' : M₁' ⊗ A ⟶ M₁'} {s' : N₂' ⊗ A ⟶ N₂'} (ha : p ≫ a = a ▷ A ≫ r) (hd : s ≫ d = d ▷ A ≫ q)
    (ha' : p ≫ a' = a' ▷ A ≫ r') (hd' : s' ≫ d' = d' ▷ A ≫ q) :
    (withRightMap A a m ⊗ₘ b) ≫ K.up γ ov r s f ≫ (c ⊗ₘ withRightMap A d n) =
      (withRightMap A a' m ⊗ₘ b') ≫ K.up γ ov r' s' f' ≫ (c' ⊗ₘ withRightMap A d' n) := by
  rw [← K.up_natural f ov ha hd, ← K.up_natural f' ov ha' hd', h]

/-- A skeleton from the second line below to the first line above, at two coupons that are related
by linear maps. -/
theorem down_congr {p : P₂ ⊗ A ⟶ P₂} {q : Q₁ ⊗ A ⟶ Q₁} {r : M₂ ⊗ A ⟶ M₂} {s : N₁ ⊗ A ⟶ N₁}
    {r' : M₂' ⊗ A ⟶ M₂'} {s' : N₁' ⊗ A ⟶ N₁'} (hb : p ≫ b = b ▷ A ≫ r) (hc : s ≫ c = c ▷ A ≫ q)
    (hb' : p ≫ b' = b' ▷ A ≫ r') (hc' : s' ≫ c' = c' ▷ A ≫ q) :
    (a ⊗ₘ withRightMap A b m) ≫ K.down γ ov r s f ≫ (withRightMap A c n ⊗ₘ d) =
      (a' ⊗ₘ withRightMap A b' m) ≫ K.down γ ov r' s' f' ≫ (withRightMap A c' n ⊗ₘ d') := by
  rw [← K.down_natural f ov hb hc, ← K.down_natural f' ov hb' hc', h]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A skeleton on the left of two coupons that are related by linear maps. -/
theorem left_congr {p : A ⊗ P₁ ⟶ P₁} {q : A ⊗ Q₁ ⟶ Q₁} {l : A ⊗ M₁ ⟶ M₁} {s : A ⊗ N₁ ⟶ N₁}
    {l' : A ⊗ M₁' ⟶ M₁'} {s' : A ⊗ N₁' ⟶ N₁'} (ha : p ≫ a = A ◁ a ≫ l) (hc : s ≫ c = A ◁ c ≫ q)
    (ha' : p ≫ a' = A ◁ a' ≫ l') (hc' : s' ≫ c' = A ◁ c' ≫ q) :
    (withLeftMap A a n ⊗ₘ b) ≫ K.left θ γ s l f ≫ (withLeftMap A c m ⊗ₘ d) =
      (withLeftMap A a' n ⊗ₘ b') ≫ K.left θ γ s' l' f' ≫ (withLeftMap A c' m ⊗ₘ d') := by
  rw [← K.left_natural f ha hc, ← K.left_natural f' ha' hc', h]

/-- A skeleton between the lines below two coupons that are related by linear maps. -/
theorem below_congr {p : P₁ ⊗ A ⟶ P₁} {q : A ⊗ P₂ ⟶ P₂} {r : M₁ ⊗ A ⟶ M₁} {l : A ⊗ M₂ ⟶ M₂}
    {r' : M₁' ⊗ A ⟶ M₁'} {l' : A ⊗ M₂' ⟶ M₂'} (ha : p ≫ a = a ▷ A ≫ r) (hb : q ≫ b = A ◁ b ≫ l)
    (ha' : p ≫ a' = a' ▷ A ≫ r') (hb' : q ≫ b' = A ◁ b' ≫ l') :
    (withRightMap A a m ⊗ₘ withLeftMap A b n) ≫ K.below θ γ r l f ≫ (c ⊗ₘ d) =
      (withRightMap A a' m ⊗ₘ withLeftMap A b' n) ≫ K.below θ γ r' l' f' ≫ (c' ⊗ₘ d') := by
  rw [← K.below_natural ha hb, ← K.below_natural ha' hb', h]

/-- A skeleton between the lines above two coupons that are related by linear maps. -/
theorem above_congr {p : Q₁ ⊗ A ⟶ Q₁} {q : A ⊗ Q₂ ⟶ Q₂} {r : N₁ ⊗ A ⟶ N₁} {l : A ⊗ N₂ ⟶ N₂}
    {r' : N₁' ⊗ A ⟶ N₁'} {l' : A ⊗ N₂' ⟶ N₂'} (hc : r ≫ c = c ▷ A ≫ p) (hd : l ≫ d = A ◁ d ≫ q)
    (hc' : r' ≫ c' = c' ▷ A ≫ p) (hd' : l' ≫ d' = A ◁ d' ≫ q) :
    (a ⊗ₘ b) ≫ K.above θ γ l r f ≫ (withRightMap A c n ⊗ₘ withLeftMap A d m) =
      (a' ⊗ₘ b') ≫ K.above θ γ l' r' f' ≫ (withRightMap A c' n ⊗ₘ withLeftMap A d' m) := by
  rw [← K.above_natural hc hd, ← K.above_natural hc' hd', h]

end Congr

end SkeletonCorner

end DefectTQFT

end
