import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# The braided line

A small braided monoidal closed category that is not symmetric: objects are integers, there is a
morphism `a ⟶ b` when `a ≤ b`, automorphisms are labelled by integers that add under composition
and tensor product, and the braiding of `a` and `b` is the automorphism of `a + b` labelled
`a * b`. Labels of braids can be computed by `lab`.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.EnrichedSanity

/-- An object of the braided line: an integer. -/
@[ext]
structure BraidLine where
  val : ℤ

/-- A morphism `a ⟶ b` of the braided line: a proof of `a ≤ b` with an integer label, which is `0` unless `a = b`. -/
@[ext]
structure BraidLine.Hom (a b : BraidLine) where
  le : a.val ≤ b.val
  k : ℤ
  k_eq : a.val < b.val → k = 0

namespace BraidLine

/-- The automorphism of an object of the braided line with a given label. -/
def auto {a b : BraidLine} (h : a.val = b.val) (k : ℤ) : Hom a b :=
  ⟨h.le, k, fun h' => absurd h (ne_of_lt h')⟩

/-- The morphism of the braided line along an inequality, labelled `0`. -/
def ofLE {a b : BraidLine} (h : a.val ≤ b.val) : Hom a b :=
  ⟨h, 0, fun _ => rfl⟩

/-- The braided line is a category: labels add along composable automorphisms. -/
instance : Category BraidLine where
  Hom := Hom
  id _ := auto rfl 0
  comp {a _ c} f g := ⟨f.le.trans g.le, if a.val = c.val then f.k + g.k else 0,
    fun h => if_neg h.ne⟩
  id_comp {a b} f := Hom.ext (by
    show (if a.val = b.val then 0 + f.k else 0) = f.k
    have := f.k_eq; have := f.le
    split_ifs <;> omega)
  comp_id {a b} f := Hom.ext (by
    show (if a.val = b.val then f.k + 0 else 0) = f.k
    have := f.k_eq; have := f.le
    split_ifs <;> omega)
  assoc {a b c d} f g h := Hom.ext (by
    show (if a.val = d.val then (if a.val = c.val then f.k + g.k else 0) + h.k else 0) =
      (if a.val = d.val then f.k + (if b.val = d.val then g.k + h.k else 0) else 0)
    have := f.k_eq; have := f.le; have := g.k_eq; have := g.le; have := h.k_eq; have := h.le
    split_ifs <;> omega)

/-- The label of a morphism of the braided line. -/
def lab {a b : BraidLine} (f : a ⟶ b) : ℤ := Hom.k f

/-- A morphism of the braided line goes up. -/
theorem lab_le {a b : BraidLine} (f : a ⟶ b) : a.val ≤ b.val := Hom.le f

/-- A morphism of the braided line between different objects is labelled `0`. -/
theorem lab_eq {a b : BraidLine} (f : a ⟶ b) : a.val < b.val → lab f = 0 := Hom.k_eq f

/-- Parallel morphisms of the braided line with the same label are equal. -/
theorem hom_ext {a b : BraidLine} {f g : a ⟶ b} (h : lab f = lab g) : f = g := Hom.ext h

/-- The label of a composite in the braided line. -/
theorem lab_comp {a b c : BraidLine} (f : a ⟶ b) (g : b ⟶ c) :
    lab (f ≫ g) = if a.val = c.val then lab f + lab g else 0 := rfl

/-- The tensor product of the braided line: the sum of the integers. -/
def tens (a b : BraidLine) : BraidLine := ⟨a.val + b.val⟩

/-- The isomorphism labelled `0` between equal integers. -/
def isoOfEq {a b : BraidLine} (h : a.val = b.val) : a ≅ b where
  hom := auto h 0
  inv := auto h.symm 0
  hom_inv_id := hom_ext (by rw [lab_comp]; split_ifs <;> rfl)
  inv_hom_id := hom_ext (by rw [lab_comp]; split_ifs <;> rfl)

/-- The braided line is monoidal: objects and labels add. -/
instance : MonoidalCategory BraidLine where
  tensorObj := tens
  whiskerLeft a {b c} f := (⟨by show a.val + b.val ≤ a.val + c.val; have := lab_le f; omega,
    lab f, fun h => lab_eq f (by change a.val + b.val < a.val + c.val at h; omega)⟩ : Hom _ _)
  whiskerRight {b c} f a := (⟨by show b.val + a.val ≤ c.val + a.val; have := lab_le f; omega,
    lab f, fun h => lab_eq f (by change b.val + a.val < c.val + a.val at h; omega)⟩ : Hom _ _)
  tensorHom {a b c d} f g := (⟨by
      show a.val + c.val ≤ b.val + d.val; have := lab_le f; have := lab_le g; omega,
    if a.val + c.val = b.val + d.val then lab f + lab g else 0,
    fun h => if_neg (by change a.val + c.val < b.val + d.val at h; omega)⟩ : Hom _ _)
  tensorUnit := ⟨0⟩
  associator a b c := isoOfEq (show a.val + b.val + c.val = a.val + (b.val + c.val) by omega)
  leftUnitor a := isoOfEq (show 0 + a.val = a.val by omega)
  rightUnitor a := isoOfEq (show a.val + 0 = a.val by omega)
  tensorHom_def {a b c d} f g := hom_ext (by
    show (if a.val + c.val = b.val + d.val then lab f + lab g else 0) =
      (if a.val + c.val = b.val + d.val then lab f + lab g else 0)
    rfl)
  id_tensorHom_id a b := hom_ext (by
    show (if a.val + b.val = a.val + b.val then (0 : ℤ) + 0 else 0) = 0
    simp)
  tensorHom_comp_tensorHom {a₁ b₁ c₁ a₂ b₂ c₂} f₁ f₂ g₁ g₂ := hom_ext (by
    show (if a₁.val + a₂.val = c₁.val + c₂.val then
        (if a₁.val + a₂.val = b₁.val + b₂.val then lab f₁ + lab f₂ else 0) +
          (if b₁.val + b₂.val = c₁.val + c₂.val then lab g₁ + lab g₂ else 0) else 0) =
      (if a₁.val + a₂.val = c₁.val + c₂.val then
        (if a₁.val = c₁.val then lab f₁ + lab g₁ else 0) +
          (if a₂.val = c₂.val then lab f₂ + lab g₂ else 0) else 0)
    have := lab_eq f₁; have := lab_le f₁; have := lab_eq g₁; have := lab_le g₁
    have := lab_eq f₂; have := lab_le f₂; have := lab_eq g₂; have := lab_le g₂
    split_ifs <;> omega)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {a₁ a₂ a₃ b₁ b₂ b₃} f₁ f₂ f₃ := hom_ext (by
    show (if a₁.val + a₂.val + a₃.val = b₁.val + (b₂.val + b₃.val) then
        (if a₁.val + a₂.val + a₃.val = b₁.val + b₂.val + b₃.val then
          (if a₁.val + a₂.val = b₁.val + b₂.val then lab f₁ + lab f₂ else 0) + lab f₃ else 0)
          + 0
        else 0) =
      (if a₁.val + a₂.val + a₃.val = b₁.val + (b₂.val + b₃.val) then
        0 + (if a₁.val + (a₂.val + a₃.val) = b₁.val + (b₂.val + b₃.val) then
          lab f₁ + (if a₂.val + a₃.val = b₂.val + b₃.val then lab f₂ + lab f₃ else 0) else 0)
        else 0)
    have := lab_eq f₁; have := lab_le f₁; have := lab_eq f₂; have := lab_le f₂
    have := lab_eq f₃; have := lab_le f₃
    split_ifs <;> omega)
  leftUnitor_naturality {a b} f := hom_ext (by
    show (if 0 + a.val = b.val then lab f + 0 else 0) =
      (if 0 + a.val = b.val then 0 + lab f else 0)
    split_ifs <;> omega)
  rightUnitor_naturality {a b} f := hom_ext (by
    show (if a.val + 0 = b.val then lab f + 0 else 0) =
      (if a.val + 0 = b.val then 0 + lab f else 0)
    split_ifs <;> omega)
  pentagon a b c d := hom_ext (by simp only [lab_comp]; split_ifs <;> rfl)
  triangle a b := hom_ext (by simp only [lab_comp]; split_ifs <;> rfl)

/-- The tensor product of objects of the braided line is the sum. -/
theorem tensorObj_val (a b : BraidLine) : (a ⊗ b).val = a.val + b.val := rfl

/-- Whiskering on the left keeps the label. -/
theorem lab_whiskerLeft (a : BraidLine) {b c : BraidLine} (f : b ⟶ c) :
    lab (a ◁ f) = lab f := rfl

/-- Whiskering on the right keeps the label. -/
theorem lab_whiskerRight {b c : BraidLine} (f : b ⟶ c) (a : BraidLine) :
    lab (f ▷ a) = lab f := rfl

/-- The braiding of the braided line: the automorphism of `a + b` labelled `a * b`. -/
def braid (a b : BraidLine) : a ⊗ b ≅ b ⊗ a where
  hom := auto (show a.val + b.val = b.val + a.val by omega) (a.val * b.val)
  inv := auto (show b.val + a.val = a.val + b.val by omega) (-(a.val * b.val))
  hom_inv_id := hom_ext (by
    show (if _ then a.val * b.val + -(a.val * b.val) else 0) = 0
    split_ifs <;> ring)
  inv_hom_id := hom_ext (by
    show (if _ then -(a.val * b.val) + a.val * b.val else 0) = 0
    split_ifs <;> ring)

/-- The braiding of `a` and `b` is labelled `a * b`. -/
theorem lab_braid_hom (a b : BraidLine) : lab (braid a b).hom = a.val * b.val := rfl

/-- The associator of the braided line is labelled `0`. -/
theorem lab_assoc_hom (a b c : BraidLine) : lab (α_ a b c).hom = 0 := rfl

/-- The inverse associator of the braided line is labelled `0`. -/
theorem lab_assoc_inv (a b c : BraidLine) : lab (α_ a b c).inv = 0 := rfl

/-- The braided line is braided, and not symmetric: the double braiding of `a` and `b` is labelled `2 * a * b`. -/
instance : BraidedCategory BraidLine where
  braiding := braid
  braiding_naturality_right a {b c} f := hom_ext (by
    show (if a.val + b.val = c.val + a.val then lab f + a.val * c.val else 0) =
      (if a.val + b.val = c.val + a.val then a.val * b.val + lab f else 0)
    split_ifs with h
    · obtain rfl : b = c := BraidLine.ext (by omega)
      ring
    · rfl)
  braiding_naturality_left {a b} f c := hom_ext (by
    show (if a.val + c.val = c.val + b.val then lab f + b.val * c.val else 0) =
      (if a.val + c.val = c.val + b.val then a.val * c.val + lab f else 0)
    split_ifs with h
    · obtain rfl : a = b := BraidLine.ext (by omega)
      ring
    · rfl)
  hexagon_forward a b c := hom_ext (by
    simp only [lab_comp, lab_whiskerLeft, lab_whiskerRight, lab_braid_hom, lab_assoc_hom]
    split_ifs <;> first | (simp only [tensorObj_val]; ring1) | ring1 |
      (exfalso; simp only [tensorObj_val] at *; omega))
  hexagon_reverse a b c := hom_ext (by
    simp only [lab_comp, lab_whiskerLeft, lab_whiskerRight, lab_braid_hom, lab_assoc_inv]
    split_ifs <;> first | (simp only [tensorObj_val]; ring1) | ring1 |
      (exfalso; simp only [tensorObj_val] at *; omega))

/-- The internal hom of the braided line from `a`: subtraction of `a`. -/
def ihomFun (a : BraidLine) : BraidLine ⥤ BraidLine where
  obj b := ⟨b.val - a.val⟩
  map {b c} f := (⟨by show b.val - a.val ≤ c.val - a.val; have := lab_le f; omega, lab f,
    fun h => lab_eq f (by change b.val - a.val < c.val - a.val at h; omega)⟩ : Hom _ _)
  map_id _ := rfl
  map_comp {b c d} f g := hom_ext (by
    change lab (f ≫ g) = lab (_ ≫ _)
    rw [lab_comp, lab_comp]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega))

/-- The internal hom of the braided line is the difference. -/
theorem ihom_val (a b : BraidLine) : ((ihomFun a).obj b).val = b.val - a.val := rfl

/-- The braided line is monoidal closed. -/
instance : MonoidalClosed BraidLine where
  closed a :=
    { rightAdj := ihomFun a
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun x b =>
            { toFun := fun f => (⟨by
                  show x.val ≤ b.val - a.val; have : a.val + x.val ≤ b.val := lab_le f; omega,
                lab f, fun h => lab_eq f (by
                  change x.val < b.val - a.val at h; change a.val + x.val < b.val; omega)⟩ :
                  Hom _ _)
              invFun := fun f => (⟨by
                  show a.val + x.val ≤ b.val; have : x.val ≤ b.val - a.val := lab_le f; omega,
                lab f, fun h => lab_eq f (by
                  change a.val + x.val < b.val at h; change x.val < b.val - a.val; omega)⟩ :
                  Hom _ _)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          homEquiv_naturality_left_symm := fun {x' x b} f g => hom_ext (by
            have e : ((tensorLeft a).obj x').val = a.val + x'.val := rfl
            change lab (f ≫ g) = lab (_ ≫ _)
            rw [lab_comp, lab_comp]
            split_ifs <;> first | rfl | (exfalso; simp only [e, ihom_val] at *; omega))
          homEquiv_naturality_right := fun {x b b'} f g => hom_ext (by
            have e : ((tensorLeft a).obj x).val = a.val + x.val := rfl
            change lab (f ≫ g) = lab (_ ≫ _)
            rw [lab_comp, lab_comp]
            split_ifs <;> first | rfl | (exfalso; simp only [e, ihom_val] at *; omega)) } }

end BraidLine

/-- The object `2` of the braided line. -/
def braidLineTwo : BraidLine := ⟨2⟩

/-- The object `3` of the braided line. -/
def braidLineThree : BraidLine := ⟨3⟩

/-- The automorphism of `2` labelled `5`. -/
def braidLineTwoAutoFive : BraidLine.Hom braidLineTwo braidLineTwo := BraidLine.auto rfl 5

/-- The morphism `2 ⟶ 3` of the braided line. -/
def braidLineTwoThree : BraidLine.Hom braidLineTwo braidLineThree :=
  BraidLine.ofLE (show (2 : ℤ) ≤ 3 by decide)

end CategoryTheory.EnrichedSanity
