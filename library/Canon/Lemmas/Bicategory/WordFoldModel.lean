/-
The Gray monoid with one object, the words as 1-cells and one 2-cell between any two words.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.Bicategory.ChaoticSymmetric

/-!
# Dual pairs with a letter as each fold

The chaotic bicategory of the free monoid on `ℕ` has one object, the words as 1-cells, composed by
concatenation, and one 2-cell between any two words.  Concatenation is also a tensor product that
makes it a Gray monoid.  Any two words are the evaluation and the coevaluation of a dual pair, so
the folds built from those of two pairs of letters show the order in which these enter.

* `WordFoldModel.bicat`: this monoidal bicategory.
* `WordFoldModel.pair m n`: the dual pair with evaluation the letter `m` and coevaluation the
  letter `n`.
* `WordFoldModel.isGrayMonoid`: the monoidal bicategory of words is a Gray monoid.
-/

open CategoryTheory Bicategory ChaoticSymmetric
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace WordFoldModel

/-- The one-object bicategory of words in the natural numbers. -/
abbrev Words : Type := MonoidalSingleObj (ChaoticMonoid (FreeMonoid ℕ))

/-- Two 1-cells are equal when their words are. -/
theorem cell_ext {X Y : Words} {f g : X ⟶ Y} (h : elt f = elt g) : f = g :=
  congrArg ChaoticMonoid.mk h

/-- Any two parallel isomorphisms of 1-cells are equal. -/
theorem iso_eq {X Y : Words} {f g : X ⟶ Y} (x y : f ≅ g) : x = y :=
  Iso.ext (twoCell_eq _ _)

instance : Bicategory.Strict Words where
  id_comp f := cell_ext (one_mul (elt f))
  comp_id f := cell_ext (mul_one (elt f))
  assoc f g h := cell_ext (mul_assoc (elt f) (elt g) (elt h))
  leftUnitor_eqToIso _ := iso_eq _ _
  rightUnitor_eqToIso _ := iso_eq _ _
  associator_eqToIso _ _ _ := iso_eq _ _

/-- The monoidal bicategory of words, with concatenation as tensor product. -/
def bicat : MonoidalBicategory Words where
  toTensorAssociator := assoc (fun u v => u * v) 1
  pentagonator := pentagonator _ _
  associahedron := associahedron _ _
  tensorUnit := ChaoticSymmetric.unit _ _
  twoUnitors := twoUnitors _ _
  unitPrism₂ _ _ _ := twoCell_eq _ _
  unitPrism₃ _ _ _ := twoCell_eq _ _

/-- The dual pair with two letters as evaluation and coevaluation. -/
def pair (m n : ℕ) : bicat.DualPair where
  left := MonoidalSingleObj.star _
  right := MonoidalSingleObj.star _
  ev := cell (FreeMonoid.of m)
  coev := cell (FreeMonoid.of n)
  cuspLeft := twoCellIso _ _
  cuspRight := twoCellIso _ _

/-- The monoidal bicategory of words is a Gray monoid. -/
theorem isGrayMonoid :
    IsGrayMonoid bicat.toTensorAssociator bicat.pentagonator bicat.twoUnitors where
  tensorObj_assoc _ _ _ := rfl
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  assocApp _ _ _ := rfl
  assocInvApp _ _ _ := rfl
  assocNat f g h := ⟨cell_ext (show (elt f * elt g) * elt h * 1 = 1 * (elt f * (elt g * elt h)) by simp [mul_assoc]), iso_eq _ _⟩
  assocInvNat f g h := ⟨cell_ext (show (elt f * (elt g * elt h)) * 1 = 1 * ((elt f * elt g) * elt h) by simp [mul_assoc]), iso_eq _ _⟩
  assocUnit _ _ _ := ⟨cell_ext (show (1 : FreeMonoid ℕ) = 1 * 1 by simp), twoCell_eq _ _⟩
  assocCounit _ _ _ := ⟨cell_ext (show (1 : FreeMonoid ℕ) * 1 = 1 by simp), twoCell_eq _ _⟩
  lApp _ := rfl
  rApp _ := rfl
  lInvApp _ := rfl
  rInvApp _ := rfl
  lNat f := ⟨cell_ext (show 1 * elt f * 1 = 1 * elt f by simp), iso_eq _ _⟩
  rNat f := ⟨cell_ext (show elt f * 1 * 1 = 1 * elt f by simp), iso_eq _ _⟩
  lUnit _ := ⟨cell_ext (show (1 : FreeMonoid ℕ) = 1 * 1 by simp), twoCell_eq _ _⟩
  lCounit _ := ⟨cell_ext (show (1 : FreeMonoid ℕ) * 1 = 1 by simp), twoCell_eq _ _⟩
  rUnit _ := ⟨cell_ext (show (1 : FreeMonoid ℕ) = 1 * 1 by simp), twoCell_eq _ _⟩
  rCounit _ := ⟨cell_ext (show (1 : FreeMonoid ℕ) * 1 = 1 by simp), twoCell_eq _ _⟩
  pentagonator _ _ _ _ := ⟨cell_ext rfl, iso_eq _ _⟩
  leftApp _ _ := ⟨cell_ext rfl, iso_eq _ _⟩
  middleApp _ _ := ⟨cell_ext rfl, iso_eq _ _⟩
  rightApp _ _ := ⟨cell_ext rfl, iso_eq _ _⟩
  isCubical := ⟨fun _ => ⟨cell_ext rfl, iso_eq _ _⟩,
    fun f g₁ g₂ => ⟨cell_ext (show elt f * 1 * (elt g₁ * elt g₂) = elt f * elt g₁ * (1 * elt g₂) by
      simp [mul_assoc]), iso_eq _ _⟩,
    fun f₁ f₂ g => ⟨cell_ext (show (elt f₁ * elt f₂) * (1 * elt g) = elt f₁ * 1 * (elt f₂ * elt g) by
      simp [mul_assoc]), iso_eq _ _⟩⟩

end WordFoldModel
