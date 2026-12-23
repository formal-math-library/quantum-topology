/-
The 2-cells good at one end are closed under the operations of the bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodComp
import Canon.Lemmas.BordismPresentation.Signature.Model.StructureGood

/-!
# Cells good at one end

The 2-cells of a componentwise-signature bordism bicategory whose representatives are good at
their targets are closed under composition, whiskering and the tensor product, and so are those
good at their sources.

## Main definitions

* `BordismPresentation.Signature.IsTargetGoodCell`,
  `BordismPresentation.Signature.IsSourceGoodCell`.

## Main results

* `IsTargetGoodCell.comp`, `IsTargetGoodCell.whiskerLeft`, `IsTargetGoodCell.whiskerRight`,
  `IsTargetGoodCell.tensor`, and the same for `IsSourceGoodCell`.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig Bordism
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- Every representative of the 2-cell is good at its target. -/
def IsTargetGoodCell {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  ∀ x, TwoClass.mk x = B.hom₂ η → IsTargetGood x

/-- Every representative of the 2-cell is good at its source. -/
def IsSourceGoodCell {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  ∀ x, TwoClass.mk x = B.hom₂ η → IsSourceGood x

variable {a b c : B.toSymMonBicat.carrier}

/-- A 2-cell is good exactly when it is good at both ends. -/
theorem isGoodCell_iff {f g : a ⟶ b} (η : f ⟶ g) :
    IsGoodCell (B := B) η ↔ IsTargetGoodCell (B := B) η ∧ IsSourceGoodCell (B := B) η :=
  ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

/-- One representative good at its target makes a 2-cell good at its target. -/
theorem IsTargetGoodCell.of_mk {f g : a ⟶ b} {η : f ⟶ g} {x : TwoHom (B.hom f) (B.hom g)}
    (h : TwoClass.mk x = B.hom₂ η) (hx : IsTargetGood x) : IsTargetGoodCell (B := B) η :=
  fun _ hy => (isTargetGood_iff_of_mk_eq (h.trans hy.symm)).1 hx

/-- One representative good at its source makes a 2-cell good at its source. -/
theorem IsSourceGoodCell.of_mk {f g : a ⟶ b} {η : f ⟶ g} {x : TwoHom (B.hom f) (B.hom g)}
    (h : TwoClass.mk x = B.hom₂ η) (hx : IsSourceGood x) : IsSourceGoodCell (B := B) η :=
  fun _ hy => (isSourceGood_iff_of_mk_eq (h.trans hy.symm)).1 hx

/-- Vertical composites of cells good at their targets are good at their targets. -/
theorem IsTargetGoodCell.comp {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : IsTargetGoodCell (B := B) η) (hθ : IsTargetGoodCell (B := B) θ) :
    IsTargetGoodCell (B := B) (η ≫ θ) := by
  obtain ⟨x, y, z, hx, hy, hz, hg⟩ := B.bicategoryCells.isVComp η θ
  exact .of_mk hz ((hη x hx).of_isVerticalGluing (hθ y hy) hg)

/-- Vertical composites of cells good at their sources are good at their sources. -/
theorem IsSourceGoodCell.comp {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : IsSourceGoodCell (B := B) η) (hθ : IsSourceGoodCell (B := B) θ) :
    IsSourceGoodCell (B := B) (η ≫ θ) := by
  obtain ⟨x, y, z, hx, hy, hz, hg⟩ := B.bicategoryCells.isVComp η θ
  exact .of_mk hz ((hη x hx).of_isVerticalGluing (hθ y hy) hg)

/-- Horizontal composites of cells good at their targets are good at their targets. -/
theorem IsTargetGoodCell.hcomp {f f' : a ⟶ b} {g g' : b ⟶ c} {η : f ⟶ f'} {θ : g ⟶ g'}
    (hη : IsTargetGoodCell (B := B) η) (hθ : IsTargetGoodCell (B := B) θ) :
    IsTargetGoodCell (B := B) ((η ▷ g) ≫ (f' ◁ θ)) := by
  obtain ⟨x, y, z, hx, hy, hz, hg⟩ := B.bicategoryCells.isHComp η θ
  exact .of_mk hz ((hη x hx).of_isHorizontalGluing (hθ y hy) (B.bicategoryCells.isGluing f' g') hg)

/-- Horizontal composites of cells good at their sources are good at their sources. -/
theorem IsSourceGoodCell.hcomp {f f' : a ⟶ b} {g g' : b ⟶ c} {η : f ⟶ f'} {θ : g ⟶ g'}
    (hη : IsSourceGoodCell (B := B) η) (hθ : IsSourceGoodCell (B := B) θ) :
    IsSourceGoodCell (B := B) ((η ▷ g) ≫ (f' ◁ θ)) := by
  obtain ⟨x, y, z, hx, hy, hz, hg⟩ := B.bicategoryCells.isHComp η θ
  exact .of_mk hz ((hη x hx).of_isHorizontalGluing (hθ y hy) (B.bicategoryCells.isGluing f g) hg)

/-- Whiskering on the left keeps goodness at the target. -/
theorem IsTargetGoodCell.whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} {θ : g ⟶ g'}
    (hθ : IsTargetGoodCell (B := B) θ) : IsTargetGoodCell (B := B) (f ◁ θ) := by
  simpa using ((isGoodCell_iff _).1 (isGoodCell_id f)).1.hcomp hθ

/-- Whiskering on the left keeps goodness at the source. -/
theorem IsSourceGoodCell.whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} {θ : g ⟶ g'}
    (hθ : IsSourceGoodCell (B := B) θ) : IsSourceGoodCell (B := B) (f ◁ θ) := by
  simpa using ((isGoodCell_iff _).1 (isGoodCell_id f)).2.hcomp hθ

/-- Whiskering on the right keeps goodness at the target. -/
theorem IsTargetGoodCell.whiskerRight {f f' : a ⟶ b} {η : f ⟶ f'} (g : b ⟶ c)
    (hη : IsTargetGoodCell (B := B) η) : IsTargetGoodCell (B := B) (η ▷ g) := by
  simpa using hη.hcomp ((isGoodCell_iff _).1 (isGoodCell_id g)).1

/-- Whiskering on the right keeps goodness at the source. -/
theorem IsSourceGoodCell.whiskerRight {f f' : a ⟶ b} {η : f ⟶ f'} (g : b ⟶ c)
    (hη : IsSourceGoodCell (B := B) η) : IsSourceGoodCell (B := B) (η ▷ g) := by
  simpa using hη.hcomp ((isGoodCell_iff _).1 (isGoodCell_id g)).2

/-- The tensor product keeps goodness at the target. -/
theorem IsTargetGoodCell.tensor {a a' b b' : B.toSymMonBicat.carrier} {f f' : a ⟶ a'}
    {g g' : b ⟶ b'} {η : f ⟶ f'} {θ : g ⟶ g'} (hη : IsTargetGoodCell (B := B) η)
    (hθ : IsTargetGoodCell (B := B) θ) :
    IsTargetGoodCell (B := B)
      (B.toSymMonBicat.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))) := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, hg⟩ := B.isTensorUnion.2 η θ
  exact .of_mk hz ((hη x hx).of_isDisjointUnion (hθ y hy) hg)

/-- The tensor product keeps goodness at the source. -/
theorem IsSourceGoodCell.tensor {a a' b b' : B.toSymMonBicat.carrier} {f f' : a ⟶ a'}
    {g g' : b ⟶ b'} {η : f ⟶ f'} {θ : g ⟶ g'} (hη : IsSourceGoodCell (B := B) η)
    (hθ : IsSourceGoodCell (B := B) θ) :
    IsSourceGoodCell (B := B)
      (B.toSymMonBicat.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))) := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, hg⟩ := B.isTensorUnion.2 η θ
  exact .of_mk hz ((hη x hx).of_isDisjointUnion (hθ y hy) hg)

end BordismPresentation.Signature
