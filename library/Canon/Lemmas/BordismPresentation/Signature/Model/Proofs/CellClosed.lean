/-
The 2-cells of weight zero which are good at their targets are closed.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.HorizontalGood
import Canon.Lemmas.BordismPresentation.Signature.Model.UnitorGood
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CircleData

/-!
# Closure of good cells of weight zero

Weights add along every vertical and horizontal gluing of cells good at their targets, so these
cells of weight zero are closed under the operations.  Where weights determine, the inverse of a
good cell of weight zero has weight zero.  So the structure cells and their inverses are among
them as soon as they are good.

## Main definitions

* `BordismPresentation.Signature.HasGoodStructureCells B`: the monoidal and symmetric structure
  cells which the laws of a balanced pseudomonoid use are good, with their inverses.

## Main results

* `BordismPresentation.Signature.holdsBothWays_isGoodZero`: good cells of weight zero.
* `BordismPresentation.Signature.isCellClosed_isGoodZero`: the closure.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- An invertible 2-cell and its inverse are good at both ends. -/
def IsGoodBothWays {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (e : f ≅ g) : Prop :=
  IsGoodCell (B := B) e.hom ∧ IsGoodCell (B := B) e.inv

/-- The inverse of a good invertible 2-cell of weight zero has weight zero. -/
theorem holdsBothWays_isGoodZero {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    (hdet : WeightsDetermine (B.obj a) (B.obj b)) {e : f ≅ g}
    (hz : (B.hom₂ e.hom).HasZeroSignature) (hg : IsGoodBothWays e) :
    HoldsBothWays (IsGoodZero (B := B)) e := by
  obtain ⟨θ, hθ, zθ⟩ := exists_cell_of_class g f (B.hom₂ e.inv).bordismClass
  have h : e.hom ≫ θ = 𝟙 f := by
    refine B.hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature hdet
      (hasZeroSignature_comp_of_isTargetGood hz zθ ((isGoodCell_iff _).1 hg.1).1)
      (B.bicategoryCells.hom₂_id f) ?_)
    refine ((B.cells.isVComp e.hom θ).eq_vcomp).trans ?_
    rw [hθ, ← (B.cells.isVComp e.hom e.inv).eq_vcomp, e.hom_inv_id]
  have hinv : θ = e.inv := by
    rw [← cancel_epi e.hom, h, e.hom_inv_id]
  exact ⟨⟨hz, ((isGoodCell_iff _).1 hg.1).1⟩, hinv ▸ zθ, ((isGoodCell_iff _).1 hg.2).1⟩

/-- Horizontal composites of cells of weight zero good at their targets have weight zero. -/
theorem hasZeroSignature_hcomp_of_isTargetGood {a b c : B.toSymMonBicat.carrier} {f f' : a ⟶ b}
    {g g' : b ⟶ c} {η : f ⟶ f'} {θ : g ⟶ g'} (hη : IsGoodZero (B := B) η)
    (hθ : IsGoodZero (B := B) θ) : (B.hom₂ ((η ▷ g) ≫ (f' ◁ θ))).HasZeroSignature := by
  obtain ⟨x, y, z, hx, hy, hz, j, j', i, i', -, hg, -⟩ := B.bicategoryCells.isHComp η θ
  refine ⟨z, hz, fun U hU => ?_⟩
  simpa using isSignature_add_of_isTargetGood_horizontal (hη.2 x hx) (hθ.2 y hy) hg
    ⟨(U : Set _), U.2⟩ hU
    ((TwoClass.hasZeroSignature_mk_iff x).1 (hx.symm ▸ hη.1) _
      (hU.preimage hg.1.1))
    ((TwoClass.hasZeroSignature_mk_iff y).1 (hy.symm ▸ hθ.1) _
      (hU.preimage hg.1.2))

variable (B) in
/-- The structure cells used by the laws of a balanced pseudomonoid are good, with their
inverses. -/
structure HasGoodStructureCells : Prop where
  tensorId : ∀ a b : B.toSymMonBicat.carrier,
    IsGoodBothWays (B := B) (B.toSymMonBicat.monoidal.tensorIdIso a b)
  assocNat : ∀ {a a' b b' c c' : B.toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c'), IsGoodBothWays (B := B) (B.toSymMonBicat.monoidal.assocNat f g h)
  assocCounit : ∀ a b c : B.toSymMonBicat.carrier,
    IsGoodBothWays (B := B) (B.toSymMonBicat.monoidal.assocCounitIso a b c)
  pentagonator : ∀ a b c d : B.toSymMonBicat.carrier,
    IsGoodBothWays (B := B) (B.toSymMonBicat.monoidal.pentagonator.app a b c d)
  middleUnitor : ∀ a b : B.toSymMonBicat.carrier,
    IsGoodBothWays (B := B) (B.toSymMonBicat.monoidal.twoUnitors.middleApp a b)
  braidingNat : ∀ {a a' b b' : B.toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b'),
    IsGoodBothWays (B := B) (B.toSymMonBicat.symmetric.braiding.bNat f g)
  braidingCounit : ∀ a b : B.toSymMonBicat.carrier,
    IsGoodBothWays (B := B) (B.toSymMonBicat.symmetric.braiding.bCounitIso a b)
  hexR : ∀ a b c : B.toSymMonBicat.carrier,
    IsGoodBothWays (B := B) (B.toSymMonBicat.symmetric.hexagonators.hexR a b c)
  hexS : ∀ a b c : B.toSymMonBicat.carrier,
    IsGoodBothWays (B := B) (B.toSymMonBicat.symmetric.hexagonators.hexS a b c)
  syllepsis : ∀ a b : B.toSymMonBicat.carrier,
    IsGoodBothWays (B := B) (B.toSymMonBicat.symmetric.syllepsis.app a b)

/-- **The good cells of weight zero are closed**, where weights determine and the structure
cells are good. -/
theorem isCellClosed_isGoodZero
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) :
    IsCellClosed B.toSymMonBicat (fun a => HasContractibleParts (B.obj a).bounding.carrier)
      (IsGoodZero (B := B)) := by
  have hid : ∀ {a b : B.toSymMonBicat.carrier} (f : a ⟶ b), IsGoodZero (B := B) (𝟙 f) :=
    fun f => ⟨B.bicategoryCells.hom₂_id f, ((isGoodCell_iff _).1 (isGoodCell_id f)).1⟩
  have wL : ∀ {a b c : B.toSymMonBicat.carrier} (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h},
      IsGoodZero (B := B) η → IsGoodZero (B := B) (f ◁ η) := fun {_ _ _} f {_ _ _} hη =>
    ⟨by simpa using hasZeroSignature_hcomp_of_isTargetGood (hid f) hη, hη.2.whiskerLeft f⟩
  have wR : ∀ {a b c : B.toSymMonBicat.carrier} {f g : a ⟶ b} {η : f ⟶ g} (h : b ⟶ c),
      IsGoodZero (B := B) η → IsGoodZero (B := B) (η ▷ h) := fun {_ _ _ _ _ _} h hη =>
    ⟨by simpa using hasZeroSignature_hcomp_of_isTargetGood hη (hid h), hη.2.whiskerRight h⟩
  have comp : ∀ {a b : B.toSymMonBicat.carrier} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h},
      IsGoodZero (B := B) η → IsGoodZero (B := B) θ → IsGoodZero (B := B) (η ≫ θ) :=
    fun hη hθ => ⟨hasZeroSignature_comp_of_isTargetGood hη.1 hθ.1 hη.2, hη.2.comp hθ.2⟩
  have both : ∀ {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} {e : f ≅ g},
      (B.hom₂ e.hom).HasZeroSignature → IsGoodBothWays e →
        HoldsBothWays (IsGoodZero (B := B)) e :=
    fun hz hg => holdsBothWays_isGoodZero (hdet _ _) hz hg
  obtain ⟨zId, zComp, zAN, zAU, zP, -, -, -, -, z2, zBN, zBU, zH, zS⟩ := B.zeroWeightCells
  exact {
    id := hid
    comp := comp
    small_unit := hasContractibleParts_tensorUnit B
    small_tensor := hasContractibleParts_tensorObj
    whiskerLeft := fun {_ _ _} f {_ _ _} _ hη => wL f hη
    whiskerRight := fun {_ _ _ _ _ _} h _ hη => wR h hη
    tensor := fun hη hθ => ⟨hasZeroSignature_tensor hη.1 hθ.1, hη.2.tensor hθ.2⟩
    associator := fun f g h => both (B.bicategoryCells.associator f g h)
      (isGoodCell_associator f g h)
    leftUnitor := fun f => both (B.bicategoryCells.leftUnitor f) (isGoodCell_leftUnitor f)
    rightUnitor := fun f => both (B.bicategoryCells.rightUnitor f) (isGoodCell_rightUnitor f)
    tensorId := fun a b => both (zId a b) (hgood.tensorId a b)
    tensorComp := fun f f' g g' => both (zComp f f' g g')
      (isGoodCell_tensorComp f f' g g')
    assocNat := fun f g h => both (zAN f g h) (hgood.assocNat f g h)
    assocCounit := fun a b c => both (zAU a b c).2 (hgood.assocCounit a b c)
    pentagonator := fun a b c d => both (zP a b c d) (hgood.pentagonator a b c d)
    middleUnitor := fun a b => both (z2 a b).2.1 (hgood.middleUnitor a b)
    braidingNat := fun f g => both (zBN f g) (hgood.braidingNat f g)
    hexR := fun a b c => both (zH a b c).1 (hgood.hexR a b c)
    hexS := fun a b c => both (zH a b c).2 (hgood.hexS a b c)
    fullTwist := fun a b => by
      have h₁ := both (zS a b) (hgood.syllepsis a b)
      have h₂ := both (zBU b a).2 (hgood.braidingCounit b a)
      exact ⟨comp (wR _ h₁.1) h₂.1, comp h₂.2 (wR _ h₁.2)⟩ }

end BordismPresentation.Signature
