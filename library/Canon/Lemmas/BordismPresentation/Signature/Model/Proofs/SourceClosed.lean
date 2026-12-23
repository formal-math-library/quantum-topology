/-
The 2-cells of weight zero which are good at their sources are closed.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CellClosed
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CircleExtend

/-!
# Closure of cells of weight zero good at their sources

Weights add along the gluings of cells good at their sources, so those of weight zero are closed
under the operations.  The structure cells are good at both ends, so they are among them.

## Main results

* `BordismPresentation.Signature.isCellClosed_isSourceGoodZero`: the closure.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- Horizontal composites of cells of weight zero good at their sources have weight zero. -/
theorem hasZeroSignature_hcomp_of_isSourceGood {a b c : B.toSymMonBicat.carrier} {f f' : a ⟶ b}
    {g g' : b ⟶ c} {η : f ⟶ f'} {θ : g ⟶ g'} (hη : IsSourceGoodZero (B := B) η)
    (hθ : IsSourceGoodZero (B := B) θ) : (B.hom₂ ((η ▷ g) ≫ (f' ◁ θ))).HasZeroSignature := by
  obtain ⟨x, y, z, hx, hy, hz, j, j', i, i', -, hg, -⟩ := B.bicategoryCells.isHComp η θ
  refine ⟨z, hz, fun U hU => ?_⟩
  simpa using isSignature_add_of_isSourceGood_horizontal (hη.2 x hx) (hθ.2 y hy) hg
    ⟨(U : Set _), U.2⟩ hU
    ((TwoClass.hasZeroSignature_mk_iff x).1 (hx.symm ▸ hη.1) _
      (hU.preimage hg.1.1))
    ((TwoClass.hasZeroSignature_mk_iff y).1 (hy.symm ▸ hθ.1) _
      (hU.preimage hg.1.2))

/-- An invertible cell good both ways, of weight zero both ways, is one good at its source. -/
theorem HoldsBothWays.isSourceGoodZero {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    {e : f ≅ g} (he : HoldsBothWays (IsGoodZero (B := B)) e) (hg : IsGoodBothWays e) :
    HoldsBothWays (IsSourceGoodZero (B := B)) e :=
  ⟨⟨he.1.1, ((isGoodCell_iff _).1 hg.1).2⟩, he.2.1, ((isGoodCell_iff _).1 hg.2).2⟩

/-- **The cells of weight zero good at their sources are closed**, where weights determine and
the structure cells are good. -/
theorem isCellClosed_isSourceGoodZero
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) :
    IsCellClosed B.toSymMonBicat (fun a => HasContractibleParts (B.obj a).bounding.carrier)
      (IsSourceGoodZero (B := B)) := by
  have hid : ∀ {a b : B.toSymMonBicat.carrier} (f : a ⟶ b), IsSourceGoodZero (B := B) (𝟙 f) :=
    fun f => ⟨B.bicategoryCells.hom₂_id f, ((isGoodCell_iff _).1 (isGoodCell_id f)).2⟩
  have wR : ∀ {a b c : B.toSymMonBicat.carrier} {f g : a ⟶ b} {η : f ⟶ g} (h : b ⟶ c),
      IsSourceGoodZero (B := B) η → IsSourceGoodZero (B := B) (η ▷ h) :=
    fun {_ _ _ _ _ _} h hη =>
      ⟨by simpa using hasZeroSignature_hcomp_of_isSourceGood hη (hid h), hη.2.whiskerRight h⟩
  have comp : ∀ {a b : B.toSymMonBicat.carrier} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h},
      IsSourceGoodZero (B := B) η → IsSourceGoodZero (B := B) θ →
        IsSourceGoodZero (B := B) (η ≫ θ) :=
    fun hη hθ => ⟨hasZeroSignature_comp_of_isSourceGood hη.1 hθ.1 hθ.2, hη.2.comp hθ.2⟩
  have h := isCellClosed_isGoodZero hdet hgood
  exact {
    id := hid
    comp := comp
    small_unit := h.small_unit
    small_tensor := h.small_tensor
    whiskerLeft := fun {_ _ _} f {_ _ _} _ hη =>
      ⟨by simpa using hasZeroSignature_hcomp_of_isSourceGood (hid f) hη, hη.2.whiskerLeft f⟩
    whiskerRight := fun {_ _ _ _ _ _} h _ hη => wR h hη
    tensor := fun hη hθ => ⟨hasZeroSignature_tensor hη.1 hθ.1, hη.2.tensor hθ.2⟩
    associator := fun f g k => (h.associator f g k).isSourceGoodZero (isGoodCell_associator f g k)
    leftUnitor := fun f => (h.leftUnitor f).isSourceGoodZero (isGoodCell_leftUnitor f)
    rightUnitor := fun f => (h.rightUnitor f).isSourceGoodZero (isGoodCell_rightUnitor f)
    tensorId := fun a b => (h.tensorId a b).isSourceGoodZero (hgood.tensorId a b)
    tensorComp := fun f f' g g' =>
      (h.tensorComp f f' g g').isSourceGoodZero (isGoodCell_tensorComp f f' g g')
    assocNat := fun f g k => (h.assocNat f g k).isSourceGoodZero (hgood.assocNat f g k)
    assocCounit := fun a b c =>
      (h.assocCounit a b c).isSourceGoodZero (hgood.assocCounit a b c)
    pentagonator := fun a b c d =>
      (h.pentagonator a b c d).isSourceGoodZero (hgood.pentagonator a b c d)
    middleUnitor := fun a b => (h.middleUnitor a b).isSourceGoodZero (hgood.middleUnitor a b)
    braidingNat := fun f g => (h.braidingNat f g).isSourceGoodZero (hgood.braidingNat f g)
    hexR := fun a b c => (h.hexR a b c).isSourceGoodZero (hgood.hexR a b c)
    hexS := fun a b c => (h.hexS a b c).isSourceGoodZero (hgood.hexS a b c)
    fullTwist := fun a b => by
      obtain ⟨s, s'⟩ := hgood.syllepsis a b
      obtain ⟨u, u'⟩ := hgood.braidingCounit b a
      obtain ⟨z, z'⟩ := h.fullTwist a b
      exact ⟨⟨z.1, (((isGoodCell_iff _).1 s).2.whiskerRight _).comp ((isGoodCell_iff _).1 u).2⟩,
        z'.1, ((isGoodCell_iff _).1 u').2.comp (((isGoodCell_iff _).1 s').2.whiskerRight _)⟩ }

end BordismPresentation.Signature
