/-
The Biadjoint and Ribbon relations for good data of the circle.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.RibbonClasses
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.SourceClosed

/-!
# The Biadjoint and Ribbon relations

The two sides of every zig-zag equation and of the Ribbon relation are composites of cells of
weight zero good at one common end, so both have weight zero.  So the sides are equal as soon as
their classes of bordisms are, as they are for data forwarded to an input of the circle.

## Main results

* `BordismPresentation.Signature.IsGoodData.biadjointLaw`: the eight zig-zag equations.
* `BordismPresentation.Signature.IsGoodData.ribbonLaw`: the Ribbon relation.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

section Closed

universe w v u

variable {M : SymMonBicat.{w, v, u}} {S : M.carrier → Prop}
  {Z : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → Prop} {a b : M.carrier} {f : a ⟶ b}
  {g : b ⟶ a}

/-- A left zigzag of cells with a closed property has the property. -/
theorem IsCellClosed.leftZigzag (h : IsCellClosed M S Z) (ha : S a) (hb : S b)
    {η : 𝟙 a ⟶ f ≫ g} {θ : g ≫ f ⟶ 𝟙 b} (hη : Z η) (hθ : Z θ) :
    Z (Bicategory.leftZigzag η θ) := by
  rw [show Bicategory.leftZigzag η θ = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ θ from by
    simp [Bicategory.leftZigzag, bicategoricalComp]]
  exact h.comp (h.whiskerRight f ha hη)
    (h.comp (h.associator f g f).1 (h.whiskerLeft f hb hθ))

/-- A right zigzag of cells with a closed property has the property. -/
theorem IsCellClosed.rightZigzag (h : IsCellClosed M S Z) (ha : S a) (hb : S b)
    {η : 𝟙 a ⟶ f ≫ g} {θ : g ≫ f ⟶ 𝟙 b} (hη : Z η) (hθ : Z θ) :
    Z (Bicategory.rightZigzag η θ) := by
  rw [show Bicategory.rightZigzag η θ = g ◁ η ≫ (α_ g f g).inv ≫ θ ▷ g from by
    simp [Bicategory.rightZigzag, bicategoricalComp]]
  exact h.comp (h.whiskerLeft g ha hη)
    (h.comp (h.associator g f g).2 (h.whiskerRight g hb hθ))

end Closed

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}

/-- Two zig-zag equations hold when they hold for the classes of bordisms and the unit and the
counit have a closed property which implies weight zero. -/
theorem IsCellClosed.zigzags_eq
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    {S : B.toSymMonBicat.carrier → Prop}
    {Z : ∀ {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}, (f ⟶ g) → Prop}
    (hZ : IsCellClosed B.toSymMonBicat S Z)
    (hzero : ∀ {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} {η : f ⟶ g},
      Z η → (B.hom₂ η).HasZeroSignature)
    {a b : B.toSymMonBicat.carrier} {f : a ⟶ b} {g : b ⟶ a} {η : 𝟙 a ⟶ f ≫ g}
    {θ : g ≫ f ⟶ 𝟙 b} (ha : S a) (hb : S b) (hη : Z η) (hθ : Z θ)
    (h : SameBordismClass (B := B) (Bicategory.leftZigzag η θ) ((λ_ _).hom ≫ (ρ_ _).inv) ∧
      SameBordismClass (B := B) (Bicategory.rightZigzag η θ) ((ρ_ _).hom ≫ (λ_ _).inv)) :
    Bicategory.leftZigzag η θ = (λ_ _).hom ≫ (ρ_ _).inv ∧
      Bicategory.rightZigzag η θ = (ρ_ _).hom ≫ (λ_ _).inv :=
  ⟨h.1.eq (hdet _ _) (hzero (hZ.leftZigzag ha hb hη hθ))
      (hzero (hZ.comp (hZ.leftUnitor _).1 (hZ.rightUnitor _).2)),
    h.2.eq (hdet _ _) (hzero (hZ.rightZigzag ha hb hη hθ))
      (hzero (hZ.comp (hZ.rightUnitor _).1 (hZ.leftUnitor _).2))⟩

namespace IsGoodData

variable (hD : IsGoodData D) (hcl : RibbonClasses D)
  (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))

include hD hcl hdet

/-- **The Biadjoint relations hold for good data of the circle.** -/
theorem biadjointLaw (hgood : HasGoodStructureCells B) : D.BiadjointLaw := by
  have hA := HasContractibleParts.of_isDiscBounded hD.disc
  have hAA := hasContractibleParts_tensorObj hA hA
  have hU := hasContractibleParts_tensorUnit B
  have ht := isCellClosed_isGoodZero hdet hgood
  have hs := isCellClosed_isSourceGoodZero hdet hgood
  exact ⟨ht.zigzags_eq hdet (fun hη => hη.1) hAA hA hD.eta hD.epsilon hcl.zigzagEta,
    ht.zigzags_eq hdet (fun hη => hη.1) hU hA hD.nu hD.mu hcl.zigzagNu,
    hs.zigzags_eq hdet (fun hη => hη.1) hA hAA hD.epsilonDagger hD.etaDagger
      hcl.zigzagEpsilonDagger,
    hs.zigzags_eq hdet (fun hη => hη.1) hA hU hD.muDagger hD.nuDagger hcl.zigzagMuDagger⟩

/-- **The Ribbon relation holds for good data of the circle.** -/
theorem ribbonLaw : D.RibbonLaw := by
  have hid : ∀ {a b : B.toSymMonBicat.carrier} (f : a ⟶ b), IsGoodZero (B := B) (𝟙 f) :=
    fun f => ⟨B.bicategoryCells.hom₂_id f, ((isGoodCell_iff _).1 (isGoodCell_id f)).1⟩
  have wR : ∀ {a b c : B.toSymMonBicat.carrier} {f g : a ⟶ b} {η : f ⟶ g} (k : b ⟶ c),
      IsGoodZero (B := B) η → (B.hom₂ (η ▷ k)).HasZeroSignature := fun {_ _ _ _ _ _} k hη => by
    simpa using hasZeroSignature_hcomp_of_isTargetGood hη (hid k)
  obtain ⟨hθ, hθ'⟩ := hD.twist.1
  exact hcl.ribbon.eq (hdet _ _)
    (wR _ ⟨hasZeroSignature_tensor hθ (hid _).1, hθ'.tensor (hid _).2⟩)
    (wR _ ⟨hasZeroSignature_tensor (hid _).1 hθ, (hid _).2.tensor hθ'⟩)

end IsGoodData

end BordismPresentation.Signature
