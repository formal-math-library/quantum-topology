/-
Properties of 2-cells inherited by the two sides of the laws of a balanced pseudomonoid.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Cell predicates and the laws of a balanced pseudomonoid

A property of 2-cells which holds for the structure cells of a symmetric monoidal bicategory and
is closed under the two compositions and the tensor product holds for both sides of each law of a
balanced pseudomonoid, as soon as it holds for the five cells and their inverses.  So, where
2-cells with the property are determined by their images under a map, a law holds as soon as its
two sides have one image.

## Main definitions

* `BordismPresentation.Signature.HoldsBothWays Z e`: `Z` holds for the two directions of `e`.
* `BordismPresentation.Signature.IsCellClosed M S Z`: the closure properties.

## Main results

* `IsCellClosed.pentagon`, `triangle`, `hexagon`, `secondHexagon`, `balance`, `twistUnit`: the
  values of the paragraphs of the laws have the property.
* `IsCellClosed.balancedPseudomonoid`: the balanced pseudomonoid of data whose laws hold in the
  image.
-/

universe w v u t

open CategoryTheory Bicategory
open RibbonGen₁ RibbonGen₂ ParagraphCalculus
open scoped CategoryTheory.Prod

namespace BordismPresentation.Signature

variable {M : SymMonBicat.{w, v, u}}

/-- The property `Z` holds for both directions of the invertible 2-cell `e`. -/
def HoldsBothWays (Z : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → Prop) {a b : M.carrier}
    {f g : a ⟶ b} (e : f ≅ g) : Prop :=
  Z e.hom ∧ Z e.inv

variable (M) in
/-- The property `Z` of 2-cells holds for the structure cells and is closed under the vertical
composition, the tensor product and the whiskering at objects with the property `S`, which the
unit has and which is closed under the tensor product. -/
structure IsCellClosed (S : M.carrier → Prop)
    (Z : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → Prop) : Prop where
  id : ∀ {a b : M.carrier} (f : a ⟶ b), Z (𝟙 f)
  comp : ∀ {a b : M.carrier} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}, Z η → Z θ → Z (η ≫ θ)
  small_unit : S M.monoidal.tensorUnit.unit
  small_tensor : ∀ {a b : M.carrier}, S a → S b → S (M.monoidal.tensorObj a b)
  whiskerLeft : ∀ {a b c : M.carrier} (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h},
    S b → Z η → Z (f ◁ η)
  whiskerRight : ∀ {a b c : M.carrier} {f g : a ⟶ b} {η : f ⟶ g} (h : b ⟶ c),
    S b → Z η → Z (η ▷ h)
  tensor : ∀ {a a' b b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {η : f ⟶ f'} {θ : g ⟶ g'},
    Z η → Z θ → Z (M.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g')))
  associator : ∀ {a b c d : M.carrier} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    HoldsBothWays Z (α_ f g h)
  leftUnitor : ∀ {a b : M.carrier} (f : a ⟶ b), HoldsBothWays Z (λ_ f)
  rightUnitor : ∀ {a b : M.carrier} (f : a ⟶ b), HoldsBothWays Z (ρ_ f)
  tensorId : ∀ a b : M.carrier, HoldsBothWays Z (M.monoidal.tensorIdIso a b)
  tensorComp : ∀ {a a' a'' b b' b'' : M.carrier} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b''), HoldsBothWays Z (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g'))
  assocNat : ∀ {a a' b b' c c' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
    HoldsBothWays Z (M.monoidal.assocNat f g h)
  assocCounit : ∀ a b c : M.carrier, HoldsBothWays Z (M.monoidal.assocCounitIso a b c)
  pentagonator : ∀ a b c d : M.carrier,
    HoldsBothWays Z (M.monoidal.pentagonator.app a b c d)
  middleUnitor : ∀ a b : M.carrier, HoldsBothWays Z (M.monoidal.twoUnitors.middleApp a b)
  braidingNat : ∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
    HoldsBothWays Z (M.symmetric.braiding.bNat f g)
  hexR : ∀ a b c : M.carrier, HoldsBothWays Z (M.symmetric.hexagonators.hexR a b c)
  hexS : ∀ a b c : M.carrier, HoldsBothWays Z (M.symmetric.hexagonators.hexS a b c)
  fullTwist : ∀ a b : M.carrier,
    HoldsBothWays Z (M.symmetric.syllepsis.fullTwistIso a b)

namespace IsCellClosed

variable {S : M.carrier → Prop} {Z : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → Prop}
  (h : IsCellClosed M S Z)

include h

/-- Closure of the tensor product of invertible cells. -/
theorem tensorHomIso {a a' b b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {e : f ≅ f'}
    {e' : g ≅ g'} (he : HoldsBothWays Z e) (he' : HoldsBothWays Z e') :
    HoldsBothWays Z (M.monoidal.tensorHomIso e e') :=
  ⟨h.tensor he.1 he'.1, h.tensor he.2 he'.2⟩

/-- The inverse of the tensorator. -/
theorem tensorator {a a' a'' b b' b'' : M.carrier} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') : HoldsBothWays Z (tensorator M.monoidal.tensor f f' g g') :=
  ⟨(h.tensorComp f f' g g').2, (h.tensorComp f f' g g').1⟩

variable {D : ModularObjectData M} (hA : S D.obj)

include hA

/-- The values of the pentagon paragraphs. -/
theorem pentagon (hα : HoldsBothWays Z D.assoc) :
    Z (dataValue D pentagonLeftPara.{t}) ∧ Z (dataValue D pentagonRightPara.{t}) := by
  unfold dataValue pentagonLeftPara pentagonRightPara tensorCompLeftInv tensorCompLeftHom
    tensorCompRightInv tensorCompRightHom ParagraphCalculus.tensorInterchange₂
      ParagraphCalculus.tensorInterchange
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  constructor <;> repeat' first
    | exact hα.1
    | exact h.id _
    | exact (h.associator _ _ _).1
    | exact (h.associator _ _ _).2
    | exact (h.leftUnitor _).1
    | exact (h.leftUnitor _).2
    | exact (h.rightUnitor _).1
    | exact (h.rightUnitor _).2
    | exact (h.tensorId _ _).1
    | exact (h.tensorId _ _).2
    | exact (h.tensorator _ _ _ _).1
    | exact (h.tensorator _ _ _ _).2
    | exact (h.assocNat _ _ _).1
    | exact (h.assocNat _ _ _).2
    | exact (h.pentagonator _ _ _ _).1
    | exact (h.pentagonator _ _ _ _).2
    | exact hA
    | exact h.small_unit
    | apply h.small_tensor
    | apply h.comp
    | apply h.whiskerLeft
    | apply h.whiskerRight
    | apply h.tensor

/-- The values of the triangle paragraphs. -/
theorem triangle (hα : HoldsBothWays Z D.assoc) (hl : HoldsBothWays Z D.leftUnit)
    (hr : HoldsBothWays Z D.rightUnit) :
    Z (dataValue D triangleLeftPara.{t}) ∧ Z (dataValue D triangleRightPara.{t}) := by
  unfold dataValue triangleLeftPara triangleRightPara tensorCompLeftInv tensorCompRightInv
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  rw [show M.evalParagraphWith _ _ _ _ _ middleUnitorPara.{t} = _ from dataValue_middleUnitor D]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  constructor <;> repeat' first
    | exact hα.1
    | exact hl.1
    | exact hr.1
    | exact h.id _
    | exact (h.associator _ _ _).1
    | exact (h.associator _ _ _).2
    | exact (h.leftUnitor _).1
    | exact (h.leftUnitor _).2
    | exact (h.rightUnitor _).1
    | exact (h.rightUnitor _).2
    | exact (h.tensorId _ _).1
    | exact (h.tensorId _ _).2
    | exact (h.tensorator _ _ _ _).1
    | exact (h.tensorator _ _ _ _).2
    | exact (h.assocNat _ _ _).1
    | exact (h.assocNat _ _ _).2
    | exact (h.middleUnitor _ _).1
    | exact hA
    | exact h.small_unit
    | apply h.small_tensor
    | apply h.comp
    | apply h.whiskerLeft
    | apply h.whiskerRight
    | apply h.tensor

/-- The values of the hexagon paragraphs. -/
theorem hexagon (hα : HoldsBothWays Z D.assoc) (hc : HoldsBothWays Z D.braid) :
    Z (dataValue D hexagonLeftPara.{t}) ∧ Z (dataValue D hexagonRightPara.{t}) := by
  unfold dataValue hexagonLeftPara hexagonRightPara tensorCompLeftHom tensorCompRightHom
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  constructor <;> repeat' first
    | exact hα.1
    | exact hc.1
    | exact h.id _
    | exact (h.associator _ _ _).1
    | exact (h.associator _ _ _).2
    | exact (h.leftUnitor _).1
    | exact (h.leftUnitor _).2
    | exact (h.rightUnitor _).1
    | exact (h.rightUnitor _).2
    | exact (h.tensorId _ _).1
    | exact (h.tensorId _ _).2
    | exact (h.tensorator _ _ _ _).1
    | exact (h.tensorator _ _ _ _).2
    | exact (h.braidingNat _ _).1
    | exact (h.braidingNat _ _).2
    | exact (h.hexR _ _ _).2
    | exact hA
    | exact h.small_unit
    | apply h.small_tensor
    | apply h.comp
    | apply h.whiskerLeft
    | apply h.whiskerRight
    | apply h.tensor

/-- The values of the paragraphs of the second hexagon. -/
theorem secondHexagon (hα : HoldsBothWays Z D.assoc) (hc : HoldsBothWays Z D.braid) :
    Z (dataValue D secondHexagonLeftPara.{t}) ∧ Z (dataValue D secondHexagonRightPara.{t}) := by
  unfold dataValue secondHexagonLeftPara secondHexagonRightPara assocInvPara tensorCompLeftHom
    tensorCompRightHom
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolCounit, Iso.refl_hom, Iso.symm_hom,
    Iso.symm_inv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  constructor <;> repeat' first
    | exact hα.2
    | exact hc.1
    | exact h.id _
    | exact (h.associator _ _ _).1
    | exact (h.associator _ _ _).2
    | exact (h.leftUnitor _).1
    | exact (h.leftUnitor _).2
    | exact (h.rightUnitor _).1
    | exact (h.rightUnitor _).2
    | exact (h.tensorId _ _).1
    | exact (h.tensorId _ _).2
    | exact (h.tensorator _ _ _ _).1
    | exact (h.tensorator _ _ _ _).2
    | exact (h.assocCounit _ _ _).2
    | exact (h.braidingNat _ _).1
    | exact (h.braidingNat _ _).2
    | exact (h.hexS _ _ _).2
    | exact hA
    | exact h.small_unit
    | apply h.small_tensor
    | apply h.comp
    | apply h.whiskerLeft
    | apply h.whiskerRight
    | apply h.tensor

/-- The values of the balance paragraphs. -/
theorem balance (hc : HoldsBothWays Z D.braid) (hθ : HoldsBothWays Z D.twist) :
    Z (dataValue D balanceLeftPara.{t}) ∧ Z (dataValue D balanceRightPara.{t}) := by
  unfold dataValue balanceLeftPara balanceRightPara
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    Iso.symm_hom, Iso.symm_inv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom, dataHom₂]
  constructor <;> repeat' first
    | exact hc.1
    | exact hθ.1
    | exact h.id _
    | exact (h.associator _ _ _).1
    | exact (h.associator _ _ _).2
    | exact (h.leftUnitor _).1
    | exact (h.leftUnitor _).2
    | exact (h.rightUnitor _).1
    | exact (h.rightUnitor _).2
    | exact (h.tensorId _ _).1
    | exact (h.tensorId _ _).2
    | exact (h.tensorator _ _ _ _).1
    | exact (h.tensorator _ _ _ _).2
    | exact (h.fullTwist _ _).1
    | exact hA
    | exact h.small_unit
    | apply h.small_tensor
    | apply h.comp
    | apply h.whiskerLeft
    | apply h.whiskerRight
    | apply h.tensor

/-- The values of the two paragraphs of the unit relation of the twist. -/
theorem twistUnit (hθ : HoldsBothWays Z D.twist) :
    Z (dataValue D (Paragraph.whiskerRight (.ofGen RibbonGen₂.theta.{t}) RibbonGen₁.u)) ∧
      Z (𝟙 (D.unit ≫ 𝟙 D.obj)) :=
  ⟨(dataValue_twistUnit.{w, v, u, t} D).symm ▸ h.whiskerLeft _ hA hθ.1, h.id _⟩

/-- The balanced pseudomonoid of data whose five invertible cells have the property, when a
map which separates the cells with the property identifies the paragraphs of each law. -/
def balancedPseudomonoid
    {κ : ∀ {a b : M.carrier}, (a ⟶ b) → (a ⟶ b) → Type*}
    (F : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → κ f g)
    (hinj : ∀ {a b : M.carrier} {f g : a ⟶ b} {η η' : f ⟶ g}, Z η → Z η' → F η = F η' → η = η')
    (hα : HoldsBothWays Z D.assoc) (hl : HoldsBothWays Z D.leftUnit)
    (hr : HoldsBothWays Z D.rightUnit) (hc : HoldsBothWays Z D.braid)
    (hθ : HoldsBothWays Z D.twist)
    (h₁ : F (dataValue D pentagonLeftPara.{t}) = F (dataValue D pentagonRightPara.{t}))
    (h₂ : F (dataValue D triangleLeftPara.{t}) = F (dataValue D triangleRightPara.{t}))
    (h₃ : F (dataValue D hexagonLeftPara.{t}) = F (dataValue D hexagonRightPara.{t}))
    (h₄ : F (dataValue D secondHexagonLeftPara.{t}) = F (dataValue D secondHexagonRightPara.{t}))
    (h₅ : F (dataValue D balanceLeftPara.{t}) = F (dataValue D balanceRightPara.{t}))
    (h₆ : F (dataValue D (Paragraph.whiskerRight (.ofGen RibbonGen₂.theta.{t}) RibbonGen₁.u)) =
   F (𝟙 (D.unit ≫ 𝟙 D.obj))) :
    BalancedPseudomonoid M where
  carrier := D.obj
  mul := D.mul
  one := D.unit
  assoc := D.assoc
  leftUnit := D.leftUnit
  rightUnit := D.rightUnit
  braid := D.braid
  twist := D.twist
  pentagon := (dataValue_pentagon_iff.{w, v, u, t} D).1
    (hinj (h.pentagon hA hα).1 (h.pentagon hA hα).2 h₁)
  triangle := (dataValue_triangle_iff.{w, v, u, t} D).1
    (hinj (h.triangle hA hα hl hr).1 (h.triangle hA hα hl hr).2 h₂)
  hexagon := (dataValue_hexagon_iff.{w, v, u, t} D).1
    (hinj (h.hexagon hA hα hc).1 (h.hexagon hA hα hc).2 h₃)
  hexagon' := (dataValue_hexagon'_iff.{w, v, u, t} D).1
    (hinj (h.secondHexagon hA hα hc).1 (h.secondHexagon hA hα hc).2 h₄)
  balance := (dataValue_balance_iff.{w, v, u, t} D).1
    (hinj (h.balance hA hc hθ).1 (h.balance hA hc hθ).2 h₅)
  twist_one := (dataValue_twistUnit.{w, v, u, t} D).symm.trans
    (hinj (twistUnit.{w, v, u, t} h hA hθ).1 (twistUnit.{w, v, u, t} h hA hθ).2 h₆)

end IsCellClosed

end BordismPresentation.Signature
