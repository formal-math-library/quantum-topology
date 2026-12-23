/-
The extension of a circle pseudomonoid to good data of weight zero.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CircleData
import Canon.Lemmas.BordismPresentation.Signature.Model.ReversedBallHom
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.BordismCells

/-!
# Extending a circle pseudomonoid

Every circle pseudomonoid of a componentwise-signature bordism bicategory is part of data for all
generators: the copants and the cap are bounded by balls, the eight further cells have weight
zero, the four units and counits are good at their targets and the four daggers at their sources,
and all generators are forwarded to those of an input of the circle in the bordism bicategory,
through comparisons which are classes of mapping cylinders.

## Main definitions

* `BordismPresentation.Signature.IsGoodData D`: the weights, goodness and bounding manifolds.
* `BordismPresentation.Signature.AreDiffeoComparisons`: comparisons by mapping cylinders.

## Main results

* `BordismPresentation.Signature.exists_isGoodData`: the extension.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open BordismPresentation.Model
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- The 2-cell has signature weight zero and is good at its source. -/
def IsSourceGoodZero {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  (B.hom₂ η).HasZeroSignature ∧ IsSourceGoodCell (B := B) η

/-- The data have a disc and four balls as bounding manifolds and cells of weight zero, good at
their targets, or for the daggers at their sources. -/
structure IsGoodData (D : ModularObjectData B.toSymMonBicat) : Prop where
  disc : IsDiscBounded (B.obj D.obj)
  mul : IsBallBounded (B.hom D.mul)
  comul : IsBallBounded (B.hom D.comul)
  unit : IsBallBounded (B.hom D.unit)
  counit : IsBallBounded (B.hom D.counit)
  assoc : HoldsBothWays (IsGoodZero (B := B)) D.assoc
  leftUnit : HoldsBothWays (IsGoodZero (B := B)) D.leftUnit
  rightUnit : HoldsBothWays (IsGoodZero (B := B)) D.rightUnit
  braid : HoldsBothWays (IsGoodZero (B := B)) D.braid
  twist : HoldsBothWays (IsGoodZero (B := B)) D.twist
  eta : IsGoodZero (B := B) D.eta
  epsilon : IsGoodZero (B := B) D.epsilon
  nu : IsGoodZero (B := B) D.nu
  mu : IsGoodZero (B := B) D.mu
  etaDagger : IsSourceGoodZero (B := B) D.etaDagger
  epsilonDagger : IsSourceGoodZero (B := B) D.epsilonDagger
  nuDagger : IsSourceGoodZero (B := B) D.nuDagger
  muDagger : IsSourceGoodZero (B := B) D.muDagger

/-- The comparisons of the four surfaces with those of the input are classes of mapping
cylinders. -/
def AreDiffeoComparisons (D : ModularObjectData B.toSymMonBicat) (I : BuildInput)
    (hx : (B.obj D.obj).manifold = circleObj)
    (em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul)
    (ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul)
    (eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit)
    (ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit) : Prop :=
  (∃ p : BordismB.CollarDiffeo _ _, em.hom = TwoBordism.Class.ofDiffeo p) ∧
    (∃ p : BordismB.CollarDiffeo _ _, ec.hom = TwoBordism.Class.ofDiffeo p) ∧
    (∃ p : BordismB.CollarDiffeo _ _, eu.hom = TwoBordism.Class.ofDiffeo p) ∧
    ∃ p : BordismB.CollarDiffeo _ _, ee.hom = TwoBordism.Class.ofDiffeo p

set_option backward.isDefEq.respectTransparency false in
/-- A ball bounded 1-cell over the reverse of a bordism of genus zero. -/
theorem exists_hom_forwards_reverse {a b : B.toSymMonBicat.carrier}
    (ha : HasContractibleParts (B.obj a).bounding.carrier)
    (hb : HasContractibleParts (B.obj b).bounding.carrier) {X Y : (BordismBicat 1).carrier}
    (hx : (B.obj a).manifold = X) (hy : (B.obj b).manifold = Y) (S : X ⟶ Y)
    [ConnectedSpace (BordismB.carrier S)] (hS : ∀ c, genus S c = 0) :
    ∃ g : b ⟶ a, (∃ S' : Y ⟶ X, S' = BordismB.reverse S ∧
        ∃ e : B.cells.bord hy hx g ≅ S', ∃ p : BordismB.CollarDiffeo (B.cells.bord hy hx g) S',
          e.hom = TwoBordism.Class.ofDiffeo p) ∧ IsBallBounded (B.hom g) := by
  subst hx hy
  have := ha.subsingleton_H1
  have := hb.subsingleton_H1
  have : ConnectedSpace S.reverse.carrier := ‹ConnectedSpace S.carrier›
  obtain ⟨g₀, hg₀, hV⟩ := exists_ballHom_of_genus_eq_zero (B.obj b) (B.obj a) rfl rfl
    (W := S.reverse) fun c => (genus_reverse S c).trans (hS c)
  obtain ⟨g, rfl⟩ := B.hom.surjective g₀
  refine ⟨g, ⟨_, rfl, eqToIso (eq_of_heq hg₀), ?_⟩, hV⟩
  have h : ∀ {f f' : Oriented.CobBicat.of (B.obj b).manifold ⟶
      Oriented.CobBicat.of (B.obj a).manifold} (h : f = f'),
      ∃ p : BordismB.CollarDiffeo f f', (eqToHom h) = TwoBordism.Class.ofDiffeo p := by
    rintro f _ rfl
    exact Oriented.CobBicat.exists_ofDiffeo_refl f
  exact h (eq_of_heq hg₀)

/-- A cell of the circle of weight zero is good and of weight zero both ways. -/
theorem holdsBothWays_of_isMappingCylinder {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    (hdet : WeightsDetermine (B.obj a) (B.obj b)) (e : f ≅ g)
    (hz : (B.hom₂ e.hom).HasZeroSignature)
    {ψ : (B.hom f).bordism.carrier → (B.hom g).bordism.carrier}
    (hψ : (B.hom₂ e.hom).bordismClass.IsMappingCylinder ψ)
    [TietzeExtension.{0, 0} (B.hom f).bounding.carrier]
    [TietzeExtension.{0, 0} (B.hom g).bounding.carrier] :
    HoldsBothWays (IsGoodZero (B := B)) e := by
  obtain ⟨e', he, h⟩ := exists_iso_of_isMappingCylinder hdet hz hψ
  rwa [Iso.ext he] at h

/-- **Every circle pseudomonoid extends to good data**, forwarded to an input of the circle. -/
theorem exists_isGoodData
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    {P : BalancedPseudomonoid B.toSymMonBicat} (hP : B.IsCirclePseudomonoid P) :
    ∃ (co : P.carrier ⟶ B.toSymMonBicat.monoidal.tensorObj P.carrier P.carrier)
      (ce : P.carrier ⟶ B.toSymMonBicat.monoidal.tensorUnit.unit)
      (e₁ : 𝟙 (B.toSymMonBicat.monoidal.tensorObj P.carrier P.carrier) ⟶ P.mul ≫ co)
      (e₂ : co ≫ P.mul ⟶ 𝟙 P.carrier)
      (e₁' : P.mul ≫ co ⟶ 𝟙 (B.toSymMonBicat.monoidal.tensorObj P.carrier P.carrier))
      (e₂' : 𝟙 P.carrier ⟶ co ≫ P.mul)
      (ν : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ P.one ≫ ce)
      (μ : ce ≫ P.one ⟶ 𝟙 P.carrier)
      (ν' : P.one ≫ ce ⟶ 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)
      (μ' : 𝟙 P.carrier ⟶ ce ≫ P.one),
      let D : ModularObjectData B.toSymMonBicat := ⟨P.carrier, P.mul, co, P.one, ce, P.assoc,
        P.leftUnit, P.rightUnit, P.braid, P.twist, e₁, e₂, e₁', e₂', ν, μ, ν', μ'⟩
      IsGoodData D ∧ ∃ I : BuildInput, I.IsCircleInput ∧
        ∃ hx em ec eu ee, ForwardsData B.cells D I hx em ec eu ee ∧
          AreDiffeoComparisons D I hx em ec eu ee := by
  obtain ⟨hP, hAd, hmb, hub, zα, zl, zr, zβ, zθ⟩ := hP
  obtain ⟨hA, ι, κ, hc⟩ := B.cells.isCirclePseudomonoid_iff_isCircleCells.1 hP
  obtain ⟨-, -, σ, δ, -, -, ⟨_, _, ⟨ψa, pa, -⟩, -⟩, ⟨_, _, ⟨ψl, pl, -⟩, -⟩,
    ⟨_, _, ⟨ψr, pr, -⟩, -⟩, ⟨_, _, ψb, -, pb, -⟩, ψt, pt, -⟩ := id hc
  -- the ends of the five cells have the extension property
  have := tietzeExtension_of_isDiscBounded hAd
  have hball := tietzeExtension_closedBall.{0} (n := 3)
  obtain ⟨em₀⟩ := id hmb
  obtain ⟨eu₀⟩ := id hub
  have := TietzeExtension.of_homeo.{0, 0} em₀
  have := TietzeExtension.of_homeo.{0, 0} eu₀
  have := tietzeExtension_hom_id hAd
  have := tietzeExtension_hom_tensor_comp P.mul (𝟙 P.carrier) P.mul
  have := tietzeExtension_hom_tensor_comp (𝟙 P.carrier) P.mul P.mul
  have := tietzeExtension_hom_tensor_comp P.one (𝟙 P.carrier) P.mul
  have := tietzeExtension_hom_tensor_comp (𝟙 P.carrier) P.one P.mul
  have := tietzeExtension_hom_assocApp_comp
    (B.toSymMonBicat.monoidal.tensorHom (𝟙 P.carrier) P.mul ≫ P.mul)
  have := tietzeExtension_hom_bApp_comp (a := P.carrier) (b := P.carrier) P.mul
  have := tietzeExtension_hom_lApp (M := B) (a := P.carrier)
  have := tietzeExtension_hom_rApp (M := B) (a := P.carrier)
  obtain ⟨I, hI, em, eu, fα, fl, fr, fβ, fθ, dm, du⟩ := hc.exists_forward_input B.cells hA
  obtain ⟨ι', κ', hm', hu', -⟩ := hI.circleCells
  obtain ⟨hmc, hmg⟩ := connectedSpace_and_genus_eq_zero_of_isPantsModel hm'
  obtain ⟨huc, hug⟩ := connectedSpace_and_genus_eq_zero_of_isDiscModel hu'
  -- copants and cap
  have hS := HasContractibleParts.of_isDiscBounded hAd
  obtain ⟨co, ⟨_, rfl, ec, dc⟩, hcob⟩ :=
    exists_hom_forwards_reverse (hasContractibleParts_tensorObj hS hS) hS
    (B.cells.obj_tensor_eq hA hA) hA I.mul hmg
  obtain ⟨ce, ⟨_, rfl, ee, de⟩, hceb⟩ :=
    exists_hom_forwards_reverse (hasContractibleParts_tensorUnit B) hS
    B.cells.obj_unit_eq hA I.unit hug
  obtain ⟨ec₀⟩ := id hcob
  obtain ⟨ee₀⟩ := id hceb
  have := TietzeExtension.of_homeo.{0, 0} ec₀
  have := TietzeExtension.of_homeo.{0, 0} ee₀
  have := tietzeExtension_hom_comp P.mul co hAd
  have := tietzeExtension_hom_comp P.one ce hAd
  -- the eight cells
  let hAA := B.cells.obj_tensor_eq hA hA
  let hU := B.cells.obj_unit_eq
  obtain ⟨e₁, f₁, z₁⟩ := exists_cell_forwards (B.cells.idIso hAA) (B.cells.compCmp em ec)
    I.data.eta
  obtain ⟨e₂, f₂, z₂⟩ := exists_cell_forwards (B.cells.compCmp ec em) (B.cells.idIso hA)
    I.data.epsilon
  obtain ⟨e₁', f₃, z₃⟩ := exists_cell_forwards (B.cells.compCmp em ec) (B.cells.idIso hAA)
    I.data.etaDagger
  obtain ⟨e₂', f₄, z₄⟩ := exists_cell_forwards (B.cells.idIso hA) (B.cells.compCmp ec em)
    I.data.epsilonDagger
  obtain ⟨ν, f₅, z₅⟩ := exists_cell_forwards (B.cells.idIso hU) (B.cells.compCmp eu ee)
    I.data.nu
  obtain ⟨μ, f₆, z₆⟩ := exists_cell_forwards (B.cells.compCmp ee eu) (B.cells.idIso hA)
    I.data.mu
  obtain ⟨ν', f₇, z₇⟩ := exists_cell_forwards (B.cells.compCmp eu ee) (B.cells.idIso hU)
    I.data.nuDagger
  obtain ⟨μ', f₈, z₈⟩ := exists_cell_forwards (B.cells.idIso hA) (B.cells.compCmp ee eu)
    I.data.muDagger
  exact ⟨co, ce, e₁, e₂, e₁', e₂', ν, μ, ν', μ',
    { disc := hAd, mul := hmb, comul := hcob, unit := hub, counit := hceb
      assoc := holdsBothWays_of_isMappingCylinder (hdet _ _) P.assoc zα pa
      leftUnit := holdsBothWays_of_isMappingCylinder (hdet _ _) P.leftUnit zl pl
      rightUnit := holdsBothWays_of_isMappingCylinder (hdet _ _) P.rightUnit zr pr
      braid := holdsBothWays_of_isMappingCylinder (hdet _ _) P.braid zβ pb
      twist := holdsBothWays_of_isMappingCylinder (hdet _ _) P.twist zθ pt
      eta := ⟨z₁, isTargetGoodCell_of_tietzeExtension e₁⟩
      epsilon := ⟨z₂, isTargetGoodCell_of_tietzeExtension e₂⟩
      nu := ⟨z₅, isTargetGoodCell_of_tietzeExtension ν⟩
      mu := ⟨z₆, isTargetGoodCell_of_tietzeExtension μ⟩
      etaDagger := ⟨z₃, isSourceGoodCell_of_tietzeExtension e₁'⟩
      epsilonDagger := ⟨z₄, isSourceGoodCell_of_tietzeExtension e₂'⟩
      nuDagger := ⟨z₇, isSourceGoodCell_of_tietzeExtension ν'⟩
      muDagger := ⟨z₈, isSourceGoodCell_of_tietzeExtension μ'⟩ },
    I, hI, hA, em, ec, eu, ee, ⟨fα, fl, fr, fβ, fθ, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈⟩,
    dm, dc, du, de⟩

end BordismPresentation.Signature
