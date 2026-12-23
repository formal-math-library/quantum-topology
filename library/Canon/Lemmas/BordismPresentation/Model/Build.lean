/-
The data of a modular object in the bordism bicategory built from pants, disc and four folds.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.BordismPresentation.Model.Balance
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.Reduce
import Canon.Lemmas.BordismPresentation.Model.RibbonLaw
import Canon.Lemmas.BordismPresentation.Model.TimeReverseCells
import Canon.Lemmas.BordismPresentation.Model.TwistUnit

/-!
# Building the data of the circle

From a pair of pants, a disc, the five invertible cells of the circle and the units and counits
of the adjunctions of the two surfaces with their reverses, this file builds the data of a modular
object in the bordism bicategory: the copants and the cap are the reversed surfaces and the
daggers are time reversals.

## Main definitions

* `BordismPresentation.Model.BuildInput`: the surfaces and cells.
* `BordismPresentation.Model.BuildInput.data`: the data of a modular object built from them.
* `BordismPresentation.Model.BuildInput.IsCircleInput`: the surfaces have standard models, the
  cells are cells of the circle and the four other cells are folds and cofolds.

## Main results

* `BuildInput.isReversedData`: the daggers are the reversals.
* `BuildInput.IsCircleInput.balanceLaw`, `ribbonLaw`, `twistUnit`: three laws of this data.
* `BuildInput.IsCircleInput.isAnomalyFree`: the assembly from the remaining laws.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

/-- Time reversal inverts an isomorphism whose class is that of a mapping cylinder. -/
theorem cellReverse_of_isMappingCylinder {X Y : CobBicat 1} {f g : X ⟶ Y} (e : f ≅ g)
    {ψ : f.carrier → g.carrier}
    (h : Class.IsMappingCylinder (M := X.as) (N := Y.as) e.hom ψ) : cellReverse e.hom = e.inv := by
  obtain ⟨P, -, hP⟩ := h.exists_eq_ofDiffeo
  rw [inv_eq_ofDiffeo e P hP, hP]
  exact classTimeReverse_ofDiffeo P

/-- The circle, as an object of the bordism bicategory. -/
abbrev circleObj : (BordismBicat 1).carrier := CobBicat.of circle

/-- The surfaces and the 2-cells from which the values of the generators are built. -/
structure BuildInput where
  /-- The pair of pants. -/
  mul : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj
  /-- The disc. -/
  unit : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj
  /-- The associator. -/
  assoc : (BordismBicat 1).monoidal.tensorHom mul (𝟙 circleObj) ≫ mul ≅
    (BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj ≫
      (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) mul ≫ mul
  /-- The left unitor. -/
  leftUnit : (BordismBicat 1).monoidal.tensorHom unit (𝟙 circleObj) ≫ mul ≅
    (BordismBicat 1).monoidal.tensorUnit.lApp circleObj
  /-- The right unitor. -/
  rightUnit : (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) unit ≫ mul ≅
    (BordismBicat 1).monoidal.tensorUnit.rApp circleObj
  /-- The braiding. -/
  braid : mul ≅ (BordismBicat 1).symmetric.braiding.bApp circleObj circleObj ≫ mul
  /-- The twist. -/
  twist : 𝟙 circleObj ≅ 𝟙 circleObj
  /-- The unit of the pants and the reversed pants. -/
  eta : 𝟙 ((BordismBicat 1).monoidal.tensorObj circleObj circleObj) ⟶ mul ≫ BordismB.reverse mul
  /-- The counit of the pants and the reversed pants. -/
  epsilon : BordismB.reverse mul ≫ mul ⟶ 𝟙 circleObj
  /-- The unit of the disc and the reversed disc. -/
  nu : 𝟙 (BordismBicat 1).monoidal.tensorUnit.unit ⟶ unit ≫ BordismB.reverse unit
  /-- The counit of the disc and the reversed disc. -/
  mu : BordismB.reverse unit ≫ unit ⟶ 𝟙 circleObj

namespace BuildInput

variable (I : BuildInput)

/-- The data of a modular object: copants and cap are the reversed surfaces, the daggers are the
time reversals. -/
def data : ModularObjectData (BordismBicat 1) where
  obj := circleObj
  mul := I.mul
  comul := BordismB.reverse I.mul
  unit := I.unit
  counit := BordismB.reverse I.unit
  assoc := I.assoc
  leftUnit := I.leftUnit
  rightUnit := I.rightUnit
  braid := I.braid
  twist := I.twist
  eta := I.eta
  epsilon := I.epsilon
  etaDagger := (cellReversal 1).rev I.eta
  epsilonDagger := (cellReversal 1).rev I.epsilon
  nu := I.nu
  mu := I.mu
  nuDagger := (cellReversal 1).rev I.nu
  muDagger := (cellReversal 1).rev I.mu

/-- In the built data the daggers are the reversals, as soon as time reversal inverts the
associator and the twist. -/
theorem isReversedData (hα : cellReverse I.assoc.hom = I.assoc.inv)
    (hθ : cellReverse I.twist.hom = I.twist.inv) : IsReversedData (cellReversal 1) I.data where
  rev_eta := rfl
  rev_epsilon := rfl
  rev_epsilonDagger := cellReverse_cellReverse I.epsilon
  rev_nu := rfl
  rev_mu := rfl
  rev_muDagger := cellReverse_cellReverse I.mu
  rev_assoc := hα
  rev_twist := hθ

/-- The map of points from a surface to its reverse. -/
abbrev reversePoint {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N) :
    S.carrier → (BordismB.reverse S).carrier := fun p => p

/-- The input is that of the circle: standard models, cells of the circle, and `η`, `ε`,
`ν`, `μ` are folds and cofolds. -/
structure IsCircleInput : Prop where
  circleCells : ∃ ι κ, (BordismBicat.monoidalCells 1).IsCircleCells I.mul ι κ I.assoc.hom
    I.leftUnit.hom I.rightUnit.hom I.braid.hom I.twist.hom
  eta : ∃ W q, Class.mk W = I.eta ∧ Fold.IsFoldMap (reversePoint I.mul) W q
  epsilon : ∃ W q, Class.mk W = I.epsilon ∧ Fold.IsCofoldMap (reversePoint I.mul) W q
  nu : ∃ W q, Class.mk W = I.nu ∧ Fold.IsFoldMap (reversePoint I.unit) W q
  mu : ∃ W q, Class.mk W = I.mu ∧ Fold.IsCofoldMap (reversePoint I.unit) W q

namespace IsCircleInput

variable {I} (hI : IsCircleInput I)
include hI

/-- Time reversal inverts the associator. -/
theorem rev_assoc : cellReverse I.assoc.hom = I.assoc.inv := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, ⟨τ, τ', ⟨ψ, hψ, -⟩, -⟩, -⟩ := hI.circleCells
  exact cellReverse_of_isMappingCylinder _ hψ

/-- Time reversal inverts the twist. -/
theorem rev_twist : cellReverse I.twist.hom = I.twist.inv := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, -, -, ψ, hψ, -⟩ := hI.circleCells
  exact cellReverse_of_isMappingCylinder _ hψ

/-- The built data satisfy the balance law. -/
theorem balanceLaw : BalancedPseudomonoid.BalanceLaw (BordismBicat 1).symmetric.syllepsis I.mul
    I.braid I.twist := by
  obtain ⟨ι, κ, h⟩ := hI.circleCells
  exact balanceLaw_of_isCircleCells h

/-- The twist of the built data fixes the disc. -/
theorem twistUnit : I.data.unit ◁ I.data.twist.hom = 𝟙 _ := by
  obtain ⟨ι, κ, -, hu, σ, δ, -, -, -, -, -, -, hθ⟩ := hI.circleCells
  exact isDiscModel_whiskerLeft_isDehnTwist hu hθ

/-- The built data satisfy the Ribbon relation. -/
theorem ribbonLaw : I.data.RibbonLaw := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, hιι⟩, ⟨-, -, D, κ₀, hD, hDD, hκκ⟩, σ, δ, -, -, -, -, -, -,
    hθ⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  refine Ribbon.ribbonLaw_circle hW (e := BordismB.reverse I.unit) (κ := κ) ?_ hθ
  exact cast (by congr 1; exact (BordismB.reverse_reverse I.unit).symm) hD

/-- **Assembly.**  The built data are anomaly-free once the remaining laws are proved for
them. -/
theorem isAnomalyFree
    (hpent : Pseudomonoid.PentagonLaw (BordismBicat 1).monoidal.pentagonator I.mul I.assoc)
    (htri : Pseudomonoid.TriangleLaw (BordismBicat 1).monoidal.twoUnitors I.mul I.unit I.assoc
      I.leftUnit I.rightUnit)
    (hhex : BalancedPseudomonoid.HexagonLaw (BordismBicat 1).symmetric.hexagonators I.mul I.assoc
      I.braid)
    (hhex' : BalancedPseudomonoid.HexagonLaw' (BordismBicat 1).symmetric.hexagonators I.mul I.assoc
      I.braid)
    (hl : ∃ φ : _ ≅ _, φ.hom = I.data.frobeniusatorLeft ∧
      φ.inv = (cellReversal 1).rev I.data.frobeniusatorLeft)
    (hr : ∃ φ : _ ≅ _, φ.hom = I.data.frobeniusatorRight ∧
      φ.inv = (cellReversal 1).rev I.data.frobeniusatorRight)
    (hz₁ : leftZigzag I.eta I.epsilon = (λ_ _).hom ≫ (ρ_ _).inv)
    (hz₂ : rightZigzag I.eta I.epsilon = (ρ_ _).hom ≫ (λ_ _).inv)
    (hz₃ : leftZigzag I.nu I.mu = (λ_ _).hom ≫ (ρ_ _).inv)
    (hz₄ : rightZigzag I.nu I.mu = (ρ_ _).hom ≫ (λ_ _).inv)
    (hp₁ : ∃ φ : _ ≅ _, φ.hom = firstLegClose I.data ∧
      φ.inv = (cellReversal 1).rev (firstLegClose I.data))
    (hp₂ : ∃ φ : _ ≅ _, φ.hom = secondLegClose I.data ∧
      φ.inv = (cellReversal 1).rev (secondLegClose I.data))
    (hmod : I.data.bubble I.data.twist.hom I.data.twist.inv = I.data.muDagger ≫ I.data.mu)
    (hanom : I.data.anomaly = 𝟙 _) : I.data.IsAnomalyFree :=
  (cellReversal 1).isAnomalyFree (I.isReversedData hI.rev_assoc hI.rev_twist) hpent htri hhex hhex'
    hI.balanceLaw hI.twistUnit hl hr hI.ribbonLaw hz₁ hz₂ hz₃ hz₄ hp₁ hp₂ hmod hanom

end IsCircleInput

end BuildInput

end BordismPresentation.Model
