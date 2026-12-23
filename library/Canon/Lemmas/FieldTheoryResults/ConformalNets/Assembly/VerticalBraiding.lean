/-
The symmetric monoidal structure of vertical composition of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Operations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalExchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalReassociation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnitSplit

/-!
# The symmetric monoidal structure of vertical composition

The interchanges of vertical fusion and tensor product, with the comparison of the composite of
the units with the unit, split vertical composition.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.verticalBraiding`: the splittings.
-/

noncomputable section

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided

open SectorObj (upperFunctor lowerFunctor)

/-- Removing a unit after a tensor product with an identity, in the terms of sectors. -/
theorem SectorObj.whiskerLeft_rightUnitor (X : SectorObj) {Y : SectorObj}
    (f : Y ⟶ SectorObj.unit) :
    (X ◁ f) ≫ (ρ_ X).hom = SectorObj.tensorMap (𝟙 X) f ≫ SectorObj.removal X :=
  congrArg (· ≫ SectorObj.removal X) (id_tensorHom X f).symm

/-- Moving brackets after a tensor product with an identity, in the terms of sectors. -/
theorem SectorObj.whiskerRight_associator {P X Y : SectorObj} (f : P ⟶ SectorObj.tensor X Y)
    (Z : SectorObj) :
    (f ▷ Z) ≫ (α_ X Y Z).hom = SectorObj.tensorMap f (𝟙 Z) ≫ SectorObj.reassociation X Y Z :=
  congrArg (· ≫ SectorObj.reassociation X Y Z) (tensorHom_id f Z).symm

/-- The braiding of two sectors is their exchange. -/
theorem SectorObj.braiding_eq_exchange (X Y : SectorObj) :
    (β_ X Y).hom = SectorObj.exchange X Y :=
  rfl

namespace Operations

variable (O : Operations)

/-- The comparisons of composites of tensor products and of units split vertical composition. -/
def verticalSplitting : StrictPullback.Splitting O.vertFunctor where
  split x y := @asIso _ _ _ _ (O.splitVert x.eq y.eq) (O.isIso_splitVert x.eq y.eq)
  unit := @asIso _ _ _ _ O.verticalUnit O.isIso_verticalUnit
  natural {x x' y y'} f g :=
    O.splitVert_natural x.eq y.eq x'.eq y'.eq f.fst f.snd g.fst g.snd f.w g.w _
  split_assoc x y z χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    exact (congrArg (O.splitVert _ _ ≫ ·)
      (SectorObj.whiskerRight_associator (O.splitVert x.eq y.eq) (O.vertObj z.eq))).trans
      ((O.splitVert_assoc x.eq y.eq z.eq w).trans (congrArg (_ ≫ _ ≫ ·)
        (id_tensorHom (O.vertObj x.eq) (O.splitVert y.eq z.eq))))
  split_braiding x y χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    exact (congrArg (O.splitVert x.eq y.eq ≫ ·)
      (SectorObj.braiding_eq_exchange (O.vertObj x.eq) (O.vertObj y.eq))).trans
      (O.splitVert_exchange x.eq y.eq w)
  split_removal x χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    exact (congrArg (O.splitVert x.eq _ ≫ ·)
      (SectorObj.whiskerLeft_rightUnitor (O.vertObj x.eq) O.verticalUnit)).trans
      (O.splitVert_removal x.eq w)

/-- **The symmetric monoidal structure of vertical composition.** -/
def verticalBraiding : O.VerticalBraiding where
  splitting := O.verticalSplitting
  split_hom _ _ := rfl
  upper_unit := ⟨rfl, O.upper_verticalUnit⟩
  lower_unit := ⟨rfl, O.lower_verticalUnit⟩

end Operations

end FieldTheoryResults.ConformalNets

end
