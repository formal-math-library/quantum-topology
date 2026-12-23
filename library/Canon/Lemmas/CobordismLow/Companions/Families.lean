import Canon.Lemmas.CobordismLow.Companions.Family
import Canon.Lemmas.CobordismLow.Companions.StructureNatural

/-!
# The structural families of relabellings

Rebracketing, the removal of an empty summand and the exchange of summands are natural families of
relabellings between the tensor products they compare.

## Main definitions

* `CobordismLow.FramedPoints.assocFamily`, `leftUnitFamily`, `rightUnitFamily`, `braidFamily`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace CobordismLow.FramedPoints

open FramedTwoCell
open FramedBordism (Relabelling)

/-- The associativity of disjoint union, as a family of relabellings. -/
def assocFamily :
    RelabellingFamily (tensorLeftAssoc tensorFunctor) (tensorRightAssoc tensorFunctor) where
  app X := Bijection.assoc X.1.1 X.1.2 X.2
  rel f := Relabelling.assoc f.1.1 f.1.2 f.2
  transfer_map₂ η := transfer_assoc η.1.1 η.1.2 η.2
  transfer_mapId := transfer_assoc_mapId
  transfer_mapComp := transfer_assoc_mapComp

/-- The removal of an empty first summand, as a family of relabellings. -/
def leftUnitFamily :
    RelabellingFamily ((Bicategory.Prod.sectR FramedPoints.empty FramedPoints).toPseudofunctor.comp
      tensorFunctor) (Pseudofunctor.id FramedPoints) where
  app X := Bijection.leftUnit X
  rel f := Relabelling.leftUnit f
  transfer_map₂ η := transfer_leftUnit η
  transfer_mapId := transfer_leftUnit_mapId
  transfer_mapComp := transfer_leftUnit_mapComp

/-- The removal of an empty second summand, as a family of relabellings. -/
def rightUnitFamily :
    RelabellingFamily ((Bicategory.Prod.sectL FramedPoints FramedPoints.empty).toPseudofunctor.comp
      tensorFunctor) (Pseudofunctor.id FramedPoints) where
  app X := Bijection.rightUnit X
  rel f := Relabelling.rightUnit f
  transfer_map₂ η := transfer_rightUnit η
  transfer_mapId := transfer_rightUnit_mapId
  transfer_mapComp := transfer_rightUnit_mapComp

/-- The exchange of summands, as a family of relabellings. -/
def braidFamily :
    RelabellingFamily tensorFunctor
      ((Bicategory.Prod.swap FramedPoints FramedPoints).toPseudofunctor.comp tensorFunctor) where
  app X := Bijection.braid X.1 X.2
  rel f := Relabelling.braid f.1 f.2
  transfer_map₂ η := transfer_braid η.1 η.2
  transfer_mapId := transfer_braid_mapId
  transfer_mapComp := transfer_braid_mapComp

end CobordismLow.FramedPoints
