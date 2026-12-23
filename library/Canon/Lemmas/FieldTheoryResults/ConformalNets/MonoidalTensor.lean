/-
The chosen tensor products of nets, defects and sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors
import Canon.FieldTheoryResults.ConformalNets.TensorProducts

/-!
# The chosen tensor products

The tensor products of finite nets, defects and sectors that are chosen in `MonoidalNets`,
`MonoidalDefects` and `MonoidalSectors`, collected.

## Main definitions

* `FieldTheoryResults.ConformalNets.spatialTensor`: the tensor products.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- The chosen tensor products of nets, defects and sectors. -/
def spatialTensor : SpatialTensor where
  net := FiniteNet.tensor
  product₀ := FiniteNet.tensorProduct
  defect X Y := (DefectObj.tensor X Y).defect
  product₁ := DefectObj.tensorProduct
  sector H K := (SectorObj.tensor H K).sector
  space := SectorObj.space
  isTensor := SectorObj.isTensor

end FieldTheoryResults.ConformalNets
