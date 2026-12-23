import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Fintype.Basic

/-!
# The segment

* `DefectTQFT.segmentComplex`: the simplices on the vertices `0` and `1`.
-/

namespace DefectTQFT

/-- The segment on `0` and `1`. -/
def segmentComplex : PreAbstractSimplicialComplex (Fin 2) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

end DefectTQFT
