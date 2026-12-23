/-
The edge between two disk-leaves and its half-twist are simple strict graph claspers of degree `1`.
-/
import Canon.Lemmas.Clasper.HalfTwistedEdge
import Canon.Lemmas.Clasper.SimpleStrictExamples

/-!
# The degree of the edge with a half-twist

## Main results

* `ComplementaryLemmas.Clasper.periodicEdge_spec`, `ComplementaryLemmas.Clasper.twistedEdge_spec`: the edge between
  two disk-leaves and the edge with a half-twist in its band are simple strict graph claspers of
  degree `1` for the periodic lines.
-/

open _root_.Clasper _root_.Clasper.TreeClasper

namespace ComplementaryLemmas.Clasper

/-- The edge between two disk-leaves is a simple strict graph clasper of degree `1` for the periodic
lines. -/
theorem periodicEdge_spec : periodicEdge.toGraphClasper.IsStrict ∧
    periodicEdge.toGraphClasper.IsSimple ∧ periodicEdge.toGraphClasper.strictDegree = 1 := by
  refine ⟨isStrict_edgeTree periodicLines (exChart_mem_iff_of_segments
    mem_periodicLines_iff_of_mem_diskLeafDomain
    stdFlip_mem_periodicLines_iff_of_mem_diskLeafDomain), isSimple_periodicEdge.2, ?_⟩
  rw [GraphClasper.strictDegree_eq_of_isConnected _ periodicEdge.isTree.1]
  show (((2 + 0 : ℕ) : ℕ) : ℚ) / 2 = 1
  norm_num

/-- The edge between two disk-leaves with a half-twist in its band is a simple strict graph clasper
of degree `1` for the periodic lines. -/
theorem twistedEdge_spec : twistedEdge.toGraphClasper.IsStrict ∧
    twistedEdge.toGraphClasper.IsSimple ∧ twistedEdge.toGraphClasper.strictDegree = 1 := by
  refine ⟨GraphClasper.IsStrict.map (contDiff_turnMap contDiff_edgeTwistAngle).contMDiff
    (injective_turnMap _) (preserves_turnMap contDiff_edgeTwistAngle) twistMap_mem_interior
    twistMap_mem_periodicLines periodicEdge_spec.1, isSimple_twistedEdge.2, ?_⟩
  rw [GraphClasper.strictDegree_eq_of_isConnected _ twistedEdge.isTree.1]
  show (((2 + 0 : ℕ) : ℕ) : ℚ) / 2 = 1
  norm_num

end ComplementaryLemmas.Clasper
