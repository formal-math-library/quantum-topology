import Canon.Topology.Category.CompactlyGenerated.Pointed
import Canon.Topology.Category.CompactlyGenerated.Pointed.Sanity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas

namespace HT.Witnesses.Topology.Category.CompactlyGenerated.Pointed

/-- The real line `ℝ` is weak Hausdorff: the image of every continuous map from a compact
Hausdorff space is compact, hence closed since `ℝ` is Hausdorff.
See more: Schwede, Global homotopy theory, Definition A.1.
Catalogue: ht-def-weak-hausdorff-space. -/
theorem weakHausdorffSpace_real : WeakHausdorffSpace.{0} ℝ :=
  CGWHTop.Sanity.weakHausdorffSpace_of_t2 ℝ

end HT.Witnesses.Topology.Category.CompactlyGenerated.Pointed

