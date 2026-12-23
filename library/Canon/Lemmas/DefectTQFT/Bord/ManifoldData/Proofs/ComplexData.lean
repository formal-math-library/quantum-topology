/-
The defect data that triangulate given adjacency maps.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.Comparison

/-!
# The defect data of given adjacency maps

Up to dimension four, adjacency maps whose spheres are manifolds with smooth strata are triangulated
by exactly one system of defect data with the same labels, whose spheres are complexes.

## Main definitions

* `DefectTQFT.complexData hn F`: these data.

## Main results

* `DefectTQFT.isTriangulationOf_complexData`: they triangulate `F`.
-/

noncomputable section

universe u

namespace DefectTQFT

variable {n : ℕ} (hn : n ≤ 4) {L : Fin (n + 1) → Type u} (F : (adjacencyLevel.{u} n).Maps L)

/-- The defect data with the labels `L` whose spheres are complexes that triangulate the spheres of
the adjacency maps `F`, in dimensions up to four.  There is only one system of such data
(`DefectTQFT.adjacency_unique`). -/
abbrev complexData : DefectData.{u} n where
  Label := L
  adjacency := (exists_adjacency (spheresAgreeBelow hn) F).choose
  adjacency_neg := (exists_adjacency (spheresAgreeBelow hn) F).choose_spec.choose
  exists_isDefectSphere :=
    (exists_adjacency (spheresAgreeBelow hn) F).choose_spec.choose_spec.choose

/-- The data of complexes triangulate the adjacency maps. -/
theorem isTriangulationOf_complexData : (complexData hn F).IsTriangulationOf F :=
  (exists_adjacency (spheresAgreeBelow hn) F).choose_spec.choose_spec.choose_spec

end DefectTQFT

end
