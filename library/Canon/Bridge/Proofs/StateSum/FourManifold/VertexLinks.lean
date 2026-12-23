import Canon.Bridge.Proofs.StateSum.FourManifold.RadialPL
import Canon.Lemmas.Triangulation.Linearisation

/-!
# Triangulations of class `C¹` of closed manifolds are combinatorial manifolds

At each vertex of a triangulation of class `C¹` of a manifold without boundary the differentials
form a complete fan, so the link of the vertex is a combinatorial sphere.

## Main results

* `TriangulationB.IsOfClass.isCombinatorialSphere_vertexLink`
* `TriangulationB.IsOfClass.isCombinatorialFourManifold`
-/

open scoped Manifold

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] {T : TriangulationB M}

/-- The vertex links of a `C¹` triangulation of an `(n + 1)`-manifold without boundary are
combinatorial `n`-spheres. -/
theorem IsOfClass.isCombinatorialSphere_vertexLink {n : ℕ} (hT : T.IsOfClass I 1)
    (hdim : Module.finrank ℝ E = n + 1) (v : Fin T.numVertices)
    [Fintype (Canon.SimplicialComplex.linkVertices T.complex {v})] :
    Canon.SimplicialComplex.IsCombinatorialSphere n
      (Canon.SimplicialComplex.vertexLink T.complex v) := by
  obtain ⟨a, hinj, hsurj⟩ := hT.exists_vertexFan
    (fun _ => BoundarylessManifold.isInteriorPoint) v
  exact Canon.SimplicialComplex.isCombinatorialSphere_vertexLink_of_fan T.complex v hdim a
    hinj hsurj

/-- A `C¹` triangulation of a 4-manifold without boundary is a combinatorial 4-manifold. -/
theorem IsOfClass.isCombinatorialFourManifold (hT : T.IsOfClass I 1)
    (hdim : Module.finrank ℝ E = 4) :
    Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex := by
  classical
  exact fun v => hT.isCombinatorialSphere_vertexLink hdim v

end TriangulationB
