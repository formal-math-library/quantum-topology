/-
The subdivisions of a polyhedron are its triangulations by its own points.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Subdivisions are triangulations

A subdivision of a finite simplicial complex `M` is a finite complex with the same polyhedron. The
abstract complex of its sets of vertices is a triangulation of `M`, and so is every complex that
triangulates the subdivision.

## Main results

* `Checks.SubdivisionTriangulation.nonempty_plTriangulation`
* `Checks.SubdivisionTriangulation.nonempty_plTriangulation_iff`
-/

open Set Geometry SimplicialComplex

namespace Checks.SubdivisionTriangulation

variable {V E : Type*} [DecidableEq V] [AddCommGroup E] [Module ℝ E] {M T : SimplicialComplex ℝ E}

open Classical in
/-- **A subdivision is a triangulation.** If the finite complexes `T` and `M` have the same
polyhedron, the abstract complex of the sets of vertices of `T` triangulates `M`. -/
theorem nonempty_plTriangulation (hT : T.faces.Finite) (hM : M.faces.Finite)
    (h : T.space = M.space) : Nonempty (T.toPreAbstractSimplicialComplex.PLTriangulation M) :=
  ⟨⟨hT, PLEquiv.ofLinearBijOn (by rw [faces_onFinsupp]; exact hT.image _) hM (weightedSum E)
    (BijOn.mk (fun x hx => h ▸ image_weightedSum_space T ▸ mem_image_of_mem _ hx)
      (injOn_weightedSum T) (h ▸ (image_weightedSum_space T).ge))⟩⟩

/-- A complex triangulates a polyhedron exactly when it triangulates its subdivisions. -/
theorem nonempty_plTriangulation_iff (hT : T.faces.Finite) (hM : M.faces.Finite)
    (h : T.space = M.space) (K : PreAbstractSimplicialComplex V) :
    Nonempty (K.PLTriangulation T) ↔ Nonempty (K.PLTriangulation M) := by
  have key : ∀ {T M : SimplicialComplex ℝ E}, T.faces.Finite → M.faces.Finite →
      T.space = M.space → Nonempty (K.PLTriangulation T) → Nonempty (K.PLTriangulation M) :=
    fun hT hM h ⟨φ⟩ => ⟨⟨φ.finite_faces, φ.toPLEquiv.trans
      (PLEquiv.ofLinearBijOn hT hM LinearMap.id (h ▸ bijOn_id _))⟩⟩
  exact ⟨key hT hM h, key hM hT h.symm⟩

end Checks.SubdivisionTriangulation
