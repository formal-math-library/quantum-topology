import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# The map of dg algebras of an edge

An edge of the infinity-category of semifree algebras is the edge of exactly one map of dg algebras.

## Main results

* `DerivedGeometry.existsUnique_algebraMap`
-/

universe u

open CategoryTheory Opposite Simplicial SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Every edge is the edge of exactly one map of dg algebras. -/
theorem existsUnique_algebraMap {v v' : (DGAlgebra k) _⦋0⦌} (e : Edge v v') :
    ∃! φ : (algebraOf v).1 ⟶ (algebraOf v').1, (algebraEdge φ).edge = e.edge := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := algebraOf v) (S := algebraOf v')
    (e.ofEq (CoherentNerve.eq_vertexOf_obj v) (CoherentNerve.eq_vertexOf_obj v'))
  have h : ∀ x, x = (algebraEdge φ).edge →
      HEq (simplexMap (m := op ⦋1⦌) x (Fin.zero_le (1 : Fin 2))) φ := by
    rintro _ rfl
    exact heq_of_eq (simplexMap_algebraEdge φ)
  exact ⟨φ, hφ, fun ψ hψ => eq_of_heq
    ((heq_of_eq (simplexMap_algebraEdge ψ).symm).trans (h _ (hψ.trans hφ.symm)))⟩

end DerivedGeometry
