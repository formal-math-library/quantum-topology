/-
Only simplices of the dimension of the manifold have positive orderings.
-/
import Canon.Triangulation.PositiveOrdering

/-!
# Positive orderings are of top dimension

An ordering of a simplex of a triangulated oriented manifold is positive when the affine
coordinates of the open simplex are an orientation-preserving parametrisation.  The differential
of such a map is bijective, so the simplex has the dimension of the manifold.

## Main results

* `Checks.openSimplex_nonempty`: the open simplex has a point.
* `Checks.finrank_eq_of_isPositiveOrderingOver`, `Checks.finrank_eq_of_isPositiveOrdering`: a
  simplex with a positive ordering has the dimension of the manifold.
-/

open Module TriangulationB

namespace Checks

/-- The centre of gravity of the open simplex. -/
theorem openSimplex_nonempty (d : ℕ) : Nonempty (openSimplex d) := by
  refine ⟨⟨WithLp.toLp 2 fun _ => ((d : ℝ) + 1)⁻¹, fun _ => by positivity, ?_⟩⟩
  have h : (0 : ℝ) < d + 1 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_lt_iff₀ h]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {d : ℕ}

/-- A simplex with a positive ordering over a map has the dimension of the manifold. -/
theorem finrank_eq_of_isPositiveOrderingOver {X : Type*} [TopologicalSpace X] {π : M → X}
    {T : TriangulationB X} {s : Fin (d + 1) → Fin T.numVertices}
    (h : T.IsPositiveOrderingOver o π s) : finrank ℝ E = d := by
  obtain ⟨-, -, F, -, hF⟩ := h
  obtain ⟨t⟩ := openSimplex_nonempty d
  obtain ⟨A, -, -⟩ := hF t
  exact A.finrank_eq.symm.trans finrank_euclideanSpace_fin

/-- A simplex of a triangulated manifold with a positive ordering has the dimension of the
manifold. -/
theorem finrank_eq_of_isPositiveOrdering {T : TriangulationB M}
    {s : Fin (d + 1) → Fin T.numVertices} (h : T.IsPositiveOrdering o s) : finrank ℝ E = d :=
  finrank_eq_of_isPositiveOrderingOver h

end Checks
