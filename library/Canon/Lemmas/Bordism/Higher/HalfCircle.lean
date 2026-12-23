import Canon.Lemmas.Bordism.Higher.CircleBordism

/-!
# The framed circle and the hyperplane of `ℝ^∞`

The framed circle of `Canon.Lemmas.Bordism.Higher.CircleBordism`, the circle of radius `1/8`
about `(0, 1/2)` in the plane with coordinates `(v, t)`, meets the hyperplane `v = 0` of `ℝ^∞`
in the two points at the heights `3/8` and `5/8`, and there its tangent line is the line of
the direction `v`.  This file describes its graph near the hyperplane: the facts that the tests
of the bordisms with coloured boundary use for the half of the circle in `v ≥ 0`, an arc with
two end points on the hyperplane.

## Main results

* `HigherBord.extendZero_one_zero`: the first coordinate in `ℝ^∞` of a vector of `ℝ^1`.
* `HigherBord.StrSimplex.mem_graphInf_circle`: the triples of the graph of the framed circle.
* `HigherBord.StrSimplex.exists_mem_graphInf_circle_ne`: over a point of the circle on the
  hyperplane the graph has a tangent vector that leaves the hyperplane.
* `HigherBord.StrSimplex.not_mem_interval_circle`: the circle does not meet its intervals.
* `HigherBord.StrSimplex.height_of_mem_graphInf_circle_wall`: at the two points of the
  heights `3/8` and `5/8` the circle is on the hyperplane.
-/

open Bundle

namespace HigherBord

/-- The first coordinate in `ℝ^∞` of a vector of `ℝ^1` extended by zero is its coordinate. -/
theorem extendZero_one_zero (v : Fin 1 → ℝ) : extendZero 1 v 0 = v 0 := by
  simp [extendZero]

/-- The triples of the graph of the framed circle: a point `x` of the circle, a vector `u`
orthogonal to the radius through `x`, and the value of the framing form on `u`. -/
theorem StrSimplex.mem_graphInf_circle
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0) :
    z ∈ StrSimplex.circle.graphInf ↔
      ∃ (x : Total 1 1 0) (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)), x ∈ circleSet ∧
        x.1 0 * u.1 0 + (x.2.1 0 - 1 / 2) * u.2 0 = 0 ∧
          z = ((x.toInf, (extendZero 1 u.1, u.2)), ⟨PUnit.unit, circleFraming x u⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.1.2, q.2.1, (mem_verticalSpace_circleSet q.2.1 q.1.2).1 q.2.2, rfl⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨⟨(x, u), hx, (mem_verticalSpace_circleSet hx u).2 hu⟩, rfl⟩

/-- Over a point of the framed circle on the hyperplane `v = 0` of `ℝ^∞`, the graph has a
triple whose tangent vector has a first coordinate different from `0`, and no box component:
the circle crosses the hyperplane transversally. -/
theorem StrSimplex.exists_mem_graphInf_circle_ne
    {z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0} (hz : z ∈ StrSimplex.circle.graphInf) (h0 : z.1.1.1 0 = 0) :
    ∃ z' ∈ StrSimplex.circle.graphInf, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 = 1 ∧ z'.1.2.2 = 0 := by
  obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_circle z).1 hz
  have hx0 : x.1 0 = 0 := (extendZero_one_zero x.1).symm.trans h0
  refine ⟨((x.toInf, (extendZero 1 (fun _ => 1), (0 : Fin 1 → ℝ))),
    ⟨PUnit.unit, circleFraming x (fun _ => 1, 0)⟩), ?_, rfl,
    extendZero_one_zero (fun _ => (1 : ℝ)), rfl⟩
  refine (StrSimplex.mem_graphInf_circle _).2 ⟨x, (fun _ => 1, 0), hx, ?_, rfl⟩
  show x.1 0 * 1 + (x.2.1 0 - 1 / 2) * 0 = 0
  rw [hx0]
  ring

/-- The height of a point of the graph of the framed circle lies between `3/8` and `5/8`. -/
theorem StrSimplex.height_of_mem_graphInf_circle
    {z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0} (hz : z ∈ StrSimplex.circle.graphInf) :
    3 / 8 ≤ z.1.1.2.1 0 ∧ z.1.1.2.1 0 ≤ 5 / 8 := by
  obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_circle z).1 hz
  exact circleSet_height hx

/-- The framed circle does not meet its intervals `[0, 1/4]` and `[3/4, 1]`. -/
theorem StrSimplex.not_mem_interval_circle
    {z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0} (hz : z ∈ StrSimplex.circle.graphInf) (j : Fin 2)
    (h1 : cupIntervals.a j z.1.1.2.2 ≤ z.1.1.2.1 0)
    (h2 : z.1.1.2.1 0 ≤ cupIntervals.b j z.1.1.2.2) : False := by
  obtain ⟨h3, h4⟩ := StrSimplex.height_of_mem_graphInf_circle hz
  rw [cupIntervals_a] at h1
  rw [cupIntervals_b] at h2
  fin_cases j
  · have h2' : z.1.1.2.1 0 ≤ 1 / 4 := h2
    linarith
  · have h1' : (3 : ℝ) / 4 ≤ z.1.1.2.1 0 := h1
    linarith

/-- The points of the framed circle on the hyperplane `v = 0` of `ℝ^∞` are the two points at
the heights `3/8` and `5/8`. -/
theorem StrSimplex.height_of_mem_graphInf_circle_wall
    {z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0} (hz : z ∈ StrSimplex.circle.graphInf) (h0 : z.1.1.1 0 = 0) :
    z.1.1.2.1 0 = 3 / 8 ∨ z.1.1.2.1 0 = 5 / 8 := by
  obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_circle z).1 hz
  have hx0 : x.1 0 = 0 := (extendZero_one_zero x.1).symm.trans h0
  have h : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
  rw [hx0] at h
  have h' : (x.2.1 0 - 3 / 8) * (x.2.1 0 - 5 / 8) = 0 := by nlinarith
  show x.2.1 0 = 3 / 8 ∨ x.2.1 0 = 5 / 8
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The point of the plane over the extended `0`-simplex with the coordinates `(v, t)`. -/
noncomputable def planePoint (v t : ℝ) : Total 1 1 0 := (fun _ => v, fun _ => t, ExtSimplex.vertex 0)

/-- The point `(v, t)` of the plane lies on the circle exactly when
`v^2 + (t - 1/2)^2 = 1/64`. -/
theorem planePoint_mem_circleSet (v t : ℝ) :
    planePoint v t ∈ circleSet ↔ v ^ 2 + (t - 1 / 2) ^ 2 = 1 / 64 :=
  Iff.rfl

/-- Every point of the plane over the extended `0`-simplex is a point `(v, t)`. -/
theorem eq_planePoint (x : Total 1 1 0) : x = planePoint (x.1 0) (x.2.1 0) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
  · rw [Fin.fin_one_eq_zero i]
    rfl
  · rw [Fin.fin_one_eq_zero i]
    rfl

/-- The graph of the framed circle over the point `(v, t)` of the circle contains the zero
vector. -/
theorem StrSimplex.zero_mem_graphInf_circle {v t : ℝ} (h : v ^ 2 + (t - 1 / 2) ^ 2 = 1 / 64) :
    (((planePoint v t).toInf, (extendZero 1 (0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ))),
        (⟨PUnit.unit, circleFraming (planePoint v t) (0, 0)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈
      StrSimplex.circle.graphInf := by
  refine (StrSimplex.mem_graphInf_circle _).2 ⟨planePoint v t, (0, 0), h, ?_, rfl⟩
  show (planePoint v t).1 0 * (0 : ℝ) + ((planePoint v t).2.1 0 - 1 / 2) * (0 : ℝ) = 0
  ring

end HigherBord
