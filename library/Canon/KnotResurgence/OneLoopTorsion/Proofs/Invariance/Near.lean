import Canon.Lemmas.Triangulation.Realization
import Canon.Torsion.Adjoint

/-!
# The nearest vertex of a point of a triangulated space

Each point gets a vertex at which its barycentric coordinate is largest.  Among points that are
close together the chosen vertices lie in the support of every one of the points, so they span a
simplex and the straight lines to them stay inside simplices.

## Main definitions

* `SpineCalculus.Singular.coords`, `SpineCalculus.Singular.near`, `SpineCalculus.Singular.nearSets`

## Main results

* `SpineCalculus.Singular.interior_nearSets`: the sets of close points cover the space.
* `SpineCalculus.Singular.coords_mem_closedFace_of_mem_carrier`
-/

noncomputable section

namespace SpineCalculus.Singular

open AbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The barycentric coordinates of a point. -/
def coords : C(X, Fin T.numVertices → ℝ) where
  toFun x := (T.toHomeomorph.symm x : Fin T.numVertices → ℝ)
  continuous_toFun := continuous_subtype_val.comp T.toHomeomorph.symm.continuous

/-- The coordinates of the point with given coordinates. -/
theorem coords_toHomeomorph (y : T.complex.stdRealization) :
    coords T (T.toHomeomorph y) = (y : Fin T.numVertices → ℝ) := by
  show ((T.toHomeomorph.symm (T.toHomeomorph y) : T.complex.stdRealization) :
    Fin T.numVertices → ℝ) = _
  rw [Homeomorph.symm_apply_apply]

/-- A point is determined by its coordinates. -/
theorem coords_injective : Function.Injective (coords T) := fun _ _ h =>
  T.toHomeomorph.symm.injective (Subtype.ext h)

/-- The coordinates of a vertex. -/
theorem coords_vertex (i : Fin T.numVertices) : coords T (T.vertex i) = Pi.single i 1 := by
  rw [TriangulationB.vertex, coords_toHomeomorph, AbstractSimplicialComplex.coe_vertex]

/-- The coordinates lie in a closed face of the complex. -/
theorem exists_coords_mem_closedFace (x : X) :
    ∃ s ∈ T.faces, coords T x ∈ closedFace s := by
  obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  exact ⟨s, hs, h⟩

/-- The coordinates are those of a point of the standard simplex. -/
theorem coords_mem_stdSimplex (x : X) : coords T x ∈ stdSimplex ℝ (Fin T.numVertices) :=
  realization_subset_stdSimplex T.complex (T.toHomeomorph.symm x).2

/-- A point is in a closed simplex exactly when its coordinates are in the closed face. -/
theorem mem_carrier_iff {x : X} {s : Finset (Fin T.numVertices)} :
    x ∈ T.carrier s ↔ coords T x ∈ closedFace s := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [coords_toHomeomorph]
  · exact fun h => ⟨T.toHomeomorph.symm x, h, T.toHomeomorph.apply_symm_apply x⟩

/-- Some coordinate is at least the average. -/
theorem exists_vertex_le_coords (x : X) :
    ∃ i, ∀ j, coords T x j ≤ coords T x i := by
  have : Nonempty (Fin T.numVertices) := by
    obtain ⟨s, hs, -⟩ := exists_coords_mem_closedFace T x
    exact ⟨(T.nonempty_of_mem s hs).choose⟩
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (coords T x) Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

open Classical in
/-- The vertices at which the coordinate of the point is largest. -/
def maxVertices (x : X) : Finset (Fin T.numVertices) :=
  Finset.univ.filter fun i => ∀ j, coords T x j ≤ coords T x i

/-- Some coordinate is largest. -/
theorem maxVertices_nonempty (x : X) : (maxVertices T x).Nonempty :=
  let ⟨i, hi⟩ := exists_vertex_le_coords T x
  ⟨i, by simp [maxVertices, hi]⟩

/-- The least vertex at which the coordinate of the point is largest. -/
def near (x : X) : Fin T.numVertices :=
  (maxVertices T x).min' (maxVertices_nonempty T x)

/-- The coordinate at the nearest vertex is the largest. -/
theorem coords_le_near (x : X) (j : Fin T.numVertices) :
    coords T x j ≤ coords T x (near T x) := by
  have h := Finset.min'_mem _ (maxVertices_nonempty T x)
  simp only [maxVertices, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h j

/-- The nearest vertex is the least of the vertices with largest coordinate. -/
theorem near_le {x : X} {i : Fin T.numVertices} (h : ∀ j, coords T x j ≤ coords T x i) :
    near T x ≤ i :=
  Finset.min'_le _ _ (by simp [maxVertices, h])

/-- The coordinate at the nearest vertex is at least the average. -/
theorem one_le_mul_near (x : X) : 1 ≤ T.numVertices * coords T x (near T x) := by
  have h := coords_mem_stdSimplex T x
  calc (1 : ℝ) = ∑ j, coords T x j := h.2.symm
    _ ≤ ∑ _j : Fin T.numVertices, coords T x (near T x) :=
      Finset.sum_le_sum fun j _ => coords_le_near T x j
    _ = _ := by simp

/-- The nearest vertex of a point with coordinates at a single vertex is that vertex. -/
theorem near_eq_of_coords_eq_single {x : X} {i : Fin T.numVertices}
    (h : coords T x = Pi.single i 1) : near T x = i := by
  by_contra hne
  have := coords_le_near T x i
  rw [h, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  linarith

/-- The sets in which the nearest vertex of each point has a positive coordinate at every
point. -/
def nearSets : Set (Set X) :=
  {U | ∀ x ∈ U, ∀ y ∈ U, coords T y (near T x) ≠ 0}

/-- The sets of close points cover the space by their interiors. -/
theorem interior_nearSets : ⋃ U ∈ nearSets T, interior U = Set.univ := by
  refine Set.eq_univ_of_forall fun x₀ => ?_
  obtain ⟨s, hs, -⟩ := exists_coords_mem_closedFace T x₀
  have hn : (0 : ℝ) < T.numVertices := by exact_mod_cast Fin.pos (T.nonempty_of_mem s hs).choose
  set ε : ℝ := 1 / (2 * T.numVertices) with hε
  have hε0 : 0 < ε := by positivity
  let U : Set X := coords T ⁻¹' Metric.ball (coords T x₀) ε
  refine Set.mem_iUnion₂.2 ⟨U, fun x hx y hy hzero => ?_, ?_⟩
  · have h1 := one_le_mul_near T x
    have h2 : |coords T x (near T x) - coords T x₀ (near T x)| < ε :=
      lt_of_le_of_lt (dist_le_pi_dist (coords T x) (coords T x₀) (near T x)) hx
    have h3 : |coords T y (near T x) - coords T x₀ (near T x)| < ε :=
      lt_of_le_of_lt (dist_le_pi_dist (coords T y) (coords T x₀) (near T x)) hy
    rw [hzero, zero_sub, abs_neg] at h3
    have h4 : (T.numVertices : ℝ) * (2 * ε) = 1 := by
      rw [hε]
      field_simp
    nlinarith [abs_lt.1 h2, abs_lt.1 h3]
  · exact mem_interior.2
      ⟨U, subset_rfl, Metric.isOpen_ball.preimage (coords T).continuous, Metric.mem_ball_self hε0⟩

/-- In a set of close points the nearest vertex of one is in every closed face at another. -/
theorem near_mem_of_nearSets {U : Set X} (hU : U ∈ nearSets T) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    {s : Finset (Fin T.numVertices)} (hs : coords T y ∈ closedFace s) : near T x ∈ s :=
  mem_of_mem_closedFace_of_ne_zero hs (hU x hx y hy)

/-- The least closed face at a point lies in every simplex that contains it. -/
theorem coords_mem_closedFace_of_mem_carrier {A : Set X}
    (hA : ∀ x ∈ A, ∃ s ∈ T.faces, T.carrier s ⊆ A ∧ x ∈ T.carrier s) {x : X} (hx : x ∈ A) :
    ∃ s ∈ T.faces, T.carrier s ⊆ A ∧ coords T x ∈ closedFace s :=
  let ⟨s, hs, hsA, hxs⟩ := hA x hx
  ⟨s, hs, hsA, (mem_carrier_iff T).1 hxs⟩

end SpineCalculus.Singular
