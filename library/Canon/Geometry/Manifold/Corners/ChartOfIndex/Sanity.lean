import Canon.Geometry.Manifold.Corners.ChartOfIndex

namespace ChartOfIndexSanity

open OpenPartialHomeomorph

/-- The point `(0, 0, 1)` of `ℝ^3_+`, two of whose three coordinates are zero.

See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
noncomputable def edgePt : EuclideanQuadrant 3 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    intro i
    fin_cases i <;> simp⟩

/-- The identity chart of `ℝ^3_+` is a chart at `(0, 0, 1)` of index `2`: two coordinates vanish.
A reading that counts the nonzero coordinates (value `1`) fails here.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem isChartAtOfIndex_refl_edgePt :
    (OpenPartialHomeomorph.refl (EuclideanQuadrant 3)).IsChartAtOfIndex edgePt 2 := by
  refine ⟨Set.mem_univ _, ?_⟩
  change (Finset.univ.filter fun i : Fin 3 => (![0, 0, 1] : Fin 3 → ℝ) i = 0).card = 2
  rw [show (Finset.univ.filter fun i : Fin 3 => (![0, 0, 1] : Fin 3 → ℝ) i = 0) = {0, 1} by
    ext i
    fin_cases i <;> simp]
  decide

/-- The index of a chart at a point is determined: if `φ` is a chart at `x` of index `p` and of
index `q`, then `p = q`.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem index_unique {X : Type*} [TopologicalSpace X] {m : ℕ}
    {φ : OpenPartialHomeomorph X (EuclideanQuadrant m)} {x : X} {p q : ℕ}
    (hp : φ.IsChartAtOfIndex x p) (hq : φ.IsChartAtOfIndex x q) : p = q :=
  hp.2.symm.trans hq.2

/-- The identity chart of `ℝ^3_+` is not a chart at `(0, 0, 1)` of index `1` (the count of
nonzero coordinates) nor of index `3`.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem not_isChartAtOfIndex_refl_edgePt :
    ¬ (OpenPartialHomeomorph.refl (EuclideanQuadrant 3)).IsChartAtOfIndex edgePt 1 ∧
      ¬ (OpenPartialHomeomorph.refl (EuclideanQuadrant 3)).IsChartAtOfIndex edgePt 3 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd (index_unique isChartAtOfIndex_refl_edgePt h) (by norm_num)
  · exact absurd (index_unique isChartAtOfIndex_refl_edgePt h) (by norm_num)

/-- The open part `{y | 0 < y₂}` of `ℝ^3_+`: the identity chart restricted to the points whose
last coordinate is positive; its source misses the origin.

See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
noncomputable def posChart : OpenPartialHomeomorph (EuclideanQuadrant 3) (EuclideanQuadrant 3) :=
  (OpenPartialHomeomorph.refl _).restrOpen {y | 0 < y.1 2}
    (isOpen_lt continuous_const (by fun_prop))

/-- The chart `posChart` counts three zero coordinates at the origin, yet it is a chart at the
origin of no index: the origin is not in its source. A reading that drops the clause
⸢`U` contains `x`⸣ fails here.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem posChart_origin :
    posChart.cornerIndex 0 = 3 ∧ ∀ p : ℕ, ¬ posChart.IsChartAtOfIndex 0 p := by
  refine ⟨?_, fun p h => ?_⟩
  · change (Finset.univ.filter fun i : Fin 3 => (0 : EuclideanSpace ℝ (Fin 3)) i = 0).card = 3
    simp
  · have h1 := h.1
    simp only [posChart, OpenPartialHomeomorph.restrOpen_source,
      OpenPartialHomeomorph.refl_source, Set.univ_inter, Set.mem_ofPred_eq] at h1
    exact lt_irrefl (0 : ℝ) h1

/-- The index of a chart at a point is at most the dimension `m`.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem index_le {X : Type*} [TopologicalSpace X] {m : ℕ}
    {φ : OpenPartialHomeomorph X (EuclideanQuadrant m)} {x : X} {p : ℕ}
    (h : φ.IsChartAtOfIndex x p) : p ≤ m := by
  rw [← h.2, OpenPartialHomeomorph.cornerIndex]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Every chart `φ` is, at each point `x` of its source, a chart at `x` of some index.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem exists_index {X : Type*} [TopologicalSpace X] {m : ℕ}
    (φ : OpenPartialHomeomorph X (EuclideanQuadrant m)) {x : X} (hx : x ∈ φ.source) :
    ∃ p, φ.IsChartAtOfIndex x p :=
  ⟨_, hx, rfl⟩

/-- A chart at `x` has index `0` exactly when `x` is in its source and every coordinate of `φ x`
is positive: `φ x` lies in the interior of `ℝ^m_+`.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem isChartAtOfIndex_zero_iff {X : Type*} [TopologicalSpace X] {m : ℕ}
    (φ : OpenPartialHomeomorph X (EuclideanQuadrant m)) (x : X) :
    φ.IsChartAtOfIndex x 0 ↔ x ∈ φ.source ∧ ∀ i, 0 < (φ x).1 i := by
  refine and_congr_right fun _ => ?_
  rw [OpenPartialHomeomorph.cornerIndex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_univ, true_implies]
  exact ⟨fun h => lt_of_le_of_ne ((φ x).2 i) (Ne.symm h), fun h => h.ne'⟩

/-- A chart at `x` has index `m` exactly when `x` is in its source and `φ x` is the corner `0`.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, §3.1.1, unnumbered, pdf p. 204.
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem isChartAtOfIndex_dim_iff {X : Type*} [TopologicalSpace X] {m : ℕ}
    (φ : OpenPartialHomeomorph X (EuclideanQuadrant m)) (x : X) :
    φ.IsChartAtOfIndex x m ↔ x ∈ φ.source ∧ φ x = 0 := by
  refine and_congr_right fun _ => ?_
  rw [OpenPartialHomeomorph.cornerIndex]
  constructor
  · intro h
    have hall : Finset.univ.filter (fun i : Fin m => (φ x).1 i = 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h)
    apply EuclideanQuadrant.ext
    ext i
    have hi : i ∈ Finset.univ.filter (fun i : Fin m => (φ x).1 i = 0) := by
      rw [hall]; exact Finset.mem_univ i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  · intro h
    rw [h]
    change (Finset.univ.filter fun i : Fin m => (0 : EuclideanSpace ℝ (Fin m)) i = 0).card = m
    simp

end ChartOfIndexSanity
