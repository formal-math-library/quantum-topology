import Canon.Geometry.Manifold.Topological
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TopManifold.Closed
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.NhdsChart
import Canon.Lemmas.TopManifold.NonManifolds
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Basic

namespace Topology

open Set

/-- For `n + 1` coordinates the upper half-space is cut out by the last one: `x` lies in
`H^(n+1)` exactly when `x_(n+1) ≥ 0`. -/
theorem mem_upperHalfSpace_succ (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ upperHalfSpace (n + 1) ↔ 0 ≤ x (Fin.last n) := by
  constructor
  · intro h
    exact h (Fin.last n) rfl
  · intro h i hi
    rw [show i = Fin.last n from Fin.ext (by simp at hi ⊢; omega)]
    exact h

/-- The upper half-line `H^1` is the set of points of the line with `x_1 ≥ 0`, and the upper
half-plane `H^2` is the set of points of the plane with `x_2 ≥ 0`. -/
theorem upperHalfSpace_one_two :
    upperHalfSpace 1 = {x | 0 ≤ x 0} ∧ upperHalfSpace 2 = {x | 0 ≤ x 1} :=
  ⟨Set.ext fun x => mem_upperHalfSpace_succ 0 x, Set.ext fun x => mem_upperHalfSpace_succ 1 x⟩

/-- The origin and the last unit vector lie in the upper half-space; the negative of the last
unit vector does not. -/
theorem single_last_mem_upperHalfSpace (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ upperHalfSpace (n + 1) ∧
      EuclideanSpace.single (Fin.last n) (1 : ℝ) ∈ upperHalfSpace (n + 1) ∧
      EuclideanSpace.single (Fin.last n) (-1 : ℝ) ∉ upperHalfSpace (n + 1) := by
  simp [mem_upperHalfSpace_succ]

/-- Only the last coordinate is constrained: the point `(-1, 0)` of the plane lies in the upper
half-plane, while `(0, -1)` does not. -/
theorem single_zero_mem_upperHalfSpace_two :
    EuclideanSpace.single (0 : Fin 2) (-1 : ℝ) ∈ upperHalfSpace 2 ∧
      EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) ∉ upperHalfSpace 2 := by
  simp [mem_upperHalfSpace_succ]

/-- The upper half-space is a closed subset of `ℝ^n`. -/
theorem isClosed_upperHalfSpace (n : ℕ) : IsClosed (upperHalfSpace n) := by
  have h : upperHalfSpace n = ⋂ i : Fin n, {x | (i : ℕ) + 1 = n → 0 ≤ x i} := by
    ext x; simp [upperHalfSpace]
  rw [h]
  refine isClosed_iInter fun i => ?_
  by_cases hi : (i : ℕ) + 1 = n
  · simpa [hi] using isClosed_le continuous_const (EuclideanSpace.proj i).continuous
  · simp [hi]

/-- The upper half-space is convex, and it is a cone: it is stable under sums and under
multiplication by nonnegative scalars. -/
theorem convex_upperHalfSpace (n : ℕ) :
    Convex ℝ (upperHalfSpace n) ∧
      (∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n, x + y ∈ upperHalfSpace n) ∧
      ∀ c : ℝ, 0 ≤ c → ∀ x ∈ upperHalfSpace n, c • x ∈ upperHalfSpace n := by
  refine ⟨fun x hx y hy a b ha hb _ i hi => ?_, fun x hx y hy i hi => ?_,
    fun c hc x hx i hi => ?_⟩
  · simpa using add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))
  · simpa using add_nonneg (hx i hi) (hy i hi)
  · simpa using mul_nonneg hc (hx i hi)

/-- The interior of the upper half-space is the open half-space `x_(n+1) > 0`, and its
frontier is the hyperplane `x_(n+1) = 0`. -/
theorem interior_frontier_upperHalfSpace (n : ℕ) :
    interior (upperHalfSpace (n + 1)) = {x | 0 < x (Fin.last n)} ∧
      frontier (upperHalfSpace (n + 1)) = {x | x (Fin.last n) = 0} := by
  have hs : upperHalfSpace (n + 1) = EuclideanSpace.proj (Fin.last n) ⁻¹' Ici (0 : ℝ) :=
    Set.ext fun x => mem_upperHalfSpace_succ n x
  have ho : IsOpenMap (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)) :=
    ContinuousLinearMap.isOpenMap _ fun y => ⟨EuclideanSpace.single (Fin.last n) y, by simp⟩
  have hc : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)) :=
    (EuclideanSpace.proj (Fin.last n)).continuous
  rw [hs, ← ho.preimage_interior_eq_interior_preimage hc,
    ← ho.preimage_frontier_eq_frontier_preimage hc, interior_Ici, frontier_Ici]
  exact ⟨rfl, Set.ext fun x => by simp⟩

/-- For `n ≥ 1` the upper half-space is a proper subset of `ℝ^n`, and together with its
reflection `x_n ≤ 0` it covers `ℝ^n`. -/
theorem upperHalfSpace_ne_univ (n : ℕ) :
    upperHalfSpace (n + 1) ≠ univ ∧
      ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        x ∈ upperHalfSpace (n + 1) ∨ -x ∈ upperHalfSpace (n + 1) := by
  refine ⟨fun h => (single_last_mem_upperHalfSpace n).2.2 (h ▸ mem_univ _), fun x => ?_⟩
  simp only [mem_upperHalfSpace_succ, PiLp.neg_apply, Left.nonneg_neg_iff]
  exact le_total 0 (x (Fin.last n))

/-- In dimension `0`, where there is no last coordinate, the upper half-space is the whole
one-point space. -/
theorem upperHalfSpace_zero : upperHalfSpace 0 = univ :=
  eq_univ_of_forall fun _ i => i.elim0

/-! ### Second countable manifolds with boundary

Tests for `Topology.IsSecondCountableManifoldWithBoundary`.

* The notion: the local condition is the existence of charts with values in the closed upper
  half-space; the manifolds of dimension `0` are the countable discrete spaces; in positive
  dimension the notion is `TopManifold.IsTopologicalManifold`, whose half-space is cut out by the
  first coordinate; the interior points of the source are the points off `TopManifold.boundary`,
  which is `Topology.manifoldBoundary`; in every dimension the notion is
  `Topology.IsManifoldWithBoundary`.
* Examples: `ℝⁿ`, the half-space `Hⁿ` with its boundary points, a point in dimension `0`, the
  unit interval, the closed ball, the manifolds without boundary (those of
  `Topology.IsTopologicalManifold`, the closed manifolds, the spheres), the product of a manifold
  with boundary and the unit interval.
* Non-examples: the line with two origins, an uncountable disjoint union of lines, spaces of
  another dimension, a line together with an isolated point.
* Properties: invariance under homeomorphisms, open subsets, uniqueness of the dimension.
-/

section SecondCountableManifoldWithBoundary

open scoped Topology

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-! #### The notion -/

/-- The local condition with charts: a space is a manifold with boundary of dimension `n` exactly
when it is Hausdorff and second countable and every point lies in the domain of an open partial
homeomorphism to the upper half-space `Hⁿ`, that is, has an open neighbourhood homeomorphic to an
open subset of `Hⁿ`. -/
theorem isSecondCountableManifoldWithBoundary_iff_exists_chart :
    IsSecondCountableManifoldWithBoundary n M ↔ T2Space M ∧ SecondCountableTopology M ∧
      ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (upperHalfSpace n), x ∈ Φ.source :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun x => TopManifold.exists_nhds_homeomorph_iff.1 (h3 x)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun x => TopManifold.exists_nhds_homeomorph_iff.2 (h3 x)⟩⟩

/-- Value. The manifolds with boundary of dimension `0` are the countable discrete spaces: the
half-space `H⁰` is the one-point space `ℝ⁰`. -/
theorem isSecondCountableManifoldWithBoundary_zero_iff :
    IsSecondCountableManifoldWithBoundary 0 M ↔ DiscreteTopology M ∧ Countable M := by
  constructor
  · rintro ⟨-, h2, h3⟩
    have hd : DiscreteTopology M := by
      refine discreteTopology_iff_isOpen_singleton.2 fun x => isOpen_iff_mem_nhds.2 fun y hy => ?_
      rw [mem_singleton_iff.1 hy]
      obtain ⟨U, hU, V, -, ⟨e⟩⟩ := h3 x
      have hsub : U ⊆ {x} := fun z hz => by
        have h1 : (e ⟨z, hz⟩ : upperHalfSpace 0) = e ⟨x, mem_of_mem_nhds hU⟩ :=
          Subtype.ext (Subsingleton.elim _ _)
        exact congrArg Subtype.val (e.injective (Subtype.ext h1))
      exact Filter.mem_of_superset hU hsub
    exact ⟨hd, TopologicalSpace.separableSpace_iff_countable.1 inferInstance⟩
  · rintro ⟨hd, hc⟩
    refine ⟨inferInstance, inferInstance, fun x => ⟨{x}, mem_nhds_discrete.2 rfl, univ,
      isOpen_univ, ⟨?_⟩⟩⟩
    have : Unique (univ : Set (upperHalfSpace 0)) :=
      { default := ⟨⟨0, fun i => i.elim0⟩, mem_univ _⟩
        uniq := fun _ => Subtype.ext (Subtype.ext (Subsingleton.elim _ _)) }
    exact Homeomorph.homeomorphOfUnique _ _

/-- Link. In dimension `n ≥ 1` the manifolds with boundary are the manifolds of
`TopManifold.IsTopologicalManifold`, which are defined with charts of two kinds: onto open
subsets of `ℝⁿ`, and onto open subsets of Mathlib's half-space, cut out by the first coordinate,
sending the point to the bounding hyperplane. -/
theorem isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold [NeZero n] :
    IsSecondCountableManifoldWithBoundary n M ↔ TopManifold.IsTopologicalManifold n M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [isSecondCountableManifoldWithBoundary_iff_exists_chart]
  exact ⟨fun ⟨h1, h2, h3⟩ =>
      ⟨h2, h1, fun x => (TopManifold.exists_closedUpperHalfSpace_chart_iff.1 (h3 x)).imp_right
        fun hΦ => ⟨inferInstance, hΦ⟩⟩,
    fun ⟨h2, h1, h3⟩ =>
      ⟨h1, h2, fun x => TopManifold.exists_closedUpperHalfSpace_chart_iff.2
        ((h3 x).imp_right fun ⟨_, hΦ⟩ => hΦ)⟩⟩

/-- The interior and the boundary points of the source. In a manifold with boundary of dimension
`n + 1`, the points with a neighbourhood homeomorphic to an open subset of the open half-space
`Hⁿ⁺¹ ∖ ∂Hⁿ⁺¹` are the points off `TopManifold.boundary`; so the boundary points of the source,
the points that are not interior, are the points of `TopManifold.boundary`. -/
theorem IsSecondCountableManifoldWithBoundary.exists_nhds_homeomorph_pos_iff
    (h : IsSecondCountableManifoldWithBoundary (n + 1) M) (x : M) :
    (∃ U ∈ 𝓝 x, ∃ V : Set (upperHalfSpace (n + 1)), IsOpen V ∧
        (∀ v ∈ V, 0 < (v : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ∧ Nonempty (U ≃ₜ V)) ↔
      x ∉ TopManifold.boundary (n + 1) M := by
  constructor
  · rintro ⟨U, hU, V, hV, hpos, ⟨e⟩⟩
    obtain ⟨Φ, hx, hsub, hΦ⟩ := TopManifold.exists_chart_of_nhds_homeomorph hU hV e
    have hxU : x ∈ U := hsub hx
    have h0 : 0 < (Φ x).1 (Fin.last n) := by
      rw [hΦ x hxU hx]
      exact hpos _ (e ⟨x, hxU⟩).2
    obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_upperHalfSpace_chart_iff.1 ⟨Φ, hx, fun i hi => by
      rwa [show i = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega)]⟩
    exact TopManifold.notMem_boundary_of_mem_source Ψ hΨ
  · intro hx
    have hm := isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 h
    obtain ⟨Ψ, hΨ⟩ := not_not.1 ((hm.mem_boundary_iff x).not.1 hx)
    obtain ⟨Φ, hΦx, hΦ⟩ := TopManifold.exists_upperHalfSpace_chart_of_chart Ψ hΨ
    exact ⟨Φ.source, Φ.open_source.mem_nhds hΦx, Φ.target, Φ.open_target,
      fun v hv => hΦ v hv (Fin.last n) rfl, ⟨Φ.toHomeomorphSourceTarget⟩⟩

/-- Link. In a manifold with boundary of dimension `n + 1` the set `Topology.manifoldBoundary`,
the points without an open neighbourhood homeomorphic to the whole of `ℝⁿ⁺¹`, is the boundary
`TopManifold.boundary`: it is the set of the boundary points of the source. -/
theorem IsSecondCountableManifoldWithBoundary.manifoldBoundary_eq_boundary
    (h : IsSecondCountableManifoldWithBoundary (n + 1) M) :
    manifoldBoundary (n + 1) M = TopManifold.boundary (n + 1) M := by
  have hm := isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 h
  ext x
  rw [hm.mem_boundary_iff x, ← TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff]
  rfl

/-- Link. The manifolds with boundary are those of `Topology.IsManifoldWithBoundary`, where
every point has an open neighbourhood homeomorphic to the whole of `ℝⁿ` or to the whole of `Hⁿ`: around an interior point
the preimage of a small ball is homeomorphic to `ℝⁿ`, and around a boundary point the preimage
of a small half-ball is homeomorphic to `Hⁿ`. -/
theorem isSecondCountableManifoldWithBoundary_iff_isManifoldWithBoundary :
    IsSecondCountableManifoldWithBoundary n M ↔ IsManifoldWithBoundary n M := by
  constructor
  · intro h
    refine ⟨h.t2Space, h.secondCountableTopology, fun x => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hd := (isSecondCountableManifoldWithBoundary_zero_iff.1 h).1
      have : Unique ({x} : Set M) := Set.uniqueSingleton x
      exact ⟨{x}, isOpen_discrete _, rfl, Or.inl ⟨Homeomorph.homeomorphOfUnique _ _⟩⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      obtain ⟨Φ, hx⟩ := (isSecondCountableManifoldWithBoundary_iff_exists_chart.1 h).2.2 x
      exact TopManifold.exists_isOpen_homeomorph_euclideanSpace_or_closedUpperHalfSpace Φ hx
  · intro h
    refine ⟨h.t2Space, h.secondCountableTopology, fun x => ?_⟩
    obtain ⟨U, hU, hxU, he | ⟨⟨e⟩⟩⟩ := h.exists_homeomorph x
    · obtain ⟨Φ, hΦ, -⟩ := TopManifold.exists_upperHalfSpace_chart_iff.2
        (TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff.1 ⟨U, hU, hxU, he⟩)
      exact TopManifold.exists_nhds_homeomorph_iff.2 ⟨Φ, hΦ⟩
    · exact ⟨U, hU.mem_nhds hxU, univ, isOpen_univ, ⟨e.trans (Homeomorph.Set.univ _).symm⟩⟩

/-! #### Examples -/

/-- Example. The space `ℝⁿ` is a manifold with boundary of dimension `n`, for every `n ≥ 0`. -/
theorem isSecondCountableManifoldWithBoundary_euclideanSpace (n : ℕ) :
    IsSecondCountableManifoldWithBoundary n (EuclideanSpace ℝ (Fin n)) :=
  isSecondCountableManifoldWithBoundary_iff_exists_chart.2 ⟨inferInstance, inferInstance,
    fun x => by
      obtain ⟨Φ, hx, -⟩ := TopManifold.exists_upperHalfSpace_chart_iff.2
        ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩
      exact ⟨Φ, hx⟩⟩

/-- Example. The half-space `Hⁿ` is a manifold with boundary of dimension `n`, for every
`n ≥ 0`. -/
theorem isSecondCountableManifoldWithBoundary_upperHalfSpace (n : ℕ) :
    IsSecondCountableManifoldWithBoundary n (upperHalfSpace n) :=
  ⟨inferInstance, inferInstance,
    fun _ => ⟨univ, Filter.univ_mem, univ, isOpen_univ, ⟨Homeomorph.refl _⟩⟩⟩

/-- Value. The boundary points of the manifold with boundary `Hⁿ⁺¹` are the points of the
hyperplane `∂Hⁿ⁺¹`, where the last coordinate vanishes; the other points are interior points:
they have a neighbourhood homeomorphic to an open subset of the open half-space. -/
theorem upperHalfSpace_exists_nhds_homeomorph_pos_iff (n : ℕ) (y : upperHalfSpace (n + 1)) :
    (∃ U ∈ 𝓝 y, ∃ V : Set (upperHalfSpace (n + 1)), IsOpen V ∧
        (∀ v ∈ V, 0 < (v : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ∧ Nonempty (U ≃ₜ V)) ↔
      0 < (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) := by
  rw [(isSecondCountableManifoldWithBoundary_upperHalfSpace (n + 1)).exists_nhds_homeomorph_pos_iff]
  let e : upperHalfSpace (n + 1) ≃ₜ EuclideanHalfSpace (n + 1) :=
    (TopManifold.closedUpperHalfSpaceLastHomeomorph n).trans (TopManifold.lastHalfSpaceHomeomorph n)
  have he : (e y).1 0 = (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) :=
    TopManifold.lastHalfSpaceHomeomorph_apply_zero n _
  rw [← TopManifold.preimage_boundary e, mem_preimage, TopManifold.boundary_halfSpace,
    mem_ofPred_eq, he]
  exact ⟨fun h => lt_of_le_of_ne (y.2 (Fin.last n) rfl) (Ne.symm h), fun h => h.ne'⟩

/-- Example. A point is a manifold with boundary of dimension `0`. -/
theorem isSecondCountableManifoldWithBoundary_zero_punit :
    IsSecondCountableManifoldWithBoundary 0 PUnit :=
  isSecondCountableManifoldWithBoundary_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- Example. The unit interval is a manifold with boundary of dimension `1`. -/
theorem isSecondCountableManifoldWithBoundary_unitInterval :
    IsSecondCountableManifoldWithBoundary 1 unitInterval :=
  isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.2
    TopManifold.isTopologicalManifold_unitInterval

/-- Example. The closed unit ball of `ℝⁿ`, `n ≥ 1`, is a manifold with boundary of dimension
`n`. -/
theorem isSecondCountableManifoldWithBoundary_closedBall [NeZero n] :
    IsSecondCountableManifoldWithBoundary n
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.2
    TopManifold.isTopologicalManifold_closedBall

/-- Example: manifolds without boundary. A closed manifold of dimension `n`, in the sense of
`TopManifold.IsClosedManifold`, is a manifold with boundary of dimension `n`. -/
theorem isSecondCountableManifoldWithBoundary_of_isClosedManifold
    (h : TopManifold.IsClosedManifold n M) : IsSecondCountableManifoldWithBoundary n M :=
  isSecondCountableManifoldWithBoundary_iff_exists_chart.2 ⟨h.2.1, h.2.2.1, fun x => by
    obtain ⟨Φ, hx, -⟩ := h.2.2.2 x
    exact ⟨Φ, hx⟩⟩

/-- Example: manifolds without boundary. The manifolds with boundary of dimension `n + 1` without
boundary points are the second countable manifolds of `Topology.IsTopologicalManifold`, in which
every point has an open neighbourhood homeomorphic to the whole of `ℝⁿ⁺¹`. -/
theorem isSecondCountableManifoldWithBoundary_and_boundary_eq_empty_iff :
    IsSecondCountableManifoldWithBoundary (n + 1) M ∧ TopManifold.boundary (n + 1) M = ∅ ↔
      SecondCountableTopology M ∧ IsTopologicalManifold (n + 1) M := by
  constructor
  · rintro ⟨h, h0⟩
    have hm := isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 h
    refine ⟨h.secondCountableTopology, h.t2Space, fun x => ?_⟩
    have hx : x ∉ TopManifold.boundary (n + 1) M := by
      rw [h0]
      exact notMem_empty x
    exact TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff.2
      (not_not.1 ((hm.mem_boundary_iff x).not.1 hx))
  · rintro ⟨h2, h⟩
    have hchart : ∀ x : M, ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))),
        x ∈ Ψ.source := fun x =>
      TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff.1 (h.exists_homeomorph x)
    refine ⟨isSecondCountableManifoldWithBoundary_iff_exists_chart.2 ⟨h.t2Space, h2, fun x => ?_⟩,
      TopManifold.boundary_eq_empty_of_forall_exists_chart hchart⟩
    obtain ⟨Φ, hΦ, -⟩ := TopManifold.exists_upperHalfSpace_chart_iff.2 (hchart x)
    exact ⟨Φ, hΦ⟩

/-- Example. The sphere `Sⁿ`, the unit sphere of `ℝⁿ⁺¹`, is a manifold with boundary of dimension
`n`, for every `n ≥ 0`. -/
theorem isSecondCountableManifoldWithBoundary_sphere (n : ℕ) :
    IsSecondCountableManifoldWithBoundary n
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  isSecondCountableManifoldWithBoundary_of_isClosedManifold (TopManifold.isClosedManifold_sphere n)

/-- Example of the source. The product of a manifold with boundary of dimension `n ≥ 1` and the
unit interval is a manifold with boundary of dimension `n + 1`. -/
theorem IsSecondCountableManifoldWithBoundary.prod_unitInterval [NeZero n]
    (h : IsSecondCountableManifoldWithBoundary n M) :
    IsSecondCountableManifoldWithBoundary (n + 1) (M × unitInterval) :=
  isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.2
    ((isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 h).prod_one
      TopManifold.isTopologicalManifold_unitInterval)

/-- Example. The solid cylinder, the product of the closed unit disc and the unit interval, is a
manifold with boundary of dimension `3`. -/
theorem isSecondCountableManifoldWithBoundary_closedBall_prod_unitInterval :
    IsSecondCountableManifoldWithBoundary 3
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval) :=
  isSecondCountableManifoldWithBoundary_closedBall.prod_unitInterval

/-! #### Properties -/

/-- Property. A space homeomorphic to a manifold with boundary of dimension `n` is one. -/
theorem IsSecondCountableManifoldWithBoundary.of_homeomorph (e : M ≃ₜ N)
    (h : IsSecondCountableManifoldWithBoundary n M) :
    IsSecondCountableManifoldWithBoundary n N := by
  obtain ⟨h1, h2, h3⟩ := isSecondCountableManifoldWithBoundary_iff_exists_chart.1 h
  refine isSecondCountableManifoldWithBoundary_iff_exists_chart.2
    ⟨e.t2Space, e.symm.secondCountableTopology, fun y => ?_⟩
  obtain ⟨Φ, hΦ⟩ := h3 (e.symm y)
  exact ⟨e.symm.toOpenPartialHomeomorph.trans Φ, by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hΦ⟩⟩

/-- Property. An open subset of a manifold with boundary of dimension `n` is one. -/
theorem IsSecondCountableManifoldWithBoundary.of_isOpen
    (h : IsSecondCountableManifoldWithBoundary n M) {O : Set M} (hO : IsOpen O) :
    IsSecondCountableManifoldWithBoundary n O := by
  obtain ⟨h1, h2, h3⟩ := isSecondCountableManifoldWithBoundary_iff_exists_chart.1 h
  refine isSecondCountableManifoldWithBoundary_iff_exists_chart.2
    ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨Φ, hΦ⟩ := h3 x
  let s : TopologicalSpace.Opens M := ⟨O, hO⟩
  have hs : Nonempty s := ⟨x⟩
  exact ⟨Φ.subtypeRestr hs, by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hΦ⟩

/-- Property. The dimension of a nonempty manifold with boundary is well defined. -/
theorem IsSecondCountableManifoldWithBoundary.dim_unique {m : ℕ} [Nonempty M]
    (hm : IsSecondCountableManifoldWithBoundary m M)
    (hn : IsSecondCountableManifoldWithBoundary n M) : m = n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0 <;> rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rfl
  · have := (isSecondCountableManifoldWithBoundary_zero_iff.1 hm).1
    have : NeZero n := ⟨hn0.ne'⟩
    exact absurd (isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 hn)
      TopManifold.not_isTopologicalManifold_of_discreteTopology
  · have := (isSecondCountableManifoldWithBoundary_zero_iff.1 hn).1
    have : NeZero m := ⟨hm0.ne'⟩
    exact absurd (isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 hm)
      TopManifold.not_isTopologicalManifold_of_discreteTopology
  · have : NeZero m := ⟨hm0.ne'⟩
    have : NeZero n := ⟨hn0.ne'⟩
    exact (isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 hm).dim_unique
      (isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 hn)

/-- Value. The space `ℝⁿ` is a manifold with boundary of dimension `m` only for `m = n`. -/
theorem isSecondCountableManifoldWithBoundary_euclideanSpace_iff {m : ℕ} :
    IsSecondCountableManifoldWithBoundary m (EuclideanSpace ℝ (Fin n)) ↔ m = n :=
  ⟨fun h => h.dim_unique (isSecondCountableManifoldWithBoundary_euclideanSpace n), fun h =>
    h ▸ isSecondCountableManifoldWithBoundary_euclideanSpace m⟩

/-! #### Non-examples -/

/-- Non-example. The line with two origins is second countable and each of its points lies in
the domain of a chart with values in `ℝ¹`, but it is not a manifold with boundary: it is not
Hausdorff. -/
theorem not_isSecondCountableManifoldWithBoundary_lineWithTwoOrigins :
    SecondCountableTopology (DoubledPoint ℝ 0) ∧
      (∀ p : DoubledPoint ℝ 0,
        ∃ ψ : OpenPartialHomeomorph (DoubledPoint ℝ 0) (EuclideanSpace ℝ (Fin 1)), p ∈ ψ.source) ∧
      ¬ IsSecondCountableManifoldWithBoundary 1 (DoubledPoint ℝ 0) :=
  ⟨DoubledPoint.secondCountableTopology, exists_chart_lineWithTwoOrigins,
    fun h => not_t2Space_lineWithTwoOrigins h.t2Space⟩

/-- Non-example. The disjoint union of uncountably many lines, one for each real number, is
Hausdorff and each of its points lies in the domain of a chart with values in `ℝ¹`, but it is not
a manifold with boundary: it is not second countable. -/
theorem not_isSecondCountableManifoldWithBoundary_sigma_real :
    T2Space (Σ _ : ℝ, ℝ) ∧
      (∀ p : Σ _ : ℝ, ℝ,
        ∃ ψ : OpenPartialHomeomorph (Σ _ : ℝ, ℝ) (EuclideanSpace ℝ (Fin 1)), p ∈ ψ.source) ∧
      ¬ IsSecondCountableManifoldWithBoundary 1 (Σ _ : ℝ, ℝ) :=
  ⟨inferInstance, Sigma.exists_chart Real.exists_chart_euclideanSpace,
    fun h => not_secondCountableTopology_sigma h.secondCountableTopology⟩

/-- Non-example. Uncountably many lines are Hausdorff and every point has an open neighbourhood
homeomorphic to `ℝ¹`, but they are not a manifold with boundary in the sense of
`Topology.IsManifoldWithBoundary` either: they are not second countable. -/
theorem not_isManifoldWithBoundary_sigma_real :
    T2Space (Σ _ : ℝ, ℝ) ∧
      (∀ p : Σ _ : ℝ, ℝ, ∃ U : Set (Σ _ : ℝ, ℝ), IsOpen U ∧ p ∈ U ∧
        Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 1))) ∧
      ¬ IsManifoldWithBoundary 1 (Σ _ : ℝ, ℝ) :=
  ⟨inferInstance, fun p => TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff.2
      (Sigma.exists_chart Real.exists_chart_euclideanSpace p),
    fun h => not_secondCountableTopology_sigma h.secondCountableTopology⟩

/-- Non-example. The circle is not a manifold with boundary of dimension `2`. -/
theorem not_isSecondCountableManifoldWithBoundary_two_circle :
    ¬ IsSecondCountableManifoldWithBoundary 2 Circle := fun h =>
  TopManifold.not_isTopologicalManifold_two_circle
    (isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 h)

/-- Non-example. A point is not a manifold with boundary of positive dimension. -/
theorem not_isSecondCountableManifoldWithBoundary_succ_punit (n : ℕ) :
    ¬ IsSecondCountableManifoldWithBoundary (n + 1) PUnit := fun h => by
  have := isSecondCountableManifoldWithBoundary_zero_punit.dim_unique h
  omega

/-- Non-example. The line together with an isolated point is not a manifold with boundary of any
dimension: the points of the line only have charts of dimension `1`, and the isolated point only
has charts of dimension `0`. -/
theorem not_isSecondCountableManifoldWithBoundary_real_sum_punit (n : ℕ) :
    ¬ IsSecondCountableManifoldWithBoundary n (ℝ ⊕ PUnit) := by
  intro h
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hd := (isSecondCountableManifoldWithBoundary_zero_iff.1 h).1
    have h0 : IsOpen (Sum.inl ⁻¹' ({Sum.inl 0} : Set (ℝ ⊕ PUnit))) :=
      (isOpen_discrete _).preimage continuous_inl
    have hs : Sum.inl ⁻¹' ({Sum.inl 0} : Set (ℝ ⊕ PUnit)) = {0} := by
      ext t
      simp
    rw [hs] at h0
    exact not_isOpen_singleton (0 : ℝ) h0
  · have : NeZero n := ⟨hn0.ne'⟩
    have hm := isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1 h
    exact TopManifold.not_isTopologicalManifold_of_discreteTopology
      (hm.of_isOpenEmbedding (IsOpenEmbedding.inr (X := ℝ) (Y := PUnit)))

end SecondCountableManifoldWithBoundary

/-! ### Interior points, boundary points and closed manifolds

Tests for `Topology.manifoldInterior`, `Topology.manifoldBoundary` and
`Topology.IsClosedManifold`.

* The notions: the interior points are the points in the domain of a chart with values in `ℝⁿ`;
  in a manifold with boundary they are the points with a neighbourhood homeomorphic to an open
  subset of the open half-space, as in the source; the closed manifolds are those of
  `TopManifold.IsClosedManifold`.
* Values of the source: the boundary of the half-space `Hⁿ` is the hyperplane `ℝⁿ⁻¹`, the
  boundary of the disc `Dⁿ` is the sphere `Sⁿ⁻¹`, and the boundary of `W × I` consists of
  `∂W × I` and of the two ends.  Further values: `ℝⁿ`, the unit interval, dimension `0`, and
  the dependence on the dimension.
* Properties: the set of the interior points is open, and homeomorphisms preserve interior and
  boundary points.
* Closed manifolds: the spheres and the finite discrete spaces are closed manifolds; the closed
  ball, `ℝⁿ`, the circle with a doubled point and the product of a closed manifold with the
  interval are not.
-/

section Boundary

open scoped Topology Manifold

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-! #### The notions -/

/-- The interior points are the points in the domain of a chart with values in `ℝⁿ`, an open
partial homeomorphism to `ℝⁿ`: it is the same to ask for an open neighbourhood homeomorphic to
the whole of `ℝⁿ` or to an open subset of it. -/
theorem mem_manifoldInterior_iff_exists_chart {x : M} :
    x ∈ manifoldInterior n M ↔
      ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source :=
  TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff

/-- The interior points of the source. In a manifold with boundary of dimension `n + 1` the points
of `Topology.manifoldInterior` are the points with a neighbourhood homeomorphic to an open subset
of the open half-space `Hⁿ⁺¹ ∖ ∂Hⁿ⁺¹`, where the last coordinate is positive. -/
theorem IsSecondCountableManifoldWithBoundary.mem_manifoldInterior_iff
    (h : IsSecondCountableManifoldWithBoundary (n + 1) M) (x : M) :
    x ∈ manifoldInterior (n + 1) M ↔
      ∃ U ∈ 𝓝 x, ∃ V : Set (upperHalfSpace (n + 1)), IsOpen V ∧
        (∀ v ∈ V, 0 < (v : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ∧ Nonempty (U ≃ₜ V) := by
  rw [h.exists_nhds_homeomorph_pos_iff, ← h.manifoldBoundary_eq_boundary]
  exact (not_not (a := x ∈ manifoldInterior (n + 1) M)).symm

/-! #### Properties -/

/-- Property. The interior points form an open set and the boundary points a closed set. -/
theorem isOpen_manifoldInterior_isClosed_manifoldBoundary :
    IsOpen (manifoldInterior n M) ∧ IsClosed (manifoldBoundary n M) := by
  have h : IsOpen (manifoldInterior n M) := isOpen_iff_forall_mem_open.2
    fun x ⟨U, hU, hxU, e⟩ => ⟨U, fun y hy => ⟨U, hU, hy, e⟩, hU, hxU⟩
  exact ⟨h, isClosed_compl_iff.2 h⟩

/-- A homeomorphism sends interior points to interior points. -/
theorem map_mem_manifoldInterior (e : M ≃ₜ N) {x : M} (hx : x ∈ manifoldInterior n M) :
    e x ∈ manifoldInterior n N := by
  obtain ⟨U, hU, hxU, ⟨f⟩⟩ := hx
  exact ⟨e '' U, e.isOpenMap _ hU, mem_image_of_mem e hxU, ⟨(e.image U).symm.trans f⟩⟩

/-- Property. A homeomorphism maps the interior points onto the interior points and the boundary
points onto the boundary points. -/
theorem image_manifoldInterior_manifoldBoundary (e : M ≃ₜ N) :
    e '' manifoldInterior n M = manifoldInterior n N ∧
      e '' manifoldBoundary n M = manifoldBoundary n N := by
  have h : e '' manifoldInterior n M = manifoldInterior n N := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact map_mem_manifoldInterior e hx
    · intro hy
      exact ⟨e.symm y, map_mem_manifoldInterior e.symm hy, e.apply_symm_apply y⟩
  refine ⟨h, ?_⟩
  rw [manifoldBoundary, manifoldBoundary, ← h, image_compl_eq e.bijective]

/-! #### Values -/

/-- Value. All points of `ℝⁿ` are interior points: `ℝⁿ` has no boundary points. -/
theorem manifoldBoundary_euclideanSpace (n : ℕ) :
    manifoldInterior n (EuclideanSpace ℝ (Fin n)) = univ ∧
      manifoldBoundary n (EuclideanSpace ℝ (Fin n)) = ∅ := by
  have h : manifoldInterior n (EuclideanSpace ℝ (Fin n)) = univ :=
    eq_univ_of_forall fun x => ⟨univ, isOpen_univ, mem_univ x, ⟨Homeomorph.Set.univ _⟩⟩
  exact ⟨h, by rw [manifoldBoundary, h, compl_univ]⟩

/-- Value. The dimension matters: seen in dimension `m`, the space `ℝⁿ` is without boundary points
only for `m = n`; for `m ≠ n` no point of `ℝⁿ` is an interior point. -/
theorem manifoldBoundary_euclideanSpace_eq_empty_iff {m : ℕ} :
    (manifoldBoundary m (EuclideanSpace ℝ (Fin n)) = ∅ ↔ m = n) ∧
      (m ≠ n → manifoldInterior m (EuclideanSpace ℝ (Fin n)) = ∅) := by
  have key : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ manifoldInterior m (EuclideanSpace ℝ (Fin n)) →
      m = n := fun x hx => by
    obtain ⟨Ψ, hΨ⟩ := mem_manifoldInterior_iff_exists_chart.1 hx
    simpa using Brouwer.finrank_eq_of_mem_source (𝓡 m) (𝓡 n) Ψ (OpenPartialHomeomorph.refl _) hΨ
      (mem_univ x)
  refine ⟨⟨fun h => key 0 ?_, fun h => h ▸ (manifoldBoundary_euclideanSpace m).2⟩,
    fun hmn => eq_empty_of_forall_notMem fun x hx => hmn (key x hx)⟩
  by_contra h0
  have h1 : (0 : EuclideanSpace ℝ (Fin n)) ∈ manifoldBoundary m (EuclideanSpace ℝ (Fin n)) := h0
  rw [h] at h1
  exact h1

/-- Value. In dimension `0` the interior points are the isolated points: a space is without
boundary points in dimension `0` exactly when it is discrete. -/
theorem manifoldBoundary_zero_eq_empty_iff : manifoldBoundary 0 M = ∅ ↔ DiscreteTopology M := by
  rw [manifoldBoundary, compl_empty_iff, eq_univ_iff_forall]
  constructor
  · intro h
    refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
    obtain ⟨U, hU, hxU, ⟨e⟩⟩ := h x
    have : Subsingleton U := e.injective.subsingleton
    rwa [show U = {x} from Set.ext fun y => ⟨fun hy =>
      congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : U) ⟨x, hxU⟩), fun hy => hy ▸ hxU⟩] at hU
  · intro h x
    have : Unique ({x} : Set M) := Set.uniqueSingleton x
    exact ⟨{x}, isOpen_discrete _, rfl, ⟨Homeomorph.homeomorphOfUnique _ _⟩⟩

/-- Example of the source. The boundary of the half-space `Hⁿ⁺¹` is the hyperplane `ℝⁿ` of the
points whose last coordinate vanishes. -/
theorem manifoldBoundary_upperHalfSpace (n : ℕ) :
    manifoldBoundary (n + 1) (upperHalfSpace (n + 1)) =
      {y : upperHalfSpace (n + 1) | (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 0} := by
  rw [(isSecondCountableManifoldWithBoundary_upperHalfSpace (n + 1)).manifoldBoundary_eq_boundary]
  let e : upperHalfSpace (n + 1) ≃ₜ EuclideanHalfSpace (n + 1) :=
    (TopManifold.closedUpperHalfSpaceLastHomeomorph n).trans (TopManifold.lastHalfSpaceHomeomorph n)
  ext y
  have he : (e y).1 0 = (y : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) :=
    TopManifold.lastHalfSpaceHomeomorph_apply_zero n _
  rw [← TopManifold.preimage_boundary e, mem_preimage, TopManifold.boundary_halfSpace,
    mem_ofPred_eq, he, mem_ofPred_eq]

/-- Value. The boundary points of the unit interval are its two end points. -/
theorem manifoldBoundary_unitInterval : manifoldBoundary 1 unitInterval = {0, 1} := by
  rw [isSecondCountableManifoldWithBoundary_unitInterval.manifoldBoundary_eq_boundary,
    TopManifold.boundary_unitInterval]

/-- Example of the source. The boundary of the disc `Dⁿ`, the closed unit ball of `ℝⁿ`, is the
sphere `Sⁿ⁻¹` of the points of norm `1`; for `n = 0` the disc is a point and the sphere is
empty. -/
theorem manifoldBoundary_closedBall (n : ℕ) :
    manifoldBoundary n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [manifoldBoundary_zero_eq_empty_iff.2 inferInstance]
    refine (eq_empty_of_forall_notMem fun x hx => ?_).symm
    have h1 : ‖(x : EuclideanSpace ℝ (Fin 0))‖ = 1 := hx
    rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h1
    exact zero_ne_one h1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [isSecondCountableManifoldWithBoundary_closedBall.manifoldBoundary_eq_boundary,
      TopManifold.boundary_closedBall]

/-- Example of the source. For a manifold with boundary `W` of dimension `n ≥ 1`, the boundary of
`W × I` consists of `∂W × I` and of the two ends `W × {0}` and `W × {1}`. -/
theorem IsSecondCountableManifoldWithBoundary.manifoldBoundary_prod_unitInterval [NeZero n]
    (h : IsSecondCountableManifoldWithBoundary n M) :
    manifoldBoundary (n + 1) (M × unitInterval) =
      {p | p.1 ∈ manifoldBoundary n M ∨ p.2 = 0 ∨ p.2 = 1} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [h.prod_unitInterval.manifoldBoundary_eq_boundary, h.manifoldBoundary_eq_boundary]
  exact (isSecondCountableManifoldWithBoundary_iff_isTopologicalManifold.1
    h).boundary_prod_unitInterval

/-! #### Closed manifolds -/

/-- Link. The closed manifolds are the closed manifolds of `TopManifold.IsClosedManifold`, whose
definition asks for second countability and for charts into the open half-space: a compact
Hausdorff space whose points have open neighbourhoods homeomorphic to `ℝⁿ` is second
countable. -/
theorem isClosedManifold_iff_topManifold :
    IsClosedManifold n M ↔ TopManifold.IsClosedManifold n M := by
  constructor
  · rintro ⟨hc, hm, hb⟩
    have := hm.t2Space
    refine TopManifold.isClosedManifold_of_compactSpace fun x =>
      mem_manifoldInterior_iff_exists_chart.1 ?_
    by_contra hx
    have h1 : x ∈ manifoldBoundary n M := hx
    rw [hb] at h1
    exact h1
  · intro h
    have hint : ∀ x : M, x ∈ manifoldInterior n M := fun x => h.exists_isOpen_homeomorph x
    refine ⟨h.compactSpace, ⟨h.t2Space, h.secondCountableTopology, fun x => ?_⟩,
      eq_empty_of_forall_notMem fun x hx => hx (hint x)⟩
    obtain ⟨U, hU, hxU, e⟩ := hint x
    exact ⟨U, hU, hxU, Or.inl e⟩

/-- The closed manifolds are the compact manifolds in the sense of
`Topology.IsTopologicalManifold`, in which every point has an open neighbourhood homeomorphic to
`ℝⁿ`. -/
theorem isClosedManifold_iff_compactSpace_and_isTopologicalManifold :
    IsClosedManifold n M ↔ CompactSpace M ∧ IsTopologicalManifold n M := by
  constructor
  · rintro ⟨hc, hm, hb⟩
    refine ⟨hc, hm.t2Space, fun x => ?_⟩
    by_contra hx
    have h1 : x ∈ manifoldBoundary n M := hx
    rw [hb] at h1
    exact h1
  · rintro ⟨hc, ht, h⟩
    refine ⟨hc, ⟨ht, (TopManifold.isClosedManifold_of_compactSpace fun x =>
      mem_manifoldInterior_iff_exists_chart.1 (h x)).secondCountableTopology, fun x => ?_⟩,
      eq_empty_of_forall_notMem fun x hx => hx (h x)⟩
    obtain ⟨U, hU, hxU, e⟩ := h x
    exact ⟨U, hU, hxU, Or.inl e⟩

/-- Example. The sphere `Sⁿ`, the unit sphere of `ℝⁿ⁺¹`, is a closed manifold of dimension
`n`. -/
theorem isClosedManifold_sphere (n : ℕ) :
    IsClosedManifold n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  isClosedManifold_iff_topManifold.2 (TopManifold.isClosedManifold_sphere n)

/-- Value. The closed manifolds of dimension `0` are the finite discrete spaces. -/
theorem isClosedManifold_zero_iff : IsClosedManifold 0 M ↔ Finite M ∧ DiscreteTopology M := by
  rw [isClosedManifold_iff_topManifold, TopManifold.isClosedManifold_zero_iff]

/-- Non-example. The disc `Dⁿ`, `n ≥ 1`, is a compact manifold with boundary, but not a closed
manifold: the points of the sphere are boundary points. -/
theorem not_isClosedManifold_closedBall [NeZero n] :
    CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      IsManifoldWithBoundary n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      ¬ IsClosedManifold n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨inferInstance,
    isSecondCountableManifoldWithBoundary_iff_isManifoldWithBoundary.1
      isSecondCountableManifoldWithBoundary_closedBall,
    fun h => TopManifold.not_isClosedManifold_closedBall (isClosedManifold_iff_topManifold.1 h)⟩

/-- Non-example. The space `ℝⁿ`, `n ≥ 1`, is a manifold without boundary points, but not a closed
manifold: it is not compact. -/
theorem not_isClosedManifold_euclideanSpace [NeZero n] :
    IsManifoldWithBoundary n (EuclideanSpace ℝ (Fin n)) ∧
      manifoldBoundary n (EuclideanSpace ℝ (Fin n)) = ∅ ∧
      ¬ IsClosedManifold n (EuclideanSpace ℝ (Fin n)) :=
  ⟨isSecondCountableManifoldWithBoundary_iff_isManifoldWithBoundary.1
      (isSecondCountableManifoldWithBoundary_euclideanSpace n),
    (manifoldBoundary_euclideanSpace n).2,
    fun h => TopManifold.not_isClosedManifold_euclideanSpace (isClosedManifold_iff_topManifold.1 h)⟩

/-- Non-example. The circle with a doubled point is compact and all its points are interior
points in dimension `1`, but it is not a closed manifold: it is not Hausdorff. -/
theorem not_isClosedManifold_doubledCircle :
    CompactSpace (DoubledPoint Circle 1) ∧ manifoldBoundary 1 (DoubledPoint Circle 1) = ∅ ∧
      ¬ IsClosedManifold 1 (DoubledPoint Circle 1) :=
  ⟨TopManifold.doubledCircle_compact_secondCountable_charts.1,
    eq_empty_of_forall_notMem fun p hp => hp (mem_manifoldInterior_iff_exists_chart.2
      (TopManifold.doubledCircle_compact_secondCountable_charts.2.2 p)),
    fun h => TopManifold.not_t2Space_doubledCircle h.isManifoldWithBoundary.t2Space⟩

/-- Example of the source. For a closed manifold `W` of dimension `n ≥ 1`, the boundary of `W × I`
consists of the two ends `W × {0}` and `W × {1}`; so `W × I` is not closed, unless `W` is
empty. -/
theorem IsClosedManifold.manifoldBoundary_prod_unitInterval [NeZero n]
    (h : IsClosedManifold n M) :
    manifoldBoundary (n + 1) (M × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} ∧
      (Nonempty M → ¬ IsClosedManifold (n + 1) (M × unitInterval)) := by
  have h' := isClosedManifold_iff_topManifold.1 h
  have hb : manifoldBoundary (n + 1) (M × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} := by
    rw [(isSecondCountableManifoldWithBoundary_of_isClosedManifold
      h').manifoldBoundary_prod_unitInterval, h.boundary_eq_empty]
    simp
  refine ⟨hb, fun ⟨x⟩ hc => ?_⟩
  have h0 : ((x, 0) : M × unitInterval) ∈ manifoldBoundary (n + 1) (M × unitInterval) := by
    rw [hb]
    exact Or.inl rfl
  rw [hc.boundary_eq_empty] at h0
  exact h0

end Boundary

end Topology
