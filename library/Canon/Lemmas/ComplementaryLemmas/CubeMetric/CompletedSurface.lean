/-
The completed cobordisms of a cube are products outside the balls.
-/
import Canon.AlgebraicTopology.InstantonFloer.Cube.Resolution
import Canon.Lemmas.ComplementaryLemmas.CubeMetric.SlidPieces

/-!
# The completed cobordisms of a cube outside the balls

The balls `Bᵢ` with `v i ≠ u i` are disjoint and closed, and outside them the completed cobordism
from `v` to `u` and its metric do not depend on the time.  So its pieces can be moved.

## Main definitions and results

* `ComplementaryLemmas.changingBall C v u`: the balls with `v i ≠ u i`.
* `ComplementaryLemmas.completedSurface v u D`: the completed surface.
* `ComplementaryLemmas.isConeAnglePiMetric_image_completedSurface`: the metrics after moving the pieces.
* `ComplementaryLemmas.isTimeCriticalPoint_image_iff`: the critical points after moving the pieces.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

open InstantonFloer

variable {M : Manifold.OrientedManifold.{0} (𝓡 3)} {N : ℕ} {C : CubeOfResolutions M N}
  {v u : Fin N → ℤ}

variable (C v u) in
/-- The balls in which two vertices of a cube differ. -/
def changingBall (i : {i : Fin N // v i ≠ u i}) : Set M.carrier :=
  C.ball i.1 '' Metric.closedBall 0 1

/-- These balls are closed. -/
theorem isClosed_changingBall (i : {i : Fin N // v i ≠ u i}) : IsClosed (changingBall C v u i) := by
  obtain ⟨_, K, -, hK⟩ := C.isCube
  exact ((isCompact_closedBall _ _).image (hK.1 i.1).1.continuous).isClosed

/-- These balls are disjoint. -/
theorem disjoint_changingBall :
    Pairwise fun i j => Disjoint (changingBall C v u i) (changingBall C v u j) := fun i j h => by
  obtain ⟨_, K, -, hK⟩ := C.isCube
  exact hK.2.1 fun e => h (Subtype.ext e)

variable (v u) in
/-- The surface of an edge with its half-cylinders. -/
abbrev completedSurface (D : CubeSaddleData C) : Set (ℝ × M.carrier) :=
  cylindricalCompletion (D.edgeSurface v u) (C.linkAt v) (C.linkAt u)

/-- Over a point outside these balls the completed surface is a line or empty. -/
theorem mem_completedSurface_iff (D : CubeSaddleData C) (h : u < v) (h' : ‖v - u‖ ≤ 1)
    {y : M.carrier} (hy : ∀ i, y ∉ changingBall C v u i) (t : ℝ) :
    (t, y) ∈ completedSurface v u D ↔ y ∈ C.linkAt v := by
  have hvu : ∀ i, v i = u i ∨ v i = u i + 1 := fun i => by
    have h1 : u i ≤ v i := h.le i
    have h2 : ‖v i - u i‖ ≤ 1 := (norm_le_pi_norm (v - u) i).trans h'
    rw [Int.norm_eq_abs] at h2
    have h3 : |v i - u i| ≤ 1 := by exact_mod_cast h2
    have h4 : v i - u i ≤ 1 := (abs_le.1 h3).2
    omega
  obtain ⟨n, K, hK, -, -, -, hone, hout, -⟩ := D.isEdge (fun i => (v i : ZMod 3))
    (fun i => (u i : ZMod 3)) fun i => by
      rcases hvu i with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h]; push_cast; rfl)
  have hy' : y ∉ ⋃ i ∈ {i | (v i : ZMod 3) = (u i : ZMod 3) + 1},
      C.ball i '' Metric.closedBall 0 1 := fun hmem => by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hmem
    refine hy ⟨i, fun e => ?_⟩ hyi
    have : (v i : ZMod 3) = (u i : ZMod 3) + 1 := hi
    rw [e] at this
    exact absurd (left_eq_add.1 this) (by decide)
  have hS : ∀ t : ℝ, (t, y) ∈ D.edgeSurface v u ↔ y ∈ C.linkAt v ∧ t ∈ Icc (0 : ℝ) 1 := fun t => by
    have := Set.ext_iff.1 hout (y, t)
    simp only [Set.mem_sdiff, mem_prod, mem_univ, and_true, hy', not_false_iff] at this
    rw [hK] at this
    exact this
  have hlink : y ∈ C.linkAt u ↔ y ∈ C.linkAt v := by
    have := Set.ext_iff.1 hone y
    rw [hK] at this
    exact this.symm.trans ((hS 1).trans (and_iff_left ⟨zero_le_one, le_rfl⟩))
  simp only [cylindricalCompletion, mem_union, mem_prod, hS, hlink, mem_Iic, mem_Ici, mem_Icc]
  constructor
  · rintro ((h | h) | h)
    exacts [h.2, h.1, h.2]
  · intro h
    rcases le_total t 0 with h0 | h0
    · exact Or.inl (Or.inl ⟨h0, h⟩)
    · rcases le_total t 1 with h1 | h1
      · exact Or.inl (Or.inr ⟨h, h0, h1⟩)
      · exact Or.inr ⟨h1, h⟩

/-- Outside these balls the completed surface does not depend on the time. -/
theorem completedSurface_static (D : CubeSaddleData C) (h : u < v) (h' : ‖v - u‖ ≤ 1) (t t' : ℝ)
    (y : M.carrier) (hy : ∀ i, y ∉ changingBall C v u i) :
    (t, y) ∈ completedSurface v u D ↔ (t', y) ∈ completedSurface v u D :=
  (mem_completedSurface_iff D h h' hy t).trans (mem_completedSurface_iff D h h' hy t').symm

/-- Outside these balls the completed metric is the cylinder of its first end. -/
theorem completed_metric_eq {D : CubeSaddleData C} (g : CompletedEdgeMetric D v u)
    {x : ℝ × M.carrier} (hx : ∀ i, x.2 ∉ changingBall C v u i) :
    g.metric x = cylinderForm g.left x :=
  g.product_off x fun hmem => by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hmem
    exact hx ⟨i, hi⟩ hyi

/-- **The pieces of a completed cobordism can be moved**: the moved metric has cone angle `π` along
the moved surface. -/
theorem isConeAnglePiMetric_image_completedSurface {D : CubeSaddleData C}
    (g : CompletedEdgeMetric D v u) (h : u < v) (h' : ‖v - u‖ ≤ 1)
    (τ : {i : Fin N // v i ≠ u i} → ℝ) {g' : CylinderForm M}
    (hg' : ∀ x, ∀ a b : ℝ × EuclideanSpace ℝ (Fin 3),
      g' x a b = g.metric (slidePieces (changingBall C v u) (-τ) x) a b) :
    Manifold.IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3))
      (slidePieces (changingBall C v u) τ '' completedSurface v u D) g' :=
  isConeAnglePiMetric_slidePieces isClosed_changingBall disjoint_changingBall
    (completedSurface_static D h h')
    (fun t t' y hy a b => by
      rw [completed_metric_eq g (x := (t, y)) hy, completed_metric_eq g (x := (t', y)) hy]
      rfl) g.metric_isCone τ hg'

/-- The critical points of the time on a completed surface move with the pieces. -/
theorem isTimeCriticalPoint_image_iff (D : CubeSaddleData C) (h : u < v) (h' : ‖v - u‖ ≤ 1)
    (τ : {i : Fin N // v i ≠ u i} → ℝ) (p : ℝ × M.carrier) :
    IsTimeCriticalPoint (slidePieces (changingBall C v u) τ '' completedSurface v u D) p ↔
      IsTimeCriticalPoint (completedSurface v u D) (slidePieces (changingBall C v u) (-τ) p) :=
  isTimeCriticalPoint_slidePieces_iff isClosed_changingBall disjoint_changingBall
    (completedSurface_static D h h')
    τ p

/-- When the time has one critical point `(σ i, b i)` over every changing ball, moving the pieces by
`τ - σ` brings these points to the times `τ i`. -/
theorem isTimeCriticalPoint_image_iff_exists (D : CubeSaddleData C) (h : u < v) (h' : ‖v - u‖ ≤ 1)
    {σ : {i : Fin N // v i ≠ u i} → ℝ} {b : {i : Fin N // v i ≠ u i} → M.carrier}
    (hb : ∀ i, b i ∈ changingBall C v u i)
    (hcrit : ∀ p, IsTimeCriticalPoint (completedSurface v u D) p ↔ ∃ i, p = (σ i, b i))
    (τ : {i : Fin N // v i ≠ u i} → ℝ) (p : ℝ × M.carrier) :
    IsTimeCriticalPoint (slidePieces (changingBall C v u) (τ - σ) '' completedSurface v u D) p ↔
      ∃ i, p = (τ i, b i) := by
  refine (isTimeCriticalPoint_image_iff D h h' (τ - σ) p).trans ((hcrit _).trans
    (exists_congr fun i => ?_))
  have e : slidePieces (changingBall C v u) (τ - σ) (σ i, b i) = (τ i, b i) := by
    rw [slidePieces_of_mem (x := (σ i, b i)) disjoint_changingBall _ (i := i) (hb i),
      Pi.sub_apply, add_sub_cancel]
  rw [← e]
  exact ⟨fun hp => by rw [← hp, slidePieces_slidePieces_neg],
    fun hp => by rw [hp, slidePieces_neg_slidePieces]⟩

/-- Moving the pieces of a closed completed surface gives a closed set. -/
theorem isClosed_image_completedSurface {D : CubeSaddleData C} (h : u < v) (h' : ‖v - u‖ ≤ 1)
    (hcl : IsClosed (completedSurface v u D)) (τ : {i : Fin N // v i ≠ u i} → ℝ) :
    IsClosed (slidePieces (changingBall C v u) τ '' completedSurface v u D) :=
  isClosed_image_slidePieces isClosed_changingBall disjoint_changingBall
    (completedSurface_static D h h')
    hcl τ

end ComplementaryLemmas
