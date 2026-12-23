/-
Tests for framings of graphs in surfaces.
-/
import Canon.Geometry.Manifold.GraphFraming
import Canon.Lemmas.Manifold.ThickeningDiffeomorph
import Canon.Lemmas.Topology.ManifoldGraph.Circle
import Canon.Lemmas.Topology.ManifoldGraph.Local
import Canon.Lemmas.Topology.ManifoldGraph.Point
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Tests for framings of graphs

General properties (a framing is an open metric neighbourhood containing the graph, two framings
of one graph are diffeomorphic, smaller neighbourhoods of a framing are framings, and the ambient
manifold is a surface), and two graphs in the plane. The framings of a vertex are the discs about
it; those of the unit circle are the annuli `{z | | |z| - 1 | < ε}` with `0 < ε < 1`, and they
retract onto the circle. Larger neighbourhoods of the circle are not framings. A point of the
line has no framing, and no graph occupies the plane without a point, which does not retract onto
itself from any of its neighbourhoods.
-/

namespace ManifoldGraph

open scoped Manifold ContDiff
open Bundle Set Metric TopologicalSpace

namespace IsRegularNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [EMetricSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [RiemannianBundle (fun x : F => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : F => TangentSpace I x)] [IsRiemannianManifold I F]
  {Γ : ManifoldGraph I F} {N N' : Set F}

/-- Property. Framings live in surfaces. -/
theorem finrank_eq_two (h : IsRegularNeighborhood Γ N) : Module.finrank ℝ E = 2 :=
  h.1

/-- Property. A framing of `Γ` is the open metric neighbourhood of `Γ` of some positive
radius. -/
theorem exists_eq_thickening (h : IsRegularNeighborhood Γ N) :
    ∃ ε : ℝ, 0 < ε ∧ N = thickening ε Γ.support := by
  obtain ⟨-, ε₀, -, -, ε, hε, rfl⟩ := h
  exact ⟨ε, hε.1, rfl⟩

/-- Property. A framing of `Γ` consists of the points at distance less than some fixed `ε > 0`
from a point of `Γ`. -/
theorem exists_forall_mem_iff_edist_lt (h : IsRegularNeighborhood Γ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ∈ N ↔ ∃ y ∈ Γ.support, edist x y < ENNReal.ofReal ε := by
  obtain ⟨ε, hε, rfl⟩ := h.exists_eq_thickening
  exact ⟨ε, hε, fun x => mem_thickening_iff_exists_edist_lt Γ.support x⟩

/-- Property. A framing is an open subset of the manifold. -/
theorem isOpen (h : IsRegularNeighborhood Γ N) : IsOpen N := by
  obtain ⟨ε, -, rfl⟩ := h.exists_eq_thickening
  exact isOpen_thickening

/-- Property. A framing of `Γ` contains the closure of `Γ`, hence `Γ`. -/
theorem closure_subset (h : IsRegularNeighborhood Γ N) : closure Γ.support ⊆ N := by
  obtain ⟨ε, hε, rfl⟩ := h.exists_eq_thickening
  exact closure_subset_thickening hε Γ.support

/-- Property. Two framings of the same set are diffeomorphic: up to diffeomorphism the framing
does not depend on the neighbourhood chosen, nor on the bound `ε₀`. -/
theorem nonempty_diffeomorph (h : IsRegularNeighborhood Γ N) (h' : IsRegularNeighborhood Γ N') :
    Nonempty ((⟨N, h.isOpen⟩ : Opens F) ≃ₘ^∞⟮I, I⟯ (⟨N', h'.isOpen⟩ : Opens F)) := by
  obtain ⟨-, ε₀, -, hd, ε, hε, rfl⟩ := h
  obtain ⟨-, ε₀', -, hd', ε', hε', rfl⟩ := h'
  rcases le_total ε₀ ε₀' with hle | hle
  · exact hd' ε ⟨hε.1, hε.2.trans_le hle⟩ ε' hε'
  · exact hd ε hε ε' ⟨hε'.1, hε'.2.trans_le hle⟩

/-- Property. The smaller neighbourhoods of a framing are framings as well. -/
theorem exists_forall_isRegularNeighborhood_thickening (h : IsRegularNeighborhood Γ N) :
    ∃ ε : ℝ, 0 < ε ∧ N = thickening ε Γ.support ∧
      ∀ ε' ∈ Ioo 0 ε, IsRegularNeighborhood Γ (thickening ε' Γ.support) := by
  obtain ⟨h2, ε₀, h0, hd, ε, hε, rfl⟩ := h
  exact ⟨ε, hε.1, rfl, fun ε' hε' => ⟨h2, ε₀, h0, hd, ε', ⟨hε'.1, hε'.2.trans hε.2⟩, rfl⟩⟩

end IsRegularNeighborhood

/-- Example (a vertex). The framings of a one-point graph in the plane are the open discs about
the point, of every radius. -/
theorem isRegularNeighborhood_singleton_iff (c : ℂ) (N : Set ℂ) :
    (vertexGraph c).IsRegularNeighborhood N ↔ ∃ ε : ℝ, 0 < ε ∧ N = ball c ε := by
  constructor
  · intro h
    obtain ⟨ε, hε, rfl⟩ := h.exists_eq_thickening
    rw [support_vertexGraph]
    exact ⟨ε, hε, thickening_singleton ε c⟩
  · rintro ⟨ε, hε, rfl⟩
    simp only [IsRegularNeighborhood, support_vertexGraph]
    exact ⟨Complex.finrank_real_complex, ε + 1, by linarith,
      fun ε₁ h₁ ε₂ h₂ => (nonempty_diffeomorph_thickening_iff (support_vertexGraph c) ε₁ ε₂).2
        (Manifold.nonempty_diffeomorph_thickening_singleton c h₁.1 h₂.1), ε,
      ⟨hε, by linarith⟩, (thickening_singleton ε c).symm⟩

/-- Non-example. A closed disc is not a framing of its centre. -/
theorem not_isRegularNeighborhood_closedBall (c : ℂ) :
    ¬ (vertexGraph c).IsRegularNeighborhood (closedBall c 1) := by
  rw [isRegularNeighborhood_singleton_iff]
  rintro ⟨ε, -, h⟩
  have h1 : c + 1 ∈ ball c ε := h ▸ (by simp)
  have hε : 1 < ε := by simpa using h1
  have h2 : c + ((1 + ε) / 2 : ℝ) ∈ closedBall c 1 := by
    rw [h, mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)] at h2
  linarith

/-- Example (a loop). The framings of the unit circle of the plane are the open annuli
`{z | | |z| - 1 | < ε}` with `0 < ε < 1`. -/
theorem isRegularNeighborhood_circle_iff (N : Set ℂ) :
    (circleGraph 1 one_ne_zero).IsRegularNeighborhood N ↔
      ∃ ε ∈ Ioo (0 : ℝ) 1, N = {z : ℂ | |‖z‖ - 1| < ε} := by
  have hS : (circleGraph 1 one_ne_zero).support = sphere (0 : ℂ) 1 := by
    rw [support_circleGraph, abs_one]
  simp only [IsRegularNeighborhood, hS]
  constructor
  · rintro ⟨-, ε₀, -, hd, ε, hε, rfl⟩
    have h1 : ε₀ ≤ 1 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨e⟩ := (nonempty_diffeomorph_thickening_iff hS (1 / 2) ((1 + ε₀) / 2)).1
        (hd (1 / 2) ⟨by norm_num, by linarith⟩ ((1 + ε₀) / 2) ⟨by linarith, by linarith⟩)
      exact Complex.not_nonempty_homeomorph_thickening_sphere (ε := 1 / 2)
        ⟨by norm_num, by norm_num⟩ (ε' := (1 + ε₀) / 2) (by linarith) ⟨e.toHomeomorph⟩
    exact ⟨ε, ⟨hε.1, hε.2.trans_le h1⟩, Complex.thickening_sphere_zero_one ε⟩
  · rintro ⟨ε, hε, rfl⟩
    exact ⟨Complex.finrank_real_complex, 1, one_pos, fun ε₁ h₁ ε₂ h₂ =>
      (nonempty_diffeomorph_thickening_iff hS ε₁ ε₂).2
        (Complex.nonempty_diffeomorph_thickening_sphere ⟨h₁.1, h₁.2.le⟩ ⟨h₂.1, h₂.2.le⟩), ε, hε,
      (Complex.thickening_sphere_zero_one ε).symm⟩

/-- Example. The annulus of the points `z` with `1/2 < |z| < 3/2` is a framing of the unit
circle. -/
theorem isRegularNeighborhood_circle_annulus :
    (circleGraph 1 one_ne_zero).IsRegularNeighborhood {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 / 2} := by
  rw [isRegularNeighborhood_circle_iff]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  ext z
  show 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 / 2 ↔ |‖z‖ - 1| < 1 / 2
  rw [abs_lt]
  constructor
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Non-example. The open disc of radius `3` is the `2`-neighbourhood of the unit circle, but
not a framing of it: the bound `ε₀` cannot exceed `1`, because the small neighbourhoods are
annuli and those of radius above `1` are discs. -/
theorem not_isRegularNeighborhood_circle_ball :
    ¬ (circleGraph 1 one_ne_zero).IsRegularNeighborhood (ball 0 3) := by
  rw [isRegularNeighborhood_circle_iff]
  rintro ⟨ε, hε, h⟩
  have h0 : (0 : ℂ) ∈ {z : ℂ | |‖z‖ - 1| < ε} := h ▸ mem_ball_self (by norm_num)
  have h0' : |‖(0 : ℂ)‖ - 1| < ε := h0
  simp at h0'
  linarith [hε.2]

/-- Non-example. The punctured open disc of radius `2` is the `1`-neighbourhood of the unit
circle and is diffeomorphic to the smaller ones, but it is not a framing: a framing lies
strictly below the bound `ε₀`, and every neighbourhood of radius above `1` is a disc. -/
theorem not_isRegularNeighborhood_circle_puncturedDisc :
    ¬ (circleGraph 1 one_ne_zero).IsRegularNeighborhood (ball 0 2 \ {0}) := by
  rw [isRegularNeighborhood_circle_iff]
  rintro ⟨ε, hε, h⟩
  have hpos : (0 : ℝ) < (3 + ε) / 2 := by linarith [hε.1]
  have hmem : (((3 + ε) / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 2 \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      linarith [hε.2]
    · rw [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact hpos.ne'
  rw [h] at hmem
  have hmem' : |‖(((3 + ε) / 2 : ℝ) : ℂ)‖ - 1| < ε := hmem
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, abs_lt] at hmem'
  linarith [hmem'.2, hε.2]

/-- Non-example. The annulus of the points `z` with `1/2 < |z| < 2` is an open neighbourhood of
the unit circle diffeomorphic to its framings, but not a framing: it is not the set of points
within a fixed distance of the circle. -/
theorem not_isRegularNeighborhood_circle_skewAnnulus :
    ¬ (circleGraph 1 one_ne_zero).IsRegularNeighborhood {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
  rw [isRegularNeighborhood_circle_iff]
  rintro ⟨ε, -, h⟩
  have h1 : ((7 / 4 : ℝ) : ℂ) ∈ {z : ℂ | |‖z‖ - 1| < ε} := by
    rw [← h]
    show 1 / 2 < ‖((7 / 4 : ℝ) : ℂ)‖ ∧ ‖((7 / 4 : ℝ) : ℂ)‖ < 2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 7 / 4 by norm_num)]
    norm_num
  have h1' : |‖((7 / 4 : ℝ) : ℂ)‖ - 1| < ε := h1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 7 / 4 by norm_num),
    abs_lt] at h1'
  have h2 : ((3 / 10 : ℝ) : ℂ) ∈ {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    rw [h]
    show |‖((3 / 10 : ℝ) : ℂ)‖ - 1| < ε
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 3 / 10 by norm_num),
      abs_lt]
    exact ⟨by linarith [h1'.2], by linarith [h1'.2]⟩
  have h2' : 1 / 2 < ‖((3 / 10 : ℝ) : ℂ)‖ := h2.1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 3 / 10 by norm_num)] at h2'
  norm_num at h2'

/-- Property. Every framing of the unit circle retracts onto the circle, along the rays from the
origin. -/
theorem exists_retraction_circle {N : Set ℂ}
    (h : (circleGraph 1 one_ne_zero).IsRegularNeighborhood N) :
    ∃ r : ℂ → ℂ, ContinuousOn r N ∧ MapsTo r N (sphere (0 : ℂ) 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, r z = z := by
  obtain ⟨ε, hε, rfl⟩ := (isRegularNeighborhood_circle_iff N).1 h
  have hne : ∀ z ∈ {z : ℂ | |‖z‖ - 1| < ε}, z ≠ 0 := fun z hz =>
    Complex.ne_zero_of_mem_thickening_sphere hε.2.le
      ((Complex.thickening_sphere_zero_one ε).symm ▸ hz)
  refine ⟨fun z => (‖z‖⁻¹ : ℝ) • z, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact (continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 (hne z hz)).smul
      continuousOn_id
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne z hz))]
  · rw [mem_sphere_zero_iff_norm] at hz
    show (‖z‖⁻¹ : ℝ) • z = z
    rw [hz, inv_one, one_smul]

/-- Non-example. In the line, a manifold that is no surface, no graph has a framing. -/
theorem not_isRegularNeighborhood_line (Γ : ManifoldGraph 𝓘(ℝ, ℝ) ℝ) (N : Set ℝ) :
    ¬ Γ.IsRegularNeighborhood N := by
  intro h
  have h2 := h.finrank_eq_two
  simp at h2

/-- Non-example. The plane without a point is the support of no graph, graphs being compact. -/
theorem support_ne_compl_singleton (Γ : ManifoldGraph 𝓘(ℝ, ℂ) ℂ) :
    Γ.support ≠ ({0}ᶜ : Set ℂ) := by
  intro h
  have hc : IsClosed ({0}ᶜ : Set ℂ) := h ▸ Γ.isCompact_support.isClosed
  exact not_isOpen_singleton (0 : ℂ) (isClosed_compl_iff.1 hc)

end ManifoldGraph
