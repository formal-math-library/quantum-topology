/-
The points of a holomorphic disc in a symmetric product of the plane, and connected sets that
lead to infinity.
-/
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Mathlib.Analysis.Complex.AbsMax

/-!
# A holomorphic disc misses what is joined to infinity

A point of the plane occurs in the unordered tuples of a disc exactly when the monic polynomials
with these roots have a zero there.  For a disc that is holomorphic for the complex structure the
value of the polynomials at a fixed point is a holomorphic function of the parameter.  By the
maximum principle for its inverse the set of the points that occur, off the points that occur over
the boundary, is open as well as closed; it is bounded.

## Main result

* `FloerAnalysis.notMem_points_of_escape`: no point of an unbounded connected set occurs in the
  disc if none occurs over its boundary.
-/

open Complex Metric Set Filter Topology HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {d : ℕ}

/-- A point occurs in an unordered tuple of complex numbers exactly when the monic polynomial with
these roots vanishes there. -/
theorem eval_vieta_eq_zero_iff {s : SymmetricProductSpace ℂ d} {p : ℂ} :
    (monicPolynomial (vieta s)).eval p = 0 ↔ p ∈ points s := by
  rw [← mem_roots_monicPolynomial]
  exact (roots_monicPolynomial_coefficients (fun z : ℂ => z) s).symm ▸ by simp

/-- The points of a disc in a symmetric product of the plane are bounded. -/
theorem exists_norm_points_lt (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ d)) :
    ∃ R : ℝ, ∀ z, ∀ p ∈ points (u z), ‖p‖ < R := by
  obtain ⟨R, hR⟩ := (isCompact_range (vieta.continuous.comp u.continuous)).isBounded.exists_norm_le
  exact ⟨R + 1, fun z p hp => (norm_lt_of_mem_roots_monicPolynomial
    (mem_roots_monicPolynomial.2 (eval_vieta_eq_zero_iff.2 hp))).trans_le
      (add_le_add_left (hR _ ⟨z, rfl⟩) 1)⟩

/-- The value at a fixed point of the monic polynomials of a holomorphic disc is holomorphic. -/
theorem diffContOnCl_eval_vieta {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ d)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u) (p : ℂ) :
    DiffContOnCl ℂ (fun z => (monicPolynomial (vieta (diskExtension u z))).eval p) (ball 0 1) := by
  have huc := MultiplicityUnique.continuousOn_diskExtension u
  refine ⟨fun z hz => ?_, ?_⟩
  · have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) (diskExtension u) z :=
      mdifferentiableAt_iff_target.2
        ⟨huc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall),
          mdifferentiableAt_iff_differentiableAt.2
            (StandardDisk.differentiableAt_chartAt_comp hu hz (mem_chart_source _ _))⟩
    have h := mdifferentiableAt_iff_differentiableAt.1
      ((CoefficientDiffeomorph.contMDiff_vieta.mdifferentiable (by simp) _).comp z hmd)
    simp only [eval_monicPolynomial]
    exact ((differentiableAt_const _).add (DifferentiableAt.fun_sum fun i _ =>
      ((differentiableAt_pi.1 h) i).mul (differentiableAt_const _))).differentiableWithinAt
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    exact continuous_eval_monicPolynomial.comp_continuousOn
      ((vieta.continuous.comp_continuousOn huc).prodMk continuousOn_const)

/-- **Escape.**  If no point of an unbounded connected set of the plane occurs over the boundary of
a disc that is holomorphic for the complex structure, none occurs in the disc. -/
theorem notMem_points_of_escape {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ d)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u) {C : Set ℂ}
    (hC : IsPreconnected C)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∀ p ∈ C, p ∉ points (u z))
    (hesc : ∀ R : ℝ, ∃ q ∈ C, R < ‖q‖) (z : closedBall (0 : ℂ) 1) {p : ℂ} (hp : p ∈ C) :
    p ∉ points (u z) := by
  intro hpz
  set F : closedBall (0 : ℂ) 1 → ℂ → ℂ := fun z p => (monicPolynomial (vieta (u z))).eval p with hF
  have hFc : Continuous fun a : closedBall (0 : ℂ) 1 × ℂ => F a.1 a.2 :=
    continuous_eval_monicPolynomial.comp
      ((vieta.continuous.comp (u.continuous.comp continuous_fst)).prodMk continuous_snd)
  -- the points that do not occur form an open set
  have hA : IsOpen {q : ℂ | ∀ z, F z q ≠ 0} := isOpen_iff_mem_nhds.2 fun q hq => by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := q)
      (P := fun q z => F z q ≠ 0) fun z _ =>
        (hFc.comp continuous_swap).continuousAt.eventually_ne (hq z)
    exact h.mono fun q' h' z => h' z (mem_univ z)
  -- so do the points with a value smaller than those over the boundary
  set V : Set ℂ := {q | ∃ z, ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → ‖F z q‖ < ‖F w q‖} with hV
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun q hq => by
    obtain ⟨z, hz⟩ := hq
    have hS : IsCompact {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).isCompact
    have h := hS.eventually_forall_of_forall_eventually (x₀ := q)
      (P := fun q w => ‖F z q‖ < ‖F w q‖) fun w hw =>
        ContinuousAt.eventually_lt
          (hFc.comp (continuous_const.prodMk continuous_fst)).norm.continuousAt
          (hFc.comp continuous_swap).norm.continuousAt (hz w hw)
    exact h.mono fun q' h' => ⟨z, h'⟩
  have hVA : ∀ q ∈ V, ∃ z, F z q = 0 := by
    rintro q ⟨y, hy⟩
    by_contra! h0
    have hext : ∀ w : closedBall (0 : ℂ) 1,
        (monicPolynomial (vieta (diskExtension u w))).eval q = F w q := fun w => by
      rw [hF, show diskExtension u w = u w from dif_pos w.2]
    obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
      ⟨0, mem_ball_self one_pos⟩ ((diffContOnCl_eval_vieta hu q).inv fun w hw => by
        rw [closure_ball (0 : ℂ) one_ne_zero] at hw
        exact (hext ⟨w, hw⟩).trans_ne (h0 _))
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    rw [closure_ball (0 : ℂ) one_ne_zero] at hmax
    have hws : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
    have h := hmax y.2
    simp only [mem_ofPred_eq, Function.comp_apply, Pi.inv_apply, norm_inv, hext ⟨w, hws⟩,
      hext y] at h
    exact (hy ⟨w, hws⟩ (mem_sphere_zero_iff_norm.1 hw)).not_ge
      ((inv_le_inv₀ (norm_pos_iff.2 (h0 _)) (norm_pos_iff.2 (h0 _))).1 h)
  have hCV : ∀ q ∈ C, ∀ z, F z q = 0 → q ∈ V := fun q hq z hz => ⟨z, fun w hw => by
    rw [hz, norm_zero]
    exact norm_pos_iff.2 fun h => hb w hw q hq (eval_vieta_eq_zero_iff.1 h)⟩
  obtain ⟨R, hR⟩ := exists_norm_points_lt u
  obtain ⟨r, hr, hrR⟩ := hesc R
  obtain ⟨q, -, hqV, hq0⟩ := hC V {q | ∀ z, F z q ≠ 0} hVo hA
    (fun q hq => or_iff_not_imp_right.2 fun h => by
      simp only [mem_ofPred_eq, not_forall, not_not] at h
      exact h.elim (hCV q hq))
    ⟨p, hp, hCV p hp z (eval_vieta_eq_zero_iff.2 hpz)⟩
    ⟨r, hr, fun z h => (hR z r (eval_vieta_eq_zero_iff.1 h)).not_gt hrR⟩
  obtain ⟨y, hy⟩ := hVA q hqV
  exact hq0 y hy

end FloerAnalysis
