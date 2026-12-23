/-
Thin tunnels along the radii of a tube.
-/
import Canon.Lemmas.Checks.Tunnels.TunnelGrowth

/-!
# Thin tunnels along the radii of a tube

## Main definitions and results

* `Checks.Tunnels.GrowsAt g φ q`: near a point of the chart `φ` the function `g` grows away from the
  axis.
* `Checks.Tunnels.EndsOnRadii T a v η φ`: the ends of the axis lie on radii of the tube.
* `Checks.Tunnels.eventually_growsAt_thin`: then the function of the tube grows at the ends of thin
  tunnels about the axis.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Checks.Tunnels

open Manifold3.TunnelFilling

variable {J : Type*} [Fintype J] {a : J → ℝ} {v : J → ℂ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- Near the point `φ q` the function `g` is smooth, zero on the axis of the chart `φ` and positive
off it, where it grows as one moves away from the axis. -/
def GrowsAt (g : M → ℝ) (φ : E3 → M) (q : E3) : Prop :=
  ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g (φ q) ∧ (q 0 = 0 → q 1 = 0 → g (φ q) = 0) ∧
    (q 0 ≠ 0 ∨ q 1 ≠ 0 → 0 < g (φ q) ∧ ∃ d > 0, HasDerivAt (fun r : ℝ => g (φ (thin r q))) d 1)

/-- The ends of the axis of the chart `φ`, of length `η`, lie on the radii of the tube `T` over the
points `a j` in the directions `v j`. -/
def EndsOnRadii (T : Knot.Tube K) (a : J → ℝ) (v : J → ℂ) (η : ℝ) (φ : E3 → M) : Prop :=
  ∀ c : ℝ, |c| = 1 → ∃ j, ∀ z ∈ Icc (1 - η) 1, ∃ r > 0,
    φ ((c * z) • EuclideanSpace.single 2 1) = T 0 (a j, (r : ℝ) * v j)

/-- Two changes of the thickness commute. -/
theorem thin_comm (r l : ℝ) (q : E3) : thin r (thin l q) = thin l (thin r q) := by
  ext i
  fin_cases i <;> simp [thin, mul_left_comm]

/-- The thickness and the point determine the thinned point continuously. -/
theorem continuous_thin : Continuous fun p : ℝ × E3 => thin p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun p : ℝ × E3 => p.1 * p.2 0
    fun_prop
  · change Continuous fun p : ℝ × E3 => p.1 * p.2 1
    fun_prop
  · change Continuous fun p : ℝ × E3 => p.2 2
    fun_prop

/-- **Thin tunnels.**  Let the ends of the axis of a chart lie on radii of a tube.  Then the
function of the tube grows at the ends of thin tunnels about the axis. -/
theorem eventually_growsAt_thin (hv : ∀ j, ‖v j‖ = 1)
    (ha : Pairwise fun j k => Real.cos (a j - a k) ≠ 1) {φ : E3 → M}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hend : EndsOnRadii T a v η φ) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ q : E3, q 0 ^ 2 + q 1 ^ 2 ≤ 4 → 1 - η ≤ |q 2| → |q 2| ≤ 1 →
      GrowsAt (spokeLevel a v T) (φ ∘ thin l) q := by
  set C : Set E3 := {q | q 0 ^ 2 + q 1 ^ 2 ≤ 4 ∧ 1 - η ≤ |q 2| ∧ |q 2| ≤ 1}
  have hC : IsCompact C := by
    refine (isCompact_closedBall (0 : E3) 3).of_isClosed_subset ?_ ?_
    · have h1 : Continuous fun q : E3 => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
      have h2 : Continuous fun q : E3 => |q 2| := by fun_prop
      exact (isClosed_le h1 continuous_const).inter
        ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))
    · rintro q ⟨hr, -, hz⟩
      rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg q),
        ← abs_of_pos (three_pos (α := ℝ)), ← sq_le_sq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      nlinarith [sq_abs (q 2), abs_nonneg (q 2)]
  let P (q : E3) : Prop := 1 - η ≤ |q 2| → |q 2| ≤ 1 → GrowsAt (spokeLevel a v T) φ q
  have key : ∀ q₀ : E3, q₀ 0 = 0 → q₀ 1 = 0 → 1 - η ≤ |q₀ 2| → |q₀ 2| ≤ 1 →
      ∀ᶠ q in 𝓝 q₀, P q := by
    intro q₀ h0 h1 hz hz1
    obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, |c| = 1 ∧ c * q₀ 2 = |q₀ 2| := by
      rcases le_total 0 (q₀ 2) with h | h
      · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, by rw [abs_neg, abs_one], by rw [neg_one_mul, abs_of_nonpos h]⟩
    have hcc : c * c = 1 := by rw [← abs_mul_abs_self, hc, one_mul]
    obtain ⟨j, hj⟩ := hend c hc
    have hax : ∀ q : E3, c * q 2 ∈ Icc (1 - η) 1 → q 0 = 0 → q 1 = 0 →
        ∃ r > 0, φ q = T 0 (a j, (r : ℝ) * v j) := fun q hq hq0 hq1 => by
      obtain ⟨r, hr, h⟩ := hj _ hq
      refine ⟨r, hr, h ▸ congrArg φ ?_⟩
      ext i
      fin_cases i <;> simp [hq0, hq1, ← mul_assoc, hcc]
    have hq₀S : c * q₀ 2 ∈ Icc (1 - η) 1 := by rw [hc0]; exact ⟨hz, hz1⟩
    obtain ⟨r₀, hr₀, hq₀⟩ := hax q₀ hq₀S h0 h1
    have hS : UniqueDiffOn ℝ {z : ℝ | c * z ∈ Icc (1 - η) 1} := by
      refine uniqueDiffOn_convex ((convex_Icc _ _).is_linear_preimage
        ⟨fun x y => mul_add c x y, fun s x => mul_left_comm c s x⟩) ⟨c * (1 - η / 2), ?_⟩
      refine mem_interior_iff_mem_nhds.2 ((continuous_const_mul c).continuousAt ?_)
      rw [← mul_assoc, hcc, one_mul]
      exact Icc_mem_nhds (by linarith) (by linarith)
    have h2 := eventually_growth_spokeLevel hv ha hφ h0 h1 hr₀ hq₀ (hS _ hq₀S) hq₀S
      fun q hq hq0 hq1 => (hax q hq hq0 hq1).imp fun r hr => hr.2
    have h3 : ∀ᶠ q in 𝓝 q₀, φ q ∈ range (T 0) :=
      hφ.contMDiff.continuous.continuousAt.eventually
        ((T.isOpenMap 0).isOpen_range.mem_nhds (hq₀ ▸ mem_range_self _))
    have h4 : ∀ᶠ q in 𝓝 q₀, 0 < c * q 2 := by
      have hcont : Continuous fun q : E3 => c * q 2 := by fun_prop
      exact hcont.continuousAt.eventually (eventually_gt_nhds
        ((sub_pos.2 hη1).trans_le (hz.trans_eq hc0.symm)))
    filter_upwards [h2, h3, h4] with q hq ⟨p, hp⟩ hqc hqz hqz1
    have hqS : c * q 2 ∈ Icc (1 - η) 1 := by
      rw [← abs_of_pos hqc, abs_mul, hc, one_mul]
      exact ⟨hqz, hqz1⟩
    refine ⟨hp ▸ contMDiffAt_spokeLevel a v T p, fun hq0 hq1 => ?_, hq hqS⟩
    obtain ⟨r, hr, h⟩ := hax q hqS hq0 hq1
    rw [h, spokeLevel_apply, spokeFn_eq_zero_iff]
    refine .inr ⟨j, by simp, ?_⟩
    rw [mul_assoc, mul_conj, normSq_eq_norm_sq, hv, one_pow, ofReal_one, mul_one, ofReal_re,
      ofReal_im]
    exact ⟨hr.le, rfl⟩
  have h1 := hC.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun l q => P (thin l q)) fun q hq => continuous_thin.continuousAt.eventually (p := P)
      (key (thin 0 q) (by simp [thin]) (by simp [thin]) hq.2.1 hq.2.2)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with l hl hl0 q hr hz hz1
  obtain ⟨h2, h3, h4⟩ : GrowsAt (spokeLevel a v T) φ (thin l q) := hl q ⟨hr, hz, hz1⟩ hz hz1
  refine ⟨h2, fun hq0 hq1 => h3 (mul_eq_zero_of_right l hq0) (mul_eq_zero_of_right l hq1),
    fun hq => ?_⟩
  simp only [thin_comm _ l] at h4
  exact h4 (hq.imp (mul_ne_zero (ne_of_gt hl0)) (mul_ne_zero (ne_of_gt hl0)))

end Checks.Tunnels
