/-
The growth of functions at positive and at negative ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.SimpleKernel

/-!
# Tame functions on a half-cylinder

The operators on a punctured surface act on functions that decay exponentially at the positive ends
and grow less than every exponential at the negative ones.  With the weight `exp (a x)` this is the
condition that a function is tame for the rate `a`.  If `A + c` is nondegenerate for small constants
`c ≠ 0`, the operator `∂ₓ + i ∂ₜ + A` is onto on tame functions for a small rate `a > 0`, and the
functions that it makes tame for the rate `-a` are those of the rate `-a` and the kernel of `A`.

## Main definition

* `FarFloer.Taubes.IsTame s a f`: the function `f` is tame for the rate `a`.

## Main results

* `FarFloer.Taubes.IsTame.exists_solution`: tame right hand sides have tame solutions.
* `FarFloer.Taubes.IsTame.exists_sub_kernel`: the part in the kernel.
-/

open Complex EmbeddedContact.Ends Filter Set Topology

noncomputable section

namespace FarFloer.Taubes

variable {f g : ℝ → ℝ → ℂ} {s : ℤˣ} {a b r : ℝ}

theorem hasGrowth_congr (h : ∀ᶠ x in atTop, ∀ t, ‖f x t‖ = ‖g x t‖) :
    HasGrowth a f ↔ HasGrowth a g := by
  refine exists_congr fun C => eventually_congr (h.mono fun x hx => ?_)
  simp only [hx]

/-- The function `f` is at most a multiple of `exp ((a - δ) x)` for some `δ > 0` at a positive end,
and of `exp ((a + δ) x)` for all `δ > 0` at a negative end. -/
def IsTame (s : ℤˣ) (a : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  (s = 1 → ∃ δ > 0, HasGrowth (a - δ) f) ∧ (s = -1 → ∀ δ > 0, HasGrowth (a + δ) f)

theorem isTame_congr (h : ∀ᶠ x in atTop, ∀ t, ‖f x t‖ = ‖g x t‖) :
    IsTame s a f ↔ IsTame s a g := by
  simp only [IsTame, hasGrowth_congr h]

theorem IsTame.mono (h : IsTame s a f) (hab : a ≤ b) : IsTame s b f :=
  ⟨fun hs => (h.1 hs).imp fun _ hδ => ⟨hδ.1, hδ.2.mono (by linarith)⟩,
    fun hs δ hδ => (h.2 hs δ hδ).mono (by linarith)⟩

/-- Tame functions grow at most like all faster exponentials. -/
theorem IsTame.hasGrowth (h : IsTame s a f) (hab : a < b) : HasGrowth b f := by
  rcases Int.units_eq_one_or s with hs | hs
  · obtain ⟨δ, hδ, h1⟩ := h.1 hs
    exact h1.mono (by linarith)
  · exact (h.2 hs (b - a) (sub_pos.2 hab)).mono (by linarith)

/-- Functions with a slower exponential growth are tame. -/
theorem HasGrowth.isTame (h : HasGrowth b f) (hab : b < a) : IsTame s a f :=
  ⟨fun _ => ⟨a - b, sub_pos.2 hab, by rwa [sub_sub_cancel]⟩,
    fun _ δ hδ => h.mono (by linarith)⟩

theorem isTame_zero : IsTame s a 0 := by
  have h (b : ℝ) : HasGrowth b 0 := ⟨0, .of_forall fun x t => by simp⟩
  exact ⟨fun _ => ⟨1, one_pos, h _⟩, fun _ _ _ => h _⟩

theorem hasGrowth_exp_smul {c : ℝ} :
    HasGrowth a (fun x t => Real.exp (-(c * x)) • f x t) ↔ HasGrowth (a + c) f := by
  refine exists_congr fun C => eventually_congr (.of_forall fun x => forall_congr' fun t => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_iff₀
    (Real.exp_pos _), mul_left_comm, ← Real.exp_add, add_mul, add_comm]

/-- The operator at the end depends on the function at the end. -/
theorem eventually_cylinderOperator_congr {S : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (h : ∀ᶠ x in atTop, ∀ t, f x t = g x t) :
    ∀ᶠ x in atTop, ∀ t, cylinderOperator S f x t = cylinderOperator S g x t := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop R] with x hx t
  have h1 : (fun x => f x t) =ᶠ[𝓝 x] fun x => g x t := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using hR y (le_of_lt hy) t
  rw [cylinderOperator, cylinderOperator, h1.deriv_eq, funext (hR x hx.le)]

variable {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A)
  (hn : ∀ c : ℝ, c ≠ 0 → |c| ≤ r → IsNondegeneratePotential fun t => A t + c • .id ℝ ℂ)
include hA hn

/-- **Solutions** for tame right hand sides. -/
theorem IsTame.exists_solution (ha : 0 < a) (har : a < r) (hg : IsEndField g) (h : IsTame s a g) :
    ∃ f, IsPeriodicField f ∧ IsTame s a f ∧
      ∀ᶠ x in atTop, ∀ t, cylinderOperator (fun _ => A) f x t = g x t := by
  have hn' {c : ℝ} (hc : 0 < c) (hcr : c ≤ r) := hn c hc.ne' ((abs_of_pos hc).trans_le hcr)
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain ⟨δ, hδ, h1⟩ := h.1 rfl
    have h2 : 0 < max (a - δ) (a / 2) := (half_pos ha).trans_le (le_max_right _ _)
    have h3 : max (a - δ) (a / 2) < a := max_lt (by linarith) (by linarith)
    obtain ⟨f, hf, h4, h5⟩ := exists_solution_end hA (hn' h2 (h3.trans har).le) hg
      (h1.mono (le_max_left _ _))
    exact ⟨f, hf, h4.isTame h3, h5⟩
  · obtain ⟨f, hf, h1, h2⟩ := exists_solution_end hA (hn' (ha.trans har) le_rfl) hg
      (h.hasGrowth har)
    refine ⟨f, hf, ⟨fun h => absurd h (by decide), fun _ δ hδ => ?_⟩, h2⟩
    rcases le_total r (a + δ) with h3 | h3
    · exact h1.mono h3
    · exact hf.isEndField.hasGrowth hA h3 (fun c hc => hn' (by linarith [hc.1]) hc.2) h1
        ((h.2 rfl δ hδ).congr h2)

/-- **The part in the kernel.**  Functions with a right hand side that is tame for the rate `-a` are
tame for this rate without their part in the kernel. -/
theorem IsTame.exists_sub_kernel (ha : 0 < a) (har : a < r) (hf : IsEndField f) (h : IsTame s a f)
    (h' : IsTame s (-a) (cylinderOperator (fun _ => A) f)) :
    ∃ e : loops, loopOperator hA e = 0 ∧ IsTame s (-a) fun x t => f x t - (e : ℝ → ℂ) t := by
  obtain ⟨e, he, h1⟩ := FarFloer.Taubes.exists_sub_kernel hA (ha.trans har) hn hf (h.hasGrowth har)
    (half_pos ha) (by linarith) (h'.hasGrowth (by linarith))
  refine ⟨e, he, fun hs => ?_, fun hs δ hδ => ?_⟩
  · obtain ⟨δ, hδ, h2⟩ := h'.1 hs
    refine ⟨min δ (r - a), lt_min hδ (sub_pos.2 har), ?_⟩
    rw [← neg_add']
    exact h1 _ (by linarith [min_le_right δ (r - a)])
      (h2.mono (by linarith [min_le_left δ (r - a)]))
  · have h2 := h1 (a - δ) (by linarith) ((h'.2 hs δ hδ).mono (by linarith))
    exact h2.mono (by linarith)

end FarFloer.Taubes
