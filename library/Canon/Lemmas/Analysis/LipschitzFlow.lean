/-
Global flows of bounded, uniformly Lipschitz, time-dependent vector fields.
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# Global flow of a bounded Lipschitz time-dependent vector field

Let `v : ℝ → E → E` be a time-dependent vector field on a Banach space that is bounded, Lipschitz
in the space variable with a constant independent of time, and continuous in time.  Then every
initial condition has a unique solution defined for all times, and the time-`s`-to-time-`t` maps
form a family of homeomorphisms `LipschitzFlow.flowHomeomorph` depending continuously on time.

The existence on compact intervals is Mathlib's Picard–Lindelöf theorem; uniqueness and the
Lipschitz dependence on the initial condition are Grönwall's inequality.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace LipschitzFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of `γ' = v t γ` on all of `ℝ`. -/
def IsSol (v : ℝ → E → E) (γ : ℝ → E) : Prop := ∀ t, HasDerivAt γ (v t (γ t)) t

variable {v : ℝ → E → E} {K C : ℝ≥0}

/-- A global solution is a continuous curve. -/
theorem IsSol.continuous {γ : ℝ → E} (h : IsSol v γ) : Continuous γ :=
  continuous_iff_continuousAt.2 fun t => (h t).continuousAt

/-- Time reversal of a solution. -/
theorem IsSol.neg {γ : ℝ → E} (h : IsSol v γ) :
    IsSol (fun t x => -v (-t) x) (fun t => γ (-t)) := by
  intro t
  have := (h (-t)).scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using this

/-- Forward Grönwall estimate for two global solutions. -/
theorem dist_le_forward (hlip : ∀ t, LipschitzWith K (v t)) {f g : ℝ → E} (hf : IsSol v f)
    (hg : IsSol v g) {s t : ℝ} (hst : s ≤ t) :
    dist (f t) (g t) ≤ dist (f s) (g s) * Real.exp (K * (t - s)) :=
  dist_le_of_trajectories_ODE hlip hf.continuous.continuousOn
    (fun r _ => (hf r).hasDerivWithinAt) hg.continuous.continuousOn
    (fun r _ => (hg r).hasDerivWithinAt) le_rfl t ⟨hst, le_rfl⟩

/-- Two-sided Grönwall estimate for two global solutions. -/
theorem dist_le (hlip : ∀ t, LipschitzWith K (v t)) {f g : ℝ → E} (hf : IsSol v f)
    (hg : IsSol v g) (s t : ℝ) :
    dist (f t) (g t) ≤ dist (f s) (g s) * Real.exp (K * |t - s|) := by
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact dist_le_forward hlip hf hg hst
  · have hlip' : ∀ t, LipschitzWith K (fun x => -v (-t) x) := fun t => (hlip (-t)).neg
    have := dist_le_forward hlip' hf.neg hg.neg (neg_le_neg hst)
    simp only [neg_neg] at this
    rw [abs_of_nonpos (sub_nonpos.2 hst)]
    convert this using 3
    ring

/-- Uniqueness of global solutions. -/
theorem IsSol.eq_of_eq (hlip : ∀ t, LipschitzWith K (v t)) {f g : ℝ → E} (hf : IsSol v f)
    (hg : IsSol v g) {s : ℝ} (h : f s = g s) : f = g := by
  funext t
  have := dist_le hlip hf hg s t
  rw [h, dist_self, zero_mul] at this
  exact dist_le_zero.1 this

variable [CompleteSpace E]

/-- Existence of a solution on a compact interval centred at the initial time. -/
theorem exists_sol_Icc (hlip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hbd : ∀ t x, ‖v t x‖ ≤ C) (t₀ : ℝ) (x₀ : E)
    (T : ℝ≥0) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt α (v t (α t)) (Icc (t₀ - T) (t₀ + T)) t := by
  have ht₀ : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨by simp, by simp⟩
  have hPL : IsPicardLindelof v (⟨t₀, ht₀⟩ : Icc (t₀ - (T : ℝ)) (t₀ + T)) x₀ (C * T) 0 C K :=
    { lipschitzOnWith := fun t _ => (hlip t).lipschitzOnWith
      continuousOn := fun x _ => (hcont x).continuousOn
      norm_le := fun t _ x _ => hbd t x
      mul_max_le := by simp }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Existence of a global solution through any point. -/
theorem exists_isSol (hlip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hbd : ∀ t x, ‖v t x‖ ≤ C) (t₀ : ℝ) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ IsSol v α := by
  choose a ha0 ha using fun n : ℕ => exists_sol_Icc hlip hcont hbd t₀ x₀ ((n : ℝ≥0) + 1)
  -- solutions on nested intervals agree
  have hderiv : ∀ n : ℕ, ∀ t ∈ Ioo (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1)),
      HasDerivAt (a n) (v t (a n t)) t := by
    intro n t ht
    have h := ha n t (by simpa using Ioo_subset_Icc_self ht)
    refine h.hasDerivAt ?_
    simpa using Icc_mem_nhds ht.1 ht.2
  have hcontOn : ∀ n : ℕ, ContinuousOn (a n) (Icc (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1))) := by
    intro n t ht
    have h := ha n t (by simpa using ht)
    simpa using h.continuousWithinAt
  have hagree : ∀ n m : ℕ, n ≤ m → EqOn (a n) (a m) (Icc (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1))) := by
    intro n m hnm
    have hsub : Icc (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1)) ⊆ Icc (t₀ - (m + 1 : ℝ)) (t₀ + (m + 1)) := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      exact Icc_subset_Icc (by linarith) (by linarith)
    have hsub' : Ioo (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1)) ⊆ Ioo (t₀ - (m + 1 : ℝ)) (t₀ + (m + 1)) := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ODE_solution_unique_of_mem_Icc (v := v) (s := fun _ => univ) (K := K) (t₀ := t₀)
      (fun t _ => (hlip t).lipschitzOnWith) ⟨by linarith, by linarith⟩ (hcontOn n)
      (hderiv n) (fun _ _ => mem_univ _) ((hcontOn m).mono hsub)
      (fun t ht => hderiv m t (hsub' ht)) (fun _ _ => mem_univ _) ?_
    rw [ha0, ha0]
  refine ⟨fun t => a ⌈|t - t₀|⌉₊ t, ?_, ?_⟩
  · simp [ha0]
  · intro t
    set n := ⌈|t - t₀|⌉₊ + 1 with hn
    have hnt : |t - t₀| < n := by
      have := Nat.le_ceil |t - t₀|
      rw [hn]; push_cast; linarith
    have htn : t ∈ Ioo (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1)) := by
      rw [abs_lt] at hnt
      constructor <;> linarith
    have hev : (fun t => a ⌈|t - t₀|⌉₊ t) =ᶠ[𝓝 t] a n := by
      have hopen : ∀ᶠ t' in 𝓝 t, |t' - t₀| < n := by
        have hc : Continuous fun t' : ℝ => |t' - t₀| := by fun_prop
        exact hc.continuousAt.eventually (gt_mem_nhds hnt)
      filter_upwards [hopen] with t' ht'
      have hk : ⌈|t' - t₀|⌉₊ ≤ n := Nat.ceil_le.2 ht'.le
      have hmem : t' ∈ Icc (t₀ - ((⌈|t' - t₀|⌉₊ : ℝ) + 1)) (t₀ + ((⌈|t' - t₀|⌉₊ : ℝ) + 1)) := by
        have h1 := Nat.le_ceil |t' - t₀|
        have h2 := abs_le.1 h1
        constructor <;> linarith [h2.1, h2.2]
      exact hagree _ _ hk hmem
    have h1 : a ⌈|t - t₀|⌉₊ t = a n t := hev.self_of_nhds
    show HasDerivAt (fun t => a ⌈|t - t₀|⌉₊ t) (v t (a ⌈|t - t₀|⌉₊ t)) t
    rw [h1]
    exact (hderiv n t htn).congr_of_eventuallyEq hev


/-- The value at time `t` of the solution of `γ' = v t γ` that passes through `x` at time `s`,
for a bounded vector field that is uniformly Lipschitz in space and continuous in time. -/
noncomputable def flow (hlip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hbd : ∀ t x, ‖v t x‖ ≤ C) (s t : ℝ) (x : E) : E :=
  Classical.choose (exists_isSol hlip hcont hbd s x) t

section flow

variable (hlip : ∀ t, LipschitzWith K (v t)) (hcont : ∀ x, Continuous fun t => v t x)
  (hbd : ∀ t x, ‖v t x‖ ≤ C)

/-- The flow from time `s` to time `s` is the identity. -/
theorem flow_self (s : ℝ) (x : E) : flow hlip hcont hbd s s x = x :=
  (Classical.choose_spec (exists_isSol hlip hcont hbd s x)).1

/-- For a fixed starting time and point, the flow is a global solution in its final time. -/
theorem isSol_flow (s : ℝ) (x : E) : IsSol v fun t => flow hlip hcont hbd s t x :=
  (Classical.choose_spec (exists_isSol hlip hcont hbd s x)).2

/-- Every global solution is carried by the flow. -/
theorem IsSol.eq_flow {γ : ℝ → E} (hγ : IsSol v γ) (s t : ℝ) :
    γ t = flow hlip hcont hbd s t (γ s) :=
  congrFun (hγ.eq_of_eq hlip (isSol_flow hlip hcont hbd s (γ s))
    (flow_self hlip hcont hbd s (γ s)).symm) t

/-- Cocycle property: flowing from `s` to `t` and then from `t` to `r` is flowing from `s` to `r`. -/
theorem flow_flow (s t r : ℝ) (x : E) :
    flow hlip hcont hbd t r (flow hlip hcont hbd s t x) = flow hlip hcont hbd s r x :=
  ((isSol_flow hlip hcont hbd s x).eq_flow hlip hcont hbd t r).symm

/-- The flow from time `s` to time `t` expands distances by at most `exp (K * |t - s|)`. -/
theorem dist_flow_le (s t : ℝ) (x y : E) :
    dist (flow hlip hcont hbd s t x) (flow hlip hcont hbd s t y) ≤
      dist x y * Real.exp (K * |t - s|) := by
  have := dist_le hlip (isSol_flow hlip hcont hbd s x) (isSol_flow hlip hcont hbd s y) s t
  simpa [flow_self] using this

/-- The flow from time `s` to time `t` is a Lipschitz map. -/
theorem lipschitzWith_flow (s t : ℝ) :
    LipschitzWith (Real.toNNReal (Real.exp (K * |t - s|))) (flow hlip hcont hbd s t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  exact dist_flow_le hlip hcont hbd s t x y

/-- Along the flow a point moves with speed at most the bound `C` of the vector field. -/
theorem lipschitzWith_flow_time (s : ℝ) (x : E) :
    LipschitzWith C fun t => flow hlip hcont hbd s t x := by
  have hsol := isSol_flow hlip hcont hbd s x
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => (hsol t).differentiableAt) fun t => ?_
  rw [(hsol t).deriv]
  exact_mod_cast hbd t _

/-- The flow from a fixed time is jointly continuous in the final time and the starting point. -/
theorem continuous_flow (s : ℝ) :
    Continuous fun p : ℝ × E => flow hlip hcont hbd s p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith _ C
    (fun t => (lipschitzWith_flow hlip hcont hbd s t).continuous)
    (fun x => lipschitzWith_flow_time hlip hcont hbd s x)

/-- The flow towards a fixed time is jointly continuous in the starting time and the starting
point. -/
theorem continuous_flow_symm (s : ℝ) :
    Continuous fun p : ℝ × E => flow hlip hcont hbd p.1 s p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u, x⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ q : ℝ × E, dist (flow hlip hcont hbd q.1 s q.2) (flow hlip hcont hbd u s x) ≤
      (dist q.2 x + C * dist u q.1) * Real.exp (K * |s - u|) := by
    rintro ⟨u', x'⟩
    have h1 : flow hlip hcont hbd u' s x' =
        flow hlip hcont hbd u s (flow hlip hcont hbd u' u x') :=
      (flow_flow hlip hcont hbd u' u s x').symm
    simp only
    rw [h1]
    refine (dist_flow_le hlip hcont hbd u s _ _).trans ?_
    have h2 : dist (flow hlip hcont hbd u' u x') x ≤ dist x' x + C * dist u u' := by
      calc dist (flow hlip hcont hbd u' u x') x
          ≤ dist (flow hlip hcont hbd u' u x') x' + dist x' x := dist_triangle _ _ _
        _ ≤ C * dist u u' + dist x' x := by
            have := (lipschitzWith_flow_time hlip hcont hbd u' x').dist_le_mul u u'
            rw [flow_self] at this
            linarith
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  refine squeeze_zero (fun _ => dist_nonneg) hbound ?_
  have hc : Continuous fun q : ℝ × E =>
      (dist q.2 x + C * dist u q.1) * Real.exp (K * |s - u|) := by fun_prop
  have := hc.tendsto (u, x)
  simpa using this

/-- A curve solving the equation on a compact interval follows the flow there. -/
theorem eq_flow_of_Icc {γ : ℝ → E} {a b : ℝ} (hc : ContinuousOn γ (Icc a b))
    (hγ : ∀ t ∈ Ico a b, HasDerivWithinAt γ (v t (γ t)) (Ici t) t) {t : ℝ} (ht : t ∈ Icc a b) :
    γ t = flow hlip hcont hbd a t (γ a) := by
  have hsol := isSol_flow hlip hcont hbd a (γ a)
  exact ODE_solution_unique hlip hc hγ hsol.continuous.continuousOn
    (fun r _ => (hsol r).hasDerivWithinAt) (flow_self hlip hcont hbd a (γ a)).symm ht

/-- The time-`s`-to-time-`t` map of the flow, as a homeomorphism. -/
noncomputable def flowHomeomorph (s t : ℝ) : E ≃ₜ E where
  toFun := flow hlip hcont hbd s t
  invFun := flow hlip hcont hbd t s
  left_inv x := by rw [flow_flow, flow_self]
  right_inv x := by rw [flow_flow, flow_self]
  continuous_toFun := (lipschitzWith_flow hlip hcont hbd s t).continuous
  continuous_invFun := (lipschitzWith_flow hlip hcont hbd t s).continuous

@[simp] theorem flowHomeomorph_apply (s t : ℝ) (x : E) :
    flowHomeomorph hlip hcont hbd s t x = flow hlip hcont hbd s t x := rfl

@[simp] theorem flowHomeomorph_symm_apply (s t : ℝ) (x : E) :
    (flowHomeomorph hlip hcont hbd s t).symm x = flow hlip hcont hbd t s x := rfl

end flow

end LipschitzFlow
