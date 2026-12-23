/-
Bounded solutions of a diagonal pair of damped equations with a small coupling.
-/
import Canon.Lemmas.FloerApplications.Taubes.DampedEquation
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A coupled pair of damped equations

For exponents `e₁`, `e₂` of size at least `η` and a continuous coupling `B` of norm at most `ρ < η`
the pair `z' = diag (e₁, e₂) z + B z + G` has exactly one bounded solution for bounded `G`.  Where
`G` grows at most like `exp (θ |s - s₀|)` with `θ < η - ρ` the solution at `s₀` is bounded by the
constant of `G` divided by `η - θ - ρ`.

## Main results

* `FarFloer.Taubes.exists_isCoupledSolution`: existence.
* `FarFloer.Taubes.IsCoupledSolution.norm_le`: the bound, hence uniqueness.
-/

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

noncomputable section

namespace FarFloer.Taubes

variable {a e₁ e₂ η θ ρ : ℝ} {B : ℝ → ℂ × ℂ → ℂ × ℂ} {G z : ℝ → ℂ × ℂ}

/-- A bounded solution of `w' = a w + g` is the response. -/
theorem eq_response_of_bounded (ha : a ≠ 0) {g w : ℝ → ℂ} {M N : ℝ} (hg : Continuous g)
    (hb : ∀ s, ‖g s‖ ≤ M) (hw : ∀ s, HasDerivAt w ((a : ℂ) * w s + g s) s)
    (hN : ∀ s, ‖w s‖ ≤ N) : w = response a g := by
  set d : ℝ → ℂ := fun s => w s - response a g s
  have hd : ∀ s, HasDerivAt d ((a : ℂ) * d s) s := fun s =>
    ((hw s).sub (hasDerivAt_response ha hg hb s)).congr_deriv (by simp only [d]; ring)
  have hconst : ∀ s, (Real.exp (-a * s) : ℂ) * d s = d 0 := fun s => by
    have h1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (Real.exp (-a * r) : ℂ) * d r) 0 r := fun r => by
      refine (((hasDerivAt_id r).const_mul (-a)).exp.ofReal_comp.fun_mul (hd r)).congr_deriv ?_
      simp only [id]
      push_cast
      ring
    simpa using is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt)
      (fun r => (h1 r).deriv) s 0
  obtain ⟨K, hK⟩ : ∃ K, ∀ s, ‖d s‖ ≤ K := by
    have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
    refine ⟨N + M * (1 / |a|), fun s => (norm_sub_le _ _).trans (add_le_add (hN s) ?_)⟩
    refine (norm_response_le_of_le ha hg hb ((exp_neg_integrableOn_Ioi 0 (abs_pos.2 ha)).const_mul M)
      fun x _ => (mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)).trans
        (le_of_eq ?_)
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (abs_pos.2 ha))]
    simp
  have h0 : d 0 = 0 := by
    refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
    have hlim : Tendsto (fun x : ℝ => Real.exp (-|a| * x) * K) atTop (𝓝 0) := by
      simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (abs_pos.2 ha))).mul_const K
    refine ge_of_tendsto hlim (Eventually.of_forall fun x => ?_)
    rcases ha.lt_or_gt with h | h
    · rw [← hconst (-x), norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        abs_of_neg h]
      simpa using mul_le_mul_of_nonneg_left (hK (-x)) (Real.exp_pos (a * x)).le
    · rw [← hconst x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        abs_of_pos h]
      exact mul_le_mul_of_nonneg_left (hK x) (Real.exp_pos _).le
  funext s
  have := hconst s
  rw [h0, mul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'))

/-- The response to a right-hand side that grows like `exp (θ |s - s₀|)`. -/
theorem norm_response_le_exp (ha : a ≠ 0) {g : ℝ → ℂ} {M C s₀ : ℝ} (hg : Continuous g)
    (hb : ∀ s, ‖g s‖ ≤ M) (hθ : 0 ≤ θ) (hθa : θ < |a|)
    (h : ∀ r, ‖g r‖ ≤ C * Real.exp (θ * |r - s₀|)) (s : ℝ) :
    ‖response a g s‖ ≤ C / (|a| - θ) * Real.exp (θ * |s - s₀|) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h s₀)
  refine (norm_response_le_of_le ha hg hb
    ((exp_neg_integrableOn_Ioi 0 (sub_pos.2 hθa)).const_mul (C * Real.exp (θ * |s - s₀|)))
    fun x hx => ?_).trans (le_of_eq ?_)
  · refine (mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have h1 : |responseSign a * x + s - s₀| ≤ x + |s - s₀| := by
      refine le_trans (le_of_eq (congrArg _ (add_sub_assoc _ _ _))) ((abs_add_le _ _).trans ?_)
      rw [abs_mul, show |responseSign a| = 1 by unfold responseSign; split_ifs <;> simp,
        one_mul, abs_of_pos hx]
    nlinarith
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    field_simp
    simp

/-- The response is linear in bounded right-hand sides. -/
theorem response_sub (ha : a ≠ 0) {g h : ℝ → ℂ} {M N : ℝ} (hg : Continuous g) (hh : Continuous h)
    (hb : ∀ s, ‖g s‖ ≤ M) (hc : ∀ s, ‖h s‖ ≤ N) :
    response a (g - h) = fun s => response a g s - response a h s := by
  have hbnd : ∀ {f : ℝ → ℂ} {K : ℝ}, Continuous f → (∀ s, ‖f s‖ ≤ K) →
      ∀ s, ‖response a f s‖ ≤ K / |a| := fun {f K} hf hK s => by
    simpa using norm_response_le_exp ha hf hK le_rfl (abs_pos.2 ha) (C := K) (s₀ := s)
      (fun r => by simpa using hK r) s
  refine (eq_response_of_bounded ha (hg.sub hh)
    (fun s => (norm_sub_le _ _).trans (add_le_add (hb s) (hc s))) (fun s => ?_)
    fun s => (norm_sub_le _ _).trans (add_le_add (hbnd hg hb s) (hbnd hh hc s))).symm
  refine ((hasDerivAt_response ha hg hb s).sub (hasDerivAt_response ha hh hc s)).congr_deriv ?_
  simp only [Pi.sub_apply]
  ring

/-- The pair `z` solves `z' = diag (e₁, e₂) z + B z + G`. -/
def IsCoupledSolution (e₁ e₂ : ℝ) (B : ℝ → ℂ × ℂ → ℂ × ℂ) (G z : ℝ → ℂ × ℂ) : Prop :=
  ∀ s, HasDerivAt (fun r => (z r).1) ((e₁ : ℂ) * (z s).1 + ((B s (z s)).1 + (G s).1)) s ∧
    HasDerivAt (fun r => (z r).2) ((e₂ : ℂ) * (z s).2 + ((B s (z s)).2 + (G s).2)) s

/-- **The bound**: where the right-hand side grows like `exp (θ |s - s₀|)` a bounded solution is
small at `s₀`. -/
theorem IsCoupledSolution.norm_le (h : IsCoupledSolution e₁ e₂ B G z) (h₁ : η ≤ |e₁|)
    (h₂ : η ≤ |e₂|) (hB : Continuous fun q : ℝ × (ℂ × ℂ) => B q.1 q.2)
    (hBn : ∀ s v, ‖B s v‖ ≤ ρ * ‖v‖) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hθρ : θ + ρ < η)
    (hGc : Continuous G) {M N C s₀ : ℝ} (hGb : ∀ s, ‖G s‖ ≤ M) (hzb : ∀ s, ‖z s‖ ≤ N)
    (hG : ∀ r, ‖G r‖ ≤ C * Real.exp (θ * |r - s₀|)) : ‖z s₀‖ ≤ C / (η - θ - ρ) := by
  have hzc : Continuous z := (continuous_iff_continuousAt.2 fun s => (h s).1.continuousAt).prodMk
    (continuous_iff_continuousAt.2 fun s => (h s).2.continuousAt)
  let R : ℝ → ℂ × ℂ := fun r => B r (z r) + G r
  have hRc : Continuous R := (hB.comp (continuous_id.prodMk hzc)).add hGc
  have hRb : ∀ r, ‖R r‖ ≤ ρ * N + M := fun r => (norm_add_le _ _).trans
    (add_le_add ((hBn r _).trans (mul_le_mul_of_nonneg_left (hzb r) hρ)) (hGb r))
  have hR₁ : ∀ r, ‖(R r).1‖ ≤ ρ * N + M := fun r => (norm_fst_le (R r)).trans (hRb r)
  have hR₂ : ∀ r, ‖(R r).2‖ ≤ ρ * N + M := fun r => (norm_snd_le (R r)).trans (hRb r)
  have he₁ : e₁ ≠ 0 := abs_pos.1 (by linarith)
  have he₂ : e₂ ≠ 0 := abs_pos.1 (by linarith)
  have hz₁ := eq_response_of_bounded he₁ hRc.fst hR₁ (fun s => (h s).1)
    fun s => (norm_fst_le (z s)).trans (hzb s)
  have hz₂ := eq_response_of_bounded he₂ hRc.snd hR₂ (fun s => (h s).2)
    fun s => (norm_snd_le (z s)).trans (hzb s)
  let S := range fun s => ‖z s‖ * Real.exp (-θ * |s - s₀|)
  have hS : BddAbove S := ⟨N, by
    rintro _ ⟨s, rfl⟩
    exact (mul_le_mul (hzb s) (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (s - s₀)]))
      (Real.exp_pos _).le ((norm_nonneg _).trans (hzb s))).trans_eq (mul_one N)⟩
  set P := sSup S
  have hP : ∀ r, ‖z r‖ ≤ P * Real.exp (θ * |r - s₀|) := fun r => by
    rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
    exact le_csSup hS ⟨r, rfl⟩
  have hP0 : 0 ≤ P := by simpa using (norm_nonneg _).trans (hP s₀)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hG s₀)
  have hR : ∀ r, ‖R r‖ ≤ (ρ * P + C) * Real.exp (θ * |r - s₀|) := fun r => by
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, mul_assoc]
    exact add_le_add ((hBn r _).trans (mul_le_mul_of_nonneg_left (hP r) hρ)) (hG r)
  have hstep : ∀ r, ‖z r‖ ≤ (ρ * P + C) / (η - θ) * Real.exp (θ * |r - s₀|) := fun r => by
    have key : ∀ {e : ℝ} {g : ℝ → ℂ}, e ≠ 0 → η ≤ |e| → Continuous g →
        (∀ t, ‖g t‖ ≤ ρ * N + M) → (∀ t, ‖g t‖ ≤ (ρ * P + C) * Real.exp (θ * |t - s₀|)) →
        ‖response e g r‖ ≤ (ρ * P + C) / (η - θ) * Real.exp (θ * |r - s₀|) :=
      fun {e g} he heη hgc hgb hg => (norm_response_le_exp he hgc hgb hθ (by linarith) hg r).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by linarith)
          (by linarith)) (Real.exp_pos _).le)
    refine max_le ?_ ?_
    · rw [show (z r).1 = response e₁ (fun t => (R t).1) r from congrFun hz₁ r]
      exact key he₁ h₁ hRc.fst hR₁ fun t => (norm_fst_le (R t)).trans (hR t)
    · rw [show (z r).2 = response e₂ (fun t => (R t).2) r from congrFun hz₂ r]
      exact key he₂ h₂ hRc.snd hR₂ fun t => (norm_snd_le (R t)).trans (hR t)
  have hle : P ≤ (ρ * P + C) / (η - θ) := csSup_le (range_nonempty _) (by
    rintro _ ⟨r, rfl⟩
    refine (mul_le_mul_of_nonneg_right (hstep r) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one])
  rw [le_div_iff₀ (by linarith)] at hle
  rw [le_div_iff₀ (by linarith)]
  have h0 : ‖z s₀‖ ≤ P := by simpa using hP s₀
  nlinarith [mul_le_mul_of_nonneg_right h0 (show 0 ≤ η - θ - ρ by linarith)]

/-- **Existence** of a bounded solution. -/
theorem exists_isCoupledSolution (h₁ : η ≤ |e₁|) (h₂ : η ≤ |e₂|) (hρ : 0 ≤ ρ) (hρη : ρ < η)
    (hB : Continuous fun q : ℝ × (ℂ × ℂ) => B q.1 q.2)
    (hBsub : ∀ s v w, B s (v - w) = B s v - B s w) (hBn : ∀ s v, ‖B s v‖ ≤ ρ * ‖v‖)
    (hGc : Continuous G) {M : ℝ} (hGb : ∀ s, ‖G s‖ ≤ M) :
    ∃ z : ℝ → ℂ × ℂ, Continuous z ∧ (∃ N, ∀ s, ‖z s‖ ≤ N) ∧ IsCoupledSolution e₁ e₂ B G z := by
  have hη : 0 < η := hρ.trans_lt hρη
  have he₁ : e₁ ≠ 0 := abs_pos.1 (by linarith)
  have he₂ : e₂ ≠ 0 := abs_pos.1 (by linarith)
  let R : (ℝ →ᵇ ℂ × ℂ) → ℝ → ℂ × ℂ := fun w r => B r (w r) + G r
  have hRc : ∀ w, Continuous (R w) := fun w =>
    (hB.comp (continuous_id.prodMk w.continuous)).add hGc
  have hRb : ∀ (w : ℝ →ᵇ ℂ × ℂ) r, ‖R w r‖ ≤ ρ * ‖w‖ + M := fun w r =>
    (norm_add_le _ _).trans (add_le_add ((hBn r _).trans
      (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm r) hρ)) (hGb r))
  have hR₁ : ∀ w r, ‖(R w r).1‖ ≤ ρ * ‖w‖ + M := fun w r => (norm_fst_le _).trans (hRb w r)
  have hR₂ : ∀ w r, ‖(R w r).2‖ ≤ ρ * ‖w‖ + M := fun w r => (norm_snd_le _).trans (hRb w r)
  have hbnd : ∀ {e : ℝ} {g : ℝ → ℂ} {K : ℝ}, e ≠ 0 → η ≤ |e| → Continuous g →
      (∀ t, ‖g t‖ ≤ K) → ∀ s, ‖response e g s‖ ≤ K / η := fun {e g K} he heη hgc hgb s => by
    refine (norm_response_le_exp he hgc hgb le_rfl (abs_pos.2 he) (C := K) (s₀ := s)
      (fun r => by simpa using hgb r) s).trans ?_
    have hK : 0 ≤ K := (norm_nonneg _).trans (hgb s)
    simpa using div_le_div_of_nonneg_left hK hη heη
  let T : (ℝ →ᵇ ℂ × ℂ) → (ℝ →ᵇ ℂ × ℂ) := fun w => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => (response e₁ (fun r => (R w r).1) s, response e₂ (fun r => (R w r).2) s))
    ((continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_response he₁ (hRc w).fst (hR₁ w) s).continuousAt).prodMk
      (continuous_iff_continuousAt.2 fun s =>
        (hasDerivAt_response he₂ (hRc w).snd (hR₂ w) s).continuousAt))
    ((ρ * ‖w‖ + M) / η)
    fun s => max_le (hbnd he₁ h₁ (hRc w).fst (hR₁ w) s) (hbnd he₂ h₂ (hRc w).snd (hR₂ w) s)
  have hT : ContractingWith ⟨ρ / η, by positivity⟩ T := by
    refine ⟨by exact_mod_cast (div_lt_one hη).2 hρη, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le
      (mul_nonneg (div_nonneg hρ hη.le) (norm_nonneg _))).2 fun s => ?_
    have hd : ∀ r, ‖R v r - R w r‖ ≤ ρ * ‖v - w‖ := fun r => by
      simp only [R, add_sub_add_right_eq_sub, ← hBsub]
      exact (hBn r _).trans (mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.norm_coe_le_norm (v - w) r) hρ)
    show ‖(T v s) - (T w s)‖ ≤ ρ / η * ‖v - w‖
    rw [div_mul_eq_mul_div]
    refine max_le ?_ ?_
    · show ‖response e₁ _ s - response e₁ _ s‖ ≤ _
      rw [← congrFun (response_sub he₁ (hRc v).fst (hRc w).fst (hR₁ v) (hR₁ w)) s]
      exact hbnd he₁ h₁ ((hRc v).fst.sub (hRc w).fst)
        (fun r => (norm_fst_le (R v r - R w r)).trans (hd r)) s
    · show ‖response e₂ _ s - response e₂ _ s‖ ≤ _
      rw [← congrFun (response_sub he₂ (hRc v).snd (hRc w).snd (hR₂ v) (hR₂ w)) s]
      exact hbnd he₂ h₂ ((hRc v).snd.sub (hRc w).snd)
        (fun r => (norm_snd_le (R v r - R w r)).trans (hd r)) s
  obtain ⟨z, hz⟩ : ∃ z, Function.IsFixedPt T z := ⟨_, hT.fixedPoint_isFixedPt⟩
  refine ⟨z, z.continuous, ⟨‖z‖, z.norm_coe_le_norm⟩, fun s => ?_⟩
  have h1 : (fun r => (z r).1) = response e₁ (fun r => (R z r).1) :=
    funext fun r => (congrArg (fun w : ℝ →ᵇ ℂ × ℂ => (w r).1) hz).symm
  have h2 : (fun r => (z r).2) = response e₂ (fun r => (R z r).2) :=
    funext fun r => (congrArg (fun w : ℝ →ᵇ ℂ × ℂ => (w r).2) hz).symm
  constructor
  · rw [h1, congrFun h1 s]
    exact hasDerivAt_response he₁ (hRc z).fst (hR₁ z) s
  · rw [h2, congrFun h2 s]
    exact hasDerivAt_response he₂ (hRc z).snd (hR₂ z) s

end FarFloer.Taubes

end
