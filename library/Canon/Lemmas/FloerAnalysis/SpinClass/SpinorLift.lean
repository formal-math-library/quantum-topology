/-
Lifts to spinors along homotopies, and the turns of transverse vectors seen by a lift.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.Topology.CircleLog
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Lifts to spinors

A family of vectors of `ℝ × ℂ` without zeros over a compact set has a continuous lift to spinors
at every time as soon as it has one at one time, and the lift can be kept where the family does
not move.  In the frame of a spinor of `v` a vector has a complex normal coordinate, which is zero
exactly for the multiples of `v`; for the stereographic sphere it is the conjugate of the
velocity in the plane up to the factor `-2`.

## Main results

* `FloerAnalysis.SpinClass.exists_lift_rel`: lifts along homotopies.
* `FloerAnalysis.SpinClass.normal`, `FloerAnalysis.SpinClass.normal_ne_zero`: the normal
  coordinate.
* `FloerAnalysis.SpinClass.exists_winds`, `FloerAnalysis.SpinClass.winds_of_homotopy`: loops
  without zeros have a number of turns, constant along homotopies.
-/

open Set Metric Function PoleDegree EulerVect ComplexConjugate
open scoped Real

noncomputable section

namespace FloerAnalysis

namespace SpinClass

/-! ### Lifts along homotopies -/

/-- The nearest eigenvector, scaled to fix the eigenvectors. -/
def snap (v : ℝ × ℂ) (s : ℂ × ℂ) : ℂ × ℂ :=
  (((2 * len v : ℝ) : ℂ)⁻¹ * (project v s).1, ((2 * len v : ℝ) : ℂ)⁻¹ * (project v s).2)

/-- Eigenvectors are fixed. -/
theorem snap_eq_self {v : ℝ × ℂ} {s : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) : snap v s = s := by
  have hl : ((2 * len v : ℝ) : ℂ) ≠ 0 := by
    have := len_pos hv
    exact_mod_cast (by positivity : (2 * len v : ℝ) ≠ 0)
  refine Prod.ext ?_ ?_ <;> simp only [snap, project] <;> rw [inv_mul_eq_iff_eq_mul₀ hl]
  · rw [h.1]
    push_cast
    ring
  · rw [h.2]
    push_cast
    ring

/-- The snapped vector is a spinor. -/
theorem isSpinor_snap (v : ℝ × ℂ) (s : ℂ × ℂ) : IsSpinor v (snap v s) :=
  (isSpinor_project v s).mul _

/-- The snapped vector of a spinor of a nearby direction is not zero. -/
theorem snap_ne_zero {a b : ℝ × ℂ} {s : ℂ × ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsSpinor a s)
    (hs : s ≠ 0) (hd : dist (unit a) (unit b) < 1 / 2) : snap b s ≠ 0 := by
  have hp := project_ne_zero ha hb h hs hd
  have hl : ((2 * len b : ℝ) : ℂ)⁻¹ ≠ 0 := by
    have := len_pos hb
    exact inv_ne_zero (by exact_mod_cast (by positivity : (2 * len b : ℝ) ≠ 0))
  exact fun e => hp (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left hl)
    ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left hl))

/-- Snapping a continuous family gives a continuous family. -/
theorem continuousOn_snap {X : Type*} [TopologicalSpace X] {K : Set X} {g : X → ℝ × ℂ}
    {s : X → ℂ × ℂ} (hg : ContinuousOn g K) (hs : ContinuousOn s K) (h0 : ∀ x ∈ K, g x ≠ 0) :
    ContinuousOn (fun x => snap (g x) (s x)) K := by
  have hl : ContinuousOn (fun x => len (g x)) K := continuous_len.comp_continuousOn hg
  have hi : ContinuousOn (fun x => ((2 * len (g x) : ℝ) : ℂ)⁻¹) K :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hl)).inv₀ fun x hx => by
      have := len_pos (h0 x hx)
      exact Complex.ofReal_ne_zero.2 (by positivity : (2 * len (g x) : ℝ) ≠ 0)
  refine (hi.mul ?_).prodMk (hi.mul ?_)
  · exact ((Complex.continuous_ofReal.comp_continuousOn (hl.add hg.fst)).mul hs.fst).add
      ((Complex.continuous_conj.comp_continuousOn hg.snd).mul hs.snd)
  · exact (hg.snd.mul hs.fst).add
      ((Complex.continuous_ofReal.comp_continuousOn (hl.sub hg.fst)).mul hs.snd)

variable {X : Type*} [PseudoMetricSpace X] {K : Set X}

/-- **Lifting along a homotopy.**  A lift at the time `1` gives one at the time `0`, equal to it
at the points where the homotopy stands still. -/
theorem exists_lift_rel (hK : IsCompact K) {f : ℝ × X → ℝ × ℂ}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ K)) (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, f p ≠ 0) {s₁ : X → ℂ × ℂ}
    (hs : ContinuousOn s₁ K) (hsx : ∀ x ∈ K, IsSpinor (f (1, x)) (s₁ x) ∧ s₁ x ≠ 0) :
    ∃ s : X → ℂ × ℂ, ContinuousOn s K ∧ (∀ x ∈ K, IsSpinor (f (0, x)) (s x) ∧ s x ≠ 0) ∧
      ∀ x ∈ K, (∀ t ∈ Icc (0 : ℝ) 1, f (t, x) = f (1, x)) → s x = s₁ x := by
  have hu : ContinuousOn (fun p => unit (f p)) (Icc (0 : ℝ) 1 ×ˢ K) :=
    ((continuous_len.comp_continuousOn hf).inv₀ fun p hp => (len_pos (h0 p hp)).ne').smul hf
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hu) (1 / 2) one_half_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hmem : ∀ k ≤ N, (1 : ℝ) - k / N ∈ Icc (0 : ℝ) 1 := fun k hk => by
    have h1 : (k : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    exact ⟨by linarith, by linarith⟩
  have hat : ∀ k ≤ N, ContinuousOn (fun x => f (1 - k / N, x)) K := fun k hk =>
    hf.comp (by fun_prop) fun x hx => ⟨hmem k hk, hx⟩
  have key : ∀ k ≤ N, ∃ s : X → ℂ × ℂ, ContinuousOn s K ∧
      (∀ x ∈ K, IsSpinor (f (1 - k / N, x)) (s x) ∧ s x ≠ 0) ∧
      ∀ x ∈ K, (∀ t ∈ Icc (0 : ℝ) 1, f (t, x) = f (1, x)) → s x = s₁ x := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨s₁, hs, fun x hx => by simpa using hsx x hx, fun _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨s, hsc, hsp, hrel⟩ := ih hk'
      refine ⟨fun x => snap (f (1 - (k + 1 : ℕ) / N, x)) (s x),
        continuousOn_snap (hat _ hk) hsc fun x hx => h0 _ ⟨hmem _ hk, hx⟩,
        fun x hx => ⟨isSpinor_snap _ _, snap_ne_zero (h0 _ ⟨hmem k hk', hx⟩)
          (h0 _ ⟨hmem _ hk, hx⟩) (hsp x hx).1 (hsp x hx).2 ?_⟩, fun x hx hst => ?_⟩
      · refine hunif _ ⟨hmem k hk', hx⟩ _ ⟨hmem _ hk, hx⟩ ?_
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have e : (1 - (k : ℝ) / N) - (1 - ((k + 1 : ℕ) : ℝ) / N) = 1 / N := by
          push_cast; ring
        rw [e, abs_of_pos (by positivity), div_lt_iff₀ hNpos]
        rw [div_lt_iff₀ hδ] at hN
        linarith
      · show snap _ (s x) = _
        rw [hrel x hx hst, hst _ (hmem _ hk)]
        exact snap_eq_self (h0 (1, x) ⟨right_mem_Icc.2 zero_le_one, hx⟩) (hsx x hx).1
  obtain ⟨s, hsc, hsp, hrel⟩ := key N le_rfl
  refine ⟨s, hsc, fun x hx => ?_, hrel⟩
  simpa [div_self hNpos.ne'] using hsp x hx

/-! ### The normal coordinate -/

/-- The normal coordinate of the vector `Y` in the frame of the spinor `s`. -/
def normal (s : ℂ × ℂ) (Y : ℝ × ℂ) : ℂ := (spinorRotation (conj s.1, -s.2) Y).2

/-- The normal coordinate written out. -/
theorem normal_eq (s : ℂ × ℂ) (Y : ℝ × ℂ) :
    normal s Y = Y.2 * s.1 ^ 2 - 2 * (Y.1 : ℂ) * s.1 * s.2 - conj Y.2 * s.2 ^ 2 := by
  rw [normal, spinorRotation_apply]
  simp only [Complex.conj_conj]
  ring

/-- A factor of the spinor enters by its square. -/
theorem normal_mul (μ : ℂ) (s : ℂ × ℂ) (Y : ℝ × ℂ) :
    normal (μ * s.1, μ * s.2) Y = μ ^ 2 * normal s Y := by
  simp only [normal_eq]
  ring

/-- A real factor of the vector enters linearly. -/
theorem normal_smul (r : ℝ) (s : ℂ × ℂ) (Y : ℝ × ℂ) : normal s (r • Y) = r * normal s Y := by
  show (spinorRotation _ (r • Y)).2 = _
  rw [map_smul, Prod.smul_snd, Complex.real_smul]
  rfl

/-- The normal coordinate is continuous. -/
theorem continuous_normal : Continuous fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2 := by
  simp only [normal_eq]
  fun_prop

/-- The normal coordinate is zero only on the multiples of the vector of the spinor. -/
theorem normal_ne_zero {v Y : ℝ × ℂ} {s : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) (hs : s ≠ 0)
    (hY : ∀ r : ℝ, Y ≠ r • v) : normal s Y ≠ 0 := by
  intro e
  set p := spinorRotation (conj s.1, -s.2) Y with hp
  have hp2 : p = p.1 • ((1, 0) : ℝ × ℂ) := by
    refine Prod.ext (by simp) ?_
    rw [Prod.smul_snd, smul_zero]
    exact e
  have hback : spinorRotation s p = (Complex.normSq s.1 + Complex.normSq s.2) ^ 2 • Y := by
    simpa using spinorRotation_conj (conj s.1, -s.2) Y
  set N := Complex.normSq s.1 + Complex.normSq s.2 with hN
  have hN0 : 0 < N := normSq_add_pos hs
  have hl : 0 < len v := len_pos hv
  have hnorth : spinorRotation s (1, 0) = (N / len v) • v := by
    have h1 := spinorRotation_north h
    rw [← hN] at h1
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  rw [hp2, map_smul, hnorth, smul_smul] at hback
  refine hY ((N ^ 2)⁻¹ * (p.1 * (N / len v))) ?_
  rw [mul_smul, hback, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hN0.ne'), one_smul]

/-! ### Turns of loops -/

/-- A continuous loop without zeros has a number of turns. -/
theorem exists_winds {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ θ, g θ ≠ 0)
    (hp : Periodic g (2 * π)) : ∃ n : ℤ, Winds g n := by
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuous_log g hg h0
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (l (2 * π)) = Complex.exp (l 0) by rw [hexp, hexp, ← hp 0, zero_add])
  exact ⟨n, l, hl, hexp, by rw [hn]; ring⟩

/-- The number of turns of a family of loops without zeros is constant. -/
theorem winds_of_homotopy {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn (uncurry G) (Icc 0 1 ×ˢ univ))
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, G τ θ ≠ 0)
    (hp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (G τ) (2 * π)) {n : ℤ} (h : Winds (G 0) n) :
    Winds (G 1) n := by
  set P : ℝ → ℝ := fun τ => projIcc (0 : ℝ) 1 zero_le_one τ
  have hP : ∀ τ, P τ ∈ Icc (0 : ℝ) 1 := fun τ => (projIcc (0 : ℝ) 1 zero_le_one τ).2
  obtain ⟨L, hL, hexp⟩ := CircleLog.exists_continuous_log (fun q : ℝ × ℝ => G (P q.1) q.2)
    (hG.comp_continuous (f := fun q : ℝ × ℝ => (P q.1, q.2))
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        continuous_snd) fun q => ⟨hP _, mem_univ _⟩) fun q => h0 _ (hP _) _
  have hd : Continuous fun τ => L (τ, 2 * π) - L (τ, 0) :=
    (hL.comp (by fun_prop)).sub (hL.comp (by fun_prop))
  have hone : ∀ τ, Complex.exp (L (τ, 2 * π) - L (τ, 0)) = 1 := fun τ => by
    have e := hp _ (hP τ) 0
    rw [zero_add] at e
    rw [Complex.exp_sub, hexp, hexp, e, div_self (h0 _ (hP τ) 0)]
  have hc := congrFun (Complex.eq_of_forall_exp_eq_exp hd
    (continuous_const (y := L ((0 : ℝ), 2 * π) - L (0, 0)))
    (fun τ => (hone τ).trans (hone 0).symm) (x₀ := 0) rfl) 1
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, Complex.exp (L (τ, θ)) = G τ θ := fun τ hτ θ => by
    rw [hexp]
    simp only [P, projIcc_of_mem zero_le_one hτ]
  refine ⟨fun θ => L (1, θ), hL.comp (by fun_prop), h1 1 (right_mem_Icc.2 zero_le_one), ?_⟩
  rw [hc]
  obtain ⟨l, hl, hle, hln⟩ := h
  rw [← hln]
  exact log_sub_eq (hL.comp (f := fun θ => ((0 : ℝ), θ)) (by fun_prop)) hl (fun θ => by
    rw [hle]; exact h1 0 (left_mem_Icc.2 zero_le_one) θ) (2 * π)

/-- A function without zeros on a convex set turns zero times along a loop in it. -/
theorem winds_zero_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) {μ : E → ℂ} (hμ : ContinuousOn μ C) (h0 : ∀ x ∈ C, μ x ≠ 0) {η : ℝ → E}
    (hη : Continuous η) (hC' : ∀ θ, η θ ∈ C) (hp : Periodic η (2 * π)) :
    Winds (fun θ => μ (η θ)) 0 := by
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, η 0 + τ • (η θ - η 0) ∈ C := fun τ hτ θ =>
    hC.add_smul_sub_mem (hC' 0) (hC' θ) hτ
  have h := winds_of_homotopy (G := fun τ θ => μ (η 0 + τ • (η θ - η 0)))
    (hμ.comp (f := fun q : ℝ × ℝ => η 0 + q.1 • (η q.2 - η 0)) (by fun_prop)
      fun q hq => hmem q.1 hq.1 q.2)
    (fun τ hτ θ => h0 _ (hmem τ hτ θ))
    (fun τ _ θ => by simp only [hp θ]) (n := 0)
    ⟨fun _ => Complex.log (μ (η 0)), continuous_const, fun θ => by
      simp [Complex.exp_log (h0 _ (hC' 0))], by simp⟩
  simpa using h

end SpinClass

end FloerAnalysis
