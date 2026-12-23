/-
Sections solving the reversed linearised equation of regular interpolating data vanish.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyDamping
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.HomotopyGaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingCokernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge

/-!
# The reversed equation of interpolating data

The fields of a decaying section which, reversed in time, solve the moving equation with the
adjoint term are orthogonal to the values of the linearised operator on the decaying sections.  For
the volume of the first frame the section times the root of the density is then orthogonal to the
range, so on regular data it vanishes.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isStrongPath_damped`: sections without value are
  strong solutions.
* `FarTopology.InstantonClosed.Cylinder.integral_pairInner_damped_eq_zero_of_reversed`: reversed
  solutions are orthogonal to the damped range.
* `FarTopology.InstantonClosed.Cylinder.eq_zero_of_damped_reversed_section`: the section is zero,
  also with a damping of the gauge row.
* `FarTopology.InstantonClosed.Cylinder.eq_zero_of_reversed_section`: the undamped equation.
-/

open Set Module Filter MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- The root of the density of the moving frame is bounded on the cylinder. -/
theorem exists_rootDensity_le : ∃ C : ℝ, ∀ t x, |rootDensity e (H.frame t) x| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame).continuous.continuousOn
  refine ⟨C, fun t x => ?_⟩
  have h : H.frame t = H.frame (max 0 (min 1 t)) := by
    rcases le_total t 0 with h | h
    · rw [H.frame_left t h, H.frame_left _ (max_le le_rfl ((min_le_right _ _).trans h))]
    rcases le_total 1 t with h1 | h1
    · rw [H.frame_right t h1, H.frame_right _ (le_max_of_le_right (le_min le_rfl h1))]
    · rw [min_eq_right h1, max_eq_right h]
  rw [h]
  simpa using hC (max 0 (min 1 t), x)
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, trivial⟩

/-- A decaying section times the root of the density of the moving frame decays. -/
theorem rootDensity_smul_mem_sections {c : PairPath M} (hc : c ∈ sections e) :
    (fun t => ((fun x => rootDensity e (H.frame t) x • (c t).1 x),
      fun a x => rootDensity e (H.frame t) x • (c t).2 a x)) ∈ sections e := by
  obtain ⟨h1, h2, hre, δ, hδ, hb⟩ := hc
  have hr := isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame
  have hs : IsSmoothPairPath fun t => ((fun x => rootDensity e (H.frame t) x • (c t).1 x),
      fun a x => rootDensity e (H.frame t) x • (c t).2 a x) :=
    ⟨hr.smul h1, fun a => hr.smul (h2 a)⟩
  refine ⟨hs.1, hs.2, fun t x => ⟨by simp [(hre t x).1], fun a => by simp [(hre t x).2 a]⟩, ?_⟩
  have hsub : ∀ S, IsExpSmall e S c := fun S =>
    ⟨δ, hδ, fun j w => (hb j w).imp fun C hC t _ => hC t trivial⟩
  have hm : ∀ S, IsExpSmall e S fun t => ((fun x => rootDensity e e' x • (c t).1 x),
      fun a x => rootDensity e e' x • (c t).2 a x) := fun S => by
    simpa using isExpSmall_mul (e := e) (S := S) (u := c) ⟨h1, h2⟩
      (p := fun x => rootDensity e e' x • (1 : ℍ[ℝ])) (q := fun _ => 1)
      ((contMDiff_rootDensity e e').smul contMDiff_const) contMDiff_const (hsub S)
  have hl : IsExpSmall e (Iic 1) fun t => ((fun x => rootDensity e (H.frame t) x • (c t).1 x),
      fun a x => rootDensity e (H.frame t) x • (c t).2 a x) := by
    refine isExpSmall_of_eqOn hs isOpen_Iio (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (fun t ht => (lt_or_ge t 0).imp id fun h => ⟨h, ht⟩) (fun t ht => ?_) (hsub _)
    simp [H.frame_left t (le_of_lt ht), rootDensity_self]
  have hr' : IsExpSmall e (Ici 1) fun t => ((fun x => rootDensity e (H.frame t) x • (c t).1 x),
      fun a x => rootDensity e (H.frame t) x • (c t).2 a x) := by
    refine isExpSmall_of_eqOn hs isOpen_Ioi (isCompact_Icc (a := (1 : ℝ)) (b := 1))
      (fun t ht => (lt_or_ge 1 t).imp id fun h => ⟨ht, h⟩) (fun t ht => ?_) (hm _)
    simp [H.frame_right t (le_of_lt ht)]
  simpa [Iic_union_Ici] using isExpSmall_union hl hr'

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The fields of a decaying section decay pointwise. -/
theorem exists_norm_smoothField_le {f : OrientedFrame o} {u : smoothPaths M}
    (hu : (u : PairPath M) ∈ sections e) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t x, ‖smoothField f u t x‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨-, -, -, δ, hδ, hb⟩ := hu
  obtain ⟨C, hC⟩ := hb 0 []
  refine ⟨2 * |C|, δ, by positivity, hδ, fun t x => ?_⟩
  obtain ⟨h1, h2⟩ := hC t trivial x
  have hle : ∀ k, ‖((smoothField f u t x : imaginaryValues) : PairValue) k‖ ≤
      |C| * Real.exp (-δ * |t|) := fun k => by
    rw [← pairVec_toPair, toPair_smoothField]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    fin_cases k <;> first | simpa [pairVec, OrientedFrame.iteratedDeriv] using h1 |
      simpa [pairVec, OrientedFrame.iteratedDeriv] using h2 _
  rw [← Submodule.norm_coe, PiLp.norm_eq_of_L2, Real.sqrt_le_left (by positivity)]
  refine (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hle k) 2).trans_eq ?_
  simp
  ring

variable [T2Space M] {A : ℝ → Form M}

omit [T2Space M] in
/-- The fields in the first frame of a decaying section decay pointwise. -/
theorem exists_norm_movingField_le {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t z, ‖movingField H u t z‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨R, hR⟩ := exists_rootDensity_le H
  obtain ⟨C, δ, hC, hδ, hb⟩ := exists_norm_smoothField_le (f := e) hu
  refine ⟨|R| * C, δ, by positivity, hδ, fun t z => ?_⟩
  rw [movingField, frameFields_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul ((hR t z).trans (le_abs_self R)) ?_ (norm_nonneg _) (abs_nonneg R)
  refine le_of_eq_of_le ?_ (hb t z)
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, ← pairVec_toPair, ← pairVec_toPair,
    toPair_smoothField, toPair_smoothField]

/-- The fields of a decaying section without value under the damped operator are a decaying
strong solution. -/
theorem exists_isStrongPath_damped (hA : ∀ t, IsConnection (A t)) {d : ℝ → ℝ}
    (hd : ContDiff ℝ ∞ d)
    {B : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (dampedTerm H d t (hA t) v : Completion (PairFields e)))
    {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e)
    (hDu : ∀ t, H.linearizedOperator A (u : PairPath M) t -
      (d t • ((u : PairPath M) t).1, 0) = 0) :
    ∃ x : ℝ →ᵇ Completion (PairFields e),
      (∀ t, x t = (movingField H u t : Completion (PairFields e))) ∧
        IsWeakPath toCompletion (movingHessian e H.frame) B 0 x ∧
          IsStrongPath toCompletion (movingHessian e H.frame) B x := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := exists_norm_movingField_le H hu
  set N := meanNorm e.toFun fun _ : M => (1 : ℝ)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hnorm : ∀ t, ‖(movingField H u t : Completion (PairFields e))‖ ≤
      C * N * Real.exp (-δ * |t|) := fun t => by
    rw [Completion.norm_coe, mul_right_comm]
    exact (FrameFields.norm_eq _).trans_le
      (meanNorm_le_mul e.isFrame continuous_const (by positivity) fun z => by simpa using hb t z)
  have hfam := isSmoothFamily_movingField H u
  have hw0 : ∀ t, movingField H (0 : smoothPaths M) t = 0 := fun t => by simp [movingField]
  set q : ℝ → PairFields e := fun t => frameHessian e (H.frame t) (movingField H u t) -
    dampedTerm H d t (hA t) (movingField H u t)
  have hq₁ : ∀ t z, HasDerivAt (fun s => movingField H u s z) (q t z) t := fun t z => by
    simpa [hw0, q] using
      hasDerivAt_movingField_damped H hA hd (w := 0) (fun s => by simpa using hDu s) t z
  have hq : ∀ t z, deriv (fun s => movingField H u s z) t = q t z := fun t z => (hq₁ t z).deriv
  have hdq : ∀ t z, HasDerivAt (fun s => q s z)
      (deriv (fun s => deriv (fun r => movingField H u r z) s) t) t := fun t z => by
    simpa only [hq] using
      ((contDiff_time (contMDiff_timeDeriv hfam) z).differentiable (by simp) t).hasDerivAt
  have hderiv : ∀ t, HasDerivAt (fun s => (movingField H u s : Completion (PairFields e)))
      (q t : Completion (PairFields e)) t := fun t =>
    (Completion.toComplL (𝕜 := ℝ) (E := PairFields e)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_field hq₁ hdq (contMDiff_timeDeriv (contMDiff_timeDeriv hfam)).continuous t)
  set x := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (movingField H u t : Completion (PairFields e)))
    (continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt) (C * N) fun t =>
      (hnorm t).trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))
  have hx : ∀ t, x t = (movingField H u t : Completion (PairFields e)) := fun _ => rfl
  have hstrong : ∀ t, HasDerivAt x
      (-(movingHessian e H.frame t (movingField H u t) + B t (x t))) t := fun t => by
    refine (hderiv t).congr_deriv ?_
    simp only [hx, movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
      hB, q, Completion.coe_sub]
    abel
  refine ⟨x, hx, fun φ t => ?_, ⟨δ, hδ, C * N, hnorm⟩, fun t => movingField H u t, fun t => rfl,
    hstrong⟩
  refine ((hstrong t).inner ℝ (hasDerivAt_const t _)).congr_deriv ?_
  have hs := inner_movingHessian (e := e) H.frame t (movingField H u t) φ
  simp only [toCompletion_apply] at hs
  simp only [hx, inner_zero_right, zero_add, inner_neg_left, inner_add_left, Pi.zero_apply,
    inner_zero_left, toCompletion_apply, hs]
  ring

omit [T2Space M] in
/-- **Reversed solutions are orthogonal to the range.**  A decaying section whose fields, reversed
in time, solve the moving equation with the adjoint of the damped term, times the root of the
density of the moving frame, is orthogonal to the values of the damped operator on the decaying
sections. -/
theorem integral_pairInner_damped_eq_zero_of_reversed (hA : ∀ t, IsConnection (A t))
    (hD : ∀ u ∈ sections e, H.linearizedOperator A u ∈ smoothPaths M) {d : ℝ → ℝ}
    (hd : ContDiff ℝ ∞ d) {B B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (dampedTerm H d t (hA t) v : Completion (PairFields e)))
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x)
    {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hcx : ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t)) {u : PairPath M}
    (hu : u ∈ sections e) :
    ∫ t, ∫ z, pairInner (H.linearizedOperator A u t - (d t • (u t).1, 0))
      ((fun z => rootDensity e (H.frame t) z • ((c : PairPath M) t).1 z),
        fun a z => rootDensity e (H.frame t) z • ((c : PairPath M) t).2 a z) z
      ∂Manifold.frameVolume e.toFun = 0 := by
  obtain ⟨Cc, δ, hCc, hδ, hcb⟩ := exists_norm_smoothField_le (f := e) hc
  set N := meanNorm e.toFun fun _ : M => (1 : ℝ)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hnorm : ∀ {v : PairFields e} {K : ℝ}, 0 ≤ K → (∀ z, ‖v z‖ ≤ K) → ‖v‖ ≤ K * N :=
    fun hK h => (FrameFields.norm_eq _).trans_le
      (meanNorm_le_mul e.isFrame continuous_const hK fun z => by simpa using h z)
  have hdec : IsDecayingPath δ x := ⟨Cc * N, fun t => by
    have h := hcx (-t)
    rw [neg_neg] at h
    rw [← h, Completion.norm_coe, mul_right_comm]
    exact hnorm (by positivity) fun z => (hcb (-t) z).trans_eq (by rw [abs_neg])⟩
  set us : smoothPaths M := ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩
  set w : smoothPaths M :=
    ⟨_, damped_mem_smoothPaths H (u := u) us.2 (hD u hu) hd⟩
  obtain ⟨Cu, δu, hCu, hδu, hub⟩ := exists_norm_movingField_le H (u := us) hu
  set q : ℝ → PairFields e := fun t => movingField H w t +
    (frameHessian e (H.frame t) (movingField H us t) -
      dampedTerm H d t (hA t) (movingField H us t))
  have hfam := isSmoothFamily_movingField H us
  have hq₁ : ∀ t z, HasDerivAt (fun s => movingField H us s z) (q t z) t :=
    hasDerivAt_movingField_damped H hA hd (w := w) fun _ => rfl
  have hq : ∀ t z, deriv (fun s => movingField H us s z) t = q t z := fun t z => (hq₁ t z).deriv
  have hfam' := contMDiff_timeDeriv hfam
  have hdq : ∀ t z, HasDerivAt (fun s => q s z)
      (deriv (fun s => deriv (fun r => movingField H us r z) s) t) t := fun t z => by
    simpa only [hq] using ((contDiff_time hfam' z).differentiable (by simp) t).hasDerivAt
  have hw : ∀ t, HasDerivAt (fun s => toCompletion (movingField H us s))
      (q t : Completion (PairFields e)) t := fun t =>
    (Completion.toComplL (𝕜 := ℝ) (E := PairFields e)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_field hq₁ hdq (contMDiff_timeDeriv hfam').continuous t)
  have h0 := integral_inner_eq_zero_of_reversed hadj hδ hdec hx hw (C := Cu * N)
    (fun t => by
      rw [toCompletion_apply, Completion.norm_coe]
      exact hnorm hCu fun z => (hub t z).trans
        (mul_le_of_le_one_right hCu (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))))
    (fun t => (movingField H w t : Completion (PairFields e))) fun t => by
      simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
        hB, q, Completion.coe_add, Completion.coe_sub]
      abel
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans h0
  show _ = ⟪(movingField H w t : Completion (PairFields e)), x (-t)⟫
  rw [← hcx, Completion.inner_coe, FrameFields.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show pairInner _ _ z = _
  simp only [movingField, frameFields_apply]
  rw [real_inner_smul_left, Submodule.coe_inner,
    ← pairVec_toPair, ← pairVec_toPair, toPair_smoothField, toPair_smoothField, inner_pairVec]
  simp [pairInner, w, real_inner_smul_right, mul_add, Finset.mul_sum]

omit [T2Space M] in
/-- A reversed solution whose section times the root of the density vanishes is zero. -/
theorem eq_zero_of_rootDensity_smul_eq_zero {x : ℝ →ᵇ Completion (PairFields e)} {c : smoothPaths M}
    (hcx : ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t))
    (hzero : (fun t => ((fun z => rootDensity e (H.frame t) z • ((c : PairPath M) t).1 z),
      fun a z => rootDensity e (H.frame t) z • ((c : PairPath M) t).2 a z)) = 0) : x = 0 := by
  refine BoundedContinuousFunction.ext fun t => ?_
  have h := hcx (-t)
  rw [neg_neg] at h
  rw [← h, show smoothField e c (-t) = 0 from toPair_injective ?_, Completion.coe_zero]
  · rfl
  rw [toPair_smoothField, map_zero]
  have hp := congrFun hzero (-t)
  refine Prod.ext (funext fun z => ?_) (funext fun a => funext fun z => ?_)
  · simpa [(rootDensity_pos e (H.frame (-t)) z).ne'] using congrFun (congrArg Prod.fst hp) z
  · simpa [(rootDensity_pos e (H.frame (-t)) z).ne'] using
      congrFun (congrFun (congrArg Prod.snd hp) a) z

/-- **The reversed equation has no section.**  Along a solution with onto 1-form row a decaying
section whose fields, reversed in time, solve the moving equation with the adjoint of the damped
term is zero, if the damping grows at most at the rate of itself times the trace of the velocity
of the frames. -/
theorem eq_zero_of_damped_reversed_section {α β : Form M} (hA : H.IsFlowLine α β A)
    (hrow : ∀ w ∈ sections e, ∃ u ∈ sections e, ∀ t, (H.linearizedOperator A u t).2 = (w t).2)
    (hD : ∀ u ∈ sections e, H.linearizedOperator A u ∈ smoothPaths M) {d : ℝ → ℝ}
    (hd : ContDiff ℝ ∞ d) (hrate : ∀ t x, deriv d t ≤ d t * (pathVelocity e H.frame t x).trace)
    (hdb : ∃ Q, ∀ t, |d t| ≤ Q)
    {B B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (dampedTerm H d t (hA.1 t) v : Completion (PairFields e)))
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x)
    {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hcx : ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t)) : x = 0 :=
  eq_zero_of_rootDensity_smul_eq_zero H hcx <| homotopy_eq_zero_of_damped_orthogonal H hA hrow
    (fun t => (hd.differentiable (by simp) t).hasDerivAt) (hd.continuous_deriv (by simp)) hrate hdb
    (rootDensity_smul_mem_sections H hc) fun _ hu =>
      integral_pairInner_damped_eq_zero_of_reversed H hA.1 hD hd hB hadj hx hc hcx hu

/-- **The undamped reversed equation has no section** for regular interpolating data. -/
theorem eq_zero_of_reversed_section {α β : Form M} (hα : α ∈ criticalSet P π)
    (hβ : β ∈ criticalSet P' π') (hA : H.IsFlowLine α β A) (hreg : H.IsRegular)
    (hD : ∀ u ∈ sections e, H.linearizedOperator A u ∈ smoothPaths M)
    {B B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hA.1 t) v : Completion (PairFields e)))
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x)
    {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hcx : ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t)) : x = 0 :=
  eq_zero_of_damped_reversed_section H hA (fun w hw => hreg α hα β hβ A hA w hw) hD (d := 0)
    contDiff_const (fun _ _ => by simp) ⟨0, fun _ => by simp⟩
    (fun t v => by simp [hB, dampedTerm]) hadj hx hc hcx

end FarTopology.InstantonClosed.Cylinder
