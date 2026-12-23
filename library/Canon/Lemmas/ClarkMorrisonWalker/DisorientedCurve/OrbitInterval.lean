/-
Orbits of positive flows as intervals.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.PositiveFlow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Orbits as intervals

An orbit of a positive flow that leads from a source to a sink is the inside of an interval, smooth
up to its ends: in the coordinates around the marks the flow is exponential, and the time is the
logarithm of `t / (1 - t)`.

## Main result

* `ClarkMorrisonWalker.DisorientedCurve.PositiveFlow.exists_interval`
-/

open Set Filter Function Topology Module Manifold
open scoped ContDiff

noncomputable section

namespace ClarkMorrisonWalker.DisorientedCurve

variable {X : DisorientedCurve}

/-- Equal vectors at equal points point to the same side. -/
theorem PointsToSide.congr {x y : X.carrier} {w : TangentSpace (𝓡 1) x} {w' : TangentSpace (𝓡 1) y}
    {b : Bool} (h : X.PointsToSide y w' b) (hxy : x = y)
    (hw : (w : EuclideanSpace ℝ (Fin 1)) = (w' : EuclideanSpace ℝ (Fin 1))) :
    X.PointsToSide x w b := by
  subst hxy
  obtain rfl : w = w' := hw
  exact h

/-- A multiple of a vector that points to the side of the fringe. -/
theorem PointsToSide.smul {x : X.carrier} {w : TangentSpace (𝓡 1) x} (h : X.PointsToSide x w true)
    {b : Bool} {r : ℝ} (hr : 0 < (if b then 1 else -1) * r) : X.PointsToSide x (r • w) b := by
  obtain ⟨hx, h⟩ := h
  obtain ⟨φ, -, -, hφ, -⟩ := X.exists_coordinate_of_mem hx
  refine ⟨hx, ?_⟩
  have h1 : (if b then r • w else -(r • w)) = ((if b then 1 else -1) * r) • w := by
    cases b <;> simp
  rw [h1, hφ, mem_ofPred_eq, map_smul]
  rw [hφ] at h
  exact mul_pos hr h

/-- A positive multiple of a positive vector, at an equal point. -/
theorem IsPositive.smul_congr {x y : X.carrier} {w : TangentSpace (𝓡 1) x}
    {w' : TangentSpace (𝓡 1) y} (h : X.IsPositive y w') {r : ℝ} (hr : 0 < r) (hxy : x = y)
    (hw : (w : EuclideanSpace ℝ (Fin 1)) = r • (w' : EuclideanSpace ℝ (Fin 1))) :
    X.IsPositive x w := by
  subst hxy
  obtain rfl : w = r • w' := hw
  exact h.smul hr

theorem exp_log_sub_log_one_sub {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.exp (Real.log t - Real.log (1 - t)) = t / (1 - t) := by
  rw [Real.exp_sub, Real.exp_log ht.1, Real.exp_log (sub_pos.2 ht.2)]

theorem pointsToSide_neg {x : X.carrier} {w : TangentSpace (𝓡 1) x} {b : Bool} :
    X.PointsToSide x (-w) b ↔ X.PointsToSide x w (!b) := by
  cases b <;> simp [PointsToSide]

namespace PositiveFlow

variable (P : X.PositiveFlow)

/-- A curve that runs along the coordinate around a mark is smooth at the mark, and its velocity
points to one of the sides. -/
theorem contMDiffWithinAt_and_pointsToSide {m : X.mark} {γ : ℝ → X.carrier} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g t₀) (hg0 : g t₀ = 0) {b : Bool}
    (hb : 0 < (if b then 1 else -1) * deriv g t₀)
    (hγ : γ =ᶠ[𝓝[Icc 0 1] t₀] fun t => P.curve m (g t)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ (Icc 0 1) t₀ ∧
      X.PointsToSide (γ t₀) (X.velocity γ t₀) b := by
  have h0 : γ t₀ = P.curve m (g t₀) := hγ.self_of_nhdsWithin ht₀
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (P.curve m) (g t₀) := by
    rw [hg0]
    exact (P.isMarkCurve m).contMDiffOn.contMDiffAt (Ioo_mem_nhds (by norm_num) one_pos)
  refine ⟨((hc.comp t₀ hg.contMDiffAt).contMDiffWithinAt).congr_of_eventuallyEq hγ h0, ?_⟩
  have h1 := (hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp t₀
    (hg.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.hasMFDerivAt
  have h2 := (h1.hasMFDerivWithinAt (s := Icc 0 1)).congr_of_eventuallyEq hγ h0
  have h3 := h2.mfderivWithin (uniqueDiffOn_Icc_zero_one t₀ ht₀).uniqueMDiffWithinAt
  refine ((P.isMarkCurve m).pointsToSide.smul hb).congr (h0.trans (congrArg _ hg0)) ?_
  let D : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (P.curve m) s
  have h4 : (D (g t₀)) ((1 : ℝ) • deriv g t₀) = deriv g t₀ • D 0 1 := by
    rw [hg0, one_smul, ← map_smul, smul_eq_mul, mul_one]
  exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L 1) h3).trans h4

/-- **An orbit from a source to a sink is the inside of an interval**, smooth up to its ends. -/
theorem exists_interval {m m' : X.mark} (hm : P.sign m = 1) (hm' : P.sign m' = -1) {b b' : Bool}
    {t₁ s₁ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1) (h : P.flow t₁ (P.ray m b (1 / 2)) = P.ray m' b' s₁) :
    ∃ γ : ℝ → X.carrier, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ (Icc 0 1) ∧ γ 0 = m ∧ γ 1 = m' ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, γ t = P.flow (Real.log t - Real.log (1 - t)) (P.ray m b (1 / 2)) ∧
        X.IsPositive (γ t) (X.velocity γ t)) ∧
      X.PointsToSide (γ 0) (X.velocity γ 0) b ∧ X.PointsToSide (γ 1) (-X.velocity γ 1) b' := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let γ : ℝ → X.carrier := fun t => if t ≤ 0 then m else if 1 ≤ t then m' else
    P.flow (Real.log t - Real.log (1 - t)) (P.ray m b (1 / 2))
  have hγ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      γ t = P.flow (Real.log t - Real.log (1 - t)) (P.ray m b (1 / 2)) := by
    simp only [γ, ht.1.not_ge, ht.2.not_ge, if_false]
  have hγ0 : γ 0 = m := if_pos le_rfl
  have hγ1 : γ 1 = m' := by simp [γ]
  -- near the source
  have h0 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ (Icc 0 1) 0 ∧
      X.PointsToSide (γ 0) (X.velocity γ 0) b := by
    refine P.contMDiffWithinAt_and_pointsToSide (m := m) (by simp)
      (g := fun t => (if b then 1 else -1) * (1 / 2 * (t / (1 - t)))) (contDiffAt_const.mul
        (contDiffAt_const.mul (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (by simp))))
      (by simp) ?_ ?_
    · have h1 : HasDerivAt (fun t : ℝ => t / (1 - t)) 1 0 := ((hasDerivAt_id' (0 : ℝ)).div
        ((hasDerivAt_id' (0 : ℝ)).const_sub 1) (by simp)).congr_deriv (by simp)
      rw [((h1.const_mul (1 / 2)).const_mul (if b then 1 else -1)).deriv]
      cases b <;> norm_num
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_half_pos)] with
        t ht ht'
      rcases ht.1.eq_or_lt with rfl | ht0
      · rw [hγ0]
        simpa using (P.isMarkCurve m).zero.symm
      · have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, by linarith [show t < 1 / 2 from ht']⟩
        rw [hγ ht1, P.flow_ray m b h2, hm, one_mul, exp_log_sub_log_one_sub ht1]
        · rfl
        · rw [hm, one_mul]
          exact sub_nonpos.2 (Real.log_le_log ht0 (by linarith [show t < 1 / 2 from ht']))
  -- near the sink
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ (Icc 0 1) 1 ∧
      X.PointsToSide (γ 1) (X.velocity γ 1) !b' := by
    refine P.contMDiffWithinAt_and_pointsToSide (m := m') (by simp)
      (g := fun t => (if b' then 1 else -1) * (s₁ * (Real.exp t₁ * ((1 - t) / t))))
      (contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_const.mul
        ((contDiffAt_const.sub contDiffAt_id).div contDiffAt_id (by simp))))) (by simp) ?_ ?_
    · have h1 : HasDerivAt (fun t : ℝ => (1 - t) / t) (-1) 1 := (((hasDerivAt_id' (1 : ℝ)).const_sub
        1).div (hasDerivAt_id' (1 : ℝ)) (by simp)).congr_deriv (by simp)
      rw [(((h1.const_mul (Real.exp t₁)).const_mul s₁).const_mul (if b' then 1 else -1)).deriv]
      have h3 := mul_pos hs₁.1 (Real.exp_pos t₁)
      cases b' <;> simp [h3]
    · have h3 : ∀ᶠ t in 𝓝 (1 : ℝ), Real.exp t₁ * (1 - t) < t :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_id (by simp)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3,
        nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)] with t ht ht' ht0
      rcases ht.2.eq_or_lt with rfl | ht1
      · rw [hγ1]
        simpa using (P.isMarkCurve m').zero.symm
      · have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
        have h4 : t₁ ≤ Real.log t - Real.log (1 - t) := by
          rw [← Real.exp_le_exp, exp_log_sub_log_one_sub htI, le_div_iff₀ (sub_pos.2 ht1)]
          exact ht'.le
        rw [hγ htI, ← sub_add_cancel (Real.log t - Real.log (1 - t)) t₁, P.flow_add, h,
          P.flow_ray m' b' hs₁, hm', neg_one_mul, neg_sub, Real.exp_sub,
          exp_log_sub_log_one_sub htI, div_div_eq_mul_div, mul_div_assoc]
        · rfl
        · rw [hm', neg_one_mul]
          exact neg_nonpos.2 (sub_nonneg.2 h4)
  -- between
  have hI {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ t ∧
      X.IsPositive (γ t) (X.velocity γ t) := by
    have h3 : γ =ᶠ[𝓝 t] fun t => P.flow (Real.log t - Real.log (1 - t)) (P.ray m b (1 / 2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht using hγ ht
    have h4 := (Real.hasDerivAt_log ht.1.ne').sub (((hasDerivAt_id' t).const_sub 1).log
      (sub_pos.2 ht.2).ne')
    have h5 : ContDiffAt ℝ ∞ (fun t => Real.log t - Real.log (1 - t)) t :=
      (contDiffAt_id.log ht.1.ne').sub
        ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.2 ht.2).ne')
    have h6 := (P.isMIntegralCurve (P.ray m b (1 / 2)) (Real.log t - Real.log (1 - t))).comp t
      h4.hasFDerivAt.hasMFDerivAt
    refine ⟨((contMDiff_of_isMIntegralCurve (n := ⊤) (P.isMIntegralCurve _)
      P.contMDiff_field).contMDiffAt.comp t h5.contMDiffAt).congr_of_eventuallyEq h3, ?_⟩
    have h7 := (h6.congr_of_eventuallyEq h3).hasMFDerivWithinAt (s := Icc 0 1) |>.mfderivWithin
      (uniqueDiffOn_Icc_zero_one t ⟨ht.1.le, ht.2.le⟩).uniqueMDiffWithinAt
    refine (P.isPositive_field _ ?_).smul_congr (r := t⁻¹ - -1 / (1 - t)) ?_ (hγ ht)
      ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L 1) h7).trans ?_)
    · exact fun h8 => P.isRayFlow.source_notMem (⟨m, hm⟩, b) _ h2 (P.isRayFlow.mem_of_mem _ _ h8)
    · have h8 := inv_pos.2 ht.1
      have h9 := div_neg_of_neg_of_pos (neg_one_lt_zero (R := ℝ)) (sub_pos.2 ht.2)
      linarith
    · exact congrArg (fun r : ℝ => r • (P.field _ : EuclideanSpace ℝ (Fin 1))) (one_smul ℝ _)
  refine ⟨γ, fun t ht => ?_, hγ0, hγ1, fun t ht => ⟨hγ ht, (hI ht).2⟩, h0.2,
    pointsToSide_neg.2 h1.2⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact h0.1
  · rcases ht.2.eq_or_lt with rfl | ht1
    · exact h1.1
    · exact (hI ⟨ht0, ht1⟩).1.contMDiffWithinAt

end PositiveFlow

end ClarkMorrisonWalker.DisorientedCurve
