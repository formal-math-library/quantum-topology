/-
The solid angle of a closed curve modulo `4π`, and the integrality of the Gauss linking integral.
-/
import Canon.Lemmas.Analysis.GaussLinking.MonopoleCurl
import Canon.Lemmas.Analysis.GaussLinking.AvoidDirection
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The solid angle of a closed curve and the integrality of the Gauss linking integral

Let `K` be a closed continuously differentiable curve in `ℝ × ℝ × ℝ`.  Seen from a point `x` off
the curve, `K` subtends a solid angle that is defined modulo `4π`:
`GaussLinking.solidAngle T K x` is the class in `AddCircle (4π)` of the integral along `K - x` of
a monopole potential whose half-line misses the curve.  Two such potentials give integrals that
differ by an integer multiple of `4π` (`GaussLinking.exists_int_integral_monopole_sub`), so the
class does not depend on the potential (`GaussLinking.solidAngle_eq_coe`).

* `GaussLinking.continuousOn_solidAngle`: the solid angle is a continuous map from the complement
  of the curve to `AddCircle (4π)`.
* `GaussLinking.coe_integral_gaussIntegrand_eq_solidAngle_sub`: along a continuously
  differentiable curve `γ` in the complement of `K`, the increment of the solid angle from
  `γ v₀` to `γ v` is the class of the integral of the Gauss integrand over `[0, T] × [v₀, v]`.
* `GaussLinking.exists_int_gaussLinking`: for two disjoint closed curves the Gauss linking
  integral is an integer multiple of `4π`, since the solid angle returns to its value.

The second statement is proved by integrating the Gauss integrand over the rectangles
`[0, T] × [0, v]`.  Near every value of `v` one monopole potential is defined along all the
closed curves `u ↦ K u - γ v`, so that the integral over a thin strip is a difference of integrals
of that potential (`GaussLinking.integral_gaussIntegrand_strip`); hence the integral over
`[0, T] × [0, v]` minus the solid angle at `γ v` is a locally constant function of `v`.
-/

open MeasureTheory Set

namespace GaussLinking

/-- The solid angle under which the closed curve `K`, run over one period `[0, T]`, is seen from
the point `x`, modulo `4π`: the class of the integral along `u ↦ K u - x` of the monopole
potential of a unit vector `n` whose opposite half-line misses that curve.  The class does not
depend on `n` (`GaussLinking.solidAngle_eq_coe`); it is set to `0` when there is no such `n`, for
instance when `x` lies on the curve. -/
noncomputable def solidAngle (T : ℝ) (K : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    AddCircle (4 * Real.pi) :=
  open Classical in
  if h : ∃ n : ℝ × ℝ × ℝ, dot3 n n = 1 ∧
      ∀ u, 0 < Real.sqrt (dot3 (K u - x) (K u - x)) + dot3 n (K u - x) then
    ((∫ u in (0:ℝ)..T, monopole h.choose (K u - x) (deriv K u) : ℝ) : AddCircle (4 * Real.pi))
  else 0

/-- The solid angle of a closed curve, computed with any monopole potential that is defined along
the curve. -/
theorem solidAngle_eq_coe {K : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hK : ContDiff ℝ 1 K) (hT : K T = K 0)
    {x n : ℝ × ℝ × ℝ} (hn : dot3 n n = 1)
    (hg : ∀ u, 0 < Real.sqrt (dot3 (K u - x) (K u - x)) + dot3 n (K u - x)) :
    solidAngle T K x =
      ((∫ u in (0:ℝ)..T, monopole n (K u - x) (deriv K u) : ℝ) : AddCircle (4 * Real.pi)) := by
  have h : ∃ n : ℝ × ℝ × ℝ, dot3 n n = 1 ∧
      ∀ u, 0 < Real.sqrt (dot3 (K u - x) (K u - x)) + dot3 n (K u - x) := ⟨n, hn, hg⟩
  rw [solidAngle, dif_pos h]
  have hk := exists_int_integral_monopole_sub (x := fun u => K u - x) (T := T)
    (hK.sub contDiff_const) (by simp only [hT]) h.choose_spec.1 hn h.choose_spec.2 hg
  simp only [deriv_sub_const] at hk
  obtain ⟨k, hk⟩ := hk
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by rw [zsmul_eq_mul, hk]⟩

/-- Over a period of length `0` the solid angle vanishes. -/
theorem solidAngle_zero (K : ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) : solidAngle 0 K x = 0 := by
  unfold solidAngle
  split_ifs <;> simp

/-- A periodic curve with a nonzero period has a positive period. -/
theorem exists_pos_periodic {K : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : T ≠ 0)
    (hp : Function.Periodic K T) : ∃ T', 0 < T' ∧ Function.Periodic K T' := by
  rcases hT.lt_or_gt with h | h
  · exact ⟨-T, by linarith, hp.neg⟩
  · exact ⟨T, h, hp⟩

/-- The first coordinate vector is a unit vector. -/
theorem dot3_e₁ : dot3 ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) = 1 := by
  simp [dot3]

/-- **Continuity of the solid angle.** The solid angle of a closed continuously differentiable
curve, modulo `4π`, is a continuous function on the complement of the curve. -/
theorem continuousOn_solidAngle {K : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K T) : ContinuousOn (solidAngle T K) {x | ∀ u, K u ≠ x} := by
  rcases eq_or_ne T 0 with rfl | hT
  · have h0 : solidAngle 0 K = fun _ => 0 := funext fun x => solidAngle_zero K x
    rw [h0]
    exact continuousOn_const
  obtain ⟨T', hT', hp'⟩ := exists_pos_periodic hT hp
  have hT0 : K T = K 0 := by simpa using hp 0
  intro x₀ hx₀
  -- a direction that is good at `x₀`, hence near `x₀`
  obtain ⟨n, hn, hg, -, -⟩ := exists_good_direction (x := fun u => K u - x₀)
    (hK.sub contDiff_const) (fun u => sub_ne_zero.2 (hx₀ u)) dot3_e₁ dot3_e₁
  set U : Set (ℝ × ℝ × ℝ) :=
    {x | ∀ u, 0 < Real.sqrt (dot3 (K u - x) (K u - x)) + dot3 n (K u - x)} with hU
  have hUn : U ∈ nhds x₀ :=
    eventually_good_direction (c₂ := fun x : ℝ × ℝ × ℝ => x) hT' hK.continuous continuous_id
      hp' hg
  -- on `U` the solid angle is the class of one integral, continuous in `x`
  have hcont : ContinuousOn (fun x => ∫ u in (0:ℝ)..T, monopole n (K u - x) (deriv K u)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : U) u => monopole n (K u - x.1) (deriv K u))
      (continuous_monopole (α := U × ℝ)
        ((hK.continuous.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst))
        ((hK.continuous_deriv le_rfl).comp continuous_snd) fun p => p.1.2 p.2) 0 T
  have h1 : ContinuousAt (fun x => ((∫ u in (0:ℝ)..T, monopole n (K u - x) (deriv K u) : ℝ) :
      AddCircle (4 * Real.pi))) x₀ :=
    ((AddCircle.continuous_mk' _).comp_continuousOn hcont).continuousAt hUn
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [hUn] with x hx
  exact (solidAngle_eq_coe hK hT0 hn hx).symm

/-- **The increment of the solid angle along a curve.** Let `K` be a closed continuously
differentiable curve of period `T` and `γ` a continuously differentiable curve that does not meet
it.  Then, modulo `4π`, the solid angle of `K` seen from `γ v` minus the solid angle seen from
`γ v₀` is the integral of the Gauss integrand of `K` and `γ` over `[0, T] × [v₀, v]`. -/
theorem coe_integral_gaussIntegrand_eq_solidAngle_sub {K γ : ℝ → ℝ × ℝ × ℝ} {T : ℝ}
    (hK : ContDiff ℝ 1 K) (hγ : ContDiff ℝ 1 γ) (hp : Function.Periodic K T)
    (hne : ∀ u t, K u ≠ γ t) (v₀ v : ℝ) :
    ((∫ u in (0:ℝ)..T, ∫ t in v₀..v, gaussIntegrand (deriv K u) (deriv γ t) (K u - γ t) : ℝ) :
        AddCircle (4 * Real.pi)) = solidAngle T K (γ v) - solidAngle T K (γ v₀) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp [solidAngle_zero]
  obtain ⟨T', hT', hp'⟩ := exists_pos_periodic hT hp
  have hT0 : K T = K 0 := by simpa using hp 0
  have hKc := continuous_gaussIntegrand_of_contDiff hK hγ hne
  -- the integral over `[0, T] × [0, v]`
  set Φ : ℝ → ℝ := fun v => ∫ u in (0:ℝ)..T, ∫ t in (0:ℝ)..v,
    gaussIntegrand (deriv K u) (deriv γ t) (K u - γ t) with hΦ
  have hint : ∀ w, Continuous fun u => ∫ t in (0:ℝ)..w,
      gaussIntegrand (deriv K u) (deriv γ t) (K u - γ t) := fun w =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hKc 0 w
  have hKu : ∀ u, Continuous fun t =>
      gaussIntegrand (deriv K u) (deriv γ t) (K u - γ t) := fun u =>
    hKc.comp (continuous_const.prodMk continuous_id)
  have hsub : ∀ w₀ w, Φ w - Φ w₀ = ∫ u in (0:ℝ)..T, ∫ t in w₀..w,
      gaussIntegrand (deriv K u) (deriv γ t) (K u - γ t) := by
    intro w₀ w
    simp only [hΦ]
    rw [← intervalIntegral.integral_sub ((hint w).intervalIntegrable 0 T)
      ((hint w₀).intervalIntegrable 0 T)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact intervalIntegral.integral_interval_sub_left ((hKu u).intervalIntegrable 0 w)
      ((hKu u).intervalIntegrable 0 w₀)
  -- the class of `Φ v` minus the solid angle at `γ v` is locally constant, hence constant
  set F : ℝ → AddCircle (4 * Real.pi) := fun v => (Φ v : AddCircle _) - solidAngle T K (γ v)
    with hF
  have hloc : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w₀
    obtain ⟨n, hn, δ, hδ, hgood⟩ :=
      exists_good_direction_nhds hK hγ.continuous hT' hp' hne w₀
    have hball : ∀ᶠ w in nhds w₀, |w - w₀| < δ := by
      filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w hw
      simpa [Real.dist_eq] using hw
    filter_upwards [hball] with w hw
    have hstrip : Φ w - Φ w₀ = (∫ u in (0:ℝ)..T, monopole n (K u - γ w) (deriv K u))
        - ∫ u in (0:ℝ)..T, monopole n (K u - γ w₀) (deriv K u) := by
      rw [hsub]
      refine integral_gaussIntegrand_strip hK hγ hp hne hn fun t ht u => ?_
      refine hgood t (lt_of_le_of_lt ?_ hw) u
      rcases le_total w₀ w with h | h
      · rw [uIcc_of_le h] at ht
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
        linarith [ht.2]
      · rw [uIcc_of_ge h] at ht
        rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
        linarith [ht.1]
    simp only [hF]
    rw [solidAngle_eq_coe hK hT0 hn (hgood w hw),
      solidAngle_eq_coe hK hT0 hn (hgood w₀ (by simpa using hδ)),
      ← AddCircle.coe_sub, ← AddCircle.coe_sub]
    congr 1
    linarith
  have hconst : F v = F v₀ := hloc.apply_eq_of_preconnectedSpace v v₀
  simp only [hF] at hconst
  rw [← hsub, AddCircle.coe_sub]
  rw [sub_eq_iff_eq_add] at hconst
  rw [hconst]
  abel

/-- **Integrality of the Gauss linking integral.** The Gauss linking integral of two disjoint
continuously differentiable curves with a common period `T` is an integer multiple of `4π`. -/
theorem exists_int_gaussLinking {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (h₁ : ContDiff ℝ 1 c₁)
    (h₂ : ContDiff ℝ 1 c₂) (hp₁ : Function.Periodic c₁ T) (hp₂ : Function.Periodic c₂ T)
    (hne : ∀ s t, c₁ s ≠ c₂ t) : ∃ k : ℤ, gaussLinking T c₁ c₂ = 4 * Real.pi * k := by
  have h := coe_integral_gaussIntegrand_eq_solidAngle_sub h₁ h₂ hp₁ hne 0 T
  have hT₂ : c₂ T = c₂ 0 := by simpa using hp₂ 0
  rw [hT₂, sub_self, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul] at hk
  unfold gaussLinking
  rw [← hk]
  ring

end GaussLinking
