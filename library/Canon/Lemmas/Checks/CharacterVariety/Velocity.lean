/-
The velocity of a path of representations as the first order term of an exponential.
-/
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Lemmas.Goldman.LieGroup.LieAlgebraLink
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The first order term of a path of representations

Goldman finds the tangent vector `u` of a path `φ_t` of representations by writing
`φ_t x = exp (t u x + O(t²)) φ x` for every `x` (page 203, formula (1.1)).  This determines `u`,
and it is `Goldman.velocity`.

## Main results

* `Checks.PathVelocity.eq_velocity_iff_exp`: for a Lie group with an exponential map.
* `Checks.PathVelocity.eq_velocity_iff_exp_units`: for the units of a Banach algebra.
-/

open Asymptotics Filter LieGroup.ChartCalculus Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.PathVelocity

open Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth curve differs from its linear part by a term of second order. -/
theorem isBigO_sub_linear {w : ℝ → E} (hw : ContDiffAt ℝ 2 w 0) :
    (fun t => w t - w 0 - t • deriv w 0) =O[𝓝 0] fun t => t ^ 2 := by
  have hd : DifferentiableAt ℝ (deriv w) 0 :=
    (ContDiffAt.derivWithin (m := 1) hw (by norm_num)).differentiableAt (by simp)
  obtain ⟨C, hC⟩ := hd.isBigO_sub.bound
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ w t := by
    filter_upwards [hw.eventually (by simp)] with t ht
    exact ht.differentiableAt (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hC.and hev)
  refine IsBigO.of_bound (max C 0) (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => ?_⟩)
  have hsub : ∀ s ∈ Metric.closedBall (0 : ℝ) |t|, |s| ≤ |t| := fun s hs => by simpa using hs
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Metric.closedBall (0 : ℝ) |t|)
    (f := fun s => w s - s • deriv w 0) (f' := fun s => deriv w s - deriv w 0)
    (C := max C 0 * |t|) (x := 0) (y := t)
    (fun s hs => ((hball
      ((by simpa using hsub s hs : dist s 0 ≤ dist t 0).trans_lt ht)).2.hasDerivAt.sub
        (by simpa using (hasDerivAt_id s).smul_const (deriv w 0))).hasDerivWithinAt)
    (fun s hs => ?_) (convex_closedBall _ _) (by simp) (by simp)
  · have h0 : w t - t • deriv w 0 - (w 0 - (0 : ℝ) • deriv w 0) = w t - w 0 - t • deriv w 0 := by
      rw [zero_smul]
      abel
    rw [h0, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq] at h
    rwa [norm_pow, Real.norm_eq_abs]
  · refine (hball ((by simpa using hsub s hs : dist s 0 ≤ dist t 0).trans_lt ht)).1.trans ?_
    rw [sub_zero, Real.norm_eq_abs]
    exact mul_le_mul (le_max_left _ _) (hsub s hs) (abs_nonneg s) (le_max_right _ _)

variable [CompleteSpace E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π]

/-- **Goldman's velocity** (formula (1.1)): let `e` be the exponential map of the Lie group `G`.
The velocity of a path `φ_t` of representations is the one `u` with
`φ_t x = e (t u x + O(t²)) φ x` for `t` near `0`, for every `x`. -/
theorem eq_velocity_iff_exp {c : ℝ → (π →* G)} (hc : IsSmoothCurve 𝓘(ℝ, E) c)
    {e : E → G} (he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e 0)
    (hadd : ∀ (X : E) (s t : ℝ), e ((s + t) • X) = e (s • X) * e (t • X))
    (hexp : ∀ X : E, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => e (t • X)) 0 (1 : ℝ) = X)
    (u : π → GroupLieAlgebra 𝓘(ℝ, E) G) :
    u = velocity 𝓘(ℝ, E) c ↔ ∀ γ, ∃ r : ℝ → E, (r =O[𝓝 0] fun t => t ^ 2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), c t γ = e (t • @id E (u γ) + r t) * c 0 γ := by
  have h0 : e 0 = 1 := by simpa using hadd 0 0 0
  -- the exponential map in the chart at the identity
  have hF : ContDiffAt ℝ ∞ (fun X => chart 𝓘(ℝ, E) G (e X)) 0 :=
    contDiffAt_chart_comp_of_eq_one _ he h0
  have hF' : HasFDerivAt (fun X => chart 𝓘(ℝ, E) G (e X))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := by
    refine (hF.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun X => ?_)
    have hline : HasDerivAt (fun t : ℝ => t • X) X 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
    have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => e (t • X)) 0 :=
      ContMDiffAt.comp (g := e) 0 (by simpa using he)
        (contDiff_id.smul contDiff_const).contDiffAt.contMDiffAt
    have h1 := DFunLike.congr_fun (mfderiv_eq_fderiv_chart 𝓘(ℝ, E)
      (hcurve.mdifferentiableAt (by simp)) (y := 1) (by simpa using h0)) (1 : ℝ)
    refine Eq.trans ?_ (h1.symm.trans (hexp X))
    have h2 : HasDerivAt (fun t : ℝ => chart 𝓘(ℝ, E) G (e (t • X))) _ 0 :=
      (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    exact h2.deriv.symm
  refine funext_iff.trans (forall_congr' fun γ => ?_)
  -- the path translated to the identity
  set y : ℝ → G := fun t => c t γ * (c 0 γ)⁻¹ with hy
  have hy0 : y 0 = 1 := mul_inv_cancel _
  have hys : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ y 0 := (hc.contMDiffAt γ).mul contMDiffAt_const
  have hz : ContDiffAt ℝ ∞ (fun t => chart 𝓘(ℝ, E) G (y t)) 0 :=
    contDiffAt_chart_comp_of_eq_one _ hys hy0
  have hvel : velocity 𝓘(ℝ, E) c γ = deriv (fun t => chart 𝓘(ℝ, E) G (y t)) 0 :=
    DFunLike.congr_fun (mfderiv_eq_fderiv_chart 𝓘(ℝ, E) (hys.mdifferentiableAt (by simp)) hy0)
      (1 : ℝ)
  constructor
  · intro hu
    obtain ⟨L, hLs, hL0, hLd, hLr⟩ : ∃ L : E → E, ContDiffAt ℝ ∞ L (chart 𝓘(ℝ, E) G (y 0)) ∧
        L (chart 𝓘(ℝ, E) G (y 0)) = 0 ∧
        HasFDerivAt L (ContinuousLinearMap.id ℝ E) (chart 𝓘(ℝ, E) G (y 0)) ∧
        ∀ᶠ x in 𝓝 (chart 𝓘(ℝ, E) G (y 0)), chart 𝓘(ℝ, E) G (e (L x)) = x := by
      rw [hy0, ← h0]
      exact ⟨_, hF.to_localInverse hF' (by simp), hF.localInverse_apply_image hF' (by simp),
        (hF.hasStrictFDerivAt' hF' (by simp)).to_localInverse.hasFDerivAt,
        (hF.hasStrictFDerivAt' hF' (by simp)).eventually_right_inverse⟩
    have hw : ContDiffAt ℝ ∞ (fun t => L (chart 𝓘(ℝ, E) G (y t))) 0 := hLs.comp 0 hz
    have hwd : deriv (fun t => L (chart 𝓘(ℝ, E) G (y t))) 0 = @id E (u γ) :=
      (hLd.comp_hasDerivAt 0 (hz.differentiableAt (by simp)).hasDerivAt).deriv.trans
        (hvel.symm.trans hu.symm)
    refine ⟨fun t => L (chart 𝓘(ℝ, E) G (y t)) - t • @id E (u γ), ?_, ?_⟩
    · have h := isBigO_sub_linear (w := fun t => L (chart 𝓘(ℝ, E) G (y t)))
        (by exact_mod_cast contDiffAt_infty.1 hw 2)
      simpa only [hwd, hL0, sub_zero] using h
    · have hes : ContinuousAt (fun t => e (L (chart 𝓘(ℝ, E) G (y t)))) 0 :=
        ContinuousAt.comp (g := e) (by rw [hL0]; exact he.continuousAt) hw.continuousAt
      filter_upwards [hz.continuousAt.eventually hLr,
        eventually_mem_chart 𝓘(ℝ, E) hes (by rw [hL0, h0]),
        eventually_mem_chart 𝓘(ℝ, E) hys.continuousAt hy0] with t ht h1 h2
      rw [add_sub_cancel, (extChartAt 𝓘(ℝ, E) (1 : G)).injOn h1 h2 ht, hy, inv_mul_cancel_right]
  · rintro ⟨r, hr, hev⟩
    have hr' : HasDerivAt r 0 0 := by
      have h := (IsBigO.hasFDerivAt (𝕜 := ℝ) (n := 2) (x₀ := (0 : ℝ)) (f := r)
        (by simpa using hr) one_lt_two).hasDerivAt
      simpa using h
    have hr0 : r 0 = 0 := by
      simpa using hr.eq_zero_imp.self_of_nhds
    have hin : HasDerivAt (fun t : ℝ => t • @id E (u γ) + r t) (@id E (u γ)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (@id E (u γ))).add hr').congr_deriv (by simp)
    have h := (hF'.comp_hasDerivAt_of_eq 0 hin (by simp [hr0])).congr_of_eventuallyEq
      (f₁ := fun t => chart 𝓘(ℝ, E) G (y t)) (by
        filter_upwards [hev] with t ht
        simp [hy, ht])
    exact (hvel.trans h.deriv).symm

/-- The same for the units of a Banach algebra `R`, such as the invertible matrices: here the
exponential is the power series. -/
theorem eq_velocity_iff_exp_units {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {c : ℝ → (π →* Rˣ)} (hc : IsSmoothCurve 𝓘(ℝ, R) c) (u : π → GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    u = velocity 𝓘(ℝ, R) c ↔ ∀ γ, ∃ r : ℝ → R, (r =O[𝓝 0] fun t => t ^ 2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (c t γ : R) = NormedSpace.exp (t • @id R (u γ) + r t) * c 0 γ := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  let e : R → Rˣ := fun X => ⟨NormedSpace.exp X, NormedSpace.exp (-X),
    by rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero],
    by rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]⟩
  have he : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, R) ∞ e :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff_iff_contDiff.2
      (contDiff_iff_contDiffAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt))
  refine (eq_velocity_iff_exp hc he.contMDiffAt (fun X s t => Units.ext ?_) (fun X => ?_) u).trans
    (forall_congr' fun γ => exists_congr fun r => and_congr_right fun _ =>
      eventually_congr (Eventually.of_forall fun t => Units.ext_iff))
  · exact (congrArg NormedSpace.exp (add_smul s t X)).trans (NormedSpace.exp_add_of_commute
      (((Commute.refl X).smul_left s).smul_right t))
  · exact Units.mfderiv_curve_apply_one (by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ))

end Checks.PathVelocity
