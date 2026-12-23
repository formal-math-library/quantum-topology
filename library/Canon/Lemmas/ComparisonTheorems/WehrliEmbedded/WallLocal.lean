/-
A neat surface near a point of the side wall of the solid cylinder.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.Manifold.SmoothRoot
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A cobordism near a point of the side wall

A cobordism in the solid cylinder meets the side wall in the vertical segments over the end points
of its two curves, transversally.  So near a point of such a segment it is a smooth graph: the
angle is a function of the radius and of the level.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.polar p x`: the point with the radius `x.1.1`, the level `x.1.2` and
  the angle `x.2`, measured from the point `p` of the unit circle.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_local_graph`: the graph.
-/

open Set Metric Filter Topology BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- The point of `ℂ × ℝ` with the radius `x.1.1`, the level `x.1.2` and the angle `x.2`, measured
from the point `p` of the unit circle. -/
def polar (p : ℂ) (x : (ℝ × ℝ) × ℝ) : ℂ × ℝ :=
  ((x.1.1 : ℂ) * (p * Complex.exp (x.2 * Complex.I)), x.1.2)

/-- Polar coordinates are smooth. -/
theorem contDiff_polar (p : ℂ) : ContDiff ℝ ∞ (polar p) := by
  have h1 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => ((x.1.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => ((x.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => Complex.exp (x.2 * Complex.I) :=
    (h2.mul contDiff_const).cexp
  exact (h1.mul (contDiff_const.mul h3)).prodMk (contDiff_snd.comp contDiff_fst)

/-- The radius of a point in polar coordinates. -/
theorem norm_polar {p : ℂ} (hp : ‖p‖ = 1) (x : (ℝ × ℝ) × ℝ) : ‖(polar p x).1‖ = |x.1.1| := by
  rw [polar, norm_mul, norm_mul, hp, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- The derivative of polar coordinates in the angle, at the point `p` of the circle. -/
theorem hasDerivAt_polar (p : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => polar p ((1, t), u)) (p * Complex.I, 0) 0 := by
  have h1 : HasDerivAt (fun u : ℝ => ((u : ℝ) : ℂ) * Complex.I) (1 * Complex.I) (0 : ℝ) :=
    Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
  have h2 : HasDerivAt (fun u : ℝ => ((1 : ℝ) : ℂ) * (p * Complex.exp ((u : ℝ) * Complex.I)))
      (p * Complex.I) 0 := by
    have h3 := (h1.cexp.const_mul p).const_mul ((1 : ℝ) : ℂ)
    have e : ((1 : ℝ) : ℂ) * (p * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))) =
        p * Complex.I := by simp
    rwa [e] at h3
  exact h2.prodMk (hasDerivAt_const _ _)

/-- **A cobordism near a point of the side wall.**  Near the point `(p, t₀)`, where `p` is an end
point of the curves, a cobordism is the graph of a smooth function `ψ`: the angle is the value of
`ψ` at the radius and the level. -/
theorem exists_local_graph {B T₀ T₁ : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism B T₀ T₁ C) {p : ℂ}
    (hp : p ∈ B) {t₀ : ℝ} (ht : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ ψ : ℝ × ℝ → ℝ, ψ (1, t₀) = 0 ∧ (∀ᶠ x in 𝓝 ((1 : ℝ), t₀), ContDiffAt ℝ ∞ ψ x) ∧
      ∀ᶠ x in 𝓝 (((1 : ℝ), t₀), (0 : ℝ)), x.1.1 ≤ 1 → x.1.2 ∈ Icc (0 : ℝ) 1 →
        (polar p x ∈ C ↔ ψ x.1 = x.2) := by
  obtain ⟨⟨-, -, -, -, hB⟩, -, -, hsub, hneat, -, -, hw⟩ := hC
  have hpn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hneat (p, t₀) ((hw p t₀ hpn).2 ⟨hp, ht⟩)
  have hpp : p * (starRingEnd ℂ) p = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hpn]; simp
  have hC0 : ∀ q ∈ U, q ∈ C → g q = 0 := fun q hq hqC => (heq.subset ⟨hqC, hq⟩).2.2
  have hd : ∀ q, HasFDerivAt g (fderiv ℝ g q) q := fun q =>
    (hg.differentiable (by simp) q).hasFDerivAt
  -- the differential does not vanish along the circle
  have hne : fderiv ℝ g (p, t₀) (p * Complex.I, 0) ≠ 0 := by
    obtain ⟨v, ⟨hv1, hv2⟩, hne⟩ := hv _ hpU
    have hv1 := hv1 hpn
    have e1 : v.1 = (v.1.im * p.re - v.1.re * p.im) • (p * Complex.I) := by
      have h1 : p.re * p.re + p.im * p.im = 1 := by
        have := congrArg Complex.re hpp
        simpa using this
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        linear_combination (-v.1.re) * h1 + p.re * hv1
      · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        linear_combination (-v.1.im) * h1 + p.im * hv1
    have e2 : fderiv ℝ g (p, t₀) (0, v.2) = 0 := by
      by_cases h01 : t₀ = 0 ∨ t₀ = 1
      · rw [hv2 h01]
        exact map_zero _
      have h2 : HasDerivAt (fun t : ℝ => g (p, t)) (fderiv ℝ g (p, t₀) (0, 1)) t₀ :=
        (hd (p, t₀)).comp_hasDerivAt t₀ ((hasDerivAt_const t₀ p).prodMk (hasDerivAt_id t₀))
      have h3 : ∀ᶠ t in 𝓝 t₀, g (p, t) = 0 := by
        have h4 : Icc (0 : ℝ) 1 ∈ 𝓝 t₀ := Icc_mem_nhds
          (lt_of_le_of_ne ht.1 fun h => h01 (Or.inl h.symm))
          (lt_of_le_of_ne ht.2 fun h => h01 (Or.inr h))
        have h5 : ∀ᶠ t in 𝓝 t₀, (p, t) ∈ U :=
          (Continuous.prodMk_right p).continuousAt.eventually_mem (hU.mem_nhds hpU)
        filter_upwards [h4, h5] with t h6 h7 using hC0 _ h7 ((hw p t hpn).2 ⟨hp, h6⟩)
      have h4 : fderiv ℝ g (p, t₀) (0, 1) = 0 :=
        h2.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq h3)
      have e3 : ((0 : ℂ), v.2) = v.2 • ((0 : ℂ), (1 : ℝ)) := by simp
      rw [e3, map_smul, h4, smul_zero]
    intro h0
    refine hne ?_
    have e3 : v = (v.1.im * p.re - v.1.re * p.im) • (p * Complex.I, (0 : ℝ)) + (0, v.2) := by
      refine Prod.ext ?_ (by simp)
      rw [Prod.fst_add, Prod.smul_fst, add_zero]
      exact e1
    rw [e3, map_add, map_smul, h0, smul_zero, zero_add, e2]
  -- the implicit function
  let x₀ : (ℝ × ℝ) × ℝ := ((1, t₀), 0)
  have hx₀ : polar p x₀ = (p, t₀) := by simp [polar, x₀]
  let Γ : (ℝ × ℝ) × ℝ → ℝ := fun x => g (polar p x)
  have hΓ : ContDiff ℝ ∞ Γ := hg.comp (contDiff_polar p)
  have hΓ0 : Γ x₀ = 0 := by
    show g (polar p x₀) = 0
    rw [hx₀]
    exact hC0 _ hpU ((hw p t₀ hpn).2 ⟨hp, ht⟩)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hdΓ : ∀ x : (ℝ × ℝ) × ℝ, HasDerivAt (fun u => Γ (x.1, u)) (fderiv ℝ Γ x (0, 1)) x.2 :=
    fun x => by
      have h1 : HasFDerivAt Γ (fderiv ℝ Γ x) (x.1, x.2) :=
        (hΓ.differentiable (by simp) x).hasFDerivAt
      exact h1.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
  have hΓne : fderiv ℝ Γ x₀ (0, 1) ≠ 0 := by
    have h1 : HasDerivAt (fun u => Γ (x₀.1, u)) (fderiv ℝ g (p, t₀) (p * Complex.I, 0)) 0 := by
      have h2 := hasDerivAt_polar p t₀
      have h3 : HasFDerivAt g (fderiv ℝ g (p, t₀)) (polar p ((1, t₀), 0)) := by
        rw [show polar p ((1, t₀), 0) = (p, t₀) from hx₀]
        exact hd _
      exact h3.comp_hasDerivAt (0 : ℝ) h2
    rwa [(hdΓ x₀).unique h1]
  have hinv : (fderiv ℝ Γ x₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hΓne),
      ContinuousLinearMap.ext_ring (by simp)⟩
  set ψ := (hΓ.contDiffAt (x := x₀)).implicitFunction hn hinv with hψ
  have hψ0 : ψ (1, t₀) = 0 := (hΓ.contDiffAt (x := x₀)).implicitFunction_apply_self hn hinv
  have hψs : ContDiffAt ℝ ∞ ψ (1, t₀) :=
    (hΓ.contDiffAt (x := x₀)).contDiffAt_implicitFunction hn hinv
  have hiff := (hΓ.contDiffAt (x := x₀)).eventually_apply_eq_iff_implicitFunction hn hinv
  rw [hΓ0] at hiff
  refine ⟨ψ, hψ0, ?_, ?_⟩
  · have h1 : ∀ᶠ x in 𝓝 ((1 : ℝ), t₀), ContinuousAt ψ x :=
      ((hψs.of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx => hx.continuousAt
    have h2 : ∀ᶠ x in 𝓝 ((1 : ℝ), t₀), Γ (x, ψ x) = 0 := by
      have := (hΓ.contDiffAt (x := x₀)).eventually_apply_implicitFunction hn hinv
      rwa [hΓ0] at this
    have h3 : ∀ᶠ x in 𝓝 ((1 : ℝ), t₀), fderiv ℝ Γ (x, ψ x) (0, 1) ≠ 0 := by
      have h4 : ContinuousAt (fun x => fderiv ℝ Γ (x, ψ x) (0, 1)) ((1 : ℝ), t₀) := by
        have h5 : Continuous fun x => fderiv ℝ Γ x (0, 1) :=
          (hΓ.continuous_fderiv (by simp)).clm_apply continuous_const
        exact h5.continuousAt.comp (continuousAt_id.prodMk hψs.continuousAt)
      exact h4.eventually_ne (by rw [hψ0]; exact hΓne)
    filter_upwards [h1, h2.eventually_nhds, h3] with x h4 h5 h6
    rw [← contMDiffAt_iff_contDiffAt]
    refine Manifold.contMDiffAt_root (F := fun u y => Γ (y, u)) (T := ψ) (x := x) ?_
      (hdΓ (x, ψ x)) h6 h4 h5
    exact (hΓ.contMDiff.comp (contMDiff_snd.prodMk_space contMDiff_fst)).contMDiffAt
  · have h1 : ∀ᶠ x in 𝓝 x₀, polar p x ∈ U :=
      (contDiff_polar p).continuous.continuousAt.eventually_mem (hU.mem_nhds (by rwa [hx₀]))
    have h2 : ∀ᶠ x in 𝓝 x₀, 0 < x.1.1 :=
      (continuous_fst.comp continuous_fst).continuousAt.eventually_mem
        (Ioi_mem_nhds (show (0 : ℝ) < x₀.1.1 from one_pos))
    filter_upwards [hiff, h1, h2] with x h3 h4 h5 h6 h7
    refine Iff.trans ⟨fun h => hC0 _ h4 h, fun h => ?_⟩ h3
    have h8 : polar p x ∈ solidCylinder :=
      ⟨mem_closedBall_zero_iff.2 (by rwa [norm_polar hpn, abs_of_pos h5]), h7⟩
    exact (heq.superset ⟨h4, h8, h⟩).1

end ComparisonTheorems.WehrliEmbedded
