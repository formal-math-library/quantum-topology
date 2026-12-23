/-
Fading a map that fixes a solid torus into the identity.
-/
import Canon.Lemmas.Analysis.FadeWeight
import Canon.Lemmas.Analysis.RankOnePerturbation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Fading into the identity

Let `N` be smooth near the open solid torus `‖w‖ = 1`, `‖u‖ < 1` of `ℂ × ℂ` and zero on it, such
that `id + N` crosses it positively.  With `s = ‖w‖ - 1` and the gentle cut-off of a width `σ u`
that tends to zero with `1 - ‖u‖` the map `id + fadeWeight s (σ u) • N` is `id + N` near the torus
and the identity away from a thin collar of it.  Its differential is close to a perturbation of
rank one of the identity along `ds`, so it is injective with bijective differential, and on each
slice `w = const` its second coordinate is close to the identity.

## Main result

* `exists_fadeToId`: the faded map.
-/

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

noncomputable section

/-- The coordinate along the radius through `a`. -/
private def radialCoord (a : ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  (innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

private theorem radialCoord_apply (a : ℂ) (v : ℂ × ℂ) : radialCoord a v = ⟪a, v.1⟫_ℝ := rfl

private theorem abs_radialCoord_le {a : ℂ} (ha : ‖a‖ = 1) (v : ℂ × ℂ) :
    |radialCoord a v| ≤ ‖v‖ := by
  rw [radialCoord_apply]
  exact (abs_real_inner_le_norm _ _).trans (by rw [ha, one_mul]; exact norm_fst_le v)

private theorem norm_radial {a : ℂ} (ha : ‖a‖ = 1) : ‖((a, 0) : ℂ × ℂ)‖ = 1 := by
  simp [Prod.norm_def, ha]

/-- On the torus a map vanishing there has differential `v ↦ ⟪a, v₁⟫ ∂ₛN`. -/
theorem fderiv_apply_of_zero_on_torus {N : ℂ × ℂ → ℂ × ℂ} {a b : ℂ}
    (hN : DifferentiableAt ℝ N (a, b)) (hzero : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → N (a, b) = 0)
    (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) (v : ℂ × ℂ) :
    fderiv ℝ N (a, b) v = ⟪a, v.1⟫_ℝ • fderiv ℝ N (a, b) (a, 0) := by
  have hflat : ∀ {γ : ℝ → ℂ × ℂ} {γ' : ℂ × ℂ}, HasDerivAt γ γ' 0 → γ 0 = (a, b) →
      (∀ t, ‖(γ t).1‖ = 1) → fderiv ℝ N (a, b) γ' = 0 := fun {γ γ'} hγ h0 h1 => by
    have hnear : (N ∘ γ) =ᶠ[𝓝 0] fun _ => (0 : ℂ × ℂ) := by
      have : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(γ t).2‖ < 1 :=
        (continuous_snd.norm.continuousAt.comp hγ.continuousAt).eventually_lt continuousAt_const
          (by simpa [h0] using hb)
      filter_upwards [this] with t ht using hzero _ _ (h1 t) ht
    exact (hN.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℂ × ℂ)).congr_of_eventuallyEq hnear)
  set c := v.1 * starRingEnd ℂ a with hc
  have hca : v.1 = a * c := by
    rw [hc, ← mul_assoc, mul_comm a v.1, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ha]
    simp
  have hdecomp : v = c.re • ((a, 0) : ℂ × ℂ) +
      ((c.im • (a * Complex.I), (0 : ℂ)) + ((0 : ℂ), v.2)) := by
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, add_zero, Complex.real_smul]
      conv_lhs => rw [hca, ← Complex.re_add_im c]
      ring
    · simp
  have hre : ⟪a, v.1⟫_ℝ = c.re := by
    rw [Complex.inner, hc]
  have hrot : HasDerivAt (fun t : ℝ => (a * Complex.exp ((t * c.im : ℝ) * Complex.I), b))
      (c.im • (a * Complex.I), (0 : ℂ)) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const c.im).ofReal_comp).mul_const Complex.I).cexp
    have := this.const_mul a
    simpa [Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using this
  have hpar : HasDerivAt (fun t : ℝ => (a, b + t • v.2)) ((0 : ℂ), v.2) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const _ _)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add b)
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, map_smul, hre,
    hflat hrot (by simp) (fun t => by
      rw [norm_mul, ha, one_mul]; exact Complex.norm_exp_ofReal_mul_I _),
    hflat hpar (by simp) fun _ => ha]
  simp

/-- A unit vector and a vector near it have nearly the same direction. -/
private theorem norm_normalize_sub_le {a w : ℂ} (ha : ‖a‖ = 1) (hw : w ≠ 0) :
    ‖‖w‖⁻¹ • w - a‖ ≤ 2 * ‖w - a‖ := by
  have h1 : ‖‖w‖⁻¹ • w - w‖ = |‖w‖ - 1| := by
    have : ‖w‖⁻¹ • w - w = (‖w‖⁻¹ - 1) • w := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, ← abs_norm w, ← abs_mul, abs_norm, sub_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), one_mul, abs_sub_comm]
  have h2 : |‖w‖ - 1| ≤ ‖w - a‖ := by
    rw [← ha]; exact abs_norm_sub_norm_le _ _
  calc ‖‖w‖⁻¹ • w - a‖ ≤ ‖‖w‖⁻¹ • w - w‖ + ‖w - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖w - a‖ := by linarith

/-- Near a point of the torus a map vanishing there is `s` times its radial derivative. -/
private theorem norm_apply_sub_le {N : ℂ × ℂ → ℂ × ℂ} {ρ ρ₀ e M : ℝ}
    (hzero : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → N (a, b) = 0) {q₀ : ℂ × ℂ} (ha : ‖q₀.1‖ = 1)
    (hdiff : ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₀ → DifferentiableAt ℝ N x)
    (hb0 : ‖q₀.2‖ + ρ ≤ 1) (hM : ‖fderiv ℝ N q₀‖ ≤ M)
    (hclose : ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₀ → ‖fderiv ℝ N x - fderiv ℝ N q₀‖ < e)
    (he0 : 0 ≤ e) (hM1 : 1 ≤ M) (hρ₀' : 4 * ρ ≤ ρ₀) (hρe : 2 * ρ * M ≤ e) (hρh : ρ ≤ 1 / 2)
    {x : ℂ × ℂ} (hx : x ∈ ball q₀ ρ) :
    x.1 ≠ 0 ∧
      ‖N x - (‖x.1‖ - 1) • fderiv ℝ N q₀ (q₀.1, 0)‖ ≤ 2 * e * |‖x.1‖ - 1| := by
  rw [mem_ball, dist_eq_norm] at hx
  have hρpos : 0 < ρ := (norm_nonneg _).trans_lt hx
  have hx1 : ‖x.1 - q₀.1‖ < ρ := (norm_fst_le (x - q₀)).trans_lt hx
  have hs : |‖x.1‖ - 1| < ρ := by
    rw [← ha]; exact (abs_norm_sub_norm_le _ _).trans_lt hx1
  have hw : x.1 ≠ 0 := fun h => by rw [h, norm_zero] at hs; norm_num at hs; linarith
  have hdir : ‖‖x.1‖⁻¹ • x.1 - q₀.1‖ ≤ 2 * ρ :=
    (norm_normalize_sub_le ha hw).trans (by linarith)
  set base : ℂ × ℂ := (‖x.1‖⁻¹ • x.1, x.2) with hbase
  have hb : ‖base - q₀‖ ≤ 2 * ρ := by
    refine max_le hdir ?_
    exact ((norm_snd_le (x - q₀)).trans hx.le).trans (by linarith)
  refine ⟨hw, ?_⟩
  set s := ‖x.1‖ - 1 with hs'
  set d : ℂ × ℂ := (‖x.1‖⁻¹ • x.1, 0) with hd
  have hbase0 : N (base) = 0 := by
    refine hzero _ _ (norm_smul_inv_norm hw) ?_
    have h2 := (norm_snd_le (x - q₀)).trans_lt hx
    calc ‖x.2‖ ≤ ‖x.2 - q₀.2‖ + ‖q₀.2‖ := norm_le_norm_sub_add _ _
      _ < 1 := by
        have : ‖(x - q₀).2‖ = ‖x.2 - q₀.2‖ := rfl
        linarith
  have hd1 : ‖d‖ = 1 := norm_radial (norm_smul_inv_norm hw)
  have hend : base + s • d = x := by
    refine Prod.ext ?_ (by simp [base, d])
    show ‖x.1‖⁻¹ • x.1 + s • (‖x.1‖⁻¹ • x.1) = x.1
    rw [show ∀ y : ℂ, y + s • y = (1 + s) • y from fun y => by rw [add_smul, one_smul], smul_smul,
      hs', add_sub_cancel,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  set f := fun t : ℝ => N (base + t • s • d) - (t * s) • fderiv ℝ N q₀ (q₀.1, 0) with hf
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖base + t • s • d - q₀‖ < ρ₀ := fun t ht => by
    have h1 : ‖t • s • d‖ ≤ ρ := by
      rw [norm_smul, norm_smul, hd1, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg s]
    calc ‖base + t • s • d - q₀‖ = ‖(base - q₀) + t • s • d‖ := by congr 1; abel
      _ ≤ 2 * ρ + ρ := (norm_add_le _ _).trans (add_le_add hb h1)
      _ < ρ₀ := by linarith
  have hfd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f
      (s • (fderiv ℝ N (base + t • s • d) d - fderiv ℝ N q₀ (q₀.1, 0))) (Icc 0 1) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => base + t • s • d) (s • d) t := by
      simpa using ((hasDerivAt_id t).smul_const (s • d)).const_add (base)
    have h := ((hdiff _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hl).sub
      (((hasDerivAt_id t).mul_const s).smul_const (fderiv ℝ N q₀ (q₀.1, 0)))
    simpa [f, smul_sub, comp_def, Pi.sub_def] using h.hasDerivWithinAt
  have hfb : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖s • (fderiv ℝ N (base + t • s • d) d - fderiv ℝ N q₀ (q₀.1, 0))‖ ≤ 2 * e * |s| := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, mul_comm (2 * e)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hclose' := hclose (base + t • s • d) (hseg t (Ico_subset_Icc_self ht))
    have h2 : ‖d - (q₀.1, 0)‖ ≤ 2 * ρ := max_le hdir (by simp [d]; linarith)
    calc ‖fderiv ℝ N (base + t • s • d) d - fderiv ℝ N q₀ (q₀.1, 0)‖
        = ‖(fderiv ℝ N (base + t • s • d) - fderiv ℝ N q₀) d +
            fderiv ℝ N q₀ (d - (q₀.1, 0))‖ := by simp
      _ ≤ e * 1 + M * (2 * ρ) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hclose'.le hd1.le (norm_nonneg _) he0))
          · exact ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hM h2 (norm_nonneg _) (by linarith)))
      _ ≤ 2 * e := by linarith
  have := norm_image_sub_le_of_norm_deriv_le_segment' hfd hfb 1 (right_mem_Icc.2 zero_le_one)
  simpa [f, hend, hbase0] using this

/-- The differential of the faded map is near a perturbation of the identity of rank one. -/
private theorem norm_fderiv_fade_sub_le {N : ℂ × ℂ → ℂ × ℂ} {σ : ℂ → ℝ} {ρ ρ₀ e M b : ℝ}
    (hzero : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → N (a, b) = 0) {q₀ : ℂ × ℂ} (ha : ‖q₀.1‖ = 1)
    (hdiff : ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₀ → DifferentiableAt ℝ N x) (hb0 : ‖q₀.2‖ + ρ ≤ 1)
    (hM : ‖fderiv ℝ N q₀‖ ≤ M)
    (hclose : ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₀ → ‖fderiv ℝ N x - fderiv ℝ N q₀‖ < e)
    (he : 0 ≤ e) (hM1 : 1 ≤ M) (hρ₀ : 4 * ρ ≤ ρ₀) (hρe : 2 * ρ * M ≤ e) (hρh : ρ ≤ 1 / 2)
    (hb4 : 4 * b ≤ 1) (hbe : 8 * b * (2 * e + M) ≤ e) {x : ℂ × ℂ} (hx : x ∈ ball q₀ ρ)
    (hσ : DifferentiableAt ℝ σ x.2) (hσ0 : 0 < σ x.2) (hσb : σ x.2 ≤ b)
    (hσd : ‖fderiv ℝ σ x.2‖ ≤ b) :
    ∃ c : ℝ, -(4 * b) ≤ c ∧ c ≤ 1 ∧ ∀ v,
      ‖fderiv ℝ (fun y : ℂ × ℂ => y + fadeWeight (‖y.1‖ - 1) (σ y.2) • N y) x v -
        (v + (c * radialCoord q₀.1 v) • fderiv ℝ N q₀ (q₀.1, 0))‖ ≤ 5 * e * ‖v‖ := by
  obtain ⟨hw, hNx⟩ := norm_apply_sub_le hzero ha hdiff hb0 hM hclose he hM1 hρ₀ hρe hρh hx
  rw [mem_ball, dist_eq_norm] at hx
  have hρpos : 0 < ρ := (norm_nonneg _).trans_lt hx
  have hx1 : ‖x.1 - q₀.1‖ < ρ := (norm_fst_le (x - q₀)).trans_lt hx
  set s := ‖x.1‖ - 1 with hs
  set B := fderiv ℝ N q₀ (q₀.1, 0)
  have hBM : ‖B‖ ≤ M := ((fderiv ℝ N q₀).le_opNorm _).trans (by
    rw [norm_radial ha, mul_one]; exact hM)
  obtain ⟨a, p, hψ, ha0, ha1, hp⟩ := hasFDerivAt_fadeWeight s hσ0
  set L := radialCoord (‖x.1‖⁻¹ • x.1) with hL
  have hnorm : HasFDerivAt (fun y : ℂ × ℂ => ‖y.1‖) L x := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).norm_sq).sqrt
      (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.2 hw))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    simp only [L, radialCoord_apply, real_inner_smul_left]
    simp [field]
  set S := (fderiv ℝ σ x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hφd : HasFDerivAt (fun y : ℂ × ℂ => fadeWeight (‖y.1‖ - 1) (σ y.2)) (a • L + p • S) x := by
    have h := hψ.comp x ((hnorm.sub_const 1).prodMk (hσ.hasFDerivAt.comp x hasFDerivAt_snd))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [S]
  have hxq : ‖x - q₀‖ < ρ₀ := by linarith
  set ψ := fadeWeight s (σ x.2) with hψdef
  refine ⟨ψ + s * a, by linarith [fadeWeight_nonneg s (σ x.2)],
    by linarith [fadeWeight_le_one s (σ x.2)], fun v => ?_⟩
  have hfd : fderiv ℝ (fun y : ℂ × ℂ => y + fadeWeight (‖y.1‖ - 1) (σ y.2) • N y) x =
      ContinuousLinearMap.id ℝ (ℂ × ℂ) + (ψ • fderiv ℝ N x + (a • L + p • S).smulRight (N x)) :=
    ((hasFDerivAt_id x).fun_add (hφd.fun_smul (hdiff x hxq).hasFDerivAt)).fderiv
  have hq : fderiv ℝ N q₀ v = radialCoord q₀.1 v • B :=
    fderiv_apply_of_zero_on_torus (hdiff _ (by rw [sub_self, norm_zero]; linarith)) hzero ha (by linarith) v
  have hsplit : (ContinuousLinearMap.id ℝ (ℂ × ℂ) + (ψ • fderiv ℝ N x +
        (a • L + p • S).smulRight (N x))) v - (v + ((ψ + s * a) * radialCoord q₀.1 v) • B) =
      ψ • (fderiv ℝ N x - fderiv ℝ N q₀) v + (a * L v) • (N x - s • B) +
        (s * a * (L v - radialCoord q₀.1 v)) • B + (p * S v) • N x := by
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply, hq, smul_eq_mul, smul_sub]
    module
  rw [hfd, hsplit]
  have hLv : |L v| ≤ ‖v‖ := abs_radialCoord_le (norm_smul_inv_norm hw) v
  have hLq : |L v - radialCoord q₀.1 v| ≤ 2 * ρ * ‖v‖ := by
    rw [hL, radialCoord_apply, radialCoord_apply, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((norm_normalize_sub_le ha hw).trans (by linarith)) (norm_fst_le v)
        (norm_nonneg _) (by linarith))
  have hsa : |s * a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hψ1 : |ψ| ≤ 1 :=
    abs_le.2 ⟨by linarith [fadeWeight_nonneg s (σ x.2)], fadeWeight_le_one s (σ x.2)⟩
  have hNM : ‖N x‖ ≤ |s| * (2 * e + M) := by
    refine (norm_le_norm_sub_add _ (s • B)).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hBM (abs_nonneg s)]
  have hSv : |S v| ≤ b * ‖v‖ := by
    refine ((fderiv ℝ σ x.2).le_opNorm v.2).trans ?_
    exact mul_le_mul hσd (norm_snd_le v) (norm_nonneg _) ((norm_nonneg _).trans hσd)
  have t1 : ‖ψ • (fderiv ℝ N x - fderiv ℝ N q₀) v‖ ≤ e * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hψ1).trans ?_
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hclose x hxq).le (norm_nonneg _))
  have t2 : ‖(a * L v) • (N x - s • B)‖ ≤ 2 * e * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |a| * |L v| * ‖N x - s • B‖ ≤ |a| * ‖v‖ * (2 * e * |s|) := by gcongr
      _ = |s * a| * (2 * e * ‖v‖) := by rw [abs_mul]; ring
      _ ≤ 1 * (2 * e * ‖v‖) := mul_le_mul_of_nonneg_right hsa (by positivity)
      _ = _ := one_mul _
  have t3 : ‖(s * a * (L v - radialCoord q₀.1 v)) • B‖ ≤ e * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |s * a| * |L v - radialCoord q₀.1 v| * ‖B‖ ≤ 1 * (2 * ρ * ‖v‖) * M := by gcongr
      _ = 2 * ρ * M * ‖v‖ := by ring
      _ ≤ e * ‖v‖ := mul_le_mul_of_nonneg_right hρe (norm_nonneg _)
  have t4 : ‖(p * S v) • N x‖ ≤ e * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hb0' : 0 ≤ b := hσ0.le.trans hσb
    calc |p| * |S v| * ‖N x‖ ≤ |p| * (b * ‖v‖) * (|s| * (2 * e + M)) := by gcongr
      _ = |s * p| * (b * (2 * e + M)) * ‖v‖ := by rw [abs_mul]; ring
      _ ≤ 8 * b * (b * (2 * e + M)) * ‖v‖ := by gcongr; linarith
      _ = b * (8 * b * (2 * e + M)) * ‖v‖ := by ring
      _ ≤ 1 * e * ‖v‖ := by gcongr; linarith
      _ = e * ‖v‖ := by rw [one_mul]
  calc _ ≤ e * ‖v‖ + 2 * e * ‖v‖ + e * ‖v‖ + e * ‖v‖ :=
        ((norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)).trans
          (add_le_add (add_le_add (add_le_add t1 t2) t3) t4)
    _ = _ := by ring

/-- The faded map near the torus, for a width below the bounds. -/
private theorem fade_near_torus {N : ℂ × ℂ → ℂ × ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hN : ContDiffOn ℝ ∞ N Ω) (hzero : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → N (a, b) = 0)
    {σ : ℂ → ℝ} (hσ : ContDiffOn ℝ ∞ σ (ball 0 1)) (hσ0 : ∀ u ∈ ball (0 : ℂ) 1, 0 < σ u)
    {κ e M ρ ρ₀ b δ : ℝ} {q q₀ : ℂ × ℂ} (hκ : 0 < κ) (he0 : 0 < e) (hM1 : 1 ≤ M)
    (he16 : 16 * e * (1 + M / κ) = 1) (hρ : 0 < ρ) (hρ₀' : 4 * ρ ≤ ρ₀) (hρe : 2 * ρ * M ≤ e)
    (hρh : ρ ≤ 1 / 2) (hρδ : ρ ≤ δ) (hb0 : 0 < b) (hb1 : b ≤ b * (2 * e + M))
    (hbρ' : b * (2 * e + M) ≤ ρ / 8) (hbe' : 8 * b * (2 * e + M) ≤ e) (hbM' : 8 * b * M ≤ 1)
    (ha : ‖q₀.1‖ = 1) (hb0' : ‖q₀.2‖ + ρ ≤ 1) (hq2 : q₀.2 = q.2)
    (hmemΩ : ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₀ → x ∈ Ω)
    (hdiff : ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₀ → DifferentiableAt ℝ N x)
    (hclose : ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₀ → ‖fderiv ℝ N x - fderiv ℝ N q₀‖ < e)
    (hMN : ‖fderiv ℝ N q₀‖ ≤ M)
    (hκK : κ ≤ min (1 / 2) (1 + radialCoord q₀.1 (fderiv ℝ N q₀ (q₀.1, 0))))
    (hdisc : ∀ u' ∈ ball q.2 ρ, u' ∈ ball (0 : ℂ) 1) (hdq : ‖q - q₀‖ ≤ σ q.2)
    (hs : |‖q.1‖ - 1| ≤ σ q.2) (hbd : ∀ u' ∈ ball q.2 ρ, σ u' ≤ b ∧ ‖fderiv ℝ σ u'‖ ≤ b) :
    let G := fun y : ℂ × ℂ => y + fadeWeight (‖y.1‖ - 1) (σ y.2) • N y
    ‖G q - q‖ < δ ∧ ‖G q - q‖ ≤ ρ / 8 ∧ (|‖q.1‖ - 1| ≤ σ q.2 →
      InjOn G (ball q (ρ / 2)) ∧ ContDiffAt ℝ ∞ G q ∧ Bijective (fderiv ℝ G q) ∧
        ∀ v, ‖(fderiv ℝ G q (0, v)).2 - v‖ ≤ 1 / 2 * ‖v‖) := by
  intro G
  have he1 : 16 * e ≤ 1 := by nlinarith [div_nonneg (by linarith : (0 : ℝ) ≤ M) hκ.le]
  have hσq := hbd q.2 (mem_ball_self hρ)
  set B₁ := 2 * e + M with hB₁
  have hball : ball q (ρ / 2) ⊆ ball q₀ ρ := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub x q q₀, hσq.1]
  have hqmem : q ∈ ball q (ρ / 2) := mem_ball_self (by positivity)
  set B := fderiv ℝ N q₀ (q₀.1, 0) with hB
  have hBM : ‖B‖ ≤ M := ((fderiv ℝ N q₀).le_opNorm _).trans (by
    rw [norm_radial ha, mul_one]; exact hMN)
  have hmove : ‖G q - q‖ ≤ σ q.2 * B₁ := by
    obtain ⟨-, hNq⟩ := norm_apply_sub_le hzero ha (hdiff) hb0' (hMN) (hclose)
      he0.le hM1 hρ₀' hρe hρh (hball hqmem)
    simp only [G, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2
      ⟨by linarith [fadeWeight_nonneg (‖q.1‖ - 1) (σ q.2)], fadeWeight_le_one _ _⟩)).trans ?_
    refine (norm_le_norm_sub_add _ ((‖q.1‖ - 1) • B)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hB₁]
    nlinarith [mul_le_mul hs hBM (norm_nonneg _) (hσ0 _ (hdisc _ (mem_ball_self hρ))).le,
      mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * e)]
  have hmb : σ q.2 * B₁ ≤ ρ / 8 :=
    (mul_le_mul_of_nonneg_right hσq.1 (by linarith)).trans hbρ'
  refine ⟨by linarith, hmove.trans hmb, fun _ => ?_⟩
  have hx2 : ∀ x ∈ ball q₀ ρ, x.2 ∈ ball q.2 ρ := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    rw [← hq2]
    exact (norm_snd_le (x - q₀)).trans_lt hx
  have hxΩ : ∀ x ∈ ball q₀ ρ, x ∈ Ω := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    exact hmemΩ x (by linarith)
  have hGs : ∀ x ∈ ball q₀ ρ, ContDiffAt ℝ ∞ G x := fun x hx => by
    have hu := hdisc _ (hx2 x hx)
    have hw' : x.1 ≠ 0 := (norm_apply_sub_le hzero ha (hdiff) hb0' (hMN)
      (hclose) he0.le hM1 hρ₀' hρe hρh hx).1
    show ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => y + fadeWeight (‖y.1‖ - 1) (σ y.2) • N y) x
    refine contDiffAt_id.add (ContDiffAt.smul (f := fun y : ℂ × ℂ =>
      fadeWeight (‖y.1‖ - 1) (σ y.2)) ?_ (hN.contDiffAt (hΩ.mem_nhds (hxΩ x hx))))
    exact (contDiffAt_fadeWeight (hσ0 _ hu)).comp x
      ((((contDiffAt_norm ℝ hw').comp x contDiffAt_fst).sub contDiffAt_const).prodMk
        ((hσ.contDiffAt (isOpen_ball.mem_nhds hu)).comp x contDiffAt_snd))
  have hder : ∀ x ∈ ball q₀ ρ, ∃ c : ℝ, |c| ≤ 1 ∧ κ ≤ 1 + c * radialCoord q₀.1 B ∧
      ∀ v, ‖fderiv ℝ G x v - (v + (c * radialCoord q₀.1 v) • B)‖ ≤ 5 * e * ‖v‖ := by
    intro x hx
    have hu := hdisc _ (hx2 x hx)
    obtain ⟨hσb, hσd⟩ := hbd _ (hx2 x hx)
    obtain ⟨c, hc0, hc1, hc⟩ := norm_fderiv_fade_sub_le hzero ha (hdiff) hb0' (hMN)
      (hclose) he0.le hM1 hρ₀' hρe hρh (b := b) (by nlinarith) (hB₁ ▸ hbe') hx
      ((hσ.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)) (hσ0 _ hu) hσb hσd
    refine ⟨c, abs_le.2 ⟨by nlinarith, hc1⟩, ?_, hc⟩
    have h0 := hκK
    show κ ≤ 1 + c * radialCoord q₀.1 B
    rcases le_total 0 c with hc | hc
    · rcases le_total 0 (radialCoord q₀.1 B) with hb | hb
      · linarith [mul_nonneg hc hb, h0.trans (min_le_left _ _)]
      · nlinarith [h0.trans (min_le_right _ _), h0.trans (min_le_left _ _)]
    · have hbM2 : |radialCoord q₀.1 B| ≤ M := (abs_radialCoord_le ha B).trans hBM
      have : |c * radialCoord q₀.1 B| ≤ 4 * b * M := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨hc0, by linarith⟩) hbM2 (abs_nonneg _) (by positivity)
      linarith [(abs_le.1 this).1, h0.trans (min_le_left _ _)]
  choose! c hc1 hcκ hc using hder
  have hsm : 5 * e * (1 + 1 * ‖B‖ / κ) < 1 := by
    have : 5 * e * (1 + 1 * ‖B‖ / κ) ≤ 5 * e * (1 + M / κ) := by rw [one_mul]; gcongr
    nlinarith
  have hinj : InjOn G (ball q₀ ρ) := RankOnePerturbation.injOn (convex_ball _ _) hκ
    (abs_radialCoord_le ha) (fun x hx => ((hGs x hx).differentiableAt (by simp)).hasFDerivAt)
    hc1 hcκ hsm hc
  have hbij := RankOnePerturbation.injective_of_near hκ (abs_radialCoord_le ha)
    (hc1 q (hball hqmem)) (hcκ q (hball hqmem)) hsm (hc q (hball hqmem))
  refine ⟨hinj.mono hball, hGs q (hball hqmem),
    ⟨hbij, LinearMap.injective_iff_surjective.1 hbij⟩, fun v => ?_⟩
  have := (norm_snd_le _).trans (hc q (hball hqmem) (0, v))
  simp only [radialCoord_apply, inner_zero_right, mul_zero, zero_smul, add_zero, Prod.snd_sub,
    Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)] at this
  nlinarith [norm_nonneg v]

/-- Bounds for the width on the discs `‖u‖ ≤ r` that make the faded map injective there. -/
private theorem exists_fade_bounds {N : ℂ × ℂ → ℂ × ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hN : ContDiffOn ℝ ∞ N Ω) (htorus : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → (a, b) ∈ Ω)
    (hzero : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → N (a, b) = 0)
    (htrans : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → -1 < ⟪a, (fderiv ℝ N (a, b) (a, 0)).1⟫_ℝ)
    {r : ℝ} (hr : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ b : ℝ, 0 < ρ ∧ ρ ≤ (1 - r) / 8 ∧ 0 < b ∧ b < 1 / 2 ∧
      ∀ σ : ℂ → ℝ, ContDiffOn ℝ ∞ σ (ball 0 1) → (∀ u ∈ ball (0 : ℂ) 1, 0 < σ u) →
      let G := fun y : ℂ × ℂ => y + fadeWeight (‖y.1‖ - 1) (σ y.2) • N y
      ∀ q : ℂ × ℂ, ‖q.2‖ ≤ r → (∀ u' ∈ ball q.2 ρ, σ u' ≤ b ∧ ‖fderiv ℝ σ u'‖ ≤ b) →
        ‖G q - q‖ < δ ∧ ‖G q - q‖ ≤ ρ / 8 ∧ (|‖q.1‖ - 1| ≤ σ q.2 →
          InjOn G (ball q (ρ / 2)) ∧ ContDiffAt ℝ ∞ G q ∧ Bijective (fderiv ℝ G q) ∧
            ∀ v, ‖(fderiv ℝ G q (0, v)).2 - v‖ ≤ 1 / 2 * ‖v‖) := by
  classical
  set K : Set (ℂ × ℂ) := sphere (0 : ℂ) 1 ×ˢ closedBall 0 r with hK
  have hKc : IsCompact K := (isCompact_sphere 0 1).prod (isCompact_closedBall 0 r)
  have hKΩ : K ⊆ Ω := fun q hq => htorus q.1 q.2 (mem_sphere_zero_iff_norm.1 hq.1)
    ((mem_closedBall_zero_iff.1 hq.2).trans_lt hr)
  obtain ⟨ρΩ, hρΩ, hthick⟩ := hKc.exists_thickening_subset_open hΩ hKΩ
  have hmemΩ : ∀ q₀ ∈ K, ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρΩ → x ∈ Ω := fun q₀ hq₀ x hx =>
    hthick (mem_thickening_iff.2 ⟨q₀, hq₀, by rwa [dist_eq_norm]⟩)
  have hN' : ContinuousOn (fderiv ℝ N) Ω := hN.continuousOn_fderiv_of_isOpen hΩ (by simp)
  set β : ℂ × ℂ → ℝ := fun q => ⟪q.1, (fderiv ℝ N q (q.1, 0)).1⟫_ℝ with hβ
  have hβc : ContinuousOn β K := continuous_fst.continuousOn.inner (continuous_fst.comp_continuousOn
    ((hN'.mono hKΩ).clm_apply (continuous_fst.prodMk continuous_const).continuousOn))
  obtain ⟨Cb, hCb⟩ := hKc.exists_bound_of_continuousOn (hN'.mono hKΩ)
  set M := max Cb 0 + 1 with hM
  have hM1 : 1 ≤ M := by linarith [le_max_right Cb 0]
  have hMN : ∀ q ∈ K, ‖fderiv ℝ N q‖ ≤ M := fun q hq =>
    (hCb q hq).trans (by linarith [le_max_left Cb 0])
  obtain ⟨κ₀, hκ₀, hκK⟩ := hKc.exists_forall_le' (f := fun q => min 1 (1 + β q)) (a := 0)
    (fun q hq => continuousWithinAt_const.min (continuousWithinAt_const.add (hβc q hq)))
    fun q hq => by
      have := htrans q.1 q.2 (mem_sphere_zero_iff_norm.1 hq.1)
        ((mem_closedBall_zero_iff.1 hq.2).trans_lt hr)
      exact lt_min one_pos (by rw [hβ]; linarith)
  set κ := min κ₀ (1 / 2) with hκdef
  have hκ : 0 < κ := lt_min hκ₀ (by norm_num)
  set e : ℝ := 1 / (16 * (1 + M / κ)) with he
  have he0 : 0 < e := by positivity
  have he16 : 16 * e * (1 + M / κ) = 1 := by rw [he]; field_simp
  have he1 : 16 * e ≤ 1 := by nlinarith [div_nonneg (by linarith : (0 : ℝ) ≤ M) hκ.le]
  obtain ⟨ρ₁, hρ₁, hclose⟩ : ∃ ρ₁ > 0, ∀ q₀ ∈ K, ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₁ →
      ‖fderiv ℝ N x - fderiv ℝ N q₀‖ < e := by
    obtain ⟨ρ₁, hρ₁, h⟩ := Metric.mem_uniformity_dist.1
      (hKc.uniformContinuousAt_of_continuousAt (fderiv ℝ N)
        (fun a ha => hN'.continuousAt (hΩ.mem_nhds (hKΩ ha))) (Metric.dist_mem_uniformity he0))
    refine ⟨ρ₁, hρ₁, fun q₀ hq₀ x hx => ?_⟩
    have := @h q₀ x (by rwa [dist_comm, dist_eq_norm]) hq₀
    rwa [mem_ofPred_eq, dist_comm, dist_eq_norm] at this
  set ρ₀ := min ρ₁ ρΩ with hρ₀
  have hdiff : ∀ q₀ ∈ K, ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₀ → DifferentiableAt ℝ N x :=
    fun q₀ hq₀ x hx => (hN.contDiffAt (hΩ.mem_nhds
      (hmemΩ q₀ hq₀ x (hx.trans_le (min_le_right _ _))))).differentiableAt (by simp)
  have hclose₀ : ∀ q₀ ∈ K, ∀ x : ℂ × ℂ, ‖x - q₀‖ < ρ₀ →
      ‖fderiv ℝ N x - fderiv ℝ N q₀‖ < e := fun q₀ hq₀ x hx =>
    hclose q₀ hq₀ x (hx.trans_le (min_le_left _ _))
  set ρ : ℝ := min (min (ρ₀ / 4) (e / (2 * M))) (min ((1 - r) / 8) (min (1 / 2) δ)) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min (div_pos (lt_min hρ₁ hρΩ) (by norm_num)) (by positivity))
    (lt_min (by linarith) (lt_min (by norm_num) hδ))
  have hρ₀' : 4 * ρ ≤ ρ₀ := by
    linarith [show ρ ≤ ρ₀ / 4 from (min_le_left _ _).trans (min_le_left _ _)]
  have hρe : 2 * ρ * M ≤ e := by
    have := (le_div_iff₀ (by positivity)).1
      (show ρ ≤ e / (2 * M) from (min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hρr : ρ ≤ (1 - r) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρh : ρ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρδ : ρ ≤ δ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set B₁ := 2 * e + M with hB₁
  have hB₁1 : 1 ≤ B₁ := by linarith
  obtain ⟨b, hb0, hbρ, hbe, hbM⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ ρ / (8 * B₁) ∧ b ≤ e / (8 * B₁) ∧
      b ≤ 1 / (8 * M) :=
    ⟨_, lt_min (lt_min (by positivity) (by positivity)) (by positivity),
      (min_le_left _ (1 / (8 * M))).trans (min_le_left (ρ / (8 * B₁)) (e / (8 * B₁))),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hbρ' : b * B₁ ≤ ρ / 8 := by rw [le_div_iff₀ (by positivity)] at hbρ; linarith
  have hbe' : 8 * b * B₁ ≤ e := by rw [le_div_iff₀ (by positivity)] at hbe; linarith
  have hbM' : 8 * b * M ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hbM; linarith
  have hb1 : b ≤ b * B₁ := le_mul_of_one_le_right hb0.le hB₁1
  refine ⟨ρ, b, hρ, hρr, hb0, by linarith, fun σ hσ hσ0 => ?_⟩
  intro G q hq hbd
  have hdisc : ∀ u' ∈ ball q.2 ρ, u' ∈ ball (0 : ℂ) 1 := fun u' hu' => by
    rw [mem_ball, dist_eq_norm] at hu'
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add u' q.2]
  have hσq := hbd q.2 (mem_ball_self hρ)
  rcases lt_or_ge (σ q.2) |‖q.1‖ - 1| with hs | hs
  · have hG : G q = q := by
      simp [G, fadeWeight_eq_zero (hσ0 _ (hdisc _ (mem_ball_self hρ))) hs.le]
    rw [hG, sub_self, norm_zero]
    exact ⟨hδ, by positivity, fun h => absurd h (not_le.2 hs)⟩
  have hw : q.1 ≠ 0 := fun h => by
    rw [h, norm_zero] at hs
    norm_num at hs
    linarith [hσq.1]
  set q₀ : ℂ × ℂ := (‖q.1‖⁻¹ • q.1, q.2) with hq₀def
  have hq₀ : q₀ ∈ K := ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw),
    mem_closedBall_zero_iff.2 hq⟩
  have hdq : ‖q - q₀‖ ≤ σ q.2 := by
    refine max_le (le_trans ?_ hs) (by simpa [q₀] using (hσ0 _ (hdisc _ (mem_ball_self hρ))).le)
    have : q.1 - ‖q.1‖⁻¹ • q.1 = (1 - ‖q.1‖⁻¹) • q.1 := by rw [sub_smul, one_smul]
    show ‖q.1 - ‖q.1‖⁻¹ • q.1‖ ≤ _
    rw [this, norm_smul, Real.norm_eq_abs, ← abs_norm q.1, ← abs_mul, abs_norm, sub_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), one_mul]
  refine fade_near_torus hΩ hN hzero hσ hσ0 hκ he0 hM1 he16 hρ hρ₀' hρe hρh hρδ hb0 hb1 hbρ'
    hbe' hbM' (mem_sphere_zero_iff_norm.1 hq₀.1) ?_ rfl
    (fun x hx => hmemΩ _ hq₀ x (hx.trans_le (min_le_right _ _))) (hdiff _ hq₀) (hclose₀ _ hq₀)
    (hMN _ hq₀) (le_min (min_le_right _ _) ((min_le_left _ _).trans
      ((hκK q₀ hq₀).trans (min_le_right _ _)))) hdisc hdq hs hbd
  show ‖q.2‖ + ρ ≤ 1
  linarith

/-- **Fading into the identity.**  Let `N` be smooth on an open set around the torus `‖w‖ = 1`,
`‖u‖ < 1` and zero on it, with positive crossing of `id + N`.  Then for `δ > 0` there is a map `G`,
smooth with bijective differential and injective on `‖u‖ < 1`, which is `id + N` near the torus,
the identity where `|‖w‖ - 1|` is at least `1/2` or at least `1 - ‖u‖`, and closer to the identity
than `δ` and than `1 - ‖u‖`; on each slice `w = const` its second coordinate is injective with
bijective differential. -/
theorem exists_fadeToId {N : ℂ × ℂ → ℂ × ℂ} {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hN : ContDiffOn ℝ ∞ N Ω) (htorus : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → (a, b) ∈ Ω)
    (hzero : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → N (a, b) = 0)
    (htrans : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → -1 < ⟪a, (fderiv ℝ N (a, b) (a, 0)).1⟫_ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ℂ × ℂ → ℂ × ℂ,
      (∀ q, ‖q.2‖ < 1 → min (1 / 2) (1 - ‖q.2‖) ≤ |‖q.1‖ - 1| → G q = q) ∧
      (∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → ∀ᶠ q in 𝓝 (a, b), G q = q + N q) ∧
      InjOn G {q | ‖q.2‖ < 1} ∧ (∀ w, InjOn (fun u => (G (w, u)).2) (ball 0 1)) ∧
      ∀ w u, ‖u‖ < 1 → ContDiffAt ℝ ∞ G (w, u) ∧ Bijective (fderiv ℝ G (w, u)) ∧
        Bijective (fun v => (fderiv ℝ G (w, u) (0, v)).2) ∧ ‖G (w, u) - (w, u)‖ < δ ∧
        ‖G (w, u) - (w, u)‖ ≤ (1 - ‖u‖) / 8 ∧ ‖G (w, u) - (w, u)‖ ≤ (1 - ‖u‖) ^ 2 / 8 := by
  have hbounds : ∀ n : ℕ, _ := fun n => exists_fade_bounds hΩ hN htorus hzero htrans
    (show 1 - (1 : ℝ) / 2 ^ (n + 3) < 1 by linarith [div_pos one_pos (pow_pos (zero_lt_two' ℝ) (n + 3))])
    (show 0 < min δ ((1 / 2 ^ (n + 3)) ^ 2 / 8) from lt_min hδ (by positivity))
  choose ρ b hρ0 hρr hb0 hb2 hkey using hbounds
  obtain ⟨σ, hσ, hσ0, hσb'⟩ := exists_fadeWidth (b := fun n => min (b n) (1 / 2 ^ (n + 3)))
    fun n => lt_min (hb0 n) (by positivity)
  have hσb : ∀ (n : ℕ), ∀ u ∈ ball (0 : ℂ) 1, 1 - ‖u‖ ≤ 2 / 2 ^ n →
      σ u ≤ b n ∧ ‖fderiv ℝ σ u‖ ≤ b n := fun n u hu h =>
    (hσb' n u hu h).imp (·.trans (min_le_left _ _)) (·.trans (min_le_left _ _))
  set G := fun y : ℂ × ℂ => y + fadeWeight (‖y.1‖ - 1) (σ y.2) • N y with hG
  -- the annulus of a point
  have hlevel : ∀ u : ℂ, ‖u‖ < 1 → ∃ n : ℕ,
      (1 : ℝ) / 2 ^ (n + 1) < 1 - ‖u‖ ∧ 1 - ‖u‖ ≤ 1 / 2 ^ n := fun u hu => by
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one (sub_pos.2 hu)
      (by linarith [norm_nonneg u]) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    exact ⟨n, by rwa [div_pow, one_pow] at h1, by rwa [div_pow, one_pow] at h2⟩
  -- the bounds of an annulus reach its two neighbours
  have hnbhd : ∀ (n : ℕ) (u : ℂ), (1 : ℝ) / 2 ^ (n + 3) ≤ 1 - ‖u‖ → 1 - ‖u‖ ≤ 3 / 2 / 2 ^ n →
      ‖u‖ ≤ 1 - 1 / 2 ^ (n + 3) ∧ ∀ u' ∈ ball u (ρ n), σ u' ≤ b n ∧ ‖fderiv ℝ σ u'‖ ≤ b n := by
    intro n u h1 h2
    refine ⟨by linarith, fun u' hu' => ?_⟩
    have hρn : ρ n ≤ 1 / 2 ^ (n + 3) := by
      have := hρr n
      linarith [div_pos one_pos (pow_pos (zero_lt_two' ℝ) (n + 3))]
    rw [mem_ball, dist_eq_norm] at hu'
    have habs := abs_le.1 ((abs_norm_sub_norm_le u' u).trans hu'.le)
    have hp : (1 : ℝ) / 2 ^ (n + 3) = 1 / 2 ^ n / 8 := by rw [pow_add]; ring
    have hp0 : (0 : ℝ) < 1 / 2 ^ n := by positivity
    have hp1 : (3 : ℝ) / 2 / 2 ^ n = 3 / 2 * (1 / 2 ^ n) := by ring
    refine hσb n u' (mem_ball_zero_iff.2 ?_) ?_
    · have := norm_le_norm_sub_add u' u
      linarith
    · have : (2 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ n) := by ring
      linarith [habs.1]
  have hself : ∀ u : ℂ, ‖u‖ < 1 → ∃ n : ℕ, ‖u‖ ≤ 1 - 1 / 2 ^ (n + 3) ∧
      (∀ u' ∈ ball u (ρ n), σ u' ≤ b n ∧ ‖fderiv ℝ σ u'‖ ≤ b n) ∧ σ u < 1 / 2 ∧
      1 / 2 ^ (n + 3) ≤ 1 - ‖u‖ := fun u hu => by
    obtain ⟨n, h1, h2⟩ := hlevel u hu
    have hp : (1 : ℝ) / 2 ^ (n + 3) = 1 / 2 ^ (n + 1) / 4 := by rw [pow_add, pow_add]; ring
    have hp0 : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
    have hp1 : (3 : ℝ) / 2 / 2 ^ n = 3 / 2 * (1 / 2 ^ n) := by ring
    obtain ⟨hu1, hbd⟩ := hnbhd n u (by linarith) (by linarith)
    exact ⟨n, hu1, hbd, (hbd u (mem_ball_self (hρ0 n))).1.trans_lt (hb2 n), by linarith⟩
  have hthin : ∀ u : ℂ, ‖u‖ < 1 → σ u ≤ min (1 / 2) (1 - ‖u‖) := fun u hu => by
    obtain ⟨-, -, -, hσu, -⟩ := hself u hu
    obtain ⟨n, h1, h2⟩ := hlevel u hu
    have hp : (1 : ℝ) / 2 ^ (n + 3) = 1 / 2 ^ (n + 1) / 4 := by rw [pow_add, pow_add]; ring
    have hp0 : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
    have hp1 : (1 : ℝ) / 2 ^ n ≤ 2 / 2 ^ n := by gcongr; norm_num
    have := (hσb' n u (mem_ball_zero_iff.2 hu) (h2.trans hp1)).1.trans (min_le_right _ _)
    exact le_min hσu.le (by linarith)
  have hfar : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → σ q.2 ≤ |‖q.1‖ - 1| → G q = q := fun q hq h => by
    simp [G, fadeWeight_eq_zero (hσ0 _ (mem_ball_zero_iff.2 hq)) h]
  have hfar' : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → σ q.2 < |‖q.1‖ - 1| → G =ᶠ[𝓝 q] id := fun q hq h => by
    filter_upwards [(continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hq :
        ∀ᶠ y : ℂ × ℂ in 𝓝 q, ‖y.2‖ < 1),
      ((hσ.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq))).comp
        continuousAt_snd).eventually_lt
          (continuous_fst.norm.sub continuous_const).abs.continuousAt h] with y hy hy'
      using hfar y hy hy'.le
  have hall : ∀ w u, ‖u‖ < 1 → ContDiffAt ℝ ∞ G (w, u) ∧ Bijective (fderiv ℝ G (w, u)) ∧
      (∀ v, ‖(fderiv ℝ G (w, u) (0, v)).2 - v‖ ≤ 1 / 2 * ‖v‖) ∧
      ‖G (w, u) - (w, u)‖ < δ ∧ ‖G (w, u) - (w, u)‖ ≤ (1 - ‖u‖) / 8 ∧
        ‖G (w, u) - (w, u)‖ ≤ (1 - ‖u‖) ^ 2 / 8 := by
    intro w u hu
    obtain ⟨n, hu1, hbd, -, hpn⟩ := hself u hu
    obtain ⟨h1, h2, h3⟩ := hkey n σ hσ hσ0 (w, u) hu1 hbd
    have h4 : ρ n / 8 ≤ (1 - ‖u‖) / 8 := by
      have := hρr n
      linarith [div_pos one_pos (pow_pos (zero_lt_two' ℝ) (n + 3))]
    have h5 : ‖G (w, u) - (w, u)‖ ≤ (1 - ‖u‖) ^ 2 / 8 := by
      refine (h1.trans_le (min_le_right _ _)).le.trans ?_
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (n + 3)) hpn 2
      linarith
    replace h1 := h1.trans_le (min_le_left _ _)
    rcases le_or_gt |‖w‖ - 1| (σ u) with hs | hs
    · obtain ⟨-, hsm, hbij, hv⟩ := h3 hs
      exact ⟨hsm, hbij, hv, h1, h2.trans h4, h5⟩
    · have he := hfar' (w, u) hu hs
      have hd : fderiv ℝ G (w, u) = ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
        he.fderiv_eq.trans fderiv_id
      refine ⟨contDiffAt_id.congr_of_eventuallyEq he, ?_, fun v => ?_, h1, h2.trans h4, h5⟩
      · rw [hd]; exact bijective_id
      · simp [hd]
  refine ⟨G, fun q hq h => ?_, fun a c ha hc => ?_, ?_, fun w => ?_, fun w u hu => ?_⟩
  · exact hfar q hq ((hthin q.2 hq).trans h)
  · have hc' : ContinuousAt (fun q : ℂ × ℂ => ((‖q.1‖ - 1, σ q.2) : ℝ × ℝ)) (a, c) :=
      (continuous_fst.norm.sub continuous_const).continuousAt.prodMk
        ((hσ.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hc))).comp
          (f := Prod.snd) continuousAt_snd)
    have h1 := fadeWeight_eventuallyEq_one (hσ0 c (mem_ball_zero_iff.2 hc))
    rw [show ((0 : ℝ), σ c) = (fun q : ℂ × ℂ => ((‖q.1‖ - 1, σ q.2) : ℝ × ℝ)) (a, c) by
      simp [ha]] at h1
    filter_upwards [hc'.eventually h1] with q hq
    simp only [G, hq, one_smul]
  · intro q hq q' hq' heq
    obtain ⟨hd, hd'⟩ := And.intro (hall q.1 q.2 hq).2.2.2.2.1 (hall q'.1 q'.2 hq').2.2.2.2.1
    have hqq : ‖q - q'‖ ≤ ‖G q - q‖ + ‖G q' - q'‖ := by
      rw [← heq, norm_sub_rev (G q) q]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    -- the two points lie in neighbouring annuli
    suffices ∀ p p' : ℂ × ℂ, ‖p.2‖ < 1 → ‖p'.2‖ < 1 → G p = G p' →
        ‖p - p'‖ ≤ ‖G p - p‖ + ‖G p' - p'‖ → |‖p.1‖ - 1| ≤ σ p.2 → p = p' by
      rcases le_or_gt |‖q.1‖ - 1| (σ q.2) with hs | hs
      · exact this q q' hq hq' heq hqq hs
      · rcases le_or_gt |‖q'.1‖ - 1| (σ q'.2) with hs' | hs'
        · exact (this q' q hq' hq heq.symm (by rw [norm_sub_rev]; linarith) hs').symm
        · rwa [hfar q hq hs.le, hfar q' hq' hs'.le] at heq
    intro p p' hp hp' heq hpp hs
    obtain ⟨n, h1, h2⟩ := hlevel p.2 hp
    have e1 : ‖G p - p‖ ≤ (1 - ‖p.2‖) / 8 := (hall p.1 p.2 hp).2.2.2.2.1
    have e2 : ‖G p' - p'‖ ≤ (1 - ‖p'.2‖) / 8 := (hall p'.1 p'.2 hp').2.2.2.2.1
    have hnn := abs_le.1 (((abs_norm_sub_norm_le p.2 p'.2).trans (norm_snd_le (p - p'))).trans hpp)
    have hp8 : (1 : ℝ) / 2 ^ (n + 3) = 1 / 2 ^ (n + 1) / 4 := by rw [pow_add, pow_add]; ring
    have hp2 : (1 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ (n + 1)) := by rw [pow_succ]; ring
    have hp3 : (3 : ℝ) / 2 / 2 ^ n = 3 * (1 / 2 ^ (n + 1)) := by rw [pow_succ]; ring
    obtain ⟨hu1, hbd⟩ := hnbhd n p.2 (by linarith) (by linarith)
    obtain ⟨hu1', hbd'⟩ := hnbhd n p'.2 (by linarith [hnn.1]) (by linarith [hnn.2])
    obtain ⟨-, hm, h3⟩ := hkey n σ hσ hσ0 p hu1 hbd
    obtain ⟨-, hm', -⟩ := hkey n σ hσ hσ0 p' hu1' hbd'
    refine (h3 hs).1 (mem_ball_self (half_pos (hρ0 n))) ?_ heq
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    linarith [hρ0 n]
  · -- on a slice the second coordinate is close to the identity
    intro u hu u' hu' heq
    have hd : ∀ x ∈ ball (0 : ℂ) 1, HasFDerivWithinAt (fun x => (G (w, x)).2 - x)
        (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
          ((fderiv ℝ G (w, x)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))) -
            ContinuousLinearMap.id ℝ ℂ) (ball 0 1) x := fun x hx => by
      have h := ((hall w x (mem_ball_zero_iff.1 hx)).1.differentiableAt (by simp)).hasFDerivAt
      exact ((hasFDerivAt_snd.comp x (h.comp x (hasFDerivAt_prodMk_right w x))).sub
        (hasFDerivAt_id x)).hasFDerivWithinAt
    have := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
      (C := 1 / 2) (fun x hx => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v =>
        (hall w x (mem_ball_zero_iff.1 hx)).2.2.1 v) hu hu'
    simp only at heq this
    rw [← heq, sub_sub_sub_cancel_left, norm_sub_rev u u'] at this
    exact (sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (u' - u)]))).symm
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall w u hu
    have hinj : Injective ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((fderiv ℝ G (w, u)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        have := h3 v
        simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.coe_snd'] at hv
        rw [hv, zero_sub, norm_neg] at this
        exact norm_eq_zero.1 (by linarith [norm_nonneg v])
    exact ⟨h1, h2, ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩, h4, h5, h6⟩
