/-
The side of the level through the parallel to which the vertical of a band points.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.BandPath

/-!
# Vectors across the level through the parallel

In the coordinates about the discs the band near its side is the level `‖Z‖ = 2`.  The framing of
the second curve and the vertical of the band point to its outside.  Such a vector mixed with a
horizontal one across the shadow of a curve in the level is nowhere tangent to the curve, and
neither is a vector with that horizontal part.

## Main definitions

* `Kirby.SlideHandlebody.radial`: the component across the level.
* `Kirby.SlideHandlebody.shadowNormal`: the horizontal vector across a shadow.

## Main results

* `Kirby.SlideHandlebody.SlideWindow.radial_pos`: the vertical points outwards.
* `Kirby.SlideHandlebody.independent_mix`, `Kirby.SlideHandlebody.independent_flat`.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein.Slide Real
open scoped ContDiff Topology RealInnerProductSpace

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Half the velocity of `‖Z‖ ^ 2` along a vector. -/
def radial (Z : ℂ) (δ : ℂ × ℝ) : ℝ := Z.re * δ.1.re + Z.im * δ.1.im

/-- The horizontal vector across a shadow with velocity `d`. -/
def shadowNormal (d : ℝ × ℝ) : ℂ × ℝ := (((-d.2 : ℝ) : ℂ), d.1)

/-- **Mixing.** An outward vector mixed with the one across the shadow is nowhere tangent to the
curve. -/
theorem independent_mix {Z : ℂ} {δ W : ℂ × ℝ} {d : ℝ × ℝ} (hd : d ≠ 0)
    (hδ : (δ.1.re, δ.2) = d) (hlev : radial Z δ = 0) (hW : 0 < radial Z W)
    (hN : Z.re * d.2 ≤ 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (h : a • δ + b • ((1 - r) • W + r • shadowNormal d) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, shadowNormal,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Prod.fst_zero, Prod.snd_zero,
    smul_eq_mul, mul_zero, add_zero] at hre him h2
  simp only [← hδ] at hN hre h2 hd
  have hrad : b * ((1 - r) * radial Z W + r * -(Z.re * δ.2)) = 0 := by
    simp only [radial] at hlev ⊢
    linear_combination Z.re * hre + Z.im * him - a * hlev
  rcases hr.2.eq_or_lt with rfl | hlt
  · have hsq : 0 < δ.1.re ^ 2 + δ.2 ^ 2 := by
      rcases not_and_or.1 (fun hh : δ.1.re = 0 ∧ δ.2 = 0 => hd (Prod.ext hh.1 hh.2)) with h0 | h0
      · positivity
      · positivity
    have hA : a * (δ.1.re ^ 2 + δ.2 ^ 2) = 0 := by linear_combination δ.1.re * hre + δ.2 * h2
    have hB : b * (δ.1.re ^ 2 + δ.2 ^ 2) = 0 := by linear_combination δ.1.re * h2 - δ.2 * hre
    exact ⟨(mul_eq_zero.1 hA).resolve_right hsq.ne', (mul_eq_zero.1 hB).resolve_right hsq.ne'⟩
  · have hpos : 0 < (1 - r) * radial Z W + r * -(Z.re * δ.2) :=
      add_pos_of_pos_of_nonneg (mul_pos (by linarith) hW) (mul_nonneg hr.1 (by linarith))
    have hb : b = 0 := (mul_eq_zero.1 hrad).resolve_right hpos.ne'
    subst hb
    simp only [zero_mul, add_zero, mul_eq_zero] at hre h2
    refine ⟨by_contra fun ha => hd (Prod.ext (hre.resolve_left ha) (h2.resolve_left ha)), rfl⟩

/-- **Horizontal parts.** A vector with the horizontal part across the shadow is nowhere tangent
to the curve. -/
theorem independent_flat {δ E : ℂ × ℝ} {d : ℝ × ℝ} (hd : d ≠ 0) (hδ : (δ.1.re, δ.2) = d)
    (hE : E.1.re = -d.2 ∧ E.2 = d.1) {a b : ℝ} (h : a • δ + b • E = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hre := congrArg Complex.re h1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.add_re,
    Complex.smul_re, Complex.zero_re, Prod.fst_zero, Prod.snd_zero, smul_eq_mul, hE.1, hE.2]
    at hre h2
  subst hδ
  have hsq : 0 < δ.1.re ^ 2 + δ.2 ^ 2 := by
    rcases not_and_or.1 (fun hh : δ.1.re = 0 ∧ δ.2 = 0 => hd (Prod.ext hh.1 hh.2)) with h0 | h0
    · positivity
    · positivity
  have hA : a * (δ.1.re ^ 2 + δ.2 ^ 2) = 0 := by linear_combination δ.1.re * hre + δ.2 * h2
  have hB : b * (δ.1.re ^ 2 + δ.2 ^ 2) = 0 := by linear_combination δ.1.re * h2 - δ.2 * hre
  exact ⟨(mul_eq_zero.1 hA).resolve_right hsq.ne', (mul_eq_zero.1 hB).resolve_right hsq.ne'⟩

/-- The functional that vanishes on the band at a point of the chart. -/
def bandNormal {S : Set (EuclideanSpace ℝ (Fin 3))} (D : SlideData S)
    (q v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪frameNormal (fderiv ℝ D.φ q (EuclideanSpace.single 0 1))
    (fderiv ℝ D.φ q (EuclideanSpace.single 1 1)), v⟫

/-- Its values on the frame of the chart. -/
theorem bandNormal_frame {S : Set (EuclideanSpace ℝ (Fin 3))} (D : SlideData S)
    (q : EuclideanSpace ℝ (Fin 3)) :
    bandNormal D q (fderiv ℝ D.φ q (EuclideanSpace.single 0 1)) = 0 ∧
      bandNormal D q (fderiv ℝ D.φ q (EuclideanSpace.single 1 1)) = 0 ∧
      0 < bandNormal D q (chartVertical D.φ q) := by
  refine ⟨by simp [bandNormal, frameNormal, PiLp.inner_apply, Fin.sum_univ_three]; ring,
    by simp [bandNormal, frameNormal, PiLp.inner_apply, Fin.sum_univ_three]; ring, ?_⟩
  have h := D.pos_chart q
  rw [Matrix.det_fin_three] at h
  simp [bandNormal, chartVertical, frameNormal, PiLp.inner_apply, Fin.sum_univ_three] at h ⊢
  linarith

namespace SlideWindow

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S} (C : SlideWindow D)

/-- The differential of the coordinates repeats with the period. -/
theorem fderiv_G_int (k : ℤ) (t : ℝ) (y : ℝ × ℝ) :
    fderiv ℝ C.G (t + k, y) = fderiv ℝ C.G (t, y) := by
  rw [show ((t + k, y) : ℝ × ℝ × ℝ) = (t, y) + ((k : ℝ), (0 : ℝ × ℝ)) by simp,
    ← fderiv_comp_add_right]
  congr 1
  funext x
  rw [Prod.add_def, add_zero]
  exact C.periodic_G_int k x.1 x.2

/-- The direction across the annulus at the parallel is the framing. -/
theorem fderiv_G_across (t : ℝ) : fderiv ℝ C.G (t, D.width, 0) (0, 1, 0) = D.vb t := by
  have h := ((C.smooth_G.differentiable (by simp)) (t, D.width, 0)).hasFDerivAt.comp_hasDerivAt
    D.width ((hasDerivAt_const D.width t).prodMk
      ((hasDerivAt_id D.width).prodMk (hasDerivAt_const D.width (0 : ℝ))))
  refine h.unique ((?_ : HasDerivAt (fun u => D.b t - (D.width - u) • D.vb t) (D.vb t)
    D.width).congr_of_eventuallyEq (Eventually.of_forall fun u => C.annulus_G t u))
  simpa using (((hasDerivAt_id D.width).const_sub D.width).smul_const (D.vb t)).const_sub (D.b t)

/-- The vertical of the band has positive component across the level. -/
theorem vertical_pos {T x : ℝ} (k : ℤ) (hT : T - k ∈ Icc (22 / 256 : ℝ) (42 / 256))
    (hx : |x - 1| < C.η) {δ : ℝ × ℝ × ℝ}
    (hδ : fderiv ℝ C.G (T, D.width, x - 1) δ =
      chartVertical D.φ (bandPoint x (2 - 16 * (T - k)))) : 0 < δ.2.1 := by
  set t := T - k
  rw [show T = t + k by simp [t], C.fderiv_G_int] at hδ
  have hti : t ∈ Ioo (5 / 64 : ℝ) (11 / 64) := ⟨by linarith [hT.1], by linarith [hT.2]⟩
  have hG := C.smooth_G.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hφ := D.smooth_chart.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd₁ : ∀ b, fderiv ℝ C.G (t, D.width, b) (1, 0, 0) =
      (-16 : ℝ) • fderiv ℝ D.φ (bandPoint (1 + b) (2 - 16 * t)) (EuclideanSpace.single 1 1) :=
    fun b => by
    have h := (hG (t, D.width, b)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t ((D.width, b) : ℝ × ℝ)))
    have hline : HasDerivAt (fun s => bandPoint (1 + b) (2 - 16 * s))
        ((-16 : ℝ) • EuclideanSpace.single 1 1) t := by
      have e : (fun s => bandPoint (1 + b) (2 - 16 * s)) =
          fun s => bandPoint (1 + b) 2 + s • ((-16 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) := by
        funext s
        ext i
        fin_cases i <;> simp [bandPoint]
        ring
      rw [e]
      simpa using ((hasDerivAt_id t).smul_const
        ((-16 : ℝ) • EuclideanSpace.single 1 (1 : ℝ))).const_add (bandPoint (1 + b) 2)
    rw [← map_smul]
    refine h.unique (((hφ _).hasFDerivAt.comp_hasDerivAt t hline).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hti.1 hti.2] with s hs
    exact C.side_G s (Ioo_subset_Icc_self hs) b
  have hd₃ : ∀ b, fderiv ℝ C.G (t, D.width, b) (0, 0, 1) =
      fderiv ℝ D.φ (bandPoint (1 + b) (2 - 16 * t)) (EuclideanSpace.single 0 1) := fun b => by
    have h := (hG (t, D.width, b)).hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b t).prodMk ((hasDerivAt_const b D.width).prodMk (hasDerivAt_id b)))
    have hline : HasDerivAt (fun s => bandPoint (1 + s) (2 - 16 * t))
        (EuclideanSpace.single 0 1) b := by
      have e : (fun s => bandPoint (1 + s) (2 - 16 * t)) =
          fun s => bandPoint 1 (2 - 16 * t) + s • EuclideanSpace.single 0 (1 : ℝ) := by
        funext s
        ext i
        fin_cases i <;> simp [bandPoint]
      rw [e]
      simpa using ((hasDerivAt_id b).smul_const
        (EuclideanSpace.single 0 (1 : ℝ))).const_add (bandPoint 1 (2 - 16 * t))
    exact h.unique (((hφ _).hasFDerivAt.comp_hasDerivAt b hline).congr_of_eventuallyEq
      (Eventually.of_forall fun s => C.side_G t (Ioo_subset_Icc_self hti) s))
  set f : ℝ → ℝ := fun b => bandNormal D (bandPoint (1 + b) (2 - 16 * t))
    (fderiv ℝ C.G (t, D.width, b) (0, 1, 0))
  have hsplit : ∀ b (p : ℝ × ℝ × ℝ), bandNormal D (bandPoint (1 + b) (2 - 16 * t))
      (fderiv ℝ C.G (t, D.width, b) p) = p.2.1 * f b := fun b p => by
    obtain ⟨h0, h1, -⟩ := bandNormal_frame D (bandPoint (1 + b) (2 - 16 * t))
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + p.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        p.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
    conv_lhs => rw [hp, map_add, map_add, map_smul, map_smul, map_smul, hd₁, hd₃]
    simp only [bandNormal, inner_add_right, real_inner_smul_right] at h0 h1 ⊢
    rw [h0, h1]
    simp [f, bandNormal]
  have hw := D.width_pos
  have hη := C.η_pos
  have hne : ∀ b, |b| ≤ C.η → f b ≠ 0 := fun b hb hz => by
    have hinj := C.regular_G t D.width ⟨by linarith, by linarith⟩ b hb
    obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ C.G (t, D.width, b)).toLinearMap) (by simp)).1 hinj
      (chartVertical D.φ (bandPoint (1 + b) (2 - 16 * t)))
    have h := hsplit b p
    rw [hz, mul_zero, show fderiv ℝ C.G (t, D.width, b) p = _ from hp] at h
    exact (bandNormal_frame D _).2.2.ne' h
  have hf : Continuous f := by
    have hq : Continuous fun b => bandPoint (1 + b) (2 - 16 * t) :=
      (contDiff_bandPoint (contDiff_const.add contDiff_id) contDiff_const).continuous
    have hD : ∀ v : E3, Continuous fun b => fderiv ℝ D.φ (bandPoint (1 + b) (2 - 16 * t)) v :=
      fun v => ((D.smooth_chart.continuous_fderiv (by simp)).comp hq).clm_apply continuous_const
    have hk := fun v k => (PiLp.continuous_apply 2 _ k).comp (hD v)
    refine Continuous.inner ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      (((C.smooth_G.continuous_fderiv (by simp)).comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).clm_apply continuous_const)
    fin_cases i <;> exact ((hk _ _).mul (hk _ _)).sub ((hk _ _).mul (hk _ _))
  have h0 : 0 < f 0 := by
    have e := (D.side_b t ⟨by linarith [hti.1], by linarith [hti.2]⟩).2
    simp only [f, C.fderiv_G_across, e, add_zero]
    exact (bandNormal_frame D _).2.2
  have hfx : 0 < f (x - 1) := by
    by_contra hc
    have h0I : (0 : ℝ) ∈ Icc (-C.η) C.η := ⟨by linarith, hη.le⟩
    obtain ⟨b, hb, hb0⟩ := isPreconnected_Icc.intermediate_value (abs_le.1 hx.le) h0I
      hf.continuousOn ⟨not_lt.1 hc, h0.le⟩
    exact hne b (abs_le.2 hb) hb0
  have h := hsplit (x - 1) δ
  rw [hδ, show 1 + (x - 1) = x by ring] at h
  exact pos_of_mul_pos_left (h ▸ (bandNormal_frame D _).2.2) hfx.le

/-- **The vertical points out of the level.** -/
theorem radial_pos (τ : ℝ) {x : ℝ} (hx : |x - 1| < C.η) {f : EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ δ, fderiv ℝ C.G (C.rho.toFun τ, D.width, x - 1) δ = f → 0 < δ.2.1) {δ : ℂ × ℝ}
    (hδ : fderiv ℝ C.cyl ((2 : ℝ) • Complex.exp ((2 * π * τ : ℝ) * Complex.I),
      bandHeight C.η x) δ = f) :
    0 < radial ((2 : ℝ) • Complex.exp ((2 * π * τ : ℝ) * Complex.I)) δ := by
  set e : ℂ := Complex.exp ((2 * π * τ : ℝ) * Complex.I) with he
  set p : ℝ × ℂ := (τ, ⟨2, 2 * bandHeight C.η x⟩) with hp
  have hre : 0 < p.2.re := two_pos (α := ℝ)
  have hq : tubeParam p = ((2 : ℝ) • e, bandHeight C.η x) := by
    simp [tubeParam, hp, he]
  have hev : C.cyl ∘ tubeParam =ᶠ[𝓝 p] C.tube := by
    filter_upwards [(Complex.continuous_re.comp continuous_snd).continuousAt.eventually
      (eventually_gt_nhds (show (0 : ℝ) < (Complex.re ∘ Prod.snd) p from hre))] with y hy
    exact C.cyl_tubeParam hy
  obtain ⟨dp, hdp⟩ := (C.isSmoothTubeMap_tube.deriv_bijective p).2 f
  have hq0 : (tubeParam p).1 ≠ 0 := by simp [hq, he]
  have hcomp := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p ((C.contDiffAt_cyl hq0).differentiableAt (by simp))
    ((contDiffAt_tubeParam hre.ne').differentiableAt (by simp))] at hcomp
  have hδ' : fderiv ℝ tubeParam p dp = δ := by
    refine (C.bijective_fderiv_cyl hq0).1 ?_
    have h : fderiv ℝ C.cyl (tubeParam p) (fderiv ℝ tubeParam p dp) = f :=
      (DFunLike.congr_fun hcomp dp).trans hdp
    rw [h, hq, hδ]
  -- the component across
  have hline : HasDerivAt (fun s : ℝ => p + s • dp) dp 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dp).const_add p
  have h1 := ((contDiffAt_tubeParam hre.ne').differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [hδ'] at h1
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((2 * π * (τ + s * dp.1) : ℝ) * Complex.I))
      (e * (((2 * π * dp.1 : ℝ) : ℂ) * Complex.I)) 0 := by
    have hin : HasDerivAt (fun s : ℝ => ((2 * π * (τ + s * dp.1) : ℝ) : ℂ) * Complex.I)
        (((2 * π * dp.1 : ℝ) : ℂ) * Complex.I) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const dp.1).const_add τ).const_mul
        (2 * π)).ofReal_comp.mul_const Complex.I
      simpa using this
    simpa [he] using hin.cexp
  have hfst : HasDerivAt (fun s : ℝ => (2 + s * dp.2.re) •
      Complex.exp ((2 * π * (τ + s * dp.1) : ℝ) * Complex.I))
      ((2 : ℝ) • (e * (((2 * π * dp.1 : ℝ) : ℂ) * Complex.I)) + dp.2.re • e) 0 := by
    have hsc : HasDerivAt (fun s : ℝ => 2 + s * dp.2.re) dp.2.re 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dp.2.re).const_add 2
    have := hsc.fun_smul hexp
    simpa [he] using this
  have hδ1 : δ.1 = (2 : ℝ) • (e * (((2 * π * dp.1 : ℝ) : ℂ) * Complex.I)) + dp.2.re • e :=
    ((hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) h1).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [tubeParam, hp])).unique hfst
  have hnorm : e.re * e.re + e.im * e.im = 1 := by
    rw [he, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * τ)]
  have hrad : radial ((2 : ℝ) • e) δ = 2 * dp.2.re := by
    rw [radial, hδ1]
    simp
    linear_combination (2 * dp.2.re) * hnorm
  rw [hrad]
  have hG := DFunLike.congr_fun (C.hasFDerivAt_tube p).fderiv dp
  rw [hdp] at hG
  have hpt : (C.rho.toFun p.1, C.g (p.2.re / 2), slabHeight C.η p.2.im) =
      (C.rho.toFun τ, D.width, x - 1) := by
    simp [hp, C.g_one, slabHeight_bandHeight C.η_pos hx]
  rw [hpt] at hG
  have hpos : 0 < deriv C.g (p.2.re / 2) * (1 / 2) * dp.2.re := hf _ hG.symm
  have hk : 0 < deriv C.g (p.2.re / 2) * (1 / 2) := mul_pos (C.deriv_g _) (by norm_num)
  linarith [pos_of_mul_pos_right hpos hk.le]

end SlideWindow

end Kirby.SlideHandlebody

end
