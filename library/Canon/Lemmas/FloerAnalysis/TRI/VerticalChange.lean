/-
Weak derivatives and integrability under a change of the second coordinate of the plane.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.TRI.Substitution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A change of the second coordinate

For an increasing smooth bijection `φ` of the line with inverse `ψ`, let `Q (s, t) = (s, ψ t)`.
If `gs` and `gt` are the weak derivatives of `f` on an open set `U` then `gs ∘ Q` and
`ψ' gt ∘ Q` are those of `f ∘ Q` on the preimage of `U`.

## Main results

* `FloerAnalysis.hasWeakPartial_comp_vertical`: the weak derivatives.
* `FloerAnalysis.memLp_comp_vertical`: composition keeps `L^p` maps.
* `FloerAnalysis.contDiffOn_of_weak_stretched`: interior smoothness for `φ' ∂ₛf + a ∂ₜf + b = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis

variable {φ ψ : ℝ → ℝ}

/-- The derivative of a change of the second coordinate. -/
theorem hasFDerivAt_vertical (hφ : ContDiff ℝ ∞ φ) (x : ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ => (y.1, φ y.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv φ x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
  hasFDerivAt_fst.prodMk
    (((hφ.differentiable (by simp)) x.2).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_snd)

/-- Its Jacobian is the derivative. -/
theorem det_vertical (a : ℝ) :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = a := by
  have h : (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ) :
      ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
        (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) :=
    LinearMap.ext fun v => by simp
  rw [ContinuousLinearMap.det, h, LinearMap.det_prodMap]
  simp

/-- Composition with a change of the second coordinate keeps `L^p` maps. -/
theorem memLp_comp_vertical {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    (hψ : ContDiff ℝ ∞ ψ) (hinj : Function.Injective ψ) {m : ℝ} (hm : 0 < m)
    (hψm : ∀ t, m ≤ deriv ψ t) {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) {g : ℝ × ℝ → V}
    (hg : MemLp g p (volume.restrict U)) :
    MemLp (fun x : ℝ × ℝ => g (x.1, ψ x.2)) p
      (volume.restrict ((fun x : ℝ × ℝ => (x.1, ψ x.2)) ⁻¹' U)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set Q : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, ψ x.2)
  have hQ : Continuous Q := continuous_fst.prodMk (hψ.continuous.comp continuous_snd)
  have hle : Measure.map Q (volume.restrict (Q ⁻¹' U)) ≤
      (ENNReal.ofReal m)⁻¹ • volume.restrict U :=
    map_restrict_le_smul_of_le_det (hQ.measurable hU)
      (fun x _ => (hasFDerivAt_vertical hψ x).hasFDerivWithinAt)
      (fun x _ y _ e => Prod.ext (congrArg Prod.fst e :) (hinj (congrArg Prod.snd e :)))
      (mapsTo_preimage _ _) hm fun x _ => by
        rw [det_vertical]
        exact (hψm _).trans (le_abs_self _)
  exact ((hg.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne')).mono_measure
    hle).comp_of_map hQ.measurable.aemeasurable

/-- A change of the second coordinate carries null sets to null sets. -/
theorem ae_comp_vertical (hψ : ContDiff ℝ ∞ ψ) (hinj : Function.Injective ψ) {m : ℝ} (hm : 0 < m)
    (hψm : ∀ t, m ≤ deriv ψ t) {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) {P : ℝ × ℝ → Prop}
    (hP : ∀ᵐ x ∂volume.restrict U, P x) :
    ∀ᵐ x ∂volume.restrict ((fun x : ℝ × ℝ => (x.1, ψ x.2)) ⁻¹' U), P (x.1, ψ x.2) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set Q : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, ψ x.2)
  have hQ : Continuous Q := continuous_fst.prodMk (hψ.continuous.comp continuous_snd)
  have hle : Measure.map Q (volume.restrict (Q ⁻¹' U)) ≤
      (ENNReal.ofReal m)⁻¹ • volume.restrict U :=
    map_restrict_le_smul_of_le_det (hQ.measurable hU)
      (fun x _ => (hasFDerivAt_vertical hψ x).hasFDerivWithinAt)
      (fun x _ y _ e => Prod.ext (congrArg Prod.fst e :) (hinj (congrArg Prod.snd e :)))
      (mapsTo_preimage _ _) hm fun x _ => by
        rw [det_vertical]
        exact (hψm _).trans (le_abs_self _)
  exact ae_of_ae_map hQ.measurable.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul hle).ae_le hP)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Weak derivatives under a change of the second coordinate.** -/
theorem hasWeakPartial_comp_vertical (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hpos : ∀ t, 0 < deriv φ t) (hψφ : ∀ t, ψ (φ t) = t) (hφψ : ∀ t, φ (ψ t) = t)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f gs gt : ℝ × ℝ → V}
    (hs : HasWeakPartial U (1, 0) f gs) (ht : HasWeakPartial U (0, 1) f gt) :
    HasWeakPartial ((fun x : ℝ × ℝ => (x.1, ψ x.2)) ⁻¹' U) (1, 0) (fun x => f (x.1, ψ x.2))
        (fun x => gs (x.1, ψ x.2)) ∧
      HasWeakPartial ((fun x : ℝ × ℝ => (x.1, ψ x.2)) ⁻¹' U) (0, 1) (fun x => f (x.1, ψ x.2))
        (fun x => deriv ψ x.2 • gt (x.1, ψ x.2)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set Q : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, ψ x.2)
  set P : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, φ x.2)
  have hPs : ContDiff ℝ ∞ P := contDiff_fst.prodMk (hφ.comp contDiff_snd)
  have hQc : Continuous Q := continuous_fst.prodMk (hψ.continuous.comp continuous_snd)
  have hQP : ∀ x, Q (P x) = x := fun x => Prod.ext rfl (hψφ x.2)
  have hPQ : ∀ x, P (Q x) = x := fun x => Prod.ext rfl (hφψ x.2)
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := P, invFun := Q, left_inv := hQP, right_inv := hPQ
      continuous_toFun := hPs.continuous, continuous_invFun := hQc }
  have himage : P '' U = Q ⁻¹' U :=
    congrFun (Set.image_eq_preimage_of_inverse hQP hPQ) U
  have hd : ∀ x ∈ U, HasFDerivWithinAt P ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv φ x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) U x := fun x _ =>
    (hasFDerivAt_vertical hφ x).hasFDerivWithinAt
  have hdet : ∀ x : ℝ × ℝ, |((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv φ x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)).det| = deriv φ x.2 := fun x => by
    rw [det_vertical, abs_of_pos (hpos _)]
  have hint : ∀ F : ℝ × ℝ → V,
      (IntegrableOn F (Q ⁻¹' U) ↔ IntegrableOn (fun x => deriv φ x.2 • F (P x)) U) ∧
        ∫ x in Q ⁻¹' U, F x = ∫ x in U, deriv φ x.2 • F (P x) := fun F => by
    refine ⟨?_, ?_⟩
    · simpa only [himage, hdet] using integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        volume hU.measurableSet hd e.injective.injOn F
    · simpa only [himage, hdet] using integral_image_eq_integral_abs_det_fderiv_smul
        volume hU.measurableSet hd e.injective.injOn F
  have hchain : ∀ (w : ℝ × ℝ → ℝ), ContDiff ℝ ∞ w → ∀ (x v : ℝ × ℝ),
      fderiv ℝ (fun y => w (P y)) x v = fderiv ℝ w (P x) (v.1, deriv φ x.2 * v.2) :=
    fun w hw x v => by
      have h : HasFDerivAt (fun y => w (P y)) _ x :=
        (hw.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_vertical hφ x)
      rw [h.fderiv]
      simp [P]
  have htest : ∀ w : ℝ × ℝ → ℝ, HasCompactSupport w → tsupport w ⊆ interior (Q ⁻¹' U) →
      HasCompactSupport (fun y => w (P y)) ∧ tsupport (fun y => w (P y)) ⊆ interior U :=
    fun w hc hsub => ⟨hc.comp_homeomorph e, fun y hy => by
      have hy' := hsub (tsupport_comp_subset_preimage w hPs.continuous hy)
      rw [(hU.preimage hQc).interior_eq, mem_preimage, hQP] at hy'
      rwa [hU.interior_eq]⟩
  refine ⟨fun w hw hc hsub => ?_, fun w hw hc hsub => ?_⟩
  · obtain ⟨hc', hsub'⟩ := htest w hc hsub
    have hφ' : ContDiff ℝ ∞ fun y : ℝ × ℝ => deriv φ y.2 :=
      (contDiff_infty_iff_deriv.1 hφ).2.comp contDiff_snd
    obtain ⟨h₁, h₂, he⟩ := hs (fun y => deriv φ y.2 * w (P y)) (hφ'.mul (hw.comp hPs))
      hc'.mul_left ((tsupport_mul_subset_right).trans hsub')
    have hd₁ : ∀ y, fderiv ℝ (fun y => deriv φ y.2 * w (P y)) y (1, 0) =
        deriv φ y.2 * fderiv ℝ w (P y) (1, 0) := fun y => by
      have hz : fderiv ℝ (fun y : ℝ × ℝ => deriv φ y.2) y (1, 0) = 0 := by
        have hd' : HasDerivAt (deriv φ) (deriv (deriv φ) y.2) y.2 :=
          (((contDiff_infty_iff_deriv.1 hφ).2.differentiable (by simp)) y.2).hasDerivAt
        have h : HasFDerivAt (fun y : ℝ × ℝ => deriv φ y.2)
            (deriv (deriv φ) y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
          hd'.comp_hasFDerivAt y hasFDerivAt_snd
        rw [h.fderiv]
        simp
      rw [fderiv_fun_mul (hφ'.differentiable (by simp) y)
        (show DifferentiableAt ℝ (fun y => w (P y)) y from
          (hw.comp hPs).differentiable (by simp) y)]
      simp [hchain w hw, hz]
    obtain ⟨i₁, e₁⟩ := hint fun x => w x • gs (Q x)
    obtain ⟨i₂, e₂⟩ := hint fun x => fderiv ℝ w x (1, 0) • f (Q x)
    simp only [hQP, smul_smul] at i₁ i₂ e₁ e₂
    simp only [hd₁] at h₂ he
    exact ⟨i₁.2 h₁, i₂.2 h₂, by rw [e₁, e₂]; exact he⟩
  · obtain ⟨hc', hsub'⟩ := htest w hc hsub
    obtain ⟨h₁, h₂, he⟩ := ht (fun y => w (P y)) (hw.comp hPs) hc' hsub'
    have hone : ∀ y : ℝ × ℝ, deriv φ y.2 * deriv ψ (φ y.2) = 1 := fun y => by
      have h := ((hψ.differentiable (by simp) (φ y.2)).hasDerivAt.comp y.2
        (hφ.differentiable (by simp) y.2).hasDerivAt).deriv
      rw [show ψ ∘ φ = id from funext hψφ, deriv_id] at h
      rw [mul_comm]
      exact h.symm
    obtain ⟨i₁, e₁⟩ := hint fun x => w x • deriv ψ x.2 • gt (Q x)
    obtain ⟨i₂, e₂⟩ := hint fun x => fderiv ℝ w x (0, 1) • f (Q x)
    have hs₁ : ∀ y, deriv φ y.2 • (w (P y) • deriv ψ (P y).2 • gt y) = w (P y) • gt y := fun y => by
      rw [smul_comm (w (P y)), smul_smul, hone, one_smul]
    have hd₂ : ∀ y, fderiv ℝ (fun y => w (P y)) y (0, 1) =
        deriv φ y.2 * fderiv ℝ w (P y) (0, 1) := fun y => by
      rw [hchain w hw, show ((0 : ℝ), deriv φ y.2 * 1) = deriv φ y.2 • ((0 : ℝ), (1 : ℝ)) by simp,
        map_smul, smul_eq_mul]
    simp only [hQP, hs₁] at i₁ e₁
    simp only [hQP, smul_smul] at i₂ e₂
    simp only [hd₂] at h₂ he
    exact ⟨i₁.2 h₁, i₂.2 h₂, by rw [e₁, e₂]; exact he⟩

/-- **Interior smoothness with a stretched time.**  A continuous weak solution of
`φ' ∂ₛf + a ∂ₜf + b = 0`, with smooth coefficients and `a² = -1`, is smooth and solves the
equation classically: in the time `φ t` it is a quasilinear Cauchy-Riemann equation. -/
theorem contDiffOn_of_weak_stretched {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ t, 0 < deriv φ t) (hψφ : ∀ t, ψ (φ t) = t)
    (hφψ : ∀ t, φ (ψ t) = t) {m : ℝ} (hm : 0 < m) (hψm : ∀ t, m ≤ deriv ψ t)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) {N : Set E} (hN : IsOpen N)
    {a : (ℝ × ℝ) × E → E →L[ℝ] E} {b : (ℝ × ℝ) × E → E} (ha : ContDiffOn ℝ ∞ a (O ×ˢ N))
    (hb : ContDiffOn ℝ ∞ b (O ×ˢ N)) (ha2 : ∀ x ∈ O ×ˢ N, ∀ w, a x (a x w) = -w)
    {f gs gt : ℝ × ℝ → E} (hf : ContinuousOn f O) (hfN : ∀ x ∈ O, f x ∈ N)
    (hgs : MemLp gs p (volume.restrict O)) (hgt : MemLp gt p (volume.restrict O))
    (hws : HasWeakPartial O (1, 0) f gs) (hwt : HasWeakPartial O (0, 1) f gt)
    (heq : ∀ᵐ x ∂volume.restrict O,
      deriv φ x.2 • gs x + a (x, f x) (gt x) + b (x, f x) = 0) :
    ContDiffOn ℝ ∞ f O ∧ ∀ x ∈ O, deriv φ x.2 • fderiv ℝ f x (1, 0) +
      a (x, f x) (fderiv ℝ f x (0, 1)) + b (x, f x) = 0 := by
  set Q : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, ψ x.2)
  set P : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, φ x.2)
  have hQP : ∀ x, Q (P x) = x := fun x => Prod.ext rfl (hψφ x.2)
  have hQs : ContDiff ℝ ∞ Q := contDiff_fst.prodMk (hψ.comp contDiff_snd)
  have hPs : ContDiff ℝ ∞ P := contDiff_fst.prodMk (hφ.comp contDiff_snd)
  have hinj : Function.Injective ψ := (Function.RightInverse.injective hφψ)
  have hdψ : ∀ t, deriv ψ t = (deriv φ (ψ t))⁻¹ := fun t => by
    refine eq_inv_of_mul_eq_one_left ?_
    have h := (((hφ.differentiable (by simp)) (ψ t)).hasDerivAt.comp t
      (hψ.differentiable (by simp) t).hasDerivAt).deriv
    rw [show φ ∘ ψ = id from funext hφψ, deriv_id] at h
    rw [mul_comm]
    exact h.symm
  have hψd : ContDiff ℝ ∞ fun x : ℝ × ℝ => deriv ψ x.2 :=
    (contDiff_infty_iff_deriv.1 hψ).2.comp contDiff_snd
  have hι : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × E => (Q q.1, q.2) :=
    (hQs.comp contDiff_fst).prodMk contDiff_snd
  have hmap : MapsTo (fun q : (ℝ × ℝ) × E => (Q q.1, q.2)) ((Q ⁻¹' O) ×ˢ N) (O ×ˢ N) :=
    fun q hq => ⟨hq.1, hq.2⟩
  obtain ⟨hws', hwt'⟩ := hasWeakPartial_comp_vertical hφ hψ hpos hψφ hφψ hO hws hwt
  have hgt' := memLp_comp_vertical hψ hinj hm hψm hO.measurableSet hgt
  have hO' : IsOpen (Q ⁻¹' O) := hO.preimage hQs.continuous
  have hA := ha.comp hι.contDiffOn hmap
  have hB := ((hψd.comp contDiff_fst).contDiffOn.smul (hb.comp hι.contDiffOn hmap)).neg
  obtain ⟨hsm, he⟩ := contDiffOn_of_weak_quasilinear hp hp' hO' (hO'.prod hN) hA hB
    (fun q hq w => ha2 _ (hmap hq) w) (hf.comp hQs.continuous.continuousOn fun x hx => hx)
    (fun x hx => ⟨hx, hfN _ hx⟩)
    (fun K hK _ => (memLp_comp_vertical hψ hinj hm hψm hO.measurableSet hgs).mono_measure
      (Measure.restrict_mono hK le_rfl))
    (fun K hK hKc => by
      obtain ⟨c, hc⟩ := hKc.exists_bound_of_continuousOn hψd.continuous.continuousOn
      refine MemLp.of_le_mul (c := c) (hgt'.mono_measure (Measure.restrict_mono hK le_rfl))
        (hψd.continuous.aestronglyMeasurable.smul
          (hgt'.mono_measure (Measure.restrict_mono hK le_rfl)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hc x hx) (norm_nonneg _)))
    hws' hwt' (by
      filter_upwards [ae_comp_vertical hψ hinj hm hψm hO.measurableSet heq] with x hx
      simp only [Function.comp_apply, Pi.smul_apply', hdψ, map_smul, Q] at hx ⊢
      have hne := (hpos (ψ x.2)).ne'
      generalize deriv φ (ψ x.2) = l at hx hne ⊢
      have hx' := congrArg (fun w => l⁻¹ • w) hx
      simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hne, one_smul] at hx'
      linear_combination (norm := module) hx')
  have hPm : MapsTo P O (Q ⁻¹' O) := fun x hx => by simpa only [mem_preimage, hQP] using hx
  have hfeq : f = fun x => f (Q (P x)) := funext fun x => by rw [hQP]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hfeq]
    exact hsm.comp hPs.contDiffOn hPm
  have hd : HasFDerivAt f ((fderiv ℝ (fun y => f (Q y)) (P x)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv φ x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) x := by
    rw [congrArg (fun g => HasFDerivAt g _ x) hfeq]
    exact ((hsm.contDiffAt (hO'.mem_nhds (hPm hx))).differentiableAt
      (by simp)).hasFDerivAt.comp x (hasFDerivAt_vertical hφ x)
  have h := he (P x) (hPm hx)
  simp only [Function.comp_def, Pi.smul_apply', hQP, hdψ] at h
  rw [show ψ (P x).2 = x.2 from hψφ x.2] at h
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero,
    mul_one]
  rw [show ((0 : ℝ), deriv φ x.2) = deriv φ x.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, map_smul]
  have h' := congrArg (fun w => deriv φ x.2 • w) h
  simp only [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ (hpos x.2).ne', one_smul] at h'
  linear_combination (norm := module) h'

end FloerAnalysis
