/-
Coordinates in star-shaped slices in which the levels of a function are circles.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Round coordinates in star-shaped slices

A function of a parameter and a point of the plane, decreasing along the rays from the origin,
is radially reparametrised: the new coordinates are the old ones near the origin, where the
function is near its maximum, and send its low levels to circles.

## Main definitions

* `DefectTQFT.HandlebodyModel.SliceField`: the function and its slices.
* `DefectTQFT.HandlebodyModel.SliceField.roundCoord`: the new coordinates.

## Main results

* `DefectTQFT.HandlebodyModel.SliceField.level_le_iff`: the levels become discs.
* `DefectTQFT.HandlebodyModel.SliceField.isOpen_image`, `contDiffOn_unround`: they are
  coordinates.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace DefectTQFT.HandlebodyModel

/-- A function on star-shaped slices of `ℝ × ℂ` that is at most `edge` and decreases along rays
strictly below `top`. -/
structure SliceField where
  /-- The domain. -/
  domain : Set (ℝ × ℂ)
  /-- The function. -/
  field : ℝ × ℂ → ℝ
  /-- The supremum. -/
  edge : ℝ
  /-- The levels from here on are left alone. -/
  top : ℝ
  /-- The levels up to here become circles. -/
  low : ℝ
  /-- The coefficient of the squared radius near the origin. -/
  coeff : ℝ
  isOpen_domain : IsOpen domain
  contDiffOn_field : ContDiffOn ℝ ∞ field domain
  star : ∀ t z, (t, z) ∈ domain → ∀ s ∈ Icc (0 : ℝ) 1, (t, s • z) ∈ domain
  radial_nonpos : ∀ p ∈ domain, fderiv ℝ field p (0, p.2) ≤ 0
  radial_neg : ∀ p ∈ domain, field p < top → fderiv ℝ field p (0, p.2) < 0
  low_lt_top : low < top
  top_lt_edge : top < edge
  top_lt_axis : ∀ t, (t, 0) ∈ domain → top < field (t, 0)
  coeff_pos : 0 < coeff
  coeff_le : ∀ p ∈ domain, coeff * Complex.normSq p.2 ≤ edge - top

namespace SliceField

variable (S : SliceField)

/-- The weight of the squared radius: nought up to `low`, one from `top` on. -/
def weight (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - S.low) / (S.top - S.low))

theorem weight_of_le {x : ℝ} (h : x ≤ S.low) : S.weight x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [S.low_lt_top]))

theorem weight_of_ge {x : ℝ} (h : S.top ≤ x) : S.weight x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith [S.low_lt_top])).2 (by linarith))

theorem contDiff_weight : ContDiff ℝ ∞ S.weight :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem weight_mem (x : ℝ) : S.weight x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem monotone_weight : Monotone S.weight := fun _ _ h =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith [S.low_lt_top]))

/-- The gauge: the squared radius near the origin and the depth below the supremum far out. -/
def gauge (p : ℝ × ℂ) : ℝ :=
  S.weight (S.field p) * (S.coeff * Complex.normSq p.2) +
    (1 - S.weight (S.field p)) * (S.edge - S.field p)

/-- The squared factor of the radial change. -/
def stretchSq (p : ℝ × ℂ) : ℝ :=
  if S.top ≤ S.field p then 1 else S.gauge p / (S.coeff * Complex.normSq p.2)

/-- The round coordinates. -/
def roundCoord (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, √(S.stretchSq p) • p.2)

/-- The inverse of the round coordinates. -/
def unround : ℝ × ℂ → ℝ × ℂ :=
  invFunOn S.roundCoord S.domain

variable {S} {p : ℝ × ℂ}

/-- The ray through a point of a slice. -/
private theorem hasDerivAt_ray (t : ℝ) (a : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((t, s • a) : ℝ × ℂ)) (0, a) s := by
  have h := (hasDerivAt_const s t).prodMk ((hasDerivAt_id s).smul_const a)
  simp only [one_smul, id] at h
  exact h

private theorem contDiff_normSq_snd : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.normSq p.2 := by
  simp only [Complex.normSq_apply]
  exact ((Complex.reCLM.contDiff.comp contDiff_snd).mul
    (Complex.reCLM.contDiff.comp contDiff_snd)).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).mul (Complex.imCLM.contDiff.comp contDiff_snd))

theorem snd_ne_zero (hp : p ∈ S.domain) (h : S.field p < S.top) : p.2 ≠ 0 := fun h0 => by
  obtain ⟨t, z⟩ := p
  obtain rfl : z = 0 := h0
  exact lt_irrefl _ (h.trans (S.top_lt_axis t hp))

theorem gauge_of_ge (h : S.top ≤ S.field p) : S.gauge p = S.coeff * Complex.normSq p.2 := by
  rw [gauge, S.weight_of_ge h]
  ring

theorem gauge_pos (hz : p.2 ≠ 0) : 0 < S.gauge p := by
  have h1 : 0 < S.coeff * Complex.normSq p.2 := mul_pos S.coeff_pos (Complex.normSq_pos.2 hz)
  obtain ⟨w0, w1⟩ := S.weight_mem (S.field p)
  rcases le_or_gt S.top (S.field p) with h | h
  · rwa [gauge_of_ge h]
  · have := S.top_lt_edge
    rw [gauge]
    rcases eq_or_lt_of_le w0 with e | e
    · rw [← e]; linarith
    · nlinarith [mul_pos e h1]

theorem stretchSq_mul (hp : p ∈ S.domain) :
    S.stretchSq p * (S.coeff * Complex.normSq p.2) = S.gauge p := by
  rw [stretchSq]
  split_ifs with h
  · rw [gauge_of_ge h, one_mul]
  · refine div_mul_cancel₀ _ (mul_pos S.coeff_pos
      (Complex.normSq_pos.2 (snd_ne_zero hp (not_le.1 h)))).ne'

theorem stretchSq_pos (hp : p ∈ S.domain) : 0 < S.stretchSq p := by
  rw [stretchSq]
  split_ifs with h
  · exact one_pos
  · have hz := snd_ne_zero hp (not_le.1 h)
    exact div_pos (gauge_pos hz) (mul_pos S.coeff_pos (Complex.normSq_pos.2 hz))

theorem contDiffOn_gauge : ContDiffOn ℝ ∞ S.gauge S.domain := by
  exact ((S.contDiff_weight.comp_contDiffOn S.contDiffOn_field).mul
      (contDiffOn_const.mul contDiff_normSq_snd.contDiffOn)).add
    ((contDiffOn_const.sub (S.contDiff_weight.comp_contDiffOn S.contDiffOn_field)).mul
      (contDiffOn_const.sub S.contDiffOn_field))

theorem contDiffAt_stretchSq (hp : p ∈ S.domain) : ContDiffAt ℝ ∞ S.stretchSq p := by
  have hd := S.isOpen_domain.mem_nhds hp
  have hF : ContinuousAt S.field p := (S.contDiffOn_field.contDiffAt hd).continuousAt
  by_cases hz : p.2 = 0
  · have htop : S.top < S.field p := by
      rw [show p = (p.1, 0) from Prod.ext rfl hz] at hp ⊢
      exact S.top_lt_axis _ hp
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hF.eventually (eventually_gt_nhds htop)] with q hq
    exact if_pos hq.le
  · have hr : S.coeff * Complex.normSq p.2 ≠ 0 :=
      (mul_pos S.coeff_pos (Complex.normSq_pos.2 hz)).ne'
    refine ((contDiffOn_gauge.contDiffAt hd).div
      (contDiff_const.mul contDiff_normSq_snd).contDiffAt hr).congr_of_eventuallyEq ?_
    filter_upwards [hd, continuousAt_snd.eventually (isOpen_ne.mem_nhds hz)] with q hq hqz
    simp only [Pi.div_apply]
    rw [eq_div_iff (mul_pos S.coeff_pos (Complex.normSq_pos.2 hqz)).ne', stretchSq_mul hq]

theorem contDiffOn_roundCoord : ContDiffOn ℝ ∞ S.roundCoord S.domain := fun _ hp =>
  (contDiffAt_fst.prodMk (((contDiffAt_stretchSq hp).sqrt (stretchSq_pos hp).ne').smul
    contDiffAt_snd)).contDiffWithinAt

theorem roundCoord_of_ge (h : S.top ≤ S.field p) : S.roundCoord p = p := by
  simp [roundCoord, stretchSq, if_pos h]

theorem coeff_mul_normSq_roundCoord (hp : p ∈ S.domain) :
    S.coeff * Complex.normSq (S.roundCoord p).2 = S.gauge p := by
  rw [← stretchSq_mul hp]
  simp only [roundCoord, Complex.real_smul, map_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt (stretchSq_pos hp).le]
  ring

/-- Above a low level the gauge is small. -/
theorem gauge_le_iff {c : ℝ} (hc : c < S.low) (hp : p ∈ S.domain) :
    (S.gauge p ≤ S.edge - c ↔ c ≤ S.field p) ∧ (S.gauge p = S.edge - c ↔ S.field p = c) := by
  by_cases h : S.field p ≤ S.low
  · rw [gauge, S.weight_of_le h]
    refine ⟨⟨fun h' => by linarith, fun h' => by linarith⟩,
      fun h' => by linarith, fun h' => by linarith⟩
  · rw [not_le] at h
    have h1 : S.coeff * Complex.normSq p.2 < S.edge - c := by
      linarith [S.coeff_le p hp, S.low_lt_top]
    have h2 : S.edge - S.field p < S.edge - c := by linarith
    obtain ⟨w0, w1⟩ := S.weight_mem (S.field p)
    have h3 : S.gauge p < S.edge - c := by
      rw [gauge]
      rcases eq_or_lt_of_le w0 with e | e
      · rw [← e]; linarith
      · nlinarith
    exact ⟨⟨fun _ => by linarith, fun _ => h3.le⟩,
      fun h' => absurd h' h3.ne, fun h' => absurd h' (by linarith)⟩

/-- **The regions above the low levels become discs.** -/
theorem level_le_iff {c : ℝ} (hc : c < S.low) (hp : p ∈ S.domain) :
    (Complex.normSq (S.roundCoord p).2 ≤ (S.edge - c) / S.coeff ↔ c ≤ S.field p) ∧
      (Complex.normSq (S.roundCoord p).2 = (S.edge - c) / S.coeff ↔ S.field p = c) := by
  rw [le_div_iff₀ S.coeff_pos, eq_div_iff S.coeff_pos.ne', mul_comm, coeff_mul_normSq_roundCoord hp]
  exact gauge_le_iff hc hp

/-- The gauge grows along the rays. -/
theorem fderiv_gauge_radial_pos (hp : p ∈ S.domain) (hz : p.2 ≠ 0) :
    0 < fderiv ℝ S.gauge p (0, p.2) := by
  have hd := S.isOpen_domain.mem_nhds hp
  set γ : ℝ → ℝ × ℂ := fun s => (p.1, s • p.2) with hγ
  have hγ1 : HasDerivAt γ ((0 : ℝ), p.2) 1 := hasDerivAt_ray p.1 p.2 1
  have hp1 : γ 1 = p := by simp [hγ]
  set d := fderiv ℝ S.field p (0, p.2) with hdd
  have hF : HasDerivAt (fun s => S.field (γ s)) d 1 := by
    refine HasFDerivAt.comp_hasDerivAt 1 ?_ hγ1
    rw [hp1]
    exact ((S.contDiffOn_field.contDiffAt hd).differentiableAt (by simp)).hasFDerivAt
  set w' := deriv S.weight (S.field p)
  have hw : HasDerivAt (fun s => S.weight (S.field (γ s))) (w' * d) 1 := by
    refine HasDerivAt.comp (h₂ := S.weight) 1 ?_ hF
    rw [hp1]
    exact (S.contDiff_weight.differentiable (by simp) _).hasDerivAt
  set n := S.coeff * Complex.normSq p.2
  have hn : HasDerivAt (fun s : ℝ => S.coeff * Complex.normSq (γ s).2) (2 * n) 1 := by
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * n) (2 * n) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const n
    rw [show (fun s : ℝ => S.coeff * Complex.normSq (γ s).2) = fun s => s ^ 2 * n from
      funext fun s => by simp [hγ, n, Complex.real_smul]; ring]
    exact h2
  have hG := (hw.mul hn).add (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hw).mul
    ((hasDerivAt_const (1 : ℝ) S.edge).sub hF))
  have hG' : HasDerivAt (fun s => S.gauge (γ s)) (fderiv ℝ S.gauge p (0, p.2)) 1 := by
    refine (HasFDerivAt.comp_hasDerivAt (l := S.gauge) 1 ?_ hγ1 :)
    rw [hp1]
    exact ((contDiffOn_gauge.contDiffAt hd).differentiableAt (by simp)).hasFDerivAt
  rw [hG'.unique (hG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => rfl))]
  simp only [Pi.sub_apply, hp1]
  have hd0 : d ≤ 0 := S.radial_nonpos p hp
  have hw0 : 0 ≤ w' := S.monotone_weight.deriv_nonneg
  obtain ⟨w0, w1⟩ := S.weight_mem (S.field p)
  have hn0 : 0 < n := mul_pos S.coeff_pos (Complex.normSq_pos.2 hz)
  have hn1 := S.coeff_le p hp
  rcases le_or_gt S.top (S.field p) with h | h
  · have hw1 : w' = 0 := IsLocalMax.deriv_eq_zero
      (Filter.Eventually.of_forall fun x => by rw [S.weight_of_ge h]; exact (S.weight_mem x).2)
    rw [hw1, S.weight_of_ge h]
    nlinarith
  · have hneg : d < 0 := S.radial_neg p hp h
    have hk : 0 ≤ w' * d * (n - (S.edge - S.field p)) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hw0 hd0) (by linarith)
    rcases eq_or_lt_of_le w1 with e | e
    · rw [e] at *
      nlinarith
    · nlinarith [mul_pos (sub_pos.2 e) (neg_pos.2 hneg), mul_nonneg w0 hn0.le]

theorem injOn_roundCoord : InjOn S.roundCoord S.domain := by
  rintro ⟨t, z⟩ hp ⟨t', z'⟩ hq h
  obtain rfl : t = t' := congrArg Prod.fst h
  have h2 : √(S.stretchSq (t, z)) • z = √(S.stretchSq (t, z')) • z' := congrArg Prod.snd h
  have hs := Real.sqrt_pos.2 (stretchSq_pos hp)
  have hs' := Real.sqrt_pos.2 (stretchSq_pos hq)
  -- `b` is on the segment to `a` and has the same gauge
  have key : ∀ (a b : ℂ) (l : ℝ), (t, a) ∈ S.domain → b = l • a → 0 ≤ l → l < 1 → a ≠ 0 →
      S.gauge (t, b) < S.gauge (t, a) := by
    intro a b l ha hb hl hl' ha0
    subst hb
    let γ : ℝ → ℝ × ℂ := fun s => (t, s • a)
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S.domain := fun s => S.star t a ha s
    have hmono : StrictMonoOn (fun s => S.gauge (γ s)) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (contDiffOn_gauge.continuousOn.comp (by fun_prop) hmem) fun s hs => ?_
      rw [interior_Icc] at hs
      have hm := hmem s (Ioo_subset_Icc_self hs)
      have hγs : HasDerivAt γ ((0 : ℝ), a) s := hasDerivAt_ray t a s
      have hD := (((contDiffOn_gauge.contDiffAt (S.isOpen_domain.mem_nhds hm)).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt s hγs
      rw [show (fun s => S.gauge (γ s)) = S.gauge ∘ γ from rfl, hD.deriv]
      have hpos := fderiv_gauge_radial_pos hm (smul_ne_zero hs.1.ne' ha0)
      rw [show ((0 : ℝ), (γ s).2) = s • ((0 : ℝ), a) by simp [γ], map_smul, smul_eq_mul] at hpos
      exact pos_of_mul_pos_right hpos hs.1.le
    have := hmono ⟨hl, hl'.le⟩ (right_mem_Icc.2 zero_le_one) hl'
    simpa [γ] using this
  have hgauge : S.gauge (t, z) = S.gauge (t, z') := by
    rw [← coeff_mul_normSq_roundCoord hp, ← coeff_mul_normSq_roundCoord hq]
    simp only [roundCoord, h2]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [smul_zero] at h2
    rw [(smul_eq_zero.1 h2.symm).resolve_left hs'.ne']
  rcases eq_or_ne z' 0 with rfl | hz'
  · rw [smul_zero] at h2
    rw [(smul_eq_zero.1 h2).resolve_left hs.ne']
  set l := √(S.stretchSq (t, z)) / √(S.stretchSq (t, z')) with hl
  have hz'l : z' = l • z := by
    rw [hl, div_eq_inv_mul, mul_smul, h2, inv_smul_smul₀ hs'.ne']
  have hl0 : 0 < l := div_pos hs hs'
  rcases lt_trichotomy l 1 with h1 | h1 | h1
  · exact absurd hgauge (key z z' l hp hz'l hl0.le h1 hz).ne'
  · rw [hz'l, h1, one_smul]
  · refine absurd hgauge
      (key z' z l⁻¹ hq ?_ (inv_nonneg.2 hl0.le) (inv_lt_one_of_one_lt₀ h1) hz').ne
    rw [hz'l, inv_smul_smul₀ hl0.ne']

theorem bijective_fderiv_roundCoord (hp : p ∈ S.domain) :
    Bijective (fderiv ℝ S.roundCoord p) := by
  have hd := S.isOpen_domain.mem_nhds hp
  suffices hinj : Injective (fderiv ℝ S.roundCoord p) from
    ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ S.roundCoord p : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))
      hinj⟩
  have hσ : ContDiffAt ℝ ∞ (fun q => √(S.stretchSq q)) p :=
    (contDiffAt_stretchSq hp).sqrt (stretchSq_pos hp).ne'
  set σ := √(S.stretchSq p) with hσ0
  set σ' := fderiv ℝ (fun q => √(S.stretchSq q)) p
  have hD : HasFDerivAt S.roundCoord ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (σ • ContinuousLinearMap.snd ℝ ℝ ℂ + σ'.smulRight p.2)) p :=
    hasFDerivAt_fst.prodMk ((hσ.differentiableAt (by simp)).hasFDerivAt.smul hasFDerivAt_snd)
  rw [hD.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, ContinuousLinearMap.coe_fst',
    _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply] at hv
  obtain ⟨h1, h2⟩ := hv
  have hpos : 0 < σ := Real.sqrt_pos.2 (stretchSq_pos hp)
  rcases eq_or_ne p.2 0 with hz | hz
  · rw [hz, smul_zero, add_zero, smul_eq_zero] at h2
    exact Prod.ext h1 (h2.resolve_left hpos.ne')
  set l : ℝ := -(σ' v) / σ
  have hv2 : v.2 = l • p.2 := by
    have : σ • v.2 = (-(σ' v)) • p.2 := by rw [neg_smul, eq_neg_iff_add_eq_zero, h2]
    rw [show l = σ⁻¹ * -(σ' v) by simp [l, div_eq_inv_mul], mul_smul, ← this,
      inv_smul_smul₀ hpos.ne']
  have hv' : v = l • ((0 : ℝ), p.2) := Prod.ext (by simp [h1]) (by simp [hv2])
  rw [hv', map_smul, smul_eq_mul] at h2
  simp only [Prod.smul_mk, smul_zero] at h2
  rw [smul_smul, ← add_smul, smul_eq_zero] at h2
  have h3 : l * (σ + σ' (0, p.2)) = 0 := by linarith [h2.resolve_right hz]
  -- the gauge grows along the ray, so the second factor is positive
  have hG : HasFDerivAt S.gauge ((2 * σ * (S.coeff * Complex.normSq p.2)) • σ' +
      (σ ^ 2 * S.coeff) • fderiv ℝ (fun q : ℝ × ℂ => Complex.normSq q.2) p) p := by
    have hn : DifferentiableAt ℝ (fun q : ℝ × ℂ => Complex.normSq q.2) p := by
      simp only [Complex.normSq_apply]
      exact (((Complex.reCLM.differentiable.comp differentiable_snd).mul
        (Complex.reCLM.differentiable.comp differentiable_snd)).add
        ((Complex.imCLM.differentiable.comp differentiable_snd).mul
        (Complex.imCLM.differentiable.comp differentiable_snd))) p
    have := (((hσ.differentiableAt (by simp)).hasFDerivAt.pow 2).mul
      (hn.hasFDerivAt.const_mul S.coeff))
    refine (this.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext w <;> simp [σ'] <;> ring
    · filter_upwards [hd] with q hq
      simp only [Pi.mul_apply, Real.sq_sqrt (stretchSq_pos hq).le, stretchSq_mul hq]
  have hn' : fderiv ℝ (fun q : ℝ × ℂ => Complex.normSq q.2) p (0, p.2) =
      2 * Complex.normSq p.2 := by
    have hn : DifferentiableAt ℝ (fun q : ℝ × ℂ => Complex.normSq q.2) p := by
      simp only [Complex.normSq_apply]
      exact (((Complex.reCLM.differentiable.comp differentiable_snd).mul
        (Complex.reCLM.differentiable.comp differentiable_snd)).add
        ((Complex.imCLM.differentiable.comp differentiable_snd).mul
        (Complex.imCLM.differentiable.comp differentiable_snd))) p
    have hγ := hasDerivAt_ray p.1 p.2 1
    have h1' := (by simpa using hn.hasFDerivAt : HasFDerivAt _ _ ((fun s : ℝ => (p.1, s • p.2)) 1)
      ).comp_hasDerivAt 1 hγ
    have h2' : HasDerivAt (fun s : ℝ => s ^ 2 * Complex.normSq p.2) (2 * Complex.normSq p.2) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (Complex.normSq p.2)
    refine h1'.unique ?_
    rw [show ((fun q : ℝ × ℂ => Complex.normSq q.2) ∘ fun s : ℝ => (p.1, s • p.2)) =
      fun s => s ^ 2 * Complex.normSq p.2 from funext fun s => by
        simp only [Function.comp, Complex.real_smul, map_mul, Complex.normSq_ofReal]
        ring]
    exact h2'
  have hpos' := fderiv_gauge_radial_pos hp hz
  rw [hG.fderiv] at hpos'
  simp only [_root_.add_apply, _root_.smul_apply, hn',
    smul_eq_mul] at hpos'
  have hne : σ + σ' (0, p.2) ≠ 0 := fun e => by
    have : σ' (0, p.2) = -σ := by linarith
    rw [this] at hpos'
    nlinarith
  rw [hv', (mul_eq_zero.1 h3).resolve_right hne, zero_smul]

theorem isOpen_image : IsOpen (S.roundCoord '' S.domain) :=
  (Manifold.contDiffOn_invFunOn_of_bijective_fderiv S.isOpen_domain contDiffOn_roundCoord
    injOn_roundCoord fun _ hp => bijective_fderiv_roundCoord hp).1

theorem contDiffOn_unround : ContDiffOn ℝ ∞ S.unround (S.roundCoord '' S.domain) :=
  (Manifold.contDiffOn_invFunOn_of_bijective_fderiv S.isOpen_domain contDiffOn_roundCoord
    injOn_roundCoord fun _ hp => bijective_fderiv_roundCoord hp).2

theorem unround_roundCoord (hp : p ∈ S.domain) : S.unround (S.roundCoord p) = p :=
  injOn_roundCoord.leftInvOn_invFunOn hp

theorem roundCoord_unround (hp : p ∈ S.roundCoord '' S.domain) :
    S.roundCoord (S.unround p) = p ∧ S.unround p ∈ S.domain :=
  ⟨invFunOn_eq hp, invFunOn_mem hp⟩

/-- A disc is covered where every ray gets below a lower level. -/
theorem mem_image_roundCoord {t : ℝ} {c : ℝ} (hc : c < S.low) {w : ℂ}
    (h0 : (t, 0) ∈ S.domain) (hw : Complex.normSq w ≤ (S.edge - c) / S.coeff)
    (hout : ∀ u : ℂ, u ≠ 0 → ∃ s : ℝ, 0 < s ∧ (t, s • u) ∈ S.domain ∧ S.field (t, s • u) ≤ c) :
    (t, w) ∈ S.roundCoord '' S.domain := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact ⟨_, h0, by simp [roundCoord]⟩
  obtain ⟨s, hs, hsd, hsF⟩ := hout w hw0
  let f : ℝ → ℝ := fun x => Complex.normSq (S.roundCoord (t, x • (s • w))).2
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, (t, x • (s • w)) ∈ S.domain := fun x => S.star t _ hsd x
  have hf : ContinuousOn f (Icc 0 1) := Complex.continuous_normSq.comp_continuousOn
    (continuous_snd.comp_continuousOn
      (contDiffOn_roundCoord.continuousOn.comp (by fun_prop) hmem))
  have h1 : Complex.normSq w ≤ f 1 := by
    refine hw.trans ?_
    simp only [f, one_smul]
    rw [div_le_iff₀ S.coeff_pos, mul_comm, coeff_mul_normSq_roundCoord hsd]
    rcases eq_or_lt_of_le hsF with e | e
    · exact ((gauge_le_iff hc hsd).2.2 e).ge
    · exact (not_le.1 fun h' => e.not_ge ((gauge_le_iff hc hsd).1.1 h')).le
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc zero_le_one hf
    (show Complex.normSq w ∈ Icc (f 0) (f 1) from
      ⟨by simp [f, roundCoord, Complex.normSq_nonneg], h1⟩)
  refine ⟨_, hmem x hx, Prod.ext rfl ?_⟩
  set σ := √(S.stretchSq (t, x • (s • w))) * (x * s) with hσ
  have hσw : (S.roundCoord (t, x • (s • w))).2 = σ • w := by
    simp only [roundCoord, hσ, smul_smul]
  have e : σ ^ 2 * Complex.normSq w = Complex.normSq w := by
    refine Eq.trans ?_ hfx
    show _ = Complex.normSq (S.roundCoord _).2
    rw [hσw, Complex.real_smul, map_mul, Complex.normSq_ofReal]
    ring
  have hσ0 : 0 ≤ σ := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hx.1 hs.le)
  have hσ1 : σ = 1 := by
    have h2 : σ ^ 2 = 1 := by
      simpa [(Complex.normSq_pos.2 hw0).ne'] using e
    nlinarith
  rw [hσw, hσ1, one_smul]

end SliceField

end DefectTQFT.HandlebodyModel

end
