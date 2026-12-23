/-
Roundings of the positive part, and the corner rounding of the stabilisation model.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Roundings of a corner

A rounding of the positive part is a smooth function with slope between `0` and `1` which is `0`
below `-1/16` and the identity above `1/16`. Rounding the corner of `u ≤ 0` or `v ≤ 0` by it
means taking `u - h (u - v) ≤ 0`. The corner `u v ≤ χ (u + v)` of the stabilisation model is one
of these: on each line `u - v = δ` its boundary is the point where `(u + v) ^ 2 - 4 χ (u + v)` is
`δ ^ 2`.

## Main results

* `Bridge.HeegaardStable.IsRamp`: the roundings; `isRamp_ramp`, `IsRamp.rescale`.
* `Bridge.HeegaardStable.exists_isRamp_of_profile`: the corner of the model as a rounding.
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Bridge.HeegaardStable

/-- A rounding of the positive part. -/
structure IsRamp (h : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ h
  /-- Its slope is between `0` and `1`. -/
  deriv_mem : ∀ x, deriv h x ∈ Icc (0 : ℝ) 1
  /-- It vanishes far below zero. -/
  eq_zero : ∀ x ≤ -(1 / 16 : ℝ), h x = 0
  /-- It is the identity far above zero. -/
  eq_self : ∀ x : ℝ, 1 / 16 ≤ x → h x = x

/-- The standard rounding is one. -/
theorem isRamp_ramp : IsRamp ramp where
  contDiff := contDiff_ramp
  deriv_mem x := by
    rw [(hasDerivAt_ramp x).deriv]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  eq_zero _ := ramp_eq_zero
  eq_self _ := ramp_eq_self

namespace IsRamp

variable {h : ℝ → ℝ} (hh : IsRamp h)
include hh

/-- A rounding is differentiable. -/
theorem hasDerivAt (x : ℝ) : HasDerivAt h (deriv h x) x :=
  (hh.contDiff.differentiable (by simp) x).hasDerivAt

/-- A rounding is monotone. -/
theorem monotone : Monotone h :=
  monotone_of_deriv_nonneg (hh.contDiff.differentiable (by simp)) fun x => (hh.deriv_mem x).1

/-- A rounding is not negative. -/
theorem nonneg (x : ℝ) : 0 ≤ h x := by
  rcases le_total x (-(1 / 16)) with hx | hx
  · rw [hh.eq_zero x hx]
  · exact (hh.eq_zero _ le_rfl).symm.le.trans (hh.monotone hx)

/-- A rounding lies above the identity. -/
theorem self_le (x : ℝ) : x ≤ h x := by
  have hm : Monotone fun x => x - h x := by
    refine monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_id x).sub (hh.hasDerivAt x))
      fun x => ?_
    exact sub_nonneg.2 (hh.deriv_mem x).2
  have := hm (le_max_left x (1 / 16))
  simp only [hh.eq_self _ (le_max_right x (1 / 16)), sub_self] at this
  linarith

/-- Below `1 / 16` a rounding is at most `1 / 16`. -/
theorem le_of_le {x : ℝ} (hx : x ≤ 1 / 16) : h x ≤ 1 / 16 :=
  (hh.monotone hx).trans (hh.eq_self _ le_rfl).le

/-- Where a rounding vanishes its slope does. -/
theorem deriv_eq_zero_of_eq_zero {x : ℝ} (hx : h x = 0) : deriv h x = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => hx ▸ hh.nonneg y)

/-- Where a rounding is the identity its slope is one. -/
theorem deriv_eq_one_of_eq_self {x : ℝ} (hx : h x = x) : deriv h x = 1 := by
  have hm : IsLocalMax (fun y => y - h y) x :=
    Eventually.of_forall fun y => show y - h y ≤ x - h x by
      rw [hx, sub_self]; exact sub_nonpos.2 (hh.self_le y)
  have := hm.hasDerivAt_eq_zero ((hasDerivAt_id x).sub (hh.hasDerivAt x))
  linarith

/-- Scaling a rounding down gives a rounding. -/
theorem rescale {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) : IsRamp fun x => γ * h (x / γ) := by
  refine ⟨contDiff_const.mul (hh.contDiff.comp (contDiff_id.div_const γ)), fun x => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · have hd : HasDerivAt (fun x => γ * h (x / γ)) (deriv h (x / γ)) x := by
      refine (((hh.hasDerivAt (x / γ)).comp x ((hasDerivAt_id x).div_const γ)).const_mul
        γ).congr_deriv ?_
      field_simp
    rw [hd.deriv]
    exact hh.deriv_mem _
  · rw [hh.eq_zero _ (by rw [div_le_iff₀ hγ]; linarith), mul_zero]
  · rw [hh.eq_self _ (by rw [le_div_iff₀ hγ]; linarith)]
    field_simp

/-- Convex combinations of roundings are roundings. -/
theorem convex {k : ℝ → ℝ} (hk : IsRamp k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsRamp fun x => (1 - s) * h x + s * k x := by
  refine ⟨(contDiff_const.mul hh.contDiff).add (contDiff_const.mul hk.contDiff), fun x => ?_,
    fun x hx => by simp [hh.eq_zero x hx, hk.eq_zero x hx],
    fun x hx => by rw [hh.eq_self x hx, hk.eq_self x hx]; ring⟩
  have hd : HasDerivAt (fun x => (1 - s) * h x + s * k x) _ x :=
    ((hh.hasDerivAt x).const_mul (1 - s)).add ((hk.hasDerivAt x).const_mul s)
  rw [hd.deriv]
  exact convex_Icc 0 1 (hh.deriv_mem x) (hk.deriv_mem x) (sub_nonneg.2 hs.2) hs.1
    (sub_add_cancel _ _)

end IsRamp

/-- **The corner of the stabilisation model is a rounding.** For an admissible profile `χ` there
is a rounding `h` with: `u ≤ 0`, or `v ≤ 0`, or `u v ≤ χ (u + v)` exactly when `u - h (u - v)` is
not positive. -/
theorem exists_isRamp_of_profile {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hanti : Antitone χ)
    (h0 : 0 < χ 0) (hz : ∀ s, 1 / 16 ≤ s → χ s = 0) :
    ∃ h : ℝ → ℝ, IsRamp h ∧
      ∀ u v : ℝ, (u ≤ 0 ∨ v ≤ 0 ∨ u * v ≤ χ (u + v)) ↔ u - h (u - v) ≤ 0 := by
  set g : ℝ → ℝ := fun σ => σ ^ 2 - 4 * χ σ
  have hg : ContDiff ℝ ∞ g := (contDiff_id.pow 2).sub (contDiff_const.mul hχ)
  have hgd : ∀ σ, HasDerivAt g (2 * σ - 4 * deriv χ σ) σ := fun σ => by
    refine (((hasDerivAt_id σ).pow 2).sub
      ((hχ.differentiable (by simp) σ).hasDerivAt.const_mul 4)).congr_deriv ?_
    simp
  have hgpos : ∀ σ, 0 < σ → 0 < 2 * σ - 4 * deriv χ σ := fun σ hσ => by
    linarith [hanti.deriv_nonpos (x := σ)]
  have hχnn : ∀ σ, 0 ≤ χ σ := fun σ =>
    (hz (max σ (1 / 16)) (le_max_right _ _)).symm.le.trans (hanti (le_max_left _ _))
  have hmono : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hg.continuous.continuousOn
      (fun σ _ => (hgd σ).hasDerivWithinAt) fun σ hσ => hgpos σ (by simpa using hσ)
  have hex : ∀ δ : ℝ, ∃ σ, 0 < σ ∧ g σ = δ ^ 2 := fun δ => by
    have hlo : g 0 < δ ^ 2 := by
      show (0 : ℝ) ^ 2 - 4 * χ 0 < δ ^ 2
      nlinarith [sq_nonneg δ]
    have hhi : δ ^ 2 ≤ g (max |δ| 1) := by
      show δ ^ 2 ≤ max |δ| 1 ^ 2 - 4 * χ (max |δ| 1)
      rw [hz _ ((by norm_num : (1 / 16 : ℝ) ≤ 1).trans (le_max_right _ _))]
      nlinarith [sq_abs δ, le_max_left |δ| 1, abs_nonneg δ]
    obtain ⟨σ, hσ, hσg⟩ := intermediate_value_Ioc (le_max_of_le_right zero_le_one)
      hg.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨σ, hσ.1, hσg⟩
  choose m hm0 hmg using hex
  have huniq : ∀ δ σ, 0 ≤ σ → g σ = δ ^ 2 → σ = m δ := fun δ σ hσ h =>
    hmono.injOn hσ (hm0 δ).le (h.trans (hmg δ).symm)
  have habs : ∀ δ, |δ| ≤ m δ := fun δ => by
    refine abs_le_of_sq_le_sq ?_ (hm0 δ).le
    have : m δ ^ 2 - 4 * χ (m δ) = δ ^ 2 := hmg δ
    linarith [hχnn (m δ)]
  have hfar : ∀ δ, 1 / 16 ≤ |δ| → m δ = |δ| := fun δ hδ => by
    refine (huniq δ |δ| (abs_nonneg δ) ?_).symm
    show |δ| ^ 2 - 4 * χ |δ| = δ ^ 2
    rw [hz _ hδ, sq_abs]; ring
  have hms : ContDiff ℝ ∞ m := by
    refine contDiff_iff_contDiffAt.2 fun δ => ?_
    have hne : (2 * m δ - 4 * deriv χ (m δ)) ≠ 0 := (hgpos _ (hm0 δ)).ne'
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hf := (hgd (m δ)).hasFDerivAt_equiv hne
    set r := hg.contDiffAt.localInverse hf hn
    have hr0 : r (g (m δ)) = m δ := hg.contDiffAt.localInverse_apply_image hf hn
    have hrs : ContDiffAt ℝ ∞ r (g (m δ)) := hg.contDiffAt.to_localInverse hf hn
    have hright := (hg.contDiffAt.hasStrictFDerivAt' hf hn).eventually_right_inverse
    rw [hmg] at hr0 hrs hright
    have hsq' : ContDiffAt ℝ ∞ (fun d : ℝ => d ^ 2) δ := contDiffAt_id.pow 2
    refine (ContDiffAt.comp δ (g := r) (f := fun d : ℝ => d ^ 2) hrs hsq').congr_of_eventuallyEq ?_
    have hsq : Tendsto (fun d : ℝ => d ^ 2) (𝓝 δ) (𝓝 (δ ^ 2)) := (continuous_pow 2).tendsto δ
    have hpos : ∀ᶠ d in 𝓝 δ, 0 < r (d ^ 2) :=
      hsq.eventually (hrs.continuousAt.eventually (eventually_gt_nhds (hr0.symm ▸ hm0 δ)))
    filter_upwards [hsq.eventually hright, hpos] with d hd hd'
    exact (huniq d _ hd'.le hd).symm
  refine ⟨fun x => (x + m x) / 2, ⟨(contDiff_id.add hms).div_const 2, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_⟩, fun u v => ?_⟩
  · have hd := (hms.differentiable (by simp) x).hasDerivAt
    have h1 : (2 * m x - 4 * deriv χ (m x)) * deriv m x = 2 * x := by
      refine ((hgd (m x)).comp x hd).unique ?_
      refine (((hasDerivAt_id x).pow 2).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun d => hmg d)
      simp
    have hD := hgpos _ (hm0 x)
    have hA := abs_le.1 (habs x)
    have hB := hanti.deriv_nonpos (x := m x)
    have hl : -1 ≤ deriv m x := by
      by_contra! hlt
      nlinarith
    have hu : deriv m x ≤ 1 := by
      by_contra! hlt
      nlinarith
    have hh : HasDerivAt (fun x => (x + m x) / 2) ((1 + deriv m x) / 2) x :=
      ((hasDerivAt_id x).add hd).div_const 2
    rw [hh.deriv]
    exact ⟨by linarith, by linarith⟩
  · rw [hfar x (le_abs.2 (.inr (by linarith))), abs_of_nonpos (by linarith)]; ring
  · rw [hfar x (le_abs.2 (.inl hx)), abs_of_nonneg (by linarith)]; ring
  · have e : u - (u - v + m (u - v)) / 2 = (u + v - m (u - v)) / 2 := by ring
    rw [e, div_nonpos_iff]
    constructor
    · intro hcase
      refine .inr ⟨?_, two_pos.le⟩
      rw [sub_nonpos]
      have hA := abs_le.1 (habs (u - v))
      rcases hcase with hu | hv | huv
      · linarith
      · linarith
      · rcases le_or_gt (u + v) 0 with hs | hs
        · linarith [hm0 (u - v)]
        refine (hmono.le_iff_le hs.le (hm0 _).le).1 ?_
        rw [hmg]
        show (u + v) ^ 2 - 4 * χ (u + v) ≤ (u - v) ^ 2
        linarith [show (u + v) ^ 2 - (u - v) ^ 2 = 4 * (u * v) by ring]
    · rintro (⟨-, h2⟩ | ⟨h, -⟩)
      · norm_num at h2
      by_contra! hno
      obtain ⟨hu, hv, huv⟩ := hno
      have hlt : g (u + v) ≤ g (m (u - v)) :=
        hmono.monotoneOn (show (0 : ℝ) ≤ u + v by linarith) (hm0 _).le (by linarith)
      rw [hmg] at hlt
      have : (u + v) ^ 2 - 4 * χ (u + v) ≤ (u - v) ^ 2 := hlt
      nlinarith

end Bridge.HeegaardStable

end
