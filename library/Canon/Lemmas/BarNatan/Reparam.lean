/-
Smooth reparametrisations of the real line that are affine on prescribed intervals.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth reparametrisations of the real line

A smooth function on the real line with positive derivative that is the identity near `0` and
near `1` restricts to a diffeomorphism of the unit interval fixing a neighbourhood of its ends.
This file produces such functions with prescribed affine pieces: one that squeezes the middle of
the interval into its lower half, one that squeezes it into its upper half, and one that carries
the three pieces `[0, 1 / 2]`, `[1 / 2, 3 / 4]`, `[3 / 4, 1]` to `[0, 1 / 4]`, `[1 / 4, 1 / 2]`,
`[1 / 2, 1]`.  They are what the unit laws and the associativity of the stacking of surfaces in a
cylinder need.

## Main results

* `BarNatan.Reparam.exists_step`: a smooth function with positive derivative that is affine from
  some point on can be bent into a larger affine function.
* `BarNatan.Reparam.exists_bridge`: the same without the comparison of the two affine functions.
* `BarNatan.Reparam.exists_lower`, `BarNatan.Reparam.exists_upper`, `BarNatan.Reparam.exists_assoc`:
  the three reparametrisations.
* `BarNatan.Reparam.exists_inverse`: such a function has a smooth inverse.
-/

open Set Filter Topology
open scoped ContDiff

namespace BarNatan

namespace Reparam

/-- The smooth step from `0`, for `t ≤ a`, to `1`, for `b ≤ t`. -/
noncomputable def step (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

/-- The step from `a` to `b` vanishes at every `t ≤ a`. -/
theorem step_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : step a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 hab).le)

/-- The step from `a` to `b` is `1` at every `t` with `b ≤ t`. -/
theorem step_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : step a b t = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right h a))

/-- The step is nonnegative. -/
theorem step_nonneg (a b t : ℝ) : 0 ≤ step a b t :=
  Real.smoothTransition.nonneg _

/-- The step is at most `1`. -/
theorem step_le_one (a b t : ℝ) : step a b t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The step is smooth. -/
theorem contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The step from `a` to `b` is monotone when `a < b`. -/
theorem monotone_step {a b : ℝ} (hab : a < b) : Monotone (step a b) := fun _ _ h =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h a) (sub_pos.2 hab).le)

/-- A smooth function with positive derivative that equals the affine function `α * t + β` from
the point `a` on can be changed on the interval `[p, q]` beyond `a` so as to equal the affine
function `α' * t + β'` from `q` on, if the second affine function is the larger one on `[p, q]`. -/
theorem exists_step {φ : ℝ → ℝ} {a p q α β α' β' : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ t, 0 < deriv φ t) (hL : ∀ t, a ≤ t → φ t = α * t + β) (hα : 0 < α) (hα' : 0 < α')
    (hap : a < p) (hpq : p < q) (hle : ∀ t ∈ Icc p q, α * t + β ≤ α' * t + β') :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, t ≤ p → ψ t = φ t) ∧
      ∀ t, q ≤ t → ψ t = α' * t + β' := by
  refine ⟨fun t => φ t + step p q t * (α' * t + β' - (α * t + β)),
    hφ.add ((contDiff_step p q).mul
      (((contDiff_const.mul contDiff_id).add contDiff_const).sub
        ((contDiff_const.mul contDiff_id).add contDiff_const))), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · rcases lt_or_ge t p with h | h
    · have : (fun t => φ t + step p q t * (α' * t + β' - (α * t + β))) =ᶠ[𝓝 t] φ := by
        filter_upwards [Iio_mem_nhds h] with u hu
        rw [step_of_le hpq (le_of_lt hu), zero_mul, add_zero]
      rw [this.deriv_eq]
      exact hφ' t
    rcases lt_or_ge q t with h' | h'
    · have : (fun t => φ t + step p q t * (α' * t + β' - (α * t + β))) =ᶠ[𝓝 t]
          fun t => α' * t + β' := by
        filter_upwards [Ioi_mem_nhds h'] with u hu
        rw [step_of_ge hpq (le_of_lt hu), hL u (hap.le.trans (hpq.le.trans (le_of_lt hu)))]
        ring
      rw [this.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ => α' * t + β') α' t := by
        simpa using ((hasDerivAt_id t).const_mul α').add_const β'
      rw [hd.deriv]
      exact hα'
    · have : (fun t => φ t + step p q t * (α' * t + β' - (α * t + β))) =ᶠ[𝓝 t]
          fun t => α * t + β + step p q t * (α' * t + β' - (α * t + β)) := by
        filter_upwards [Ioi_mem_nhds (hap.trans_le h)] with u hu
        rw [hL u (le_of_lt hu)]
      rw [this.deriv_eq]
      have hs : HasDerivAt (step p q) (deriv (step p q) t) t :=
        ((contDiff_step p q).differentiable (by simp) t).hasDerivAt
      have hd : HasDerivAt (fun t : ℝ => α * t + β + step p q t * (α' * t + β' - (α * t + β)))
          (α + (deriv (step p q) t * (α' * t + β' - (α * t + β)) +
            step p q t * (α' - α))) t := by
        have h1 : HasDerivAt (fun t : ℝ => α * t + β) α t := by
          simpa using ((hasDerivAt_id t).const_mul α).add_const β
        have h2 : HasDerivAt (fun t : ℝ => α' * t + β') α' t := by
          simpa using ((hasDerivAt_id t).const_mul α').add_const β'
        exact h1.add (hs.mul (h2.sub h1))
      rw [hd.deriv]
      have hs0 := step_nonneg p q t
      have hs1 := step_le_one p q t
      have hs' : 0 ≤ deriv (step p q) t := (monotone_step hpq).deriv_nonneg
      have hdiff : 0 ≤ α' * t + β' - (α * t + β) := sub_nonneg.2 (hle t ⟨h, h'⟩)
      have hprod := mul_nonneg hs' hdiff
      have hconv : 0 < α + step p q t * (α' - α) := by
        rcases le_total (step p q t) (1 / 2) with h2 | h2
        · nlinarith
        · nlinarith
      linarith
  · show φ t + step p q t * (α' * t + β' - (α * t + β)) = φ t
    rw [step_of_le hpq ht, zero_mul, add_zero]
  · show φ t + step p q t * (α' * t + β' - (α * t + β)) = α' * t + β'
    rw [step_of_ge hpq ht, hL t (hap.le.trans (hpq.le.trans ht))]
    ring

/-- A smooth function with positive derivative that equals the affine function `α * t + β` from
the point `a` on can be changed on the interval `[p, q]` beyond `a` so as to equal the affine
function `α' * t + β'` from `q` on, if the value of the first at `p` is less than the value of
the second at `q`. -/
theorem exists_bridge {φ : ℝ → ℝ} {a p q α β α' β' : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ t, 0 < deriv φ t) (hL : ∀ t, a ≤ t → φ t = α * t + β) (hα : 0 < α) (hα' : 0 < α')
    (hap : a < p) (hpq : p < q) (hlt : α * p + β < α' * q + β') :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, t ≤ p → ψ t = φ t) ∧
      ∀ t, q ≤ t → ψ t = α' * t + β' := by
  set g : ℝ := α' * q + β' - (α * p + β) with hg
  have hg0 : 0 < g := sub_pos.2 hlt
  have hqp : 0 < q - p := sub_pos.2 hpq
  set κ : ℝ := g / (2 * (q - p)) with hκ
  have hκ0 : 0 < κ := div_pos hg0 (by positivity)
  have hκq : κ * (q - p) = g / 2 := by
    rw [hκ]
    field_simp
  set d : ℝ := min ((q - p) / 3) (g / (4 * α)) with hd
  set d' : ℝ := min ((q - p) / 3) (g / (4 * α')) with hd'
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hd0' : 0 < d' := lt_min (by positivity) (by positivity)
  have hd1 : d ≤ (q - p) / 3 := min_le_left _ _
  have hd1' : d' ≤ (q - p) / 3 := min_le_left _ _
  have hd2 : α * d ≤ g / 4 := by
    have : d ≤ g / (4 * α) := min_le_right _ _
    calc α * d ≤ α * (g / (4 * α)) := mul_le_mul_of_nonneg_left this hα.le
      _ = g / 4 := by field_simp
  have hd2' : α' * d' ≤ g / 4 := by
    have : d' ≤ g / (4 * α') := min_le_right _ _
    calc α' * d' ≤ α' * (g / (4 * α')) := mul_le_mul_of_nonneg_left this hα'.le
      _ = g / 4 := by field_simp
  -- the intermediate affine function `κ * t + (α * p + β + g / 4 - κ * p)`
  obtain ⟨ψ₁, hψ₁, hψ₁', hψ₁p, hψ₁q⟩ := exists_step (β' := α * p + β + g / 4 - κ * p) hφ hφ' hL hα
    hκ0 hap (lt_add_of_pos_right p hd0) (fun t ht => by
      have h1 : 0 ≤ t - p := sub_nonneg.2 ht.1
      have h2 : t - p ≤ d := by linarith [ht.2]
      have h3 : α * (t - p) ≤ α * d := mul_le_mul_of_nonneg_left h2 hα.le
      have h4 : 0 ≤ κ * (t - p) := mul_nonneg hκ0.le h1
      nlinarith)
  obtain ⟨ψ₂, hψ₂, hψ₂', hψ₂p, hψ₂q⟩ := exists_step (a := p + d) (p := q - d') (q := q)
    (β' := β') hψ₁ hψ₁' hψ₁q hκ0 hα' (by linarith) (sub_lt_self q hd0') (fun t ht => by
      have h1 : 0 ≤ q - t := sub_nonneg.2 ht.2
      have h2 : q - t ≤ d' := by linarith [ht.1]
      have h3 : α' * (q - t) ≤ α' * d' := mul_le_mul_of_nonneg_left h2 hα'.le
      have h4 : 0 ≤ κ * (q - t) := mul_nonneg hκ0.le h1
      have h5 : κ * t = κ * (q - p) - κ * (q - t) + κ * p := by ring
      nlinarith)
  refine ⟨ψ₂, hψ₂, hψ₂', fun t ht => ?_, hψ₂q⟩
  rw [hψ₂p t (by linarith), hψ₁p t ht]

/-- The identity function of the real line is smooth. -/
private theorem contDiff_id' : ContDiff ℝ ∞ (fun t : ℝ => t) := contDiff_id

/-- The identity function of the real line has positive derivative. -/
private theorem deriv_id_pos (t : ℝ) : 0 < deriv (fun t : ℝ => t) t := by
  rw [deriv_id'']
  exact one_pos

/-- A reparametrisation that squeezes the middle of the unit interval into its lower half: it
is the identity near `0` and near `1` and it halves the points of `[ε, 1 - ε]`. -/
theorem exists_lower {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, t ≤ ε / 4 → φ t = t) ∧
      (∀ t, ε ≤ t → t ≤ 1 - ε → φ t = t / 2) ∧ ∀ t, 1 - ε / 2 ≤ t → φ t = t := by
  obtain ⟨ψ₁, hψ₁, hψ₁', hψ₁p, hψ₁q⟩ := exists_bridge (a := 0) (p := ε / 4) (q := ε) (α := 1)
    (β := 0) (α' := 1 / 2) (β' := 0) contDiff_id' deriv_id_pos (fun t _ => by ring) one_pos
    (by norm_num) (by linarith) (by linarith) (by linarith)
  obtain ⟨ψ₂, hψ₂, hψ₂', hψ₂p, hψ₂q⟩ := exists_step (a := ε) (p := 1 - ε) (q := 1 - ε / 2)
    (α' := 1) (β' := 0) hψ₁ hψ₁' hψ₁q (by norm_num) one_pos (by linarith) (by linarith)
    (fun t ht => by linarith [ht.1])
  refine ⟨ψ₂, hψ₂, hψ₂', fun t ht => ?_, fun t ht ht' => ?_, fun t ht => ?_⟩
  · rw [hψ₂p t (by linarith), hψ₁p t ht]
  · rw [hψ₂p t ht', hψ₁q t ht]
    ring
  · rw [hψ₂q t ht]
    ring

/-- A reparametrisation that squeezes the middle of the unit interval into its upper half: it
is the identity near `0` and near `1` and it maps the points `t` of `[ε, 1 - ε]` to
`(t + 1) / 2`. -/
theorem exists_upper {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, t ≤ ε / 2 → φ t = t) ∧
      (∀ t, ε ≤ t → t ≤ 1 - ε → φ t = (t + 1) / 2) ∧ ∀ t, 1 - ε / 4 ≤ t → φ t = t := by
  obtain ⟨ψ₁, hψ₁, hψ₁', hψ₁p, hψ₁q⟩ := exists_step (a := 0) (p := ε / 2) (q := ε) (α := 1)
    (β := 0) (α' := 1 / 2) (β' := 1 / 2) contDiff_id' deriv_id_pos (fun t _ => by ring) one_pos
    (by norm_num) (by linarith) (by linarith) (fun t ht => by linarith [ht.2])
  obtain ⟨ψ₂, hψ₂, hψ₂', hψ₂p, hψ₂q⟩ := exists_bridge (a := ε) (p := 1 - ε) (q := 1 - ε / 4)
    (α' := 1) (β' := 0) hψ₁ hψ₁' hψ₁q (by norm_num) one_pos (by linarith) (by linarith)
    (by linarith)
  refine ⟨ψ₂, hψ₂, hψ₂', fun t ht => ?_, fun t ht ht' => ?_, fun t ht => ?_⟩
  · rw [hψ₂p t (by linarith), hψ₁p t ht]
  · rw [hψ₂p t ht', hψ₁q t ht]
    ring
  · rw [hψ₂q t ht]
    ring

/-- A reparametrisation that carries the pieces `[0, 1 / 2]`, `[1 / 2, 3 / 4]`, `[3 / 4, 1]` of
the unit interval to `[0, 1 / 4]`, `[1 / 4, 1 / 2]`, `[1 / 2, 1]`: it is the identity near `0`
and near `1`, and away from the ends of the three pieces it is affine on each of them. -/
theorem exists_assoc {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 8) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, t ≤ ε / 4 → φ t = t) ∧
      (∀ t, ε ≤ t → t ≤ 1 / 2 - ε → φ t = t / 2) ∧
      (∀ t, 1 / 2 + ε ≤ t → t ≤ 3 / 4 - ε → φ t = t - 1 / 4) ∧
      (∀ t, 3 / 4 + ε ≤ t → t ≤ 1 - ε → φ t = 2 * t - 1) ∧ ∀ t, 1 - ε / 2 ≤ t → φ t = t := by
  obtain ⟨ψ₁, hψ₁, hψ₁', hψ₁p, hψ₁q⟩ := exists_bridge (a := 0) (p := ε / 4) (q := ε) (α := 1)
    (β := 0) (α' := 1 / 2) (β' := 0) contDiff_id' deriv_id_pos (fun t _ => by ring) one_pos
    (by norm_num) (by linarith) (by linarith) (by linarith)
  obtain ⟨ψ₂, hψ₂, hψ₂', hψ₂p, hψ₂q⟩ := exists_step (a := ε) (p := 1 / 2) (q := 1 / 2 + ε)
    (α' := 1) (β' := -(1 / 4)) hψ₁ hψ₁' hψ₁q (by norm_num) one_pos (by linarith) (by linarith)
    (fun t ht => by linarith [ht.1])
  obtain ⟨ψ₃, hψ₃, hψ₃', hψ₃p, hψ₃q⟩ := exists_step (a := 1 / 2 + ε) (p := 3 / 4)
    (q := 3 / 4 + ε) (α' := 2) (β' := -1) hψ₂ hψ₂' hψ₂q one_pos (by norm_num) (by linarith)
    (by linarith) (fun t ht => by linarith [ht.1])
  obtain ⟨ψ₄, hψ₄, hψ₄', hψ₄p, hψ₄q⟩ := exists_step (a := 3 / 4 + ε) (p := 1 - ε)
    (q := 1 - ε / 2) (α' := 1) (β' := 0) hψ₃ hψ₃' hψ₃q (by norm_num) one_pos (by linarith)
    (by linarith) (fun t ht => by linarith [ht.2])
  refine ⟨ψ₄, hψ₄, hψ₄', fun t ht => ?_, fun t ht ht' => ?_, fun t ht ht' => ?_,
    fun t ht ht' => ?_, fun t ht => ?_⟩
  · rw [hψ₄p t (by linarith), hψ₃p t (by linarith), hψ₂p t (by linarith), hψ₁p t ht]
  · rw [hψ₄p t (by linarith), hψ₃p t (by linarith), hψ₂p t (by linarith), hψ₁q t ht]
    ring
  · rw [hψ₄p t (by linarith), hψ₃p t (by linarith), hψ₂q t ht]
    ring
  · rw [hψ₄p t ht', hψ₃q t ht]
    ring
  · rw [hψ₄q t ht]
    ring

/-- A smooth function on the real line with positive derivative that is the identity near `0`
and below, and near `1` and above, has a smooth inverse. -/
theorem exists_inverse {φ : ℝ → ℝ} {δ : ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t)
    (hid : ∀ t, t < δ ∨ 1 - δ < t → φ t = t) (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, ψ (φ t) = t) ∧ ∀ t, φ (ψ t) = t := by
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  have hsurj : Function.Surjective φ := by
    intro y
    have hlo : φ (min y 0 - 1) = min y 0 - 1 :=
      hid _ (Or.inl (by linarith [min_le_right y 0]))
    have hhi : φ (max y 1 + 1) = max y 1 + 1 :=
      hid _ (Or.inr (by linarith [le_max_right y 1]))
    have hle : min y 0 - 1 ≤ max y 1 + 1 := by
      linarith [min_le_left y 0, le_max_left y 1]
    have := intermediate_value_Icc hle hφ.continuous.continuousOn
    obtain ⟨t, -, ht⟩ := this (show y ∈ Icc (φ (min y 0 - 1)) (φ (max y 1 + 1)) by
      rw [hlo, hhi]
      exact ⟨by linarith [min_le_left y 0], by linarith [le_max_left y 1]⟩)
    exact ⟨t, ht⟩
  set e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective φ hsurj with he
  have hcoe : ∀ t, e.toHomeomorph t = φ t := fun t => rfl
  refine ⟨e.toHomeomorph.symm, ?_, fun t => ?_, fun t => ?_⟩
  · refine e.toHomeomorph.contDiff_symm_deriv (f' := deriv φ) (fun t => (hφ' t).ne')
      (fun t => ?_) ?_
    · exact (hφ.differentiable (by simp) t).hasDerivAt
    · exact hφ
  · rw [← hcoe t]
    exact e.toHomeomorph.symm_apply_apply t
  · rw [← hcoe]
    exact e.toHomeomorph.apply_symm_apply t

/-- The affine combination of the identity and a function with positive derivative has
positive derivative. -/
theorem deriv_lerp_pos {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 < deriv (fun t => t + s * (φ t - t)) t := by
  have hd : HasDerivAt φ (deriv φ t) t := (hφ.differentiable (by simp) t).hasDerivAt
  have : HasDerivAt (fun t => t + s * (φ t - t)) (1 + s * (deriv φ t - 1)) t :=
    (hasDerivAt_id t).add ((hd.sub (hasDerivAt_id t)).const_mul s)
  rw [this.deriv]
  have h1 := hφ' t
  rcases le_total s (1 / 2) with h2 | h2
  · nlinarith [hs.1, hs.2]
  · nlinarith [hs.1, hs.2]

/-! ### Differentials along the projection to the plane and along vertical rescalings -/

/-- The differential of a function of the first coordinate alone. -/
theorem fderiv_comp_fst_apply {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (q v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ => g q.1) q v = fderiv ℝ g q.1 v.1 := by
  have h : HasFDerivAt (fun q : ℂ × ℝ => g q.1)
      ((fderiv ℝ g q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (hg.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst
  rw [h.fderiv]
  rfl

/-- The differential of a function composed with the vertical rescaling
`(z, t) ↦ (z, 2 * t - c)`. -/
theorem fderiv_comp_rescale_apply {g : ℂ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ)
    (q v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ => g (q.1, 2 * q.2 - c)) q v =
      fderiv ℝ g (q.1, 2 * q.2 - c) (v.1, 2 * v.2) := by
  have hA : HasFDerivAt (fun q : ℂ × ℝ => (q.1, 2 * q.2 - c))
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul 2).sub_const c)
  have h : HasFDerivAt (fun q : ℂ × ℝ => g (q.1, 2 * q.2 - c))
      ((fderiv ℝ g (q.1, 2 * q.2 - c)).comp
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ))) q :=
    (hg.differentiable (by simp) (q.1, 2 * q.2 - c)).hasFDerivAt.comp q hA
  rw [h.fderiv]
  simp

end Reparam

end BarNatan
