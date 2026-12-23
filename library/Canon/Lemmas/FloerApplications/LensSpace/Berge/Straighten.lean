/-
Straightening an arc across the open disc in polar coordinates.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Basic

/-!
# Straightening arcs in the disc

An arc of the open unit disc `β ↦ a (β / c)` in polar coordinates, `0 < β < c`, with radius tending
to `1` at both ends, is carried to any other such arc by a homeomorphism of the disc: the angle
moves piecewise linearly and on every ray the radius does.

## Main definitions

* `FarFloer.LensBerge.straighten c c₁ a b`: the map from the arc of `a` over `[0, c]` to the arc
  of `b` over `[0, c₁]`.

## Main results

* `FarFloer.LensBerge.straightenHomeomorph`: it is a homeomorphism of the open disc.
* `FarFloer.LensBerge.straighten_arc`: it carries arc to arc.
-/

open Set Complex Metric
open scoped Real Topology

noncomputable section

namespace FarFloer.LensBerge

/-- The radius function of an arc: continuous, `1` at both ends and between `0` and `1` inside. -/
structure IsArcRadius (a : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn a (Icc 0 1)
  zero : a 0 = 1
  one : a 1 = 1
  mem : ∀ s ∈ Ioo (0 : ℝ) 1, a s ∈ Ioo (0 : ℝ) 1

/-- The radius function is positive and at most one. -/
theorem IsArcRadius.mem_Ioc {a : ℝ → ℝ} (ha : IsArcRadius a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    a s ∈ Ioc (0 : ℝ) 1 := by
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [ha.zero]; norm_num
  rcases hs.2.eq_or_lt with rfl | h1
  · rw [ha.one]; norm_num
  exact Ioo_subset_Ioc_self (ha.mem s ⟨h0, h1⟩)

/-- Two radius functions are one at the same places. -/
theorem IsArcRadius.eq_one_of_eq_one {a b : ℝ → ℝ} (ha : IsArcRadius a) (hb : IsArcRadius b)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : a s = 1) : b s = 1 := by
  rcases hs.1.eq_or_lt with rfl | h0
  · exact hb.zero
  rcases hs.2.eq_or_lt with rfl | h1
  · exact hb.one
  exact absurd h (ha.mem s ⟨h0, h1⟩).2.ne

/-- The place on the arc of the ray at angle `β`, the ends for the rays that miss it. -/
def arcPlace (c β : ℝ) : ℝ := min 1 (max 0 (β / c))

/-- The place is in the unit interval. -/
theorem arcPlace_mem (c β : ℝ) : arcPlace c β ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- The piecewise linear change of angle taking `0`, `c`, `2π` to `0`, `c₁`, `2π`. -/
def ramp (c c₁ β : ℝ) : ℝ :=
  if β ≤ c then c₁ / c * β else c₁ + (2 * π - c₁) / (2 * π - c) * (β - c)

/-- The piecewise linear change of radius taking `0`, `a`, `1` to `0`, `b`, `1`. -/
def radial (a b r : ℝ) : ℝ := if r ≤ a then r * (b / a) else 1 - (1 - r) * ((1 - b) / (1 - a))

/-- The image of the point with polar coordinates `(r, β)`. -/
def straightenPolar (c c₁ : ℝ) (a b : ℝ → ℝ) (r β : ℝ) : ℂ :=
  (radial (a (arcPlace c β)) (b (arcPlace c β)) r : ℂ) * exp (ramp c c₁ β * Complex.I)

/-- The map carrying the arc of `a` over `[0, c]` to the arc of `b` over `[0, c₁]`. -/
def straighten (c c₁ : ℝ) (a b : ℝ → ℝ) (z : ℂ) : ℂ :=
  straightenPolar c c₁ a b ‖z‖ (arg (-z) + π)

section

variable {c c₁ : ℝ} (hc : c ∈ Ioo 0 (2 * π)) (hc₁ : c₁ ∈ Ioo 0 (2 * π))

include hc hc₁

/-- The change of angle keeps the full turn. -/
theorem ramp_mem {β : ℝ} (hβ : β ∈ Icc 0 (2 * π)) : ramp c c₁ β ∈ Icc 0 (2 * π) := by
  obtain ⟨h0, h1⟩ := hc
  obtain ⟨h2, h3⟩ := hc₁
  unfold ramp
  split_ifs with h
  · have : c₁ / c * β ≤ c₁ / c * c := mul_le_mul_of_nonneg_left h (by positivity)
    rw [div_mul_cancel₀ _ h0.ne'] at this
    exact ⟨mul_nonneg (by positivity) hβ.1, by linarith⟩
  · have hm : 0 ≤ (2 * π - c₁) / (2 * π - c) := div_nonneg (by linarith) (by linarith)
    have : (2 * π - c₁) / (2 * π - c) * (β - c) ≤ (2 * π - c₁) / (2 * π - c) * (2 * π - c) :=
      mul_le_mul_of_nonneg_left (by linarith [hβ.2]) hm
    rw [div_mul_cancel₀ _ (by linarith : (2 * π - c) ≠ 0)] at this
    have := mul_nonneg hm (show 0 ≤ β - c by linarith)
    constructor <;> linarith

/-- The change of angle in the other direction undoes it. -/
theorem ramp_ramp (β : ℝ) : ramp c₁ c (ramp c c₁ β) = β := by
  obtain ⟨h0, h1⟩ := hc
  obtain ⟨h2, h3⟩ := hc₁
  have hA : (0 : ℝ) < 2 * π - c := by linarith
  have hB : (0 : ℝ) < 2 * π - c₁ := by linarith
  unfold ramp
  split_ifs with h h' h'
  · field_simp
  · exfalso
    have : c₁ / c * β ≤ c₁ / c * c := mul_le_mul_of_nonneg_left h (by positivity)
    rw [div_mul_cancel₀ _ h0.ne'] at this
    exact h' this
  · exfalso
    have : 0 < (2 * π - c₁) / (2 * π - c) * (β - c) := mul_pos (div_pos hB hA) (by linarith)
    linarith
  · field_simp
    ring

/-- The place of a ray is the place of its image. -/
theorem arcPlace_ramp (β : ℝ) : arcPlace c₁ (ramp c c₁ β) = arcPlace c β := by
  obtain ⟨h0, h1⟩ := hc
  obtain ⟨h2, h3⟩ := hc₁
  unfold ramp
  split_ifs with h
  · rw [arcPlace, arcPlace, show c₁ / c * β / c₁ = β / c by field_simp]
  · have : 0 ≤ (2 * π - c₁) / (2 * π - c) * (β - c) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    have e1 : 1 ≤ β / c := (one_le_div h0).2 (by linarith)
    have e2 : 1 ≤ (c₁ + (2 * π - c₁) / (2 * π - c) * (β - c)) / c₁ :=
      (one_le_div h2).2 (by linarith)
    rw [arcPlace, arcPlace, min_eq_left (le_max_of_le_right e1),
      min_eq_left (le_max_of_le_right e2)]

omit hc₁ in
/-- The change of angle is continuous. -/
theorem continuous_ramp : Continuous (ramp c c₁) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  rintro β (rfl : β = c)
  rw [sub_self, mul_zero, add_zero, div_mul_cancel₀ _ hc.1.ne']

end

section

variable {a b r : ℝ}

/-- The change of radius keeps `[0, 1)`. -/
theorem radial_mem (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) (hab : b = 1 → a = 1)
    (hr : r ∈ Ico (0 : ℝ) 1) : radial a b r ∈ Ico (0 : ℝ) 1 := by
  unfold radial
  split_ifs with h
  · refine ⟨mul_nonneg hr.1 (div_nonneg hb.1.le ha.1.le), ?_⟩
    rcases hb.2.eq_or_lt with rfl | hlt
    · obtain rfl := hab rfl
      simpa using hr.2
    · have : r * (b / a) ≤ a * (b / a) :=
        mul_le_mul_of_nonneg_right h (div_nonneg hb.1.le ha.1.le)
      rw [mul_div_cancel₀ _ ha.1.ne'] at this
      linarith
  · have ha1 : a < 1 := (not_le.1 h).trans hr.2
    have hb1 : b < 1 := hb.2.lt_of_ne fun hb1 => ha1.ne (hab hb1)
    have h1 : (1 - r) * ((1 - b) / (1 - a)) ≤ (1 - a) * ((1 - b) / (1 - a)) :=
      mul_le_mul_of_nonneg_right (by linarith [not_le.1 h])
        (div_nonneg (by linarith) (by linarith))
    rw [mul_div_cancel₀ _ (by linarith : (1 - a) ≠ 0)] at h1
    have h2 : 0 < (1 - r) * ((1 - b) / (1 - a)) :=
      mul_pos (by linarith [hr.2]) (div_pos (by linarith) (by linarith))
    exact ⟨by linarith [hb.1], by linarith⟩

/-- The change of radius in the other direction undoes it. -/
theorem radial_radial (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) (hab : b = 1 → a = 1)
    (hr : r ∈ Ico (0 : ℝ) 1) : radial b a (radial a b r) = r := by
  have := ha.1
  have := hb.1
  unfold radial
  by_cases h : r ≤ a
  · have : r * (b / a) ≤ b := by
      rw [mul_div_assoc', div_le_iff₀ ha.1, mul_comm]
      exact mul_le_mul_of_nonneg_left h hb.1.le
    rw [if_pos h, if_pos this]
    field_simp
  · have ha1 : a < 1 := (not_le.1 h).trans hr.2
    have hb1 : b < 1 := hb.2.lt_of_ne fun hb1 => ha1.ne (hab hb1)
    have : ¬ 1 - (1 - r) * ((1 - b) / (1 - a)) ≤ b := by
      have : (1 - r) * ((1 - b) / (1 - a)) < (1 - a) * ((1 - b) / (1 - a)) :=
        mul_lt_mul_of_pos_right (by linarith [not_le.1 h]) (div_pos (by linarith) (by linarith))
      rw [mul_div_cancel₀ _ (by linarith : (1 - a) ≠ 0)] at this
      linarith
    rw [if_neg h, if_neg this, sub_sub_cancel, mul_assoc, div_mul_div_comm,
      mul_comm (1 - b) (1 - a),
      div_self (mul_ne_zero (sub_ne_zero.2 ha1.ne') (sub_ne_zero.2 hb1.ne')), mul_one,
      sub_sub_cancel]

end

variable {c c₁ : ℝ} {a b : ℝ → ℝ}

/-- A radius function read on a ray is continuous. -/
theorem IsArcRadius.continuous_arcPlace (ha : IsArcRadius a) (c : ℝ) :
    Continuous fun β => a (arcPlace c β) :=
  ha.continuousOn.comp_continuous (by unfold arcPlace; fun_prop) (arcPlace_mem c)

/-- The image in polar coordinates is continuous short of the boundary. -/
theorem continuousOn_straightenPolar (hc : c ∈ Ioo 0 (2 * π))
    (ha : IsArcRadius a) (hb : IsArcRadius b) {s₀ : ℝ} (hs₀ : s₀ < 1) :
    ContinuousOn (fun x : ℝ × ℝ => straightenPolar c c₁ a b x.1 x.2)
      (Icc 0 s₀ ×ˢ Icc 0 (2 * π)) := by
  set A := fun x : ℝ × ℝ => a (arcPlace c x.2) with hA
  set B := fun x : ℝ × ℝ => b (arcPlace c x.2) with hB
  have hAc : Continuous A := (ha.continuous_arcPlace c).comp continuous_snd
  have hBc : Continuous B := (hb.continuous_arcPlace c).comp continuous_snd
  suffices ContinuousOn (fun x : ℝ × ℝ => radial (A x) (B x) x.1) (Icc 0 s₀ ×ˢ Icc 0 (2 * π)) from
    (continuous_ofReal.comp_continuousOn this).mul
      (((continuous_ofReal.comp ((continuous_ramp (c₁ := c₁) hc).comp continuous_snd)).mul
        continuous_const).cexp.continuousOn)
  set K := Icc (0 : ℝ) s₀ ×ˢ Icc (0 : ℝ) (2 * π) with hK
  have hKc : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have hapos : ∀ x, 0 < A x := fun x => (ha.mem_Ioc (arcPlace_mem _ _)).1
  have e : K = K ∩ {x | x.1 ≤ A x} ∪ K ∩ {x | A x ≤ x.1} := by
    rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
    exact fun x _ => le_total x.1 (A x)
  rw [e]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hKc.inter (isClosed_le continuous_fst hAc))
    (hKc.inter (isClosed_le hAc continuous_fst))
  · refine ContinuousOn.congr (f := fun x => x.1 * (B x / A x)) ?_ fun x hx => if_pos hx.2
    exact continuous_fst.continuousOn.mul (hBc.continuousOn.div hAc.continuousOn
      fun x _ => (hapos x).ne')
  · refine ContinuousOn.congr (f := fun x => 1 - (1 - x.1) * ((1 - B x) / (1 - A x))) ?_
      fun x hx => ?_
    · exact continuousOn_const.sub ((continuousOn_const.sub continuous_fst.continuousOn).mul
        ((continuousOn_const.sub hBc.continuousOn).div (continuousOn_const.sub hAc.continuousOn)
          fun x hx => by
            have h1 : A x ≤ x.1 := hx.2
            have h2 : x.1 ≤ s₀ := hx.1.1.2
            exact (sub_pos.2 (by linarith)).ne'))
    · have h2 : x.1 ≤ s₀ := hx.1.1.2
      have hlt : A x < 1 := lt_of_le_of_lt (hx.2.trans h2) hs₀
      unfold radial
      split_ifs with h
      · obtain heq : x.1 = A x := le_antisymm h hx.2
        simp only [heq]
        rw [mul_div_cancel₀ _ (hapos x).ne', mul_div_cancel₀ _ (sub_pos.2 hlt).ne',
          sub_sub_cancel]
      · rfl

/-- The map in any polar coordinates. -/
theorem straighten_mul_exp (hc : c ∈ Ioo 0 (2 * π)) (ha : IsArcRadius a) (hb : IsArcRadius b)
    {r β : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hβ : β ∈ Icc 0 (2 * π)) :
    straighten c c₁ a b (r * exp (β * Complex.I)) = straightenPolar c c₁ a b r β := by
  have hn : ‖(r : ℂ) * exp (β * Complex.I)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hr.1, mul_one]
  rw [straighten, hn]
  rcases hr.1.eq_or_lt with rfl | hr0
  · have h : ∀ β, straightenPolar c c₁ a b 0 β = 0 := fun β => by
      rw [straightenPolar, radial, if_pos (ha.mem_Ioc (arcPlace_mem _ _)).1.le]
      simp
    rw [h, h]
  have e : -((r : ℂ) * exp (β * Complex.I)) = r * exp ((β - π : ℝ) * Complex.I) := by
    rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I]
    ring
  have hπ := Real.pi_pos
  rcases hβ.1.eq_or_lt with rfl | hβ0
  · have : arg (-((r : ℂ) * exp ((0 : ℝ) * Complex.I))) = π := by
      rw [ofReal_zero, zero_mul, exp_zero, mul_one, ← ofReal_neg, arg_ofReal_of_neg (by linarith)]
    rw [this]
    have h1 : arcPlace c (π + π) = 1 :=
      min_eq_left (le_max_of_le_right ((one_le_div hc.1).2 (by linarith [hc.2])))
    have h0 : arcPlace c 0 = 0 := by simp [arcPlace]
    rw [straightenPolar, straightenPolar, h1, h0, ha.one, hb.one, ha.zero, hb.zero, ramp, ramp,
      if_neg (by linarith [hc.2]), if_pos hc.1.le, show π + π = 2 * π by ring,
      div_mul_cancel₀ _ (by linarith [hc.2] : (2 * π - c) ≠ 0), add_sub_cancel, mul_zero,
      ofReal_zero, zero_mul, exp_zero, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I]
  · rw [e, arg_real_mul _ hr0, arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
      ⟨by linarith, by linarith [hβ.2]⟩, sub_add_cancel]

/-- Every point in polar coordinates. -/
theorem exists_polar (z : ℂ) :
    ∃ β ∈ Icc 0 (2 * π), z = ‖z‖ * exp (β * Complex.I) := by
  refine ⟨arg (-z) + π, ⟨by linarith [neg_pi_lt_arg (-z)],
    by linarith [arg_le_pi (-z)]⟩, ?_⟩
  rw [ofReal_add, add_mul, exp_add, exp_pi_mul_I, ← mul_assoc, ← norm_neg z,
    norm_mul_exp_arg_mul_I]
  ring

/-- The map is continuous on the open disc. -/
theorem continuousOn_straighten (hc : c ∈ Ioo 0 (2 * π))
    (ha : IsArcRadius a) (hb : IsArcRadius b) :
    ContinuousOn (straighten c c₁ a b) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  set s₀ := (‖z‖ + 1) / 2 with hs₀
  have h1 : s₀ < 1 := by linarith
  suffices ContinuousOn (straighten c c₁ a b) (closedBall 0 s₀) from
    (this.continuousAt (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (by linarith)))
      ).continuousWithinAt
  set K := Icc (0 : ℝ) s₀ ×ˢ Icc (0 : ℝ) (2 * π)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let P : K → closedBall (0 : ℂ) s₀ := fun x => ⟨x.1.1 * exp (x.1.2 * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, norm_real,
      Real.norm_of_nonneg x.2.1.1, mul_one]
    exact x.2.1.2⟩
  have hP : Continuous P := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hsurj : Function.Surjective P := fun w => by
    obtain ⟨β, hβ, hw⟩ := exists_polar (w : ℂ)
    exact ⟨⟨(‖(w : ℂ)‖, β), ⟨norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩, hβ⟩,
      Subtype.ext hw.symm⟩
  rw [continuousOn_iff_continuous_domRestrict,
    (hP.isClosedMap.isQuotientMap hP hsurj).continuous_iff]
  refine ((continuousOn_straightenPolar (c₁ := c₁) hc ha hb h1).comp_continuous
    continuous_subtype_val fun x => x.2).congr fun x => ?_
  exact (straighten_mul_exp hc ha hb ⟨x.2.1.1, x.2.1.2.trans_lt h1⟩ x.2.2).symm

/-- The radius of the image of a point in polar coordinates, and the point back. -/
theorem straighten_straightenPolar (hc : c ∈ Ioo 0 (2 * π)) (hc₁ : c₁ ∈ Ioo 0 (2 * π))
    (ha : IsArcRadius a) (hb : IsArcRadius b) {r β : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hβ : β ∈ Icc 0 (2 * π)) :
    straightenPolar c c₁ a b r β ∈ ball (0 : ℂ) 1 ∧
      straighten c₁ c b a (straightenPolar c c₁ a b r β) = r * exp (β * Complex.I) := by
  set s := arcPlace c β with hs
  have hmem := radial_mem (ha.mem_Ioc (arcPlace_mem c β)) (hb.mem_Ioc (arcPlace_mem c β))
    (hb.eq_one_of_eq_one ha (arcPlace_mem c β)) hr
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, straightenPolar, norm_mul, norm_exp_ofReal_mul_I, norm_real,
      Real.norm_of_nonneg hmem.1, mul_one]
    exact hmem.2
  · rw [straightenPolar, straighten_mul_exp hc₁ hb ha hmem (ramp_mem hc hc₁ hβ), straightenPolar,
      arcPlace_ramp hc hc₁, ramp_ramp hc hc₁, radial_radial (ha.mem_Ioc (arcPlace_mem c β))
        (hb.mem_Ioc (arcPlace_mem c β)) (hb.eq_one_of_eq_one ha (arcPlace_mem c β)) hr]

/-- The map keeps the disc and is undone by the map back. -/
theorem straighten_straighten (hc : c ∈ Ioo 0 (2 * π)) (hc₁ : c₁ ∈ Ioo 0 (2 * π))
    (ha : IsArcRadius a) (hb : IsArcRadius b) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    straighten c c₁ a b z ∈ ball (0 : ℂ) 1 ∧
      straighten c₁ c b a (straighten c c₁ a b z) = z := by
  obtain ⟨β, hβ, hzβ⟩ := exists_polar z
  have hr : ‖z‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg _, mem_ball_zero_iff.1 hz⟩
  rw [hzβ, straighten_mul_exp hc ha hb hr hβ]
  exact straighten_straightenPolar hc hc₁ ha hb hr hβ

/-- The straightening as a homeomorphism of the open disc. -/
def straightenHomeomorph (hc : c ∈ Ioo 0 (2 * π)) (hc₁ : c₁ ∈ Ioo 0 (2 * π))
    (ha : IsArcRadius a) (hb : IsArcRadius b) : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 where
  toFun z := ⟨straighten c c₁ a b z, (straighten_straighten hc hc₁ ha hb z.2).1⟩
  invFun z := ⟨straighten c₁ c b a z, (straighten_straighten hc₁ hc hb ha z.2).1⟩
  left_inv z := Subtype.ext (straighten_straighten hc hc₁ ha hb z.2).2
  right_inv z := Subtype.ext (straighten_straighten hc₁ hc hb ha z.2).2
  continuous_toFun :=
    ((continuousOn_straighten hc ha hb).comp_continuous continuous_subtype_val
      fun z => z.2).subtype_mk _
  continuous_invFun :=
    ((continuousOn_straighten hc₁ hb ha).comp_continuous continuous_subtype_val
      fun z => z.2).subtype_mk _

/-- The map carries arc to arc. -/
theorem straighten_arc (hc : c ∈ Ioo 0 (2 * π)) (ha : IsArcRadius a) (hb : IsArcRadius b)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    straighten c c₁ a b (a s * exp ((c * s : ℝ) * Complex.I)) =
      b s * exp ((c₁ * s : ℝ) * Complex.I) := by
  have h1 : c * s ≤ c := mul_le_of_le_one_right hc.1.le hs.2.le
  have hp : arcPlace c (c * s) = s := by
    rw [arcPlace, mul_div_cancel_left₀ _ hc.1.ne', max_eq_right hs.1.le, min_eq_right hs.2.le]
  rw [straighten_mul_exp hc ha hb (Ioo_subset_Ico_self (ha.mem s hs))
    ⟨mul_nonneg hc.1.le hs.1.le, h1.trans hc.2.le⟩, straightenPolar, hp, radial, if_pos le_rfl,
    mul_div_cancel₀ _ (ha.mem s hs).1.ne', ramp, if_pos h1, ← mul_assoc,
    div_mul_cancel₀ _ hc.1.ne']

/-- A point lies on the arc of `a` exactly if its image lies on the arc of `b`. -/
theorem exists_straighten_eq_arc_iff (hc : c ∈ Ioo 0 (2 * π)) (hc₁ : c₁ ∈ Ioo 0 (2 * π))
    (ha : IsArcRadius a) (hb : IsArcRadius b) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∃ s ∈ Ioo (0 : ℝ) 1, straighten c c₁ a b z = b s * exp ((c₁ * s : ℝ) * Complex.I)) ↔
      ∃ s ∈ Ioo (0 : ℝ) 1, z = a s * exp ((c * s : ℝ) * Complex.I) := by
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, by
      rw [← (straighten_straighten hc hc₁ ha hb hz).2, h, straighten_arc hc₁ hb ha hs]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, straighten_arc hc ha hb hs⟩

end FarFloer.LensBerge
