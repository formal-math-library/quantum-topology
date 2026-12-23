/-
Rules for evaluating the crossing function of two sheets on arcs along which one of the two
functions is given by a wedge collapse or by a wall function.
-/
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.FundamentalGroup.SheetPair

/-!
# Evaluation rules for the crossing function of two sheets

Let `Ψ` be the crossing function of two circle-valued functions `A`, `B` on a space
(`FundamentalGroup.IsSheetCocycle`), with letters `x`, `y`.  On an arc of a curve along which
`A` avoids `1`, the value of `Ψ` is a power of `y` which is read off from a real lift of `B`.
This file gives the exponent for the shapes of functions used for the link of the Y-clasper of
the torus:

* if `B = -wedgeCollapse u` along the arc, for a continuous complex function `u` which avoids
  the non-negative real axis, the exponent is `1`, `0` or `-1` according to the signs of the
  imaginary part of `u` at the two ends (`arcPath_right_wedge`, and `arcPath_left_wedge` for
  `A`);
* if `A = exp (iπ s)` with `s` a continuous function `o` cut off to `[-1, 1]`, the exponent is
  given by the signs of `o` at the two ends (`arcPath_left_wall`);
* if `B` is constant along the arc, the value is `1` (`arcPath_right_const`).
-/

open Set unitInterval Topology

namespace FundamentalGroup

open Clasper

/-- The function `-wedgeCollapse` has a continuous real lift on the plane slit along the
non-negative real axis: `π + 2π ℓ` with `ℓ` between `0` and `1`, and `ℓ ≥ 1/2` exactly on the
closed upper half plane. -/
theorem exists_lift_neg_wedgeCollapse :
    ∃ ℓ : ℂ → ℝ, ContinuousOn ℓ {u : ℂ | u.re < 0 ∨ u.im ≠ 0} ∧
      ∀ u : ℂ, u.re < 0 ∨ u.im ≠ 0 →
        Circle.exp (Real.pi + 2 * Real.pi * ℓ u) = -wedgeCollapse u ∧ 0 ≤ ℓ u ∧ ℓ u ≤ 1 ∧
          (1 / 2 ≤ ℓ u ↔ 0 ≤ u.im) := by
  classical
  have hpi : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    rfl
  let ℓ : ℂ → ℝ := fun u =>
    if u.re < 0 then max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2))
    else if 0 < u.im then 1 else 0
  have hneg : ∀ u : ℂ, u.re < 0 →
      ℓ u = max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2)) := fun u hu => if_pos hu
  -- outside the wedge the lift is `1` above the real axis and `0` below it
  have hsat : ∀ v : ℂ, -v.re < 8 * |v.im| → ℓ v = if 0 < v.im then 1 else 0 := by
    intro v hv
    rcases lt_or_ge v.re 0 with hre | hre
    · have hm : 0 < min 1 (-v.re) / 8 := by
        have : 0 < min 1 (-v.re) := lt_min one_pos (by linarith)
        positivity
      have h8 : min 1 (-v.re) / 8 < |v.im| := by
        have := min_le_right 1 (-v.re)
        linarith
      rw [hneg v hre]
      rcases lt_or_ge 0 v.im with him | him
      · rw [abs_of_pos him] at h8
        have h1 : 1 ≤ (v.im / (min 1 (-v.re) / 8) + 1) / 2 := by
          have : 1 ≤ v.im / (min 1 (-v.re) / 8) := by
            rw [le_div_iff₀ hm]
            linarith
          linarith
        rw [if_pos him, min_eq_left h1, max_eq_right zero_le_one]
      · rw [abs_of_nonpos him] at h8
        have h1 : (v.im / (min 1 (-v.re) / 8) + 1) / 2 ≤ 0 := by
          have : v.im / (min 1 (-v.re) / 8) ≤ -1 := by
            rw [div_le_iff₀ hm]
            linarith
          linarith
        rw [if_neg (not_lt.2 him), min_eq_right (h1.trans zero_le_one), max_eq_left h1]
    · exact if_neg (not_lt.2 hre)
  refine ⟨ℓ, ?_, fun u hu => ?_⟩
  · intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_ge u.re 0 with hre | hre
    · have hopen : IsOpen {v : ℂ | v.re < 0} := isOpen_lt Complex.continuous_re continuous_const
      have hev : (fun v : ℂ => max 0 (min 1 ((v.im / (min 1 (-v.re) / 8) + 1) / 2))) =ᶠ[nhds u]
          ℓ := by
        filter_upwards [hopen.mem_nhds hre] with v hv
        exact (hneg v hv).symm
      refine ContinuousAt.congr ?_ hev
      have hm : min 1 (-u.re) / 8 ≠ 0 := by
        have : 0 < min 1 (-u.re) := lt_min one_pos (by linarith)
        positivity
      have hden : ContinuousAt (fun v : ℂ => min 1 (-v.re) / 8) u := by fun_prop
      have hq : ContinuousAt (fun v : ℂ => v.im / (min 1 (-v.re) / 8)) u :=
        Complex.continuous_im.continuousAt.div hden hm
      exact continuousAt_const.max (continuousAt_const.min
        ((hq.add continuousAt_const).div_const 2))
    · have him : u.im ≠ 0 := hu.resolve_left (not_lt.2 hre)
      have hopen : IsOpen {v : ℂ | -v.re < 8 * |v.im|} := isOpen_lt (by fun_prop) (by fun_prop)
      have hmem : -u.re < 8 * |u.im| := by
        have := abs_pos.2 him
        linarith
      rcases lt_or_gt_of_ne him with hlt | hgt
      · have hopen' : IsOpen {v : ℂ | v.im < 0} :=
          isOpen_lt Complex.continuous_im continuous_const
        have hev : (fun _ : ℂ => (0 : ℝ)) =ᶠ[nhds u] ℓ := by
          filter_upwards [hopen.mem_nhds hmem, hopen'.mem_nhds hlt] with v hv hv'
          rw [hsat v hv, if_neg (not_lt.2 (le_of_lt hv'))]
        exact continuousAt_const.congr hev
      · have hopen' : IsOpen {v : ℂ | 0 < v.im} :=
          isOpen_lt continuous_const Complex.continuous_im
        have hev : (fun _ : ℂ => (1 : ℝ)) =ᶠ[nhds u] ℓ := by
          filter_upwards [hopen.mem_nhds hmem, hopen'.mem_nhds hgt] with v hv hv'
          rw [hsat v hv, if_pos hv']
        exact continuousAt_const.congr hev
  · rcases lt_or_ge u.re 0 with hre | hre
    · have hm : 0 < min 1 (-u.re) / 8 := by
        have : 0 < min 1 (-u.re) := lt_min one_pos (by linarith)
        positivity
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Circle.exp_add, hpi, hneg u hre, wedgeCollapse, if_pos hre]
        simp
      · rw [hneg u hre]
        exact le_max_left _ _
      · rw [hneg u hre]
        exact max_le zero_le_one (min_le_left _ _)
      · rw [hneg u hre]
        constructor
        · intro h
          by_contra him
          rw [not_le] at him
          have hq : u.im / (min 1 (-u.re) / 8) < 0 := div_neg_of_neg_of_pos him hm
          have hlt : max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2)) < 1 / 2 :=
            max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
          linarith
        · intro him
          have hq : 0 ≤ u.im / (min 1 (-u.re) / 8) := div_nonneg him hm.le
          exact le_max_of_le_right (le_min (by norm_num) (by linarith))
    · have him : u.im ≠ 0 := hu.resolve_left (not_lt.2 hre)
      have hmem : -u.re < 8 * |u.im| := by
        have := abs_pos.2 him
        linarith
      rw [hsat u hmem, wedgeCollapse_of_re_nonneg hre]
      rcases lt_or_gt_of_ne him with hlt | hgt
      · rw [if_neg (not_lt.2 hlt.le)]
        refine ⟨by simp [hpi], le_rfl, zero_le_one, ?_⟩
        constructor
        · intro h
          norm_num at h
        · intro h
          exact absurd h (not_le.2 hlt)
      · rw [if_pos hgt]
        refine ⟨?_, zero_le_one, le_rfl, ?_⟩
        · rw [mul_one, Circle.exp_add, hpi, Circle.exp_two_pi, mul_one]
        · exact ⟨fun _ => hgt.le, fun _ => by norm_num⟩

namespace IsSheetCocycle

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {A B : C(X, Circle)} {x y : H}
  {Ψ : ∀ p q : X, Path p q → H}

/-- The number of turns of the lift `π + 2π ℓ`, for `ℓ` between `0` and `1`. -/
theorem floor_pi_add_div (ℓ : ℝ) (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ 1) :
    ⌊(Real.pi + 2 * Real.pi * ℓ) / (2 * Real.pi)⌋ = if 1 / 2 ≤ ℓ then 1 else 0 := by
  have he : (Real.pi + 2 * Real.pi * ℓ) / (2 * Real.pi) = 1 / 2 + ℓ := by
    field_simp
  rw [he]
  split_ifs with h
  · rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith

/-- **Wedge rule for the second sheet.**  On an arc of a curve along which `A` avoids `1` and
`B = -wedgeCollapse u`, for a continuous function `u` which avoids the non-negative real axis,
the value is `y` to the power `[0 ≤ Im u (b)] - [0 ≤ Im u (a)]`. -/
theorem arcPath_right_wedge (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → ℂ} (hu : ContinuousOn u (Icc a b))
    (hu0 : ∀ s ∈ Icc a b, (u s).re < 0 ∨ (u s).im ≠ 0) (hA : ∀ s ∈ Icc a b, A (c s) ≠ 1)
    (hB : ∀ s ∈ Icc a b, B (c s) = -wedgeCollapse (u s)) :
    Ψ _ _ (arcPath c a b) =
      y ^ ((if 0 ≤ (u b).im then (1 : ℤ) else 0) - if 0 ≤ (u a).im then 1 else 0) := by
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_lift_neg_wedgeCollapse
  have hcont : ContinuousOn (fun s => Real.pi + 2 * Real.pi * ℓ (u s)) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul (hℓ.comp hu hu0))
  rw [h.arcPath_right c hab hcont hA fun s hs => ((hℓ' _ (hu0 s hs)).1).trans (hB s hs).symm]
  obtain ⟨-, hb0, hb1, hb⟩ := hℓ' _ (hu0 b (right_mem_Icc.2 hab))
  obtain ⟨-, ha0, ha1, ha⟩ := hℓ' _ (hu0 a (left_mem_Icc.2 hab))
  rw [floor_pi_add_div _ hb0 hb1, floor_pi_add_div _ ha0 ha1]
  simp only [hb, ha]

/-- **Wedge rule for the first sheet.** -/
theorem arcPath_left_wedge (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → ℂ} (hu : ContinuousOn u (Icc a b))
    (hu0 : ∀ s ∈ Icc a b, (u s).re < 0 ∨ (u s).im ≠ 0) (hB : ∀ s ∈ Icc a b, B (c s) ≠ 1)
    (hA : ∀ s ∈ Icc a b, A (c s) = -wedgeCollapse (u s)) :
    Ψ _ _ (arcPath c a b) =
      x ^ ((if 0 ≤ (u b).im then (1 : ℤ) else 0) - if 0 ≤ (u a).im then 1 else 0) := by
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_lift_neg_wedgeCollapse
  have hcont : ContinuousOn (fun s => Real.pi + 2 * Real.pi * ℓ (u s)) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul (hℓ.comp hu hu0))
  rw [h.arcPath_left c hab hcont hB fun s hs => ((hℓ' _ (hu0 s hs)).1).trans (hA s hs).symm]
  obtain ⟨-, hb0, hb1, hb⟩ := hℓ' _ (hu0 b (right_mem_Icc.2 hab))
  obtain ⟨-, ha0, ha1, ha⟩ := hℓ' _ (hu0 a (left_mem_Icc.2 hab))
  rw [floor_pi_add_div _ hb0 hb1, floor_pi_add_div _ ha0 ha1]
  simp only [hb, ha]

/-- The number of turns of the lift `π s`, for `s` a real number cut off to `[-1, 1]`. -/
theorem floor_pi_mul_clamp_div (r : ℝ) :
    ⌊Real.pi * max (-1) (min 1 r) / (2 * Real.pi)⌋ = (if 0 ≤ r then (1 : ℤ) else 0) - 1 := by
  have he : Real.pi * max (-1) (min 1 r) / (2 * Real.pi) = max (-1) (min 1 r) / 2 := by
    field_simp
  have hl : (-1 : ℝ) ≤ max (-1) (min 1 r) := le_max_left _ _
  have hu : max (-1) (min 1 r) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  rw [he]
  split_ifs with h
  · have h0 : 0 ≤ max (-1) (min 1 r) := le_max_of_le_right (le_min zero_le_one h)
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · have h0 : max (-1) (min 1 r) < 0 :=
      max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (not_le.1 h))
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith

/-- **Wall rule for the first sheet.**  On an arc of a curve along which `B` avoids `1` and
`A = exp (iπ s)`, with `s` the value of a continuous function `o` cut off to `[-1, 1]`, the
value is `x` to the power `[0 ≤ o (b)] - [0 ≤ o (a)]`. -/
theorem arcPath_left_wall (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b)
    {o : ℝ → ℝ} (ho : ContinuousOn o (Icc a b)) (hB : ∀ s ∈ Icc a b, B (c s) ≠ 1)
    (hA : ∀ s ∈ Icc a b, A (c s) = Circle.exp (Real.pi * max (-1) (min 1 (o s)))) :
    Ψ _ _ (arcPath c a b) =
      x ^ ((if 0 ≤ o b then (1 : ℤ) else 0) - if 0 ≤ o a then 1 else 0) := by
  have hcont : ContinuousOn (fun s => Real.pi * max (-1) (min 1 (o s))) (Icc a b) :=
    continuousOn_const.mul
      ((continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn ho)
  rw [h.arcPath_left c hab hcont hB fun s hs => (hA s hs).symm, floor_pi_mul_clamp_div,
    floor_pi_mul_clamp_div]
  congr 1
  ring

/-- On an arc of a curve along which `A` avoids `1` and `B` is constant, the value is `1`. -/
theorem arcPath_right_const (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ s ∈ Icc a b, A (c s) ≠ 1) (hB : ∀ s ∈ Icc a b, B (c s) = B (c a)) :
    Ψ _ _ (arcPath c a b) = 1 := by
  obtain ⟨γ₀, hγ₀⟩ := Circle.exp_surjective (B (c a))
  rw [h.arcPath_right c hab (Γ := fun _ => γ₀) continuousOn_const hA
    fun s hs => hγ₀.trans (hB s hs).symm, sub_self, zpow_zero]

/-- On an arc of a curve along which `B` avoids `1` and `A` is constant, the value is `1`. -/
theorem arcPath_left_const (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b)
    (hB : ∀ s ∈ Icc a b, B (c s) ≠ 1) (hA : ∀ s ∈ Icc a b, A (c s) = A (c a)) :
    Ψ _ _ (arcPath c a b) = 1 := by
  obtain ⟨γ₀, hγ₀⟩ := Circle.exp_surjective (A (c a))
  rw [h.arcPath_left c hab (Γ := fun _ => γ₀) continuousOn_const hB
    fun s hs => hγ₀.trans (hA s hs).symm, sub_self, zpow_zero]

/-- The value on an arc along which `B` avoids `1`, from a real lift of `A` whose values at the
two ends differ by an integer multiple of `2π`. -/
theorem arcPath_left_of_sub_eq (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) {a b : ℝ}
    (hab : a ≤ b) {Γ : ℝ → ℝ} (hΓ : ContinuousOn Γ (Icc a b)) (hB : ∀ s ∈ Icc a b, B (c s) ≠ 1)
    (hA : ∀ s ∈ Icc a b, Circle.exp (Γ s) = A (c s)) {k : ℤ}
    (hk : Γ b = Γ a + 2 * Real.pi * k) : Ψ _ _ (arcPath c a b) = x ^ k := by
  have he : Γ b / (2 * Real.pi) = Γ a / (2 * Real.pi) + k := by
    rw [hk]
    field_simp
  rw [h.arcPath_left c hab hΓ hB hA, he, Int.floor_add_intCast, add_sub_cancel_left]

end IsSheetCocycle

end FundamentalGroup
