/-
The strength of a coupling on a wide strip.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The strength of a coupling

Functions on a wide strip are coupled with variations of vortices. The strength of the coupling is
constant on the pages, large behind their edges, and at the end the coupling is switched off slowly.
There is a path from the constant strength to this one. Its derivative is small in terms of the
square of the strength.

## Main definitions

* `FloerAnalysis.StripStrength`: the numbers.
* `FloerAnalysis.StripStrength.strength`: the functions.

## Main result

* `FloerAnalysis.StripStrength.exists_abs_deriv_strength_le`: **the derivatives.**
-/

open Filter Real Set Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis

/-- The distance of a place `x` in the strip from the edge `j`, negative behind it. The edges `.inr i`
are the left one, at `0`, and the edges `.inl i` are the right one, at `1`. -/
def edgePlace {d : ℕ} (j : Fin d ⊕ Fin d) (x : ℝ) : ℝ := j.elim (fun _ => 1 - x) fun _ => x

/-- **The strength of a coupling on a wide strip** is `page` on the pages, `guide` behind their
edges and `ray` at the end. It rises before the edges, over the distance `collar`. Behind the edge
`j` it falls over the distance `fall`, up to the place `front j`, and it ends over the distance
`slow`, at the place `last j`. -/
structure StripStrength (d : ℕ) where
  page : ℝ
  guide : ℝ
  ray : ℝ
  collar : ℝ
  fall : ℝ
  slow : ℝ
  front : Fin d ⊕ Fin d → ℝ
  last : Fin d ⊕ Fin d → ℝ
  page_pos : 0 < page
  page_le : page ≤ ray
  ray_le : ray ≤ guide
  collar_pos : 0 < collar
  collar_le : collar ≤ 1 / 2
  fall_pos : 0 < fall
  slow_pos : 0 < slow
  front_add_le (j : Fin d ⊕ Fin d) : front j + fall ≤ 0
  last_add_le (j : Fin d ⊕ Fin d) : last j + slow ≤ front j

namespace StripStrength

variable {d : ℕ} (Q : StripStrength d)

/-- One in the middle of the pages, zero behind their edges. -/
private def middle (x : ℝ) : ℝ :=
  smoothTransition (x / Q.collar) * smoothTransition ((1 - x) / Q.collar)

/-- One at the end behind the edge `j`, zero before. -/
private def rear (j : Fin d ⊕ Fin d) (x : ℝ) : ℝ :=
  smoothTransition ((Q.front j + Q.fall - edgePlace j x) / Q.fall)

/-- The reciprocal of the strength of the component `i`, at the time `t` of the path from the
constant strength. -/
def length (t : ℝ) (i : Fin d) (x : ℝ) : ℝ :=
  (1 - t) * Q.page⁻¹ + t * (Q.guide⁻¹ + (Q.page⁻¹ - Q.guide⁻¹) * Q.middle x +
    (Q.ray⁻¹ - Q.guide⁻¹) * (Q.rear (.inr i) x + Q.rear (.inl i) x))

/-- The cut-off function at the end behind the edge `j`. -/
private def stop (j : Fin d ⊕ Fin d) (x : ℝ) : ℝ :=
  smoothTransition ((edgePlace j x - Q.last j) / Q.slow)

/-- The strength of the component `i`, at the time `t` of the path from the constant strength. -/
def strength (t : ℝ) (i : Fin d) (x : ℝ) : ℝ :=
  Q.stop (.inr i) x * Q.stop (.inl i) x / Q.length t i x

theorem guide_pos : 0 < Q.guide := Q.page_pos.trans_le (Q.page_le.trans Q.ray_le)

theorem ray_pos : 0 < Q.ray := Q.page_pos.trans_le Q.page_le

private theorem inv_le : Q.guide⁻¹ ≤ Q.ray⁻¹ ∧ Q.ray⁻¹ ≤ Q.page⁻¹ :=
  ⟨inv_anti₀ Q.ray_pos Q.ray_le, inv_anti₀ Q.page_pos Q.page_le⟩

private theorem middle_mem (x : ℝ) : Q.middle x ∈ Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- Behind the edges the strength does not depend on the pages. -/
private theorem middle_eq_zero {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) : Q.middle x = 0 := by
  have := Q.collar_pos
  rcases hx with hx | hx
  · rw [middle, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx this.le),
      zero_mul]
  · rw [middle, smoothTransition.zero_of_nonpos (x := (1 - x) / _)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) this.le), mul_zero]

private theorem rear_eq_zero {j : Fin d ⊕ Fin d} {x : ℝ} (hx : Q.front j + Q.fall ≤ edgePlace j x) :
    Q.rear j x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) Q.fall_pos.le)

private theorem rear_eq_one {j : Fin d ⊕ Fin d} {x : ℝ} (hx : edgePlace j x ≤ Q.front j) :
    Q.rear j x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div Q.fall_pos).2 (by linarith))

private theorem stop_eq_one {j : Fin d ⊕ Fin d} {x : ℝ} (hx : Q.last j + Q.slow ≤ edgePlace j x) :
    Q.stop j x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div Q.slow_pos).2 (by linarith))

private theorem stop_eq_zero {j : Fin d ⊕ Fin d} {x : ℝ} (hx : edgePlace j x ≤ Q.last j) :
    Q.stop j x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) Q.slow_pos.le)

/-- Before the edge `j` the strength does not depend on what is behind it. -/
private theorem front_lt (j : Fin d ⊕ Fin d) {x : ℝ} (hx : 0 ≤ edgePlace j x) :
    Q.rear j x = 0 ∧ Q.stop j x = 1 := by
  have h1 := Q.front_add_le j
  have h2 := Q.last_add_le j
  have h3 := Q.fall_pos
  exact ⟨Q.rear_eq_zero (by linarith), Q.stop_eq_one (by linarith)⟩

theorem length_mem {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin d) (x : ℝ) :
    Q.length t i x ∈ Icc Q.guide⁻¹ Q.page⁻¹ := by
  have h1 := Q.inv_le
  have h2 : Q.guide⁻¹ + (Q.page⁻¹ - Q.guide⁻¹) * Q.middle x +
      (Q.ray⁻¹ - Q.guide⁻¹) * (Q.rear (.inr i) x + Q.rear (.inl i) x) ∈ Icc Q.guide⁻¹ Q.page⁻¹ := by
    have h3 := Q.middle_mem x
    have h4 (j : Fin d ⊕ Fin d) : Q.rear j x ∈ Icc 0 1 :=
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    rcases le_total x 0 with hx | hx
    · rw [Q.middle_eq_zero (.inl hx), (Q.front_lt (.inl i) (x := x) (by
        change 0 ≤ 1 - x; linarith)).1]
      constructor <;> nlinarith [(h4 (.inr i)).1, (h4 (.inr i)).2]
    · rw [(Q.front_lt (.inr i) (x := x) hx).1]
      rcases le_total x 1 with hx1 | hx1
      · rw [(Q.front_lt (.inl i) (x := x) (by change 0 ≤ 1 - x; linarith)).1]
        constructor <;> nlinarith [h3.1, h3.2]
      · rw [Q.middle_eq_zero (.inr hx1)]
        constructor <;> nlinarith [(h4 (.inl i)).1, (h4 (.inl i)).2]
  constructor
  · rw [length]
    nlinarith [h2.1, ht.1, ht.2, h1.1, h1.2]
  · rw [length]
    nlinarith [h2.2, ht.1, ht.2]

theorem length_pos {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin d) (x : ℝ) : 0 < Q.length t i x :=
  (inv_pos.2 Q.guide_pos).trans_le (Q.length_mem ht i x).1

/-- The strength at the end, at the time `t` of the path. -/
def endStrength (t : ℝ) : ℝ := ((1 - t) * Q.page⁻¹ + t * Q.ray⁻¹)⁻¹

/-- Where the strength falls behind the edges. -/
def fallZone (i : Fin d) : Set ℝ :=
  {x | ∃ j : Fin d ⊕ Fin d, j.elim id id = i ∧ edgePlace j x ∈ Icc (Q.front j) (Q.front j + Q.fall)}

/-- Where the coupling ends. -/
def slowZone (i : Fin d) : Set ℝ :=
  {x | ∃ j : Fin d ⊕ Fin d, j.elim id id = i ∧ edgePlace j x ∈ Icc (Q.last j) (Q.last j + Q.slow)}

theorem length_eq_of_le {i : Fin d} {j : Fin d ⊕ Fin d} (hj : j.elim id id = i) {x : ℝ}
    (hx : edgePlace j x ≤ Q.front j) (t : ℝ) : Q.length t i x = (Q.endStrength t)⁻¹ := by
  have h1 := Q.front_add_le j
  have h2 := Q.fall_pos
  rw [endStrength, inv_inv, length]
  rcases j with j | j <;> obtain rfl : j = i := hj
  · have h3 : 1 - x ≤ Q.front (.inl j) := hx
    rw [Q.middle_eq_zero (.inr (by linarith)), Q.rear_eq_one (j := .inl j) hx,
      (Q.front_lt (.inr j) (x := x) (show 0 ≤ x by linarith)).1]
    ring
  · have h3 : x ≤ Q.front (.inr j) := hx
    rw [Q.middle_eq_zero (.inl (by linarith)), Q.rear_eq_one (j := .inr j) hx,
      (Q.front_lt (.inl j) (x := x) (show 0 ≤ 1 - x by linarith)).1]
    ring

private theorem contDiff_edgePlace (j : Fin d ⊕ Fin d) : ContDiff ℝ ∞ (edgePlace j) := by
  rcases j with j | j
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

theorem contDiff_strength {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin d) :
    ContDiff ℝ ∞ (Q.strength t i) := by
  have h1 : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have h2 (j : Fin d ⊕ Fin d) : ContDiff ℝ ∞ (Q.rear j) :=
    h1.comp ((contDiff_const.sub (contDiff_edgePlace j)).div_const _)
  have h3 (j : Fin d ⊕ Fin d) : ContDiff ℝ ∞ (Q.stop j) :=
    h1.comp (((contDiff_edgePlace j).sub contDiff_const).div_const _)
  have h4 : ContDiff ℝ ∞ Q.middle :=
    (h1.comp (contDiff_id.div_const _)).mul (h1.comp ((contDiff_const.sub contDiff_id).div_const _))
  exact ((h3 _).mul (h3 _)).div (contDiff_const.add (contDiff_const.mul ((contDiff_const.add
    (contDiff_const.mul h4)).add (contDiff_const.mul ((h2 _).add (h2 _)))))) fun x =>
      (Q.length_pos ht i x).ne'

private theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv smoothTransition x = 0 := by
  rcases hx with hx | hx
  · refine IsLocalMin.deriv_eq_zero (.of_forall fun y => ?_)
    rw [smoothTransition.zero_of_nonpos hx]
    exact smoothTransition.nonneg y
  · refine IsLocalMax.deriv_eq_zero (.of_forall fun y => ?_)
    rw [smoothTransition.one_of_one_le hx]
    exact smoothTransition.le_one y

private theorem exists_abs_deriv_smoothTransition_le :
    ∃ C, 0 ≤ C ∧ ∀ x, |deriv smoothTransition x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨|C|, abs_nonneg C, fun x => ?_⟩
  by_cases hx : x ∈ Icc 0 1
  · exact (hC x hx).trans (le_abs_self C)
  · rw [deriv_smoothTransition_eq_zero, abs_zero]
    · exact abs_nonneg C
    · exact (not_and_or.1 hx).imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le

private theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition x) x :=
  ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt

private theorem exists_hasDerivAt_edgePlace (j : Fin d ⊕ Fin d) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ x, HasDerivAt (edgePlace j) σ x := by
  rcases j with j | j
  · exact ⟨-1, by simp, fun x => (hasDerivAt_id x).const_sub 1⟩
  · exact ⟨1, abs_one, fun x => hasDerivAt_id x⟩

/-- **The strength changes slowly**, in terms of the strength itself where it does not end. -/
theorem exists_abs_deriv_strength_le : ∃ C, 0 ≤ C ∧ ∀ {d : ℕ} (Q : StripStrength d) {t : ℝ},
    t ∈ Icc 0 1 → ∀ i x, |deriv (Q.strength t i) x| ≤
      t * (C / (Q.collar * Q.page)) * (Ioo 0 Q.collar ∪ Ioo (1 - Q.collar) 1).indicator
        (fun x => Q.strength t i x ^ 2) x +
      t * (C / (Q.fall * Q.ray)) * (Q.fallZone i).indicator (fun x => Q.strength t i x ^ 2) x +
      C / Q.slow * Q.endStrength t * (Q.slowZone i).indicator 1 x := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨C, hC0, fun {d} Q {t} ht i x => ?_⟩
  have hc := Q.collar_pos
  have hfa := Q.fall_pos
  have hsl := Q.slow_pos
  have hpa := Q.page_pos
  have hra := Q.ray_pos
  -- the derivatives of the factors
  have h1 (j : Fin d ⊕ Fin d) : ∃ r, HasDerivAt (Q.rear j) r x ∧ |r| ≤ C / Q.fall ∧
      (r ≠ 0 → edgePlace j x ∈ Ioo (Q.front j) (Q.front j + Q.fall)) := by
    obtain ⟨σ, hσ, h1⟩ := exists_hasDerivAt_edgePlace j
    refine ⟨_, (hasDerivAt_smoothTransition _).comp x (((h1 x).const_sub _).div_const _), ?_,
      fun h2 => ?_⟩
    · rw [abs_mul, abs_div, abs_neg, hσ, abs_of_pos hfa, mul_one_div]
      exact div_le_div_of_nonneg_right (hC _) hfa.le
    · have h3 := left_ne_zero_of_mul h2
      by_contra h4
      refine h3 (deriv_smoothTransition_eq_zero ?_)
      rw [div_nonpos_iff, one_le_div hfa]
      rcases not_and_or.1 h4 with h4 | h4
      · exact .inr (by linarith)
      · exact .inl (.inr ⟨by linarith, hfa.le⟩)
  have h2 (j : Fin d ⊕ Fin d) : ∃ r, HasDerivAt (Q.stop j) r x ∧ |r| ≤ C / Q.slow ∧
      (r ≠ 0 → edgePlace j x ∈ Ioo (Q.last j) (Q.last j + Q.slow)) := by
    obtain ⟨σ, hσ, h2⟩ := exists_hasDerivAt_edgePlace j
    refine ⟨_, (hasDerivAt_smoothTransition _).comp x (((h2 x).sub_const _).div_const _), ?_,
      fun h2 => ?_⟩
    · rw [abs_mul, abs_div, hσ, abs_of_pos hsl, mul_one_div]
      exact div_le_div_of_nonneg_right (hC _) hsl.le
    · have h3 := left_ne_zero_of_mul h2
      by_contra h4
      refine h3 (deriv_smoothTransition_eq_zero ?_)
      rw [div_nonpos_iff, one_le_div hsl]
      rcases not_and_or.1 h4 with h4 | h4
      · exact .inl (.inr ⟨by linarith, hsl.le⟩)
      · exact .inr (by linarith)
  obtain ⟨m, hm, hmC, hm0⟩ : ∃ r, HasDerivAt Q.middle r x ∧ |r| ≤ C / Q.collar ∧
      (r ≠ 0 → x ∈ Ioo 0 Q.collar ∪ Ioo (1 - Q.collar) 1) := by
    refine ⟨_, ((hasDerivAt_smoothTransition _).comp x ((hasDerivAt_id x).div_const _)).mul
      ((hasDerivAt_smoothTransition _).comp x (((hasDerivAt_id x).const_sub 1).div_const _)), ?_⟩
    have h3 := Q.collar_le
    have h4 (y : ℝ) : |deriv smoothTransition y * (1 / Q.collar)| ≤ C / Q.collar := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Q.collar), mul_one_div]
      exact div_le_div_of_nonneg_right (hC _) hc.le
    have h5 {y : ℝ} (h : deriv smoothTransition (y / Q.collar) ≠ 0) : y ∈ Ioo 0 Q.collar := by
      by_contra h6
      refine h (deriv_smoothTransition_eq_zero ?_)
      rw [div_nonpos_iff, one_le_div hc]
      rcases not_and_or.1 h6 with h6 | h6
      · exact .inl (.inr ⟨by linarith, hc.le⟩)
      · exact .inr (by linarith)
    simp only [Function.comp_apply, id_eq]
    rcases le_total x (1 / 2) with hx | hx
    · have h6 : 1 ≤ (1 - x) / Q.collar := (one_le_div hc).2 (by linarith)
      rw [smoothTransition.one_of_one_le h6, deriv_smoothTransition_eq_zero (.inr h6), zero_mul,
        mul_zero, add_zero, mul_one]
      exact ⟨h4 _, fun h7 => .inl (h5 (left_ne_zero_of_mul h7))⟩
    · have h6 : 1 ≤ x / Q.collar := (one_le_div hc).2 (by linarith)
      rw [smoothTransition.one_of_one_le h6, deriv_smoothTransition_eq_zero (.inr h6), zero_mul,
        zero_mul, zero_add, one_mul, neg_div, mul_neg, abs_neg]
      refine ⟨h4 _, fun h7 => .inr ?_⟩
      have h8 := h5 (left_ne_zero_of_mul (neg_ne_zero.1 h7))
      constructor <;> linarith [h8.1, h8.2]
  obtain ⟨rr, hrr, hrrC, hrr0⟩ := h1 (.inr i)
  obtain ⟨rl, hrl, hrlC, hrl0⟩ := h1 (.inl i)
  obtain ⟨sr, hsr, hsrC, hsr0⟩ := h2 (.inr i)
  obtain ⟨sl, hsl', hslC, hsl0⟩ := h2 (.inl i)
  have hw := Q.length_pos ht i x
  have hinv := Q.inv_le
  have hgu := inv_pos.2 Q.guide_pos
  obtain ⟨w', hw', hD⟩ : ∃ w', w' = t * ((Q.page⁻¹ - Q.guide⁻¹) * m +
      (Q.ray⁻¹ - Q.guide⁻¹) * (rr + rl)) ∧ deriv (Q.strength t i) x =
        ((sr * Q.stop (.inl i) x + Q.stop (.inr i) x * sl) * Q.length t i x -
          Q.stop (.inr i) x * Q.stop (.inl i) x * w') / Q.length t i x ^ 2 := by
    have h3 : HasDerivAt (Q.length t i) (t * ((Q.page⁻¹ - Q.guide⁻¹) * m +
        (Q.ray⁻¹ - Q.guide⁻¹) * (rr + rl))) x :=
      ((((hm.const_mul _).const_add _).add ((hrr.add hrl).const_mul _)).const_mul t).const_add _
    exact ⟨_, rfl, ((hsr.mul hsl').div h3 hw.ne').deriv⟩
  have hend : 0 < Q.endStrength t := by
    have h3 := mul_nonneg (sub_nonneg.2 ht.2) (inv_pos.2 hpa).le
    have h4 := mul_nonneg ht.1 (inv_pos.2 hra).le
    rw [endStrength, inv_pos]
    rcases ht.1.eq_or_lt with rfl | h5
    · simpa using hpa
    · exact add_pos_of_nonneg_of_pos h3 (mul_pos h5 (inv_pos.2 hra))
  have ht0 := ht.1
  have hT1 : 0 ≤ t * (C / (Q.collar * Q.page)) * (Ioo 0 Q.collar ∪ Ioo (1 - Q.collar) 1).indicator
      (fun x => Q.strength t i x ^ 2) x :=
    mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hT2 : 0 ≤ t * (C / (Q.fall * Q.ray)) * (Q.fallZone i).indicator
      (fun x => Q.strength t i x ^ 2) x :=
    mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hT3 : 0 ≤ C / Q.slow * Q.endStrength t * (Q.slowZone i).indicator 1 x :=
    mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hstr : Q.strength t i x = Q.stop (.inr i) x * Q.stop (.inl i) x / Q.length t i x := rfl
  -- behind one edge
  have key (j : Fin d ⊕ Fin d) (hj : j.elim id id = i) {a r : ℝ} (hr : |r| ≤ C / Q.fall)
      (hr0 : r ≠ 0 → edgePlace j x ∈ Ioo (Q.front j) (Q.front j + Q.fall)) (ha : |a| ≤ C / Q.slow)
      (ha0 : a ≠ 0 → edgePlace j x ∈ Ioo (Q.last j) (Q.last j + Q.slow))
      (hD : deriv (Q.strength t i) x = (a * Q.length t i x - Q.stop j x * (t *
        ((Q.ray⁻¹ - Q.guide⁻¹) * r))) / Q.length t i x ^ 2)
      (hs : Q.strength t i x = Q.stop j x / Q.length t i x) :
      |deriv (Q.strength t i) x| ≤ t * (C / (Q.fall * Q.ray)) * (Q.fallZone i).indicator
        (fun x => Q.strength t i x ^ 2) x +
      C / Q.slow * Q.endStrength t * (Q.slowZone i).indicator 1 x := by
    rcases eq_or_ne r 0 with h3 | h3
    · rw [h3, mul_zero, mul_zero, mul_zero, sub_zero] at hD
      refine le_trans ?_ (le_add_of_nonneg_left hT2)
      rcases eq_or_ne a 0 with h4 | h4
      · rwa [hD, h4, zero_mul, zero_div, abs_zero]
      · have h5 := ha0 h4
        have h6 := Q.length_eq_of_le hj (x := x) (h5.2.le.trans (Q.last_add_le j)) t
        rw [hD, indicator_of_mem (show x ∈ Q.slowZone i from ⟨j, hj, h5.1.le, h5.2.le⟩),
          Pi.one_apply, mul_one, h6, sq, mul_div_mul_right _ _ (inv_ne_zero hend.ne'),
          div_inv_eq_mul, abs_mul, abs_of_pos hend]
        exact mul_le_mul_of_nonneg_right ha hend.le
    · have h5 := hr0 h3
      have h6 : a = 0 := by
        by_contra h6
        linarith [(ha0 h6).2, Q.last_add_le j, h5.1]
      have h7 : Q.stop j x = 1 := Q.stop_eq_one ((Q.last_add_le j).trans h5.1.le)
      refine le_trans ?_ (le_add_of_nonneg_right hT3)
      rw [indicator_of_mem (show x ∈ Q.fallZone i from ⟨j, hj, h5.1.le, h5.2.le⟩), hs, h7, hD, h6,
        h7, zero_mul, zero_sub, one_mul, abs_div, abs_neg, abs_mul, abs_of_nonneg ht0, abs_mul,
        abs_of_nonneg (by linarith), abs_of_pos (by positivity : 0 < Q.length t i x ^ 2), div_pow,
        one_pow, mul_one_div]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ht0) (sq_nonneg _)
      refine (mul_le_mul (by linarith : _ ≤ Q.ray⁻¹) hr (abs_nonneg _)
        (inv_pos.2 hra).le).trans_eq ?_
      field_simp
  have hfr := Q.front_add_le
  have hla := Q.last_add_le
  by_cases hx0 : x < 0
  · have h3 : m = 0 := by
      by_contra h3
      have h4 := Q.collar_le
      rcases hm0 h3 with h5 | h5 <;> linarith [h5.1]
    have h4 := Q.front_lt (.inl i) (x := x) (show 0 ≤ 1 - x by linarith)
    have h5 : rl = 0 := by
      by_contra h5
      have h6 : 1 - x < _ := (hrl0 h5).2
      linarith [hfr (.inl i)]
    have h6 : sl = 0 := by
      by_contra h6
      have h7 : 1 - x < _ := (hsl0 h6).2
      linarith [hfr (.inl i), hla (.inl i)]
    rw [h3, h5, mul_zero, zero_add, add_zero] at hw'
    rw [h4.2, h6, mul_one, mul_one, mul_zero, add_zero, hw'] at hD
    rw [h4.2, mul_one] at hstr
    exact (key (.inr i) rfl hrrC hrr0 hsrC hsr0 hD hstr).trans (by linarith)
  by_cases hx1 : 1 < x
  · have h3 : m = 0 := by
      by_contra h3
      have h4 := Q.collar_le
      rcases hm0 h3 with h5 | h5 <;> linarith [h5.2]
    have h4 := Q.front_lt (.inr i) (x := x) (show 0 ≤ x by linarith)
    have h5 : rr = 0 := by
      by_contra h5
      have h6 : x < _ := (hrr0 h5).2
      linarith [hfr (.inr i)]
    have h6 : sr = 0 := by
      by_contra h6
      have h7 : x < _ := (hsr0 h6).2
      linarith [hfr (.inr i), hla (.inr i)]
    rw [h3, h5, mul_zero, zero_add, zero_add] at hw'
    rw [h4.2, h6, zero_mul, one_mul, one_mul, zero_add, hw'] at hD
    rw [h4.2, one_mul] at hstr
    exact (key (.inl i) rfl hrlC hrl0 hslC hsl0 hD hstr).trans (by linarith)
  · rw [not_lt] at hx0 hx1
    have h3 := Q.front_lt (.inl i) (x := x) (show 0 ≤ 1 - x by linarith)
    have h4 := Q.front_lt (.inr i) (x := x) hx0
    have h5 : rl = 0 := by
      by_contra h5
      have h6 : 1 - x < _ := (hrl0 h5).2
      linarith [hfr (.inl i)]
    have h6 : sl = 0 := by
      by_contra h6
      have h7 : 1 - x < _ := (hsl0 h6).2
      linarith [hfr (.inl i), hla (.inl i)]
    have h7 : rr = 0 := by
      by_contra h5
      have h6 : x < _ := (hrr0 h5).2
      linarith [hfr (.inr i)]
    have h8 : sr = 0 := by
      by_contra h6
      have h7 : x < _ := (hsr0 h6).2
      linarith [hfr (.inr i), hla (.inr i)]
    rw [h5, h7, add_zero, mul_zero, add_zero] at hw'
    rw [h3.2, h4.2, h6, h8, zero_mul, mul_zero, add_zero, zero_mul, zero_sub, one_mul, one_mul, hw']
      at hD
    rw [h3.2, h4.2, one_mul] at hstr
    refine le_trans ?_ ((le_add_of_nonneg_right hT2).trans (le_add_of_nonneg_right hT3))
    rcases eq_or_ne m 0 with h9 | h9
    · rwa [hD, h9, mul_zero, mul_zero, neg_zero, zero_div, abs_zero]
    · rw [indicator_of_mem (hm0 h9), hstr, hD, abs_div, abs_neg, abs_mul, abs_of_nonneg ht0,
        abs_mul, abs_of_nonneg (by linarith), abs_of_pos (by positivity : 0 < Q.length t i x ^ 2),
        div_pow, one_pow, mul_one_div]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ht0) (sq_nonneg _)
      refine (mul_le_mul (by linarith : _ ≤ Q.page⁻¹) hmC (abs_nonneg _)
        (inv_pos.2 hpa).le).trans_eq ?_
      field_simp

theorem endStrength_mem {t : ℝ} (ht : t ∈ Icc 0 1) : Q.endStrength t ∈ Icc Q.page Q.ray := by
  have h1 := Q.inv_le.2
  have h2 := inv_pos.2 Q.ray_pos
  have h3 : (1 - t) * Q.page⁻¹ + t * Q.ray⁻¹ ∈ Icc Q.ray⁻¹ Q.page⁻¹ := by
    constructor <;> nlinarith [ht.1, ht.2]
  constructor
  · rw [endStrength, le_inv_comm₀ Q.page_pos (h2.trans_le h3.1)]
    exact h3.2
  · rw [endStrength, inv_le_comm₀ (h2.trans_le h3.1) Q.ray_pos]
    exact h3.1

theorem strength_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin d) (x : ℝ) : 0 ≤ Q.strength t i x :=
  div_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (Q.length_pos ht i x).le

/-- All components have the same strength on the pages. -/
theorem strength_eq_of_mem (t : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) (i j : Fin d) :
    Q.strength t i x = Q.strength t j x := by
  have h1 (k : Fin d ⊕ Fin d) : Q.rear k x = 0 ∧ Q.stop k x = 1 := Q.front_lt k <| by
    rcases k with k | k
    exacts [sub_nonneg.2 hx.2, hx.1]
  simp only [strength, length, (h1 _).1, (h1 _).2]

theorem strength_eq_page (t : ℝ) {x : ℝ} (hx : x ∈ Icc Q.collar (1 - Q.collar)) (i : Fin d) :
    Q.strength t i x = Q.page := by
  have hc := Q.collar_pos
  have h1 (k : Fin d ⊕ Fin d) : Q.rear k x = 0 ∧ Q.stop k x = 1 := Q.front_lt k <| by
    rcases k with k | k
    exacts [sub_nonneg.2 (by linarith [hx.2]), hc.le.trans hx.1]
  have h2 : Q.middle x = 1 := by
    rw [middle, smoothTransition.one_of_one_le ((one_le_div hc).2 hx.1),
      smoothTransition.one_of_one_le ((one_le_div hc).2 (by linarith [hx.2])), one_mul]
  simp only [strength, length, (h1 _).1, (h1 _).2, h2]
  rw [show (1 - t) * Q.page⁻¹ + t * (Q.guide⁻¹ + (Q.page⁻¹ - Q.guide⁻¹) * 1 +
    (Q.ray⁻¹ - Q.guide⁻¹) * (0 + 0)) = Q.page⁻¹ by ring, one_mul, one_div, inv_inv]

/-- The coupling has an end behind each edge. -/
theorem last_lt_of_strength_ne_zero {t : ℝ} {i : Fin d} {x : ℝ} (hx : Q.strength t i x ≠ 0)
    {j : Fin d ⊕ Fin d} (hj : j.elim id id = i) : Q.last j < edgePlace j x := by
  by_contra h1
  refine hx ?_
  rcases j with j | j <;> obtain rfl : j = i := hj
  · rw [strength, Q.stop_eq_zero (j := .inl j) (not_lt.1 h1), mul_zero, zero_div]
  · rw [strength, Q.stop_eq_zero (j := .inr j) (not_lt.1 h1), zero_mul, zero_div]

/-- The strength is at least the one on the pages, except at the end. -/
theorem page_le_strength {t : ℝ} (ht : t ∈ Icc 0 1) {i : Fin d} {x : ℝ}
    (hx : ∀ j : Fin d ⊕ Fin d, j.elim id id = i → Q.last j + Q.slow ≤ edgePlace j x) :
    Q.page ≤ Q.strength t i x := by
  rw [strength, Q.stop_eq_one (hx (.inr i) rfl), Q.stop_eq_one (hx (.inl i) rfl), one_mul, one_div,
    le_inv_comm₀ Q.page_pos (Q.length_pos ht i x)]
  exact (Q.length_mem ht i x).2

/-- The strength before the end. -/
theorem strength_eq_endStrength (t : ℝ) {i : Fin d} {j : Fin d ⊕ Fin d} (hj : j.elim id id = i)
    {x : ℝ} (hx : edgePlace j x ∈ Icc (Q.last j + Q.slow) (Q.front j)) :
    Q.strength t i x = Q.endStrength t := by
  have h1 := Q.front_add_le j
  have h2 := Q.fall_pos
  rw [strength, Q.length_eq_of_le hj hx.2, div_inv_eq_mul]
  rcases j with j | j <;> obtain rfl : j = i := hj
  · have h3 : 1 - x ≤ Q.front (.inl j) := hx.2
    rw [Q.stop_eq_one (j := .inl _) hx.1, (Q.front_lt (.inr _) (x := x) (show 0 ≤ x by linarith)).2,
      one_mul, one_mul]
  · have h3 : x ≤ Q.front (.inr j) := hx.2
    rw [Q.stop_eq_one (j := .inr _) hx.1,
      (Q.front_lt (.inl _) (x := x) (show 0 ≤ 1 - x by linarith)).2, one_mul, one_mul]

theorem strength_le {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin d) (x : ℝ) :
    Q.strength t i x ≤ Q.guide := by
  have h1 := Q.length_pos ht i x
  have h2 := (Q.length_mem ht i x).1
  rw [strength, div_le_iff₀ h1]
  refine (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)).trans ?_
  rwa [inv_le_iff_one_le_mul₀' Q.guide_pos] at h2

end StripStrength

end FloerAnalysis
