/-
A map of space that collapses a rectangle to its centre.
-/
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Collapsing a rectangle

The map collapses the rectangle with half sides `η`, `h` of the first coordinate plane to its
centre along the rays from the centre, and fixes everything outside the box with half sides `2η`,
`2h`, `η`.

## Main definitions

* `SkeinStructure.GraphBasis.squash η h`: the map.
* `SkeinStructure.GraphBasis.squashBox η h`, `rectangle η h`: the box and the rectangle.
-/

open Set

noncomputable section

namespace SkeinStructure.GraphBasis

variable (η h : ℝ)

/-- The radius of a point of the plane measured by the rectangle. -/
def rectNorm (d : ℝ × ℝ × ℝ) : ℝ := max (|d.1| / η) (|d.2.1| / h)

/-- The fraction of the distance to the centre that is lost. -/
def pullFraction (d : ℝ × ℝ × ℝ) : ℝ :=
  (1 - min (|d.2.2| / η) 1) * max 0 (min 1 ((2 - rectNorm η h d) / max (rectNorm η h d) 1))

/-- The collapse of the rectangle. -/
def squash (d : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - pullFraction η h d) * d.1, (1 - pullFraction η h d) * d.2.1, d.2.2)

/-- The open box outside which the collapse is the identity. -/
def squashBox : Set (ℝ × ℝ × ℝ) :=
  {d | |d.1| < 2 * η ∧ |d.2.1| < 2 * h ∧ |d.2.2| < η}

/-- The rectangle. -/
def rectangle : Set (ℝ × ℝ × ℝ) :=
  {d | |d.1| ≤ η ∧ |d.2.1| ≤ h ∧ d.2.2 = 0}

/-- The radius is continuous. -/
theorem continuous_rectNorm : Continuous (rectNorm η h) :=
  ((continuous_abs.comp continuous_fst).div_const _).max
    ((continuous_abs.comp continuous_snd.fst).div_const _)

/-- The lost fraction is continuous. -/
theorem continuous_pullFraction : Continuous (pullFraction η h) :=
  (continuous_const.sub (((continuous_abs.comp continuous_snd.snd).div_const _).min
    continuous_const)).mul
    (continuous_const.max (continuous_const.min
      ((continuous_const.sub (continuous_rectNorm η h)).div
        ((continuous_rectNorm η h).max continuous_const)
        fun _ => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne')))

/-- The collapse is continuous. -/
theorem continuous_squash : Continuous (squash η h) :=
  ((continuous_const.sub (continuous_pullFraction η h)).mul continuous_fst).prodMk
    (((continuous_const.sub (continuous_pullFraction η h)).mul continuous_snd.fst).prodMk
      continuous_snd.snd)

variable {η h} (hη : 0 < η) (hh : 0 < h)

include hη in
/-- The radius is not negative. -/
theorem rectNorm_nonneg (d : ℝ × ℝ × ℝ) : 0 ≤ rectNorm η h d :=
  le_max_of_le_left (by positivity)

include hη in
/-- The lost fraction is between zero and one. -/
theorem pullFraction_mem (d : ℝ × ℝ × ℝ) : pullFraction η h d ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ |d.2.2| / η := by positivity
  have h2 : 0 ≤ min (|d.2.2| / η) 1 := le_min h1 zero_le_one
  have h3 : min (|d.2.2| / η) 1 ≤ 1 := min_le_right _ _
  refine ⟨mul_nonneg (sub_nonneg.2 h3) (le_max_left _ _),
    mul_le_one₀ (by linarith) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))⟩

include hη in
/-- Outside the box nothing is lost. -/
theorem pullFraction_eq_zero {d : ℝ × ℝ × ℝ} (hd : d ∉ squashBox η h) (hh : 0 < h) :
    pullFraction η h d = 0 := by
  rcases le_or_gt η |d.2.2| with h3 | h3
  · rw [pullFraction, min_eq_right ((one_le_div hη).2 h3), sub_self, zero_mul]
  · have hN : 2 ≤ rectNorm η h d := by
      simp only [squashBox, Set.mem_ofPred_eq, not_and_or, not_lt] at hd
      rcases hd with hd | hd | hd
      · exact le_max_of_le_left ((le_div_iff₀ hη).2 hd)
      · exact le_max_of_le_right ((le_div_iff₀ hh).2 hd)
      · exact absurd hd (not_le.2 h3)
    rw [pullFraction, max_eq_left (min_le_iff.2 (Or.inr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_of_le_right zero_le_one)))), mul_zero]

include hη hh in
/-- Outside the box the collapse is the identity. -/
theorem squash_eq_self {d : ℝ × ℝ × ℝ} (hd : d ∉ squashBox η h) : squash η h d = d := by
  simp [squash, pullFraction_eq_zero hη hd hh]

include hη in
/-- The collapse moves towards the centre. -/
theorem abs_squash_fst_le (d : ℝ × ℝ × ℝ) : |(squash η h d).1| ≤ |d.1| := by
  obtain ⟨h0, h1⟩ := pullFraction_mem hη (h := h) d
  rw [squash, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

include hη hh in
/-- The collapse keeps the box and its outside. -/
theorem squash_mem_box_iff {d : ℝ × ℝ × ℝ} :
    squash η h d ∈ squashBox η h ↔ d ∈ squashBox η h := by
  refine ⟨fun hm => by_contra fun hn => hn (squash_eq_self hη hh hn ▸ hm), fun hm => ?_⟩
  obtain ⟨h0, h1⟩ := pullFraction_mem hη (h := h) d
  refine ⟨(abs_squash_fst_le hη d).trans_lt hm.1, lt_of_le_of_lt ?_ hm.2.1, hm.2.2⟩
  rw [squash, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

include hη hh in
/-- All is lost exactly on the rectangle. -/
theorem pullFraction_eq_one_iff {d : ℝ × ℝ × ℝ} :
    pullFraction η h d = 1 ↔ d ∈ rectangle η h := by
  have hN : rectNorm η h d ≤ 1 ↔ |d.1| ≤ η ∧ |d.2.1| ≤ h := by
    rw [rectNorm, max_le_iff, div_le_one hη, div_le_one hh]
  constructor
  · intro e
    have h2 : 0 ≤ min (|d.2.2| / η) 1 := le_min (by positivity) zero_le_one
    have h3 : max 0 (min 1 ((2 - rectNorm η h d) / max (rectNorm η h d) 1)) ≤ (1 : ℝ) :=
      max_le zero_le_one (min_le_left _ _)
    have h4 : 0 ≤ max 0 (min 1 ((2 - rectNorm η h d) / max (rectNorm η h d) 1)) := le_max_left _ _
    rw [pullFraction] at e
    have e1 : min (|d.2.2| / η) 1 = 0 := by nlinarith [min_le_right (|d.2.2| / η) 1]
    have e2 : max 0 (min 1 ((2 - rectNorm η h d) / max (rectNorm η h d) 1)) = 1 := by
      rwa [e1, sub_zero, one_mul] at e
    have hle : rectNorm η h d ≤ 1 := by
      by_contra hlt
      have hlt := not_le.1 hlt
      rw [max_eq_left hlt.le] at e2
      have h5 : min 1 ((2 - rectNorm η h d) / rectNorm η h d) < 1 :=
        min_lt_of_right_lt (by rw [div_lt_one (by linarith)]; linarith)
      exact (max_lt zero_lt_one h5).ne e2
    refine ⟨(hN.1 hle).1, (hN.1 hle).2, ?_⟩
    have : |d.2.2| / η = 0 := by
      rcases min_choice (|d.2.2| / η) (1 : ℝ) with h | h <;> rw [h] at e1
      · exact e1
      · exact absurd e1 one_ne_zero
    simpa [hη.ne'] using this
  · rintro ⟨h1, h2, h3⟩
    have hle := hN.2 ⟨h1, h2⟩
    rw [pullFraction, h3, abs_zero, zero_div, min_eq_left zero_le_one, max_eq_right hle, div_one,
      min_eq_left (by linarith), max_eq_right zero_le_one]
    ring

include hη hh in
/-- The rectangle collapses to the centre. -/
theorem squash_rectangle {d : ℝ × ℝ × ℝ} (hd : d ∈ rectangle η h) : squash η h d = 0 := by
  simp [squash, (pullFraction_eq_one_iff hη hh).2 hd, hd.2.2]

include hη in
/-- The radius after the collapse. -/
theorem rectNorm_squash (d : ℝ × ℝ × ℝ) :
    rectNorm η h (squash η h d) = rectNorm η h d - (1 - min (|d.2.2| / η) 1) *
      max 0 (min (rectNorm η h d) (2 - rectNorm η h d)) := by
  have hs := sub_nonneg.2 (pullFraction_mem hη (h := h) d).2
  have e : rectNorm η h (squash η h d) = (1 - pullFraction η h d) * rectNorm η h d := by
    simp only [rectNorm, squash, abs_mul, abs_of_nonneg hs, mul_max_of_nonneg _ _ hs,
      mul_div_assoc]
  have hN := rectNorm_nonneg (h := h) hη d
  rw [e, pullFraction, sub_mul, one_mul, mul_assoc]
  congr 2
  rw [max_mul_of_nonneg _ _ hN, min_mul_of_nonneg _ _ hN, zero_mul, one_mul]
  rcases le_total (rectNorm η h d) 1 with h1 | h1
  · rw [max_eq_right h1, div_one,
      min_eq_left (show rectNorm η h d ≤ 2 - rectNorm η h d by linarith),
      min_eq_left]
    exact le_mul_of_one_le_left hN (by linarith)
  · rw [max_eq_left h1, div_mul_cancel₀ _ (by linarith : rectNorm η h d ≠ 0)]

include hη hh in
/-- Off the rectangle the collapse is injective. -/
theorem squash_injOn {d d' : ℝ × ℝ × ℝ} (hd : d ∉ rectangle η h) (hd' : d' ∉ rectangle η h)
    (he : squash η h d = squash η h d') : d = d' := by
  have e1 := congrArg Prod.fst he
  have e2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) he
  have e3 : d.2.2 = d'.2.2 := by simpa [squash] using congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) he
  have eN := congrArg (rectNorm η h) he
  rw [rectNorm_squash hη, rectNorm_squash hη, ← e3] at eN
  have hN := rectNorm_nonneg (h := h) hη d
  have hN' := rectNorm_nonneg (h := h) hη d'
  have hl0 : 0 ≤ min (|d.2.2| / η) 1 := le_min (by positivity) zero_le_one
  have hrect : ∀ x : ℝ × ℝ × ℝ, x ∉ rectangle η h → |x.2.2| / η = 0 → 1 < rectNorm η h x := by
    intro x hx h0
    by_contra hle
    rw [not_lt, rectNorm, max_le_iff, div_le_one hη, div_le_one hh] at hle
    exact hx ⟨hle.1, hle.2, by simpa [hη.ne'] using h0⟩
  have eqN : rectNorm η h d = rectNorm η h d' := by
    set b := fun N : ℝ => max 0 (min N (2 - N)) with hb
    have hlip : ∀ u v : ℝ, |b u - b v| ≤ |u - v| := fun u v => by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
      rw [show (2 - u) - (2 - v) = -(u - v) by ring, abs_neg]
    have he' : rectNorm η h d - rectNorm η h d' =
        (1 - min (|d.2.2| / η) 1) * (b (rectNorm η h d) - b (rectNorm η h d')) := by
      rw [mul_sub]; linarith
    rcases hl0.eq_or_lt with hl | hl
    · have h0 : |d.2.2| / η = 0 := by
        rcases min_choice (|d.2.2| / η) (1 : ℝ) with h' | h' <;> rw [h'] at hl
        · exact hl.symm
        · exact absurd hl zero_ne_one
      have g := hrect d hd h0
      have g' := hrect d' hd' (e3 ▸ h0)
      rw [← hl, sub_zero, one_mul] at he'
      simp only [hb, min_eq_right (show 2 - rectNorm η h d ≤ rectNorm η h d by linarith),
        min_eq_right (show 2 - rectNorm η h d' ≤ rectNorm η h d' by linarith)] at he'
      rcases le_total (rectNorm η h d) 2 with u | u <;>
        rcases le_total (rectNorm η h d') 2 with v | v <;>
        simp only [max_eq_right, max_eq_left, sub_nonneg, sub_nonpos, u, v] at he' <;> linarith
    · by_contra hne
      have hpos := abs_pos.2 (sub_ne_zero.2 hne)
      have := congrArg abs he'
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (min_le_right (|d.2.2| / η) (1 : ℝ)))] at this
      nlinarith [hlip (rectNorm η h d) (rectNorm η h d'),
        mul_le_mul_of_nonneg_left (hlip (rectNorm η h d) (rectNorm η h d'))
          (sub_nonneg.2 (min_le_right (|d.2.2| / η) (1 : ℝ)))]
  have es : pullFraction η h d = pullFraction η h d' := by rw [pullFraction, pullFraction, eqN, e3]
  have hne : (1 - pullFraction η h d) ≠ 0 :=
    sub_ne_zero.2 fun e => hd ((pullFraction_eq_one_iff hη hh).1 e.symm)
  simp only [squash] at e1 e2
  rw [← es] at e1 e2
  exact Prod.ext (mul_left_cancel₀ hne e1) (Prod.ext (mul_left_cancel₀ hne e2) e3)

include hη hh in
/-- The collapse is onto. -/
theorem squash_surjective : Function.Surjective (squash η h) := by
  intro d
  rcases (rectNorm_nonneg (h := h) hη d).eq_or_lt with h0 | h0
  · obtain ⟨h1, h2⟩ : d.1 = 0 ∧ d.2.1 = 0 := by
      rw [rectNorm] at h0
      have a := (le_max_left _ _).trans h0.ge
      have b := (le_max_right _ _).trans h0.ge
      rw [div_le_iff₀ hη, zero_mul, abs_nonpos_iff] at a
      rw [div_le_iff₀ hh, zero_mul, abs_nonpos_iff] at b
      exact ⟨a, b⟩
    exact ⟨d, by simp [squash, h1, h2, Prod.ext_iff]⟩
  set R := max 1 (2 / rectNorm η h d)
  have hR : 1 ≤ R := le_max_left _ _
  let g : ℝ → ℝ := fun r => (1 - pullFraction η h (r * d.1, r * d.2.1, d.2.2)) * r
  have hg : Continuous g :=
    (continuous_const.sub ((continuous_pullFraction η h).comp (by fun_prop))).mul continuous_id
  have hgR : g R = R := by
    have hout : (R * d.1, R * d.2.1, d.2.2) ∉ squashBox η h := fun hm => by
      have h2 : 2 ≤ R * rectNorm η h d := by
        rw [← div_le_iff₀ h0]; exact le_max_right _ _
      have h3 : R * rectNorm η h d < 2 := by
        rw [rectNorm, mul_max_of_nonneg _ _ (by linarith), max_lt_iff, ← mul_div_assoc,
          ← mul_div_assoc, div_lt_iff₀ hη, div_lt_iff₀ hh]
        have a := hm.1
        have b := hm.2.1
        simp only [abs_mul, abs_of_nonneg (zero_le_one.trans hR)] at a b
        exact ⟨a, b⟩
      linarith
    simp [g, pullFraction_eq_zero hη hout hh]
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (zero_le_one.trans hR) hg.continuousOn
    (show (1 : ℝ) ∈ Icc (g 0) (g R) by rw [hgR]; exact ⟨by simp [g], hR⟩)
  refine ⟨(r * d.1, r * d.2.1, d.2.2), Prod.ext ?_ (Prod.ext ?_ rfl)⟩
  · show _ * (r * d.1) = d.1
    rw [← mul_assoc]; exact (congrArg (· * d.1) hr).trans (one_mul _)
  · show _ * (r * d.2.1) = d.2.1
    rw [← mul_assoc]; exact (congrArg (· * d.2.1) hr).trans (one_mul _)

end SkeinStructure.GraphBasis

end
