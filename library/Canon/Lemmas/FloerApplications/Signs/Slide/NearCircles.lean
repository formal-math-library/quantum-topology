/-
Round circles near the core of a round band as graphs of a smooth family of heights.
-/
import Canon.Lemmas.FloerAnalysis.HS.RoundBand

/-!
# Circles near a core as graphs

The circle whose centre is `p η` from that of a round band and whose radius exceeds that of the
core by `q η` is, for small `η`, the graph of a height that depends smoothly on `η` and on the
angle and vanishes with `η`.

## Main results

* `FarFloer.Signs.shiftHeight`: the height.
* `FarFloer.Signs.range_roundPoint_shiftHeight`: its graph is the circle.
* `FarFloer.Signs.contDiffOn_shiftHeight`: it is smooth where it is defined.
-/

noncomputable section

open Set Function Filter Topology Complex FloerAnalysis FloerAnalysis.HS
open scoped ContDiff Real

namespace FarFloer.Signs

variable {R δ p q η k : ℝ}

/-- Under the root: the squared radius less the squared distance of the line from the new centre. -/
def shiftGap (R p q : ℝ) (w : ℝ × ℝ) : ℝ :=
  (R + q * w.1) ^ 2 - (p * w.1) ^ 2 * Real.sin w.2 ^ 2

/-- The distance of the circle from the old centre at an angle. -/
def shiftRadius (R p q : ℝ) (w : ℝ × ℝ) : ℝ :=
  p * w.1 * Real.cos w.2 + √(shiftGap R p q w)

/-- The height of the circle in the band. -/
def shiftHeight (R δ p q : ℝ) (w : ℝ × ℝ) : ℝ :=
  (shiftRadius R p q w ^ 2 - R ^ 2) / (2 * δ * shiftRadius R p q w)

/-- Where the height is defined: the line meets the circle in front. -/
def shiftDomain (R p q : ℝ) : Set (ℝ × ℝ) :=
  {w | 0 < shiftGap R p q w ∧ 0 < shiftRadius R p q w}

/-- The domain is open. -/
theorem isOpen_shiftDomain : IsOpen (shiftDomain R p q) := by
  have h : Continuous (shiftGap R p q) := by unfold shiftGap; fun_prop
  have h' : Continuous (shiftRadius R p q) := by unfold shiftRadius; fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt continuous_const h')

/-- It holds the line of the core. -/
theorem zero_mem_shiftDomain (hR : 0 < R) (θ : ℝ) : ((0 : ℝ), θ) ∈ shiftDomain R p q := by
  simp [shiftDomain, shiftRadius, shiftGap, Real.sqrt_sq hR.le, hR]

/-- The height vanishes on the core. -/
theorem shiftHeight_zero (hR : 0 < R) (θ : ℝ) : shiftHeight R δ p q (0, θ) = 0 := by
  simp [shiftHeight, shiftRadius, shiftGap, Real.sqrt_sq hR.le]

/-- The height is periodic in the angle. -/
theorem periodic_shiftHeight (η : ℝ) :
    Periodic (fun θ => shiftHeight R δ p q (η, θ)) (2 * π) := fun θ => by
  simp [shiftHeight, shiftRadius, shiftGap]

/-- The height is smooth. -/
theorem contDiffOn_shiftHeight (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (shiftHeight R δ p q) (shiftDomain R p q) := by
  have hgap : ContDiff ℝ ∞ (shiftGap R p q) :=
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).pow 2).sub
      (((contDiff_const.mul contDiff_fst).pow 2).mul ((Real.contDiff_sin.comp contDiff_snd).pow 2))
  have hρ : ContDiffOn ℝ ∞ (shiftRadius R p q) (shiftDomain R p q) :=
    ((contDiff_const.mul contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)).contDiffOn.add
      (hgap.contDiffOn.sqrt fun w hw => hw.1.ne')
  exact ((hρ.pow 2).sub contDiffOn_const).div (contDiffOn_const.mul hρ) fun w hw =>
    (mul_pos (mul_pos two_pos hδ) hw.2).ne'

/-- **The graph is the circle.** -/
theorem range_roundPoint_shiftHeight (hR : 0 < R) (hδ : 0 < δ) (h : |p * η| < R + q * η) :
    range (fun θ => roundPoint k R δ (θ, shiftHeight R δ p q (η, θ))) =
      roundCircle (k + p * η - (R + q * η)) (k + p * η + (R + q * η)) := by
  set r := R + q * η
  have hgap : ∀ θ, 0 < shiftGap R p q (η, θ) ∧
      (p * η * Real.cos θ) ^ 2 < shiftGap R p q (η, θ) := fun θ => by
    have h2 : (p * η) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [(abs_lt.1 h).1]) (abs_lt.1 h).2
    have := Real.sin_sq_add_cos_sq θ
    unfold shiftGap
    constructor <;> nlinarith [sq_nonneg (p * η * Real.cos θ)]
  have hpos : ∀ θ, 0 < shiftRadius R p q (η, θ) := fun θ => by
    have := abs_lt.1 (abs_lt_of_sq_lt_sq (a := p * η * Real.cos θ)
      (by rw [Real.sq_sqrt (hgap θ).1.le]; exact (hgap θ).2) (Real.sqrt_nonneg _))
    unfold shiftRadius
    linarith
  have hroot : ∀ θ, shiftRadius R p q (η, θ) ^ 2 -
      2 * shiftRadius R p q (η, θ) * (p * η * Real.cos θ) + (p * η) ^ 2 - r ^ 2 = 0 := fun θ => by
    have hs := Real.sq_sqrt (hgap θ).1.le
    unfold shiftRadius shiftGap at *
    linear_combination hs - (p * η) ^ 2 * Real.sin_sq_add_cos_sq θ
  have hrad : ∀ θ, roundRadius R δ (shiftHeight R δ p q (η, θ)) = shiftRadius R p q (η, θ) :=
    fun θ => (eq_roundRadius hR (hpos θ) (by
      have := hpos θ
      unfold shiftHeight
      field_simp)).symm
  have hval : ∀ w : ℝ × ℝ, roundForm (k + p * η - r) (k + p * η + r) (roundPoint k R δ w) =
      roundRadius R δ w.2 ^ 2 - 2 * roundRadius R δ w.2 * (p * η * Real.cos w.1) +
        (p * η) ^ 2 - r ^ 2 := fun w => by
    rw [roundForm_roundPoint]; ring
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨θ, rfl⟩
    show roundForm _ _ _ = 0
    rw [hval, hrad]
    exact hroot θ
  · have hzk : z ≠ k := by
      rintro rfl
      have hz' : (k - (k + p * η - r)) * (k - (k + p * η + r)) = 0 := by
        simpa [roundCircle, roundForm_eq] using hz
      rcases mul_eq_zero.1 hz' with e | e <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]
    obtain ⟨θ, y, rfl, -⟩ := exists_roundPoint_eq (k := k) hR hδ hzk
    have hz' : roundRadius R δ y ^ 2 - 2 * roundRadius R δ y * (p * η * Real.cos θ) +
        (p * η) ^ 2 - r ^ 2 = 0 := (hval (θ, y)).symm.trans hz
    set u := roundRadius R δ y
    set v := shiftRadius R p q (η, θ) with hv
    have hu : 0 < u := roundRadius_pos hR y
    have h0 := hroot θ
    rw [← hv] at h0
    -- the two roots have negative product
    rcases mul_eq_zero.1 (show (u - v) * (u + v - 2 * (p * η * Real.cos θ)) = 0 by
      linear_combination hz' - h0) with e | e
    · refine ⟨θ, ?_⟩
      show roundPoint k R δ (θ, _) = roundPoint k R δ (θ, y)
      rw [(strictMono_roundRadius hR hδ).injective (a₁ := y) (a₂ := shiftHeight R δ p q (η, θ))
        (by rw [hrad]; show u = v; linarith)]
    · have h3 : u * v = (p * η) ^ 2 - r ^ 2 := by
        linear_combination v * e - h0
      have h2 : (p * η) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [(abs_lt.1 h).1]) (abs_lt.1 h).2
      linarith [mul_pos hu (hpos θ)]

end FarFloer.Signs
