/-
The two points of the double cover over a point, numbered by nearness to a target.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleCover
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The two points over a point, near a target

Over a point of the half-plane the double cover has the two roots of a quadratic, which have no
continuous numbering about the branch value.  Numbered by the distance to a target they are
continuous where the target is one of the roots of the limit: the product of the distances of the
two roots to the target is the value of the quadratic there.

## Main definitions

* `BorderedFloer.Strips.East.nearRoot`: the roots, the first the one nearer to the target.

## Main results

* `BorderedFloer.Strips.East.nearRoot_spec`: they lie over the point and are all such points.
* `BorderedFloer.Strips.East.tendsto_nearRoot`: they are continuous at a target that is a root.
-/

open Set Filter Metric Complex
open scoped Topology

noncomputable section

namespace BorderedFloer.Strips.East

/-- The points of the double cover over `w`, that with the number `true` no farther from `t` than
the other. -/
def nearRoot (p q : ℝ) (t : ℂ) (k : Bool) (w : ℂ) : ℂ :=
  let x := w + ((p - q : ℝ) : ℂ)
  let d := (x ^ 2 + ((4 * p * q : ℝ) : ℂ)) ^ (2⁻¹ : ℂ)
  let near : Bool := decide (‖(x + d) / 2 - t‖ ≤ ‖(x - d) / 2 - t‖)
  if k = near then (x + d) / 2 else (x - d) / 2

variable {p q : ℝ} {t w z : ℂ}

private theorem nearRoot_quadratic (p q : ℝ) (t w : ℂ) :
    nearRoot p q t true w + nearRoot p q t false w = w + ((p - q : ℝ) : ℂ) ∧
      nearRoot p q t true w * nearRoot p q t false w = -((p * q : ℝ) : ℂ) ∧
      ‖nearRoot p q t true w - t‖ ≤ ‖nearRoot p q t false w - t‖ := by
  set x := w + ((p - q : ℝ) : ℂ) with hx
  set d := (x ^ 2 + ((4 * p * q : ℝ) : ℂ)) ^ (2⁻¹ : ℂ) with hd
  have hd2 : d * d = x ^ 2 + ((4 * p * q : ℝ) : ℂ) := by
    rw [← sq, hd]
    simp
  have hprod : (x + d) / 2 * ((x - d) / 2) = -((p * q : ℝ) : ℂ) := by
    push_cast at hd2 ⊢
    linear_combination (-1 / 4 : ℂ) * hd2
  by_cases hn : ‖(x + d) / 2 - t‖ ≤ ‖(x - d) / 2 - t‖
  · simp only [nearRoot, ← hx, ← hd, decide_eq_true hn, if_true, Bool.false_eq_true, if_false]
    exact ⟨by ring, hprod, hn⟩
  · simp only [nearRoot, ← hx, ← hd, decide_eq_false hn, if_true, Bool.true_eq_false, if_false]
    exact ⟨by ring, by rw [mul_comm]; exact hprod, (not_le.1 hn).le⟩

/-- **The two roots** lie over the point, in the closed half-plane over its points, are all points
over it and differ off the branch values. -/
theorem nearRoot_spec (hp : 0 < p) (hq : 0 < q) (hw : 0 ≤ w.im) :
    (∀ k, 0 ≤ (nearRoot p q t k w).im ∧ nearRoot p q t k w ≠ 0 ∧
      doubleCover p q (nearRoot p q t k w) = w) ∧
    (∀ z, z ≠ 0 → doubleCover p q z = w → ∃ k, z = nearRoot p q t k w) ∧
    ((w - ((q - p : ℝ) : ℂ)) ^ 2 ≠ -((4 * p * q : ℝ) : ℂ) →
      nearRoot p q t true w ≠ nearRoot p q t false w) := by
  obtain ⟨hsum, hprod, -⟩ := nearRoot_quadratic p q t w
  have hpq : ((p * q : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_pos hp hq).ne'
  have hne : ∀ k, nearRoot p q t k w ≠ 0 := fun k h => hpq (neg_eq_zero.1 (by
    rw [← hprod]
    cases k <;> simp [h]))
  have hcov : ∀ k, doubleCover p q (nearRoot p q t k w) = w := fun k => by
    have hk : nearRoot p q t k w * (w + ((p - q : ℝ) : ℂ) - nearRoot p q t k w) =
        -((p * q : ℝ) : ℂ) := by
      rw [← hsum]
      cases k
      · rw [add_sub_cancel_right, mul_comm]; exact hprod
      · rw [add_sub_cancel_left]; exact hprod
    have := hne k
    simp only [doubleCover]
    field_simp
    push_cast at hk ⊢
    linear_combination (-1 : ℂ) * hk
  refine ⟨fun k => ⟨?_, hne k, hcov k⟩, fun z hz hzw => ?_, fun h e => h ?_⟩
  · have h := congrArg Complex.im (hcov k)
    rw [doubleCover_im] at h
    have hpos : 0 < 1 + p * q / normSq (nearRoot p q t k w) :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_pos hp hq).le (normSq_nonneg _))
    exact nonneg_of_mul_nonneg_left (h ▸ hw) hpos
  · rcases (doubleCover_eq_iff hz (hne true)).1 (hzw.trans (hcov true).symm) with h | h
    · exact ⟨true, h⟩
    · refine ⟨false, mul_left_cancel₀ (hne true) ?_⟩
      rw [hprod, mul_comm]
      exact h
  · rw [← e] at hsum hprod
    push_cast at hsum hprod ⊢
    linear_combination (-(w - ((q : ℂ) - p)) - 2 * nearRoot p q t true w) * hsum +
      4 * hprod

/-- **The roots are continuous** at a target that is a root of the limit. -/
theorem tendsto_nearRoot {α : Type*} {l : Filter α} {P Q : α → ℝ} {W : α → ℂ}
    (hP : Tendsto P l (𝓝 p)) (hQ : Tendsto Q l (𝓝 q)) (hW : Tendsto W l (𝓝 w))
    (ht : t ^ 2 - (w + ((p - q : ℝ) : ℂ)) * t - ((p * q : ℝ) : ℂ) = 0) (k : Bool) :
    Tendsto (fun a => nearRoot (P a) (Q a) t k (W a)) l
      (𝓝 (if k then t else w + ((p - q : ℝ) : ℂ) - t)) := by
  have hx : Tendsto (fun a => W a + ((P a - Q a : ℝ) : ℂ)) l (𝓝 (w + ((p - q : ℝ) : ℂ))) :=
    hW.add ((continuous_ofReal.tendsto _).comp (hP.sub hQ))
  have hval : Tendsto (fun a => √‖t ^ 2 - (W a + ((P a - Q a : ℝ) : ℂ)) * t -
      ((P a * Q a : ℝ) : ℂ)‖) l (𝓝 0) := by
    have := (((hx.mul_const t).const_sub (t ^ 2)).sub
      ((continuous_ofReal.tendsto _).comp (hP.mul hQ))).norm.sqrt
    rw [ht, norm_zero, Real.sqrt_zero] at this
    exact this
  have htrue : Tendsto (fun a => nearRoot (P a) (Q a) t true (W a)) l (𝓝 t) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun a => norm_nonneg _) (fun a => ?_)
      hval)
    obtain ⟨hsum, hprod, hle⟩ := nearRoot_quadratic (P a) (Q a) t (W a)
    refine Real.le_sqrt_of_sq_le ?_
    have he : t ^ 2 - (W a + ((P a - Q a : ℝ) : ℂ)) * t - ((P a * Q a : ℝ) : ℂ) =
        (nearRoot (P a) (Q a) t true (W a) - t) * (nearRoot (P a) (Q a) t false (W a) - t) := by
      linear_combination t * hsum - hprod
    rw [he, norm_mul, sq]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  cases k
  · refine ((hx.sub htrue).congr fun a => ?_)
    rw [← (nearRoot_quadratic (P a) (Q a) t (W a)).1, add_sub_cancel_left]
  · exact htrue

end BorderedFloer.Strips.East
