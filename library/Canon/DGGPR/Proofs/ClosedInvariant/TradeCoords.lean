/-
Coordinates of the column about the coupon of a trade.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.DGGPR.Proofs.Local.ColumnPair
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# Coordinates of a column

Space is mapped onto the interior of the column, one coordinate at a time, so that two parallel
strands are vertical lines in the middle plane and the square of a coupon with two legs at each
base is a flat coupon with its legs at equidistant places.

## Main definitions

* `DGGPR.Spanning.columnCoords`: the map.
* `DGGPR.Spanning.strandPlace`: the places of the strands on the middle line.

## Main results

* `DGGPR.Spanning.exists_fderiv_columnCoords`: the differential is diagonal and positive.
* `DGGPR.Spanning.columnCoords_mem_columnSlab`, `DGGPR.Spanning.columnCoords_injective`
* `DGGPR.Spanning.eq_of_columnCoords_eq`: the points over the two strands.
-/

open scoped ContDiff
open RibbonGraphB Set

noncomputable section

namespace DGGPR.Spanning

/-- The increasing bijection of the line onto the interval between `-1` and `1`. -/
def squash (u : ℝ) : ℝ := u / Real.sqrt (1 + u ^ 2)

/-- The coordinates of the column: the first coordinate of space runs along the second of the
column, the second along the height and the third along the first. -/
def columnCoords (z : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (1 / 2 + 1 / 2 * squash (z 2), 1 / 2 + Real.sqrt (1 / 10) * squash (2 * z 0),
    1 / 2 + 3 / 2 * squash (z 1))

/-- The place of the right strand, minus that of the left one. -/
def strandPlace : ℝ := Real.sqrt (5 / 3) / 2

theorem abs_squash_lt (u : ℝ) : |squash u| < 1 := by
  have h : |u| < Real.sqrt (1 + u ^ 2) :=
    (Real.sqrt_sq_eq_abs u).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith))
  rw [squash, abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity)),
    div_lt_one (Real.sqrt_pos.2 (by positivity))]
  exact h

theorem squash_neg (u : ℝ) : squash (-u) = -squash u := by simp [squash, neg_div]

theorem strictMono_squash : StrictMono squash := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a < b → squash a < squash b := fun {a b} ha hab => by
    rw [squash, squash, div_lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_pos.2 (by positivity))]
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + a ^ 2 by positivity)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + b ^ 2 by positivity)
    nlinarith [mul_nonneg ha (Real.sqrt_nonneg (1 + b ^ 2)),
      mul_pos (ha.trans_lt hab) (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + a ^ 2 by positivity)),
      mul_lt_mul'' hab hab ha ha]
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact key ha hab
  rcases le_or_gt b 0 with hb | hb
  · have := key (neg_nonneg.2 hb) (neg_lt_neg hab)
    rw [squash_neg, squash_neg] at this
    linarith
  · exact (div_neg_of_neg_of_pos ha (Real.sqrt_pos.2 (by positivity))).trans
      (div_pos hb (Real.sqrt_pos.2 (by positivity)))

theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ => by positivity)
    fun _ => (Real.sqrt_pos.2 (by positivity)).ne'

theorem deriv_squash_pos (u : ℝ) : 0 < deriv squash u := by
  have hs : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hq : (0 : ℝ) < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.2 hs
  have h : HasDerivAt squash ((1 * Real.sqrt (1 + u ^ 2) -
      u * ((↑(2 : ℕ) * u ^ (2 - 1) * 1) / (2 * Real.sqrt (1 + u ^ 2)))) /
        Real.sqrt (1 + u ^ 2) ^ 2) u :=
    (hasDerivAt_id u).div ((((hasDerivAt_id u).pow 2).const_add 1).sqrt hs.ne') hq.ne'
  rw [h.deriv]
  refine div_pos ?_ (pow_pos hq 2)
  have h2 := Real.sq_sqrt hs.le
  field_simp
  push_cast
  nlinarith

/-- The map is smooth. -/
theorem contDiff_columnCoords : ContDiff ℝ ∞ columnCoords := by
  have hp : ∀ i, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.add (contDiff_const.mul (contDiff_squash.comp (hp 2))))).prodMk
    ((contDiff_const.add (contDiff_const.mul
      (contDiff_squash.comp (contDiff_const.mul (hp 0))))).prodMk
        (contDiff_const.add (contDiff_const.mul (contDiff_squash.comp (hp 1)))))

/-- The differential sends the first axis along the second, the second along the third and the
third along the first, forwards. -/
theorem exists_fderiv_columnCoords (z : EuclideanSpace ℝ (Fin 3)) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c > (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ columnCoords z v = (a * v 2, b * v 0, c * v 1) := by
  set P := fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  have hs : ∀ t, HasDerivAt squash (deriv squash t) t := fun t =>
    ((contDiff_squash.differentiable (by simp)) t).hasDerivAt
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => 1 / 2 + 1 / 2 * squash (w 2))
      (((1 : ℝ) / 2) • deriv squash (z 2) • P 2) z :=
    (((hs (z 2)).comp_hasFDerivAt z (P 2).hasFDerivAt).const_mul (1 / 2)).const_add (1 / 2)
  have h0 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 3) => 1 / 2 + Real.sqrt (1 / 10) * squash (2 * w 0))
      (Real.sqrt (1 / 10) • deriv squash (2 * z 0) • (2 : ℝ) • P 0) z :=
    (((hs (2 * z 0)).comp_hasFDerivAt z (((P 0).hasFDerivAt).const_mul 2)).const_mul _).const_add _
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => 1 / 2 + 3 / 2 * squash (w 1))
      (((3 : ℝ) / 2) • deriv squash (z 1) • P 1) z :=
    (((hs (z 1)).comp_hasFDerivAt z (P 1).hasFDerivAt).const_mul (3 / 2)).const_add (1 / 2)
  have h : HasFDerivAt columnCoords _ z := h2.prodMk (h0.prodMk h1)
  refine ⟨1 / 2 * deriv squash (z 2), by linarith [deriv_squash_pos (z 2)],
    Real.sqrt (1 / 10) * deriv squash (2 * z 0) * 2, mul_pos (mul_pos
      (Real.sqrt_pos.2 (by norm_num)) (deriv_squash_pos _)) two_pos,
    3 / 2 * deriv squash (z 1), by linarith [deriv_squash_pos (z 1)], fun v => ?_⟩
  rw [h.fderiv]
  simp [P, mul_assoc]

/-- The image lies in the slab of the column. -/
theorem columnCoords_mem_columnSlab (z : EuclideanSpace ℝ (Fin 3)) :
    columnCoords z ∈ columnSlab := by
  have h2 := abs_lt.1 (abs_squash_lt (z 2))
  have h1 := abs_lt.1 (abs_squash_lt (z 1))
  have h0 := abs_lt.1 (abs_squash_lt (2 * z 0))
  have hs : Real.sqrt (1 / 10) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp := Real.sqrt_nonneg (1 / 10)
  simp only [columnCoords, columnSlab, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioo]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The map is injective. -/
theorem columnCoords_injective : Function.Injective columnCoords := fun z w h => by
  simp only [columnCoords, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨h2, h0, h1⟩ := h
  have e := strictMono_squash.injective
  ext i
  fin_cases i
  · have := e (mul_left_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne' h0)
    simpa using this
  · exact e (mul_left_cancel₀ (by norm_num) h1)
  · exact e (mul_left_cancel₀ (by norm_num) h2)

/-- The right strand of the column is over the place of the right strand. -/
theorem sqrt_mul_squash_strandPlace : Real.sqrt (1 / 10) * squash (2 * strandPlace) = 1 / 4 := by
  have h53 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 3 by norm_num)
  rw [strandPlace, mul_div_cancel₀ _ two_ne_zero, squash, h53, ← mul_div_assoc,
    ← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by norm_num),
    show ((1 : ℝ) / 10 * (5 / 3)) / (1 + 5 / 3) = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **The points over the two strands** are those at their places in the middle plane. -/
theorem eq_of_columnCoords_eq {z : EuclideanSpace ℝ (Fin 3)} {y t : ℝ}
    (h : columnCoords z = (1 / 2, y, t)) :
    (y = 1 / 4 → z = !₂[-strandPlace, z 1, 0]) ∧ (y = 3 / 4 → z = !₂[strandPlace, z 1, 0]) := by
  simp only [columnCoords, Prod.mk.injEq, add_eq_left, mul_eq_zero] at h
  obtain ⟨h2, h0, -⟩ := h
  have h2' : z 2 = 0 := strictMono_squash.injective
    ((h2.resolve_left (by norm_num)).trans (show (0 : ℝ) = squash 0 by simp [squash]))
  have key : ∀ s : ℝ, Real.sqrt (1 / 10) * squash (2 * z 0) = Real.sqrt (1 / 10) * squash (2 * s) →
      z = !₂[s, z 1, 0] := fun s e => by
    have := strictMono_squash.injective
      (mul_left_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne' e)
    ext i
    fin_cases i
    · simpa using this
    · simp
    · simpa using h2'
  refine ⟨fun hy => key _ ?_, fun hy => key _ ?_⟩
  · rw [mul_neg, squash_neg, mul_neg, sqrt_mul_squash_strandPlace]
    linarith
  · rw [sqrt_mul_squash_strandPlace]
    linarith

/-- The lines at the places of the strands go to the two strands. -/
theorem columnCoords_strand (u : ℝ) :
    columnCoords !₂[-strandPlace, u, 0] = (1 / 2, 1 / 4, 1 / 2 + 3 / 2 * squash u) ∧
      columnCoords !₂[strandPlace, u, 0] = (1 / 2, 3 / 4, 1 / 2 + 3 / 2 * squash u) := by
  have h := sqrt_mul_squash_strandPlace
  have h' : Real.sqrt (1 / 10) * squash (2 * -strandPlace) = -(1 / 4) := by
    rw [mul_neg, squash_neg, mul_neg, h]
  have h0 : squash 0 = 0 := by simp [squash]
  constructor <;> simp only [columnCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h, h', h0] <;> norm_num

end DGGPR.Spanning

end
