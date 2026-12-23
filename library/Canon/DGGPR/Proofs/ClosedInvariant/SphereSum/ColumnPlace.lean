/-
The coordinates of the column across the sphere of a non-separating cut.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.Collar
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.LegFigure

/-!
# The coordinates of a column across a cut

Space is carried into the collar of the first ball of a cut with the lanes on the rays of the legs
and the segment of width three quarters on the directions of the coupon.  The height is changed so
that the lower cube holds the page of the unit circle at height zero and, above it, the heights of
the two coupons, one below the middle of the column and one above.

## Main definitions

* `DGGPR.SphereSum.columnPlace`: the coordinates.
* `DGGPR.SphereSum.IsColumnProfile`: the two changes of variable.

## Main results

* `DGGPR.SphereSum.exists_isColumnProfile`
* `DGGPR.SphereSum.fderiv_columnPlace_up`, `DGGPR.SphereSum.fderiv_columnPlace_apply_two`
-/

noncomputable section

open Set Function Real Canon Canon.CircleSurgery DGGPR.Spanning
open Canon.Skein (Encircled.lane)
open scoped ContDiff

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The column with the change `k` of the height, in the collar of the first ball. -/
def columnPlace (f k : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  boxShell (windowColumn f !₂[z 0, k (z 1), z 2])

/-- The changes of variable of the column across a cut crossed by `n` legs: `f` carries the lanes
to the places of the legs and the width to that of the coupons, `k` the heights of the cube to
those of the column. -/
structure IsColumnProfile (n : ℕ) (f k : ℝ → ℝ) : Prop where
  contDiff_place : ContDiff ℝ ∞ f
  deriv_place : ∀ t, 0 < deriv f t
  contDiff_height : ContDiff ℝ ∞ k
  deriv_height : ∀ t, 0 < deriv k t
  lane : ∀ j, f (Encircled.lane n j) = legPlace n j - 1 / 2
  left : f (-(3 / 8)) = couponMargin n - 1 / 2
  right : f (3 / 8) = 1 / 2 - couponMargin n
  bottom : k (-(3 / 2)) = -(3 / 2)
  page : k 0 = 0
  lowCoupon : k (1 / 5) = 11 / 5 ∧ k (2 / 5) = 27 / 10
  middle : k (1 / 2) = 3
  highCoupon : k (3 / 5) = 33 / 10 ∧ k (4 / 5) = 37 / 10
  cubeTop : k 1 = 4
  top : k (3 / 2) = 9 / 2

/-- The changes of variable exist when there is a leg. -/
theorem exists_isColumnProfile {n : ℕ} (hn0 : 0 < n) : ∃ f k, IsColumnProfile n f k := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set m := couponMargin n with hm
  have hm0 := couponMargin_pos n
  have hm1 : m < 1 / (n + 1 : ℝ) := by
    rw [hm, couponMargin, one_div_lt_one_div (by positivity) hn]
    linarith
  set p : Fin (n + 2) → ℝ := fun i =>
    if (i : ℕ) = 0 then m - 1 / 2 else if (i : ℕ) = n + 1 then 1 / 2 - m
      else (i : ℕ) / (n + 1 : ℝ) - 1 / 2
  set t : Fin (n + 2) → ℝ := fun i => -(3 / 8) + 3 / 4 * ((i : ℕ) / (n + 1 : ℝ)) with htdef
  have ht : StrictMono t := fun a b h => by
    have : (a : ℝ) < b := by exact_mod_cast h
    simp only [htdef]
    gcongr
  have hp : StrictMono p := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    have hi : (i : ℕ) < n + 1 := i.2
    simp only [p, Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, if_false]
    rw [if_neg (show ¬ (i : ℕ) = n + 1 by omega)]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [if_pos h0, h0, if_neg (by omega)]
      push_cast
      rw [sub_lt_sub_iff_right]
      simpa using hm1
    · rw [if_neg (by omega)]
      by_cases h1 : (i : ℕ) + 1 = n + 1
      · rw [if_pos h1]
        have e : ((i : ℕ) : ℝ) = n := by exact_mod_cast (show (i : ℕ) = n by omega)
        rw [e, show (n : ℝ) / (n + 1) = 1 - 1 / (n + 1 : ℝ) by field_simp; ring]
        linarith
      · rw [if_neg h1]
        push_cast
        gcongr
        linarith
  obtain ⟨f, hf, hf', hft⟩ := exists_increasing_through (n + 1) t p ht hp
  obtain ⟨k, hk, hk', hkt⟩ := exists_increasing_through 8
    ![-(3 / 2), 0, 1 / 5, 2 / 5, 1 / 2, 3 / 5, 4 / 5, 1, 3 / 2]
    ![-(3 / 2), 0, 11 / 5, 27 / 10, 3, 33 / 10, 37 / 10, 4, 9 / 2]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [Fin.castSucc] <;> norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [Fin.castSucc] <;> norm_num)
  refine ⟨f, k, hf, hf', hk, hk', fun j => ?_, ?_, ?_, hkt 0, hkt 1, ⟨hkt 2, hkt 3⟩, hkt 4,
    ⟨hkt 5, hkt 6⟩, hkt 7, hkt 8⟩
  · have h := hft j.castSucc.succ
    have hj := j.2
    simp only [p, htdef, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, if_false] at h
    rw [if_neg (by omega)] at h
    simp only [Nat.cast_add, Nat.cast_one] at h
    rw [legPlace, ← h]
    congr 1
    simp [Encircled.lane, Canon.Skein.lanePlace]
    ring
  · have h := hft 0
    simpa [p, htdef] using h
  · have h := hft (Fin.last (n + 1))
    simp only [p, htdef, Fin.val_last, Nat.succ_ne_zero, if_false, if_true] at h
    push_cast at h
    rwa [div_self hn.ne', show (-(3 / 8) + 3 / 4 * 1 : ℝ) = 3 / 8 by norm_num] at h

variable {n : ℕ} {f k : ℝ → ℝ}

/-- The coordinates lie between the radii two and three, at the radius of the height. -/
theorem norm_columnPlace (f k : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖columnPlace f k z‖ = heightRadius (k (z 1)) := by
  rw [columnPlace, norm_boxShell_column]
  simp

/-- In the middle plane the coordinates are those of the page. -/
theorem columnPlace_mid (f k : ℝ → ℝ) (t y : ℝ) :
    columnPlace f k !₂[t, y, 0] =
      (heightRadius (k y) / √(1 + f t ^ 2)) • !₂[f t, -1, 0] := by
  simp [columnPlace, boxShell_windowColumn_mid, heightRadius]

/-- The change of heights is strictly increasing. -/
theorem IsColumnProfile.strictMono_height (h : IsColumnProfile n f k) : StrictMono k :=
  strictMono_of_deriv_pos h.deriv_height

/-- A higher point of the column is nearer to the centre. -/
theorem IsColumnProfile.heightRadius_lt_iff (h : IsColumnProfile n f k) {a b : ℝ} :
    heightRadius (k a) < heightRadius (k b) ↔ b < a :=
  (strictAnti_heightRadius.comp_strictMono h.strictMono_height).lt_iff_gt

private theorem contDiff_heightChange (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ fun z : E3 => (!₂[z 0, k (z 1), z 2] : E3) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact hk.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- The coordinates of the column are smooth. -/
theorem IsColumnProfile.contDiff (h : IsColumnProfile n f k) :
    ContDiff ℝ ∞ (columnPlace f k) :=
  contDiff_boxShell.comp ((contDiff_windowColumn h.contDiff_place).comp
    (contDiff_heightChange h.contDiff_height))

/-- The coordinates of the column are injective. -/
theorem IsColumnProfile.injective (h : IsColumnProfile n f k) : Injective (columnPlace f k) := by
  intro u v e
  have e' := boxShell_windowColumn_injective h.contDiff_place h.deriv_place e
  ext i
  fin_cases i
  · simpa using congrArg (fun q : E3 => q 0) e'
  · exact h.strictMono_height.injective (by simpa using congrArg (fun q : E3 => q 1) e')
  · simpa using congrArg (fun q : E3 => q 2) e'

/-- A point on the ray of a leg is on its lane. -/
theorem IsColumnProfile.eq_lane (h : IsColumnProfile n f k) {z : EuclideanSpace ℝ (Fin 3)}
    {j : Fin n} {s : ℝ} (hs : 0 < s)
    (he : columnPlace f k z = s • !₂[legPlace n j - 1 / 2, -1, 0]) :
    z 0 = Encircled.lane n j ∧ z 2 = 0 := by
  simpa using eq_lane_of_windowColumn h.contDiff_place h.deriv_place h.lane hs he

/-- The radius over a height decreases with the height. -/
private theorem exists_hasDerivAt_radius (h : IsColumnProfile n f k) (y : ℝ) :
    ∃ d, d < 0 ∧ HasDerivAt (fun v => heightRadius (k v)) d y := by
  have ht : HasDerivAt columnTime (-exp (k y)) (k y) := (Real.hasDerivAt_exp _).const_sub _
  have hw : HasDerivAt windowTime (1 / (1 + columnTime (k y) ^ 2) / π) (columnTime (k y)) :=
    ((hasDerivAt_arctan _).div_const π).const_add (1 / 2)
  have hr : HasDerivAt heightRadius
      (2 * (exp (2 * π * windowTime (columnTime (k y))) *
        (2 * π * (1 / (1 + columnTime (k y) ^ 2) / π * -exp (k y))))) (k y) :=
    (((hw.comp (k y) ht).const_mul (2 * π)).exp).const_mul 2
  refine ⟨_, ?_, hr.comp y (h.contDiff_height.differentiable (by simp) y).hasDerivAt⟩
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg (exp_pos _)
    (mul_neg_of_pos_of_neg two_pi_pos (mul_neg_of_pos_of_neg (by positivity)
      (neg_lt_zero.2 (exp_pos _)))))) (h.deriv_height y)

/-- Upwards is inwards along the ray. -/
theorem fderiv_columnPlace_up (h : IsColumnProfile n f k) (t y : ℝ) :
    ∃ d : ℝ, 0 < d ∧ fderiv ℝ (columnPlace f k) !₂[t, y, 0] (EuclideanSpace.single 1 1) =
      -(d • columnPlace f k !₂[t, y, 0]) := by
  obtain ⟨d, hd, hR⟩ := exists_hasDerivAt_radius h y
  have hR0 : 0 < heightRadius (k y) := by linarith [(heightRadius_mem (k y)).1]
  refine ⟨-d / heightRadius (k y), div_pos (neg_pos.2 hd) hR0, ?_⟩
  refine ((h.contDiff.differentiable (by simp) _).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).unique ?_
  show HasDerivAt (fun s : ℝ => columnPlace f k
    ((!₂[t, y, 0] : E3) + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) _ 0
  have hline : ∀ s : ℝ, (!₂[t, y, 0] : E3) + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) =
      !₂[t, y + s, 0] := fun s => by
    ext i
    fin_cases i <;> simp
  simp only [hline, columnPlace_mid]
  have h1 : HasDerivAt (fun s : ℝ => heightRadius (k (y + s))) d 0 :=
    HasDerivAt.comp_const_add y 0 (by simpa using hR)
  refine ((h1.div_const (√(1 + f t ^ 2))).smul_const (!₂[f t, -1, 0] : E3)).congr_deriv ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  field_simp

/-- Off the middle plane is to the same side in space. -/
theorem fderiv_columnPlace_apply_two (h : IsColumnProfile n f k) (t y : ℝ) :
    ∃ K, 0 < K ∧ ∀ u : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (columnPlace f k) !₂[t, y, 0] u 2 = K * u 2 := by
  set c := columnIm f t
  have hc : 0 < c := by
    show 0 < 1 / √(1 + f t ^ 2)
    positivity
  refine ⟨heightRadius (k y) * (2 * c), mul_pos (by linarith [(heightRadius_mem (k y)).1])
    (by linarith), fun u => ?_⟩
  have hval : ∀ z : E3, columnPlace f k z 2 = heightRadius (k (z 1)) *
      ((1 - (columnRe f (z 0) ^ 2 + (2 * z 2 - columnIm f (z 0)) ^ 2)) /
        (1 + (columnRe f (z 0) ^ 2 + (2 * z 2 - columnIm f (z 0)) ^ 2))) := fun z => by
    simp [columnPlace, boxShell, windowColumn, polarVec, sphereVec, windowPoint,
      Complex.normSq_apply, heightRadius, ← pow_two, div_eq_inv_mul]
    ring
  have hd := h.contDiff.differentiable (by simp) !₂[t, y, 0]
  refine ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp _ hd.hasFDerivAt
    ).hasLineDerivAt u)).unique ?_
  have hunit : ∀ v, columnRe f v ^ 2 + columnIm f v ^ 2 = 1 := fun v => by
    simp only [columnRe, columnIm, div_pow]
    rw [sq_sqrt (by positivity)]
    field_simp
    ring
  have hS : ∀ v : E3, columnPlace f k v 2 = heightRadius (k (v 1)) *
      ((4 * v 2 * columnIm f (v 0) - 4 * v 2 ^ 2) /
        (2 - 4 * v 2 * columnIm f (v 0) + 4 * v 2 ^ 2)) := fun v => by
    rw [hval]
    have := hunit (v 0)
    congr 2 <;> first | linear_combination -this | linear_combination this
  have hf := h.contDiff_place.differentiable (by simp) t
  have hcd : DifferentiableAt ℝ (fun s : ℝ => columnIm f (t + s * u 0)) 0 := by
    have : DifferentiableAt ℝ (fun s : ℝ => f (t + s * u 0)) 0 :=
      (h.contDiff_place.differentiable (by simp) _).comp 0 (by fun_prop)
    have h0 : (0 : ℝ) < 1 + f (t + 0 * u 0) ^ 2 := by positivity
    exact (differentiableAt_const (1 : ℝ)).div
      (((differentiableAt_const (1 : ℝ)).add (this.pow 2)).sqrt h0.ne') (Real.sqrt_pos.2 h0).ne'
  have hrd : DifferentiableAt ℝ (fun s : ℝ => heightRadius (k (y + s * u 1))) 0 := by
    obtain ⟨d, -, hr⟩ := exists_hasDerivAt_radius h (y + 0 * u 1)
    exact hr.differentiableAt.comp (f := fun s : ℝ => y + s * u 1) 0 (by fun_prop)
  show HasDerivAt (fun s : ℝ => columnPlace f k ((!₂[t, y, 0] : E3) + s • u) 2) _ 0
  simp only [hS, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val, zero_add]
  have hN : HasDerivAt (fun s : ℝ => 4 * (s * u 2) * columnIm f (t + s * u 0) - 4 * (s * u 2) ^ 2)
      (4 * u 2 * c) 0 := by
    have h1 := (((hasDerivAt_id' (0 : ℝ)).mul_const (u 2)).const_mul 4).mul hcd.hasDerivAt
    have h2 := (((hasDerivAt_id' (0 : ℝ)).mul_const (u 2)).pow 2).const_mul 4
    exact (h1.sub h2).congr_deriv (by simp [c])
  have hD : DifferentiableAt ℝ
      (fun s : ℝ => 2 - 4 * (s * u 2) * columnIm f (t + s * u 0) + 4 * (s * u 2) ^ 2) 0 := by
    fun_prop
  exact (hrd.hasDerivAt.mul (hN.fun_div hD.hasDerivAt (by simp))).congr_deriv (by simp; ring)

end DGGPR.SphereSum

end
