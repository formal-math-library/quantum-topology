/-
The distortion of linear maps of the plane.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign

/-!
# The distortion of linear maps of the plane

## Main definitions

* `BareCurves.IsConformalUpTo`: the linear map is conformal up to `r`.

## Main results

* `BareCurves.IsConformalUpTo.comp`, `BareCurves.IsConformalUpTo.symm`: composites and inverses.
* `BareCurves.norm_apply_sub_apply_le`: near complex structures are near for a linear map that is
  complex linear for one of them.
-/

open Set SkeinCount

noncomputable section

namespace BareCurves

/-- The derivative `D` of a map of surfaces is **conformal up to `r`**: it commutes with the quarter
turn up to `r` times its own length. -/
def IsConformalUpTo (r : ℝ) (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ b, ‖D (turn b) - turn (D b)‖ ≤ r * ‖D b‖

variable {r s : ℝ}

private theorem exists_smul_add_smul_turn {x y : EuclideanSpace ℝ (Fin 2)} (hs : 0 ≤ s)
    (h : ‖x‖ ≤ s * ‖y‖) : ∃ α β : ℝ, |α| ≤ s ∧ |β| ≤ s ∧ x = α • y + β • turn y := by
  obtain rfl | hy := eq_or_ne y 0
  · exact ⟨0, 0, by simpa, by simpa, by simpa using h⟩
  have hy0 := norm_pos_iff.2 hy
  have hn (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hy1 := hn y
  have hx1 := hn x
  have hy2 : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by rw [← hy1]; positivity
  have key (a : ℝ) (ha : a ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2) : |a / ‖y‖ ^ 2| ≤ s := by
    rw [abs_div, abs_of_pos (a := ‖y‖ ^ 2) (by positivity), div_le_iff₀ (by positivity)]
    calc |a| ≤ ‖x‖ * ‖y‖ := abs_le_of_sq_le_sq (by rwa [mul_pow]) (by positivity)
      _ ≤ s * ‖y‖ * ‖y‖ := by gcongr
      _ = s * ‖y‖ ^ 2 := by ring
  refine ⟨(x 0 * y 0 + x 1 * y 1) / ‖y‖ ^ 2, (x 0 * y 1 - x 1 * y 0) / ‖y‖ ^ 2, key _ ?_,
    key _ ?_, ?_⟩
  · rw [hx1, hy1]
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0)]
  · rw [hx1, hy1]
    nlinarith [sq_nonneg (x 0 * y 0 + x 1 * y 1)]
  · rw [hy1]
    ext k
    fin_cases k <;> simp [turn] <;> field_simp <;> ring

/-- A nearly conformal map nearly keeps ratios of lengths. -/
theorem IsConformalUpTo.norm_apply_le {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hD : IsConformalUpTo r D) (hr : r ≤ 1) {x y : EuclideanSpace ℝ (Fin 2)} (hs : 0 ≤ s)
    (h : ‖x‖ ≤ s * ‖y‖) : ‖D x‖ ≤ 3 * s * ‖D y‖ := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := exists_smul_add_smul_turn hs h
  have h1 : ‖D (turn y)‖ ≤ 2 * ‖D y‖ := by
    have h2 := norm_le_norm_add_norm_sub' (D (turn y)) (turn (D y))
    have h3 : ‖turn (D y)‖ = ‖D y‖ := by
      simp [turn, EuclideanSpace.norm_eq, add_comm]
    nlinarith [hD y, norm_nonneg (D y)]
  rw [map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |α| * ‖D y‖ + |β| * ‖D (turn y)‖ ≤ s * ‖D y‖ + s * (2 * ‖D y‖) := by gcongr
    _ = _ := by ring

/-- The composite of nearly conformal maps. -/
theorem IsConformalUpTo.comp {D D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hD : IsConformalUpTo r D) (hr : r ≤ 1) (hD' : IsConformalUpTo s D') (hs : 0 ≤ s) :
    IsConformalUpTo (r + 3 * s) (D.comp D') := fun b => by
  have h1 := hD.norm_apply_le hr hs (hD' b)
  have h2 := hD (D' b)
  rw [map_sub] at h1
  calc ‖D (D' (turn b)) - turn (D (D' b))‖
      ≤ ‖D (D' (turn b)) - D (turn (D' b))‖ + ‖D (turn (D' b)) - turn (D (D' b))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
        rw [ContinuousLinearMap.comp_apply]
        linarith

/-- The inverse of a nearly conformal map. -/
theorem IsConformalUpTo.symm {D D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hD : IsConformalUpTo r D) (hr : r ∈ Icc (0 : ℝ) 1) (h : ∀ b, D (D' b) = b)
    (h' : ∀ b, D' (D b) = b) :
    IsConformalUpTo (3 * r) D' := fun c => by
  set b := D' c
  set x := D' (turn c) - turn b with hxb
  have h1 : ‖D x‖ ≤ r * ‖D b‖ := by
    rw [hxb, map_sub, h, ← h c, norm_sub_rev]
    exact hD b
  obtain hx | hx := eq_or_ne x 0
  · rw [hx, norm_zero]
    have := hr.1
    positivity
  have hx0 := norm_pos_iff.2 hx
  have h2 := hD.norm_apply_le hr.2 (x := b) (y := x) (s := ‖b‖ / ‖x‖) (by positivity)
    (by rw [div_mul_cancel₀ _ hx0.ne'])
  have h3 : 0 < ‖D x‖ := norm_pos_iff.2 fun h0 => hx (by rw [← h' x, h0, map_zero])
  have h4 : ‖D x‖ * ‖x‖ ≤ ‖D x‖ * (3 * r * ‖b‖) := by
    calc ‖D x‖ * ‖x‖ ≤ r * (3 * (‖b‖ / ‖x‖) * ‖D x‖) * ‖x‖ := by
          have := hr.1
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left h4 h3

/-- The condition number of a linear map of the plane that is complex linear for the structure `J`
of its domain. -/
private theorem norm_apply_mul_norm_le
    {B J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hB : Function.Injective B)
    (hJ : ∀ b, B (J b) = turn (B b)) {M : ℝ} (hM : ∀ b, ‖J b‖ ≤ M * ‖b‖)
    (x b : EuclideanSpace ℝ (Fin 2)) :
    ‖B x‖ * ‖b‖ ≤ (1 + M) * ‖x‖ * ‖B b‖ := by
  obtain rfl | hb := eq_or_ne b 0
  · simp
  have hb0 : 0 < ‖B b‖ := norm_pos_iff.2 fun h => hb (hB (by rw [h, map_zero]))
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM b)
    exact nonneg_of_mul_nonneg_left this (norm_pos_iff.2 hb)
  obtain ⟨α, β, hα, hβ, hx⟩ := exists_smul_add_smul_turn (x := B x) (y := B b) (s := ‖B x‖ / ‖B b‖)
    (by positivity) (by rw [div_mul_cancel₀ _ hb0.ne'])
  have htt (y : EuclideanSpace ℝ (Fin 2)) : turn (turn y) = -y := by
    ext k
    fin_cases k <;> simp [turn]
  have h1 : α • x - β • J x = (α ^ 2 + β ^ 2) • b := hB (by
    rw [map_sub, map_smul, map_smul, map_smul, hJ, hx, map_add, map_smul, map_smul, htt]
    module)
  have h2 : ‖B x‖ ^ 2 = (α ^ 2 + β ^ 2) * ‖B b‖ ^ 2 := by
    rw [hx, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [turn]
    ring
  have h3 : (α ^ 2 + β ^ 2) * ‖b‖ ≤ ‖B x‖ / ‖B b‖ * (1 + M) * ‖x‖ := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ α ^ 2 + β ^ 2), ← Real.norm_eq_abs, ← norm_smul, ← h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |α| * ‖x‖ + |β| * ‖J x‖
        ≤ ‖B x‖ / ‖B b‖ * ‖x‖ + ‖B x‖ / ‖B b‖ * (M * ‖x‖) := by
          gcongr
          exact hM x
      _ = _ := by ring
  obtain hx0 | hx0 := (norm_nonneg (B x)).eq_or_lt
  · rw [← hx0, zero_mul]
    positivity
  refine le_of_mul_le_mul_left (a := ‖B x‖) ?_ hx0
  calc ‖B x‖ * (‖B x‖ * ‖b‖) = (α ^ 2 + β ^ 2) * ‖b‖ * ‖B b‖ ^ 2 := by
        rw [← mul_assoc, ← sq, h2]
        ring
    _ ≤ ‖B x‖ / ‖B b‖ * (1 + M) * ‖x‖ * ‖B b‖ ^ 2 := by gcongr
    _ = _ := by
        field_simp

/-- Two complex structures `J` and `J'` that are near in the coordinates `T` are near for a linear
map of the plane that is complex linear for `J`. -/
theorem norm_apply_sub_apply_le
    {B J J' T T' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hB : Function.Injective B) (hJ : ∀ b, B (J b) = turn (B b)) (hT : ∀ x, T (T' x) = x)
    (hT' : ∀ x, T' (T x) = x) {M c : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖T (J (T' x))‖ ≤ M * ‖x‖)
    (hc : ∀ x, ‖T (J' (T' x)) - T (J (T' x))‖ ≤ c * ‖x‖) (b : EuclideanSpace ℝ (Fin 2)) :
    ‖B (J' b) - B (J b)‖ ≤ (1 + M) * c * ‖B b‖ := by
  have h1 := norm_apply_mul_norm_le (B := B.comp T') (J := T.comp (J.comp T')) (M := M)
    (fun x y h => by
      have h' : T' x = T' y := hB h
      rw [← hT x, h', hT]) (fun b => by
      simp only [ContinuousLinearMap.comp_apply, hT', hJ]) hM (T (J' b) - T (J b)) (T b)
  simp only [ContinuousLinearMap.comp_apply, map_sub, hT'] at h1
  have h2 := hc (T b)
  rw [hT'] at h2
  obtain hx0 | hx0 := (norm_nonneg (T b)).eq_or_lt
  · have hb : b = 0 := by rw [← hT' b, norm_eq_zero.1 hx0.symm, map_zero]
    simp [hb]
  refine le_of_mul_le_mul_right (h1.trans ?_) hx0
  calc _ ≤ (1 + M) * (c * ‖T b‖) * ‖B b‖ := by gcongr
    _ = _ := by ring

end BareCurves
