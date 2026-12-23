/-
The bracket of any two generators of the specialised elliptic Hall algebra.
-/
import Canon.EllipticHall.Basic
import Canon.Lemmas.EllipticHall.BracketBases

/-!
# The bracket of the specialised elliptic Hall algebra

Put `w_x = (s^(-d) - s^d) u_x`, `d` the degree of `x`, and `w_0 = 0`.  The defining relations give
`[w_x, w_y] = (s^D - s^(-D)) w_(x+y)`, `D = det x y`, in an empty triangle with a primitive side;
`EllipticHall.satisfiesBracket_of_not_empty` gives it for all pairs, by induction on `|D|`.

## Main results

* `EllipticHall.DiagonalAlgebra.w_mul_w_sub`: the bracket of all pairs.
-/

noncomputable section

namespace EllipticHall

variable {K : Type*} [Field K]

namespace DiagonalAlgebra

variable (s : Kˣ)

/-- The rescaled generator `(s ^ (-d x) - s ^ d x) u_x`, zero at the origin. -/
def wVec (x : ℤ × ℤ) : DiagonalAlgebra s :=
  if h : x = 0 then 0 else qDiff s (-(deg x : ℤ)) • u s ⟨x, h⟩

/-- Generators on one line commute. -/
theorem u_mul_u_comm (x y : Index) (h : det (x : ℤ × ℤ) y = 0) :
    u s x * u s y = u s y * u s x := by
  have := RingQuot.mkAlgHom_rel K (IsHallRelation.collinear (T := diagonalTerm s) x y h)
  simp only [map_mul] at this
  exact this

/-- The commutator of an empty triangle. -/
theorem u_triangle (x y z : Index) (hx : deg (x : ℤ × ℤ) = 1) (h : IsEmptyTriangle x y)
    (hz : (z : ℤ × ℤ) = x + y) :
    u s y * u s x - u s x * u s y =
      ((Int.sign (det x y) : K) * QuantumGroup.qInt s (deg (z : ℤ × ℤ) : ℤ) ^ 2) • u s z := by
  have := RingQuot.mkAlgHom_rel K (IsHallRelation.triangle (T := diagonalTerm s) x y z hx h hz)
  simp only [map_sub, map_mul, map_smul, diagonalTerm, smul_smul] at this
  exact this

/-- The two scalars of the bracket in an empty triangle agree. -/
theorem triangle_coeff {x y : ℤ × ℤ} (hx : deg x = 1) (h : IsEmptyTriangle x y) :
    qDiff s (det x y) * qDiff s (-(deg (x + y) : ℤ)) =
      -(qDiff s (-(deg x : ℤ)) * qDiff s (-(deg y : ℤ)) *
        ((Int.sign (det x y) : K) * QuantumGroup.qInt s (deg (x + y) : ℤ) ^ 2)) := by
  simp only [hx, Nat.cast_one, qDiff_neg]
  obtain ⟨hd, he⟩ | ⟨hd, he⟩ := h.deg_cases hx
  all_goals
    have hq := qDiff_one_mul_qInt s (deg (x + y))
    obtain hp | hn := lt_or_gt_of_ne h.1
  · rw [Int.sign_eq_neg_one_of_neg hp, hd, Nat.cast_one,
      show det x y = -(deg (x + y) : ℤ) by omega, qDiff_neg]
    push_cast
    linear_combination
      -(qDiff s 1 * QuantumGroup.qInt (R := K) s (deg (x + y)) + qDiff s (deg (x + y))) * hq
  · rw [Int.sign_eq_one_of_pos hn, hd, Nat.cast_one,
      show det x y = (deg (x + y) : ℤ) by omega]
    push_cast
    linear_combination
      (qDiff s 1 * QuantumGroup.qInt (R := K) s (deg (x + y)) + qDiff s (deg (x + y))) * hq
  · rw [Int.sign_eq_neg_one_of_neg hp, hd, Nat.cast_one,
      show det x y = -(deg y : ℤ) by omega, qDiff_neg]
    simp [QuantumGroup.qInt]
    ring
  · rw [Int.sign_eq_one_of_pos hn, hd, Nat.cast_one, show det x y = (deg y : ℤ) by omega]
    simp [QuantumGroup.qInt]
    ring

/-- Rescaled generators on one line commute. -/
theorem w_comm (x y : ℤ × ℤ) (h : det x y = 0) : wVec s x * wVec s y = wVec s y * wVec s x := by
  unfold wVec
  split_ifs with hx hy hy <;> simp
  rw [u_mul_u_comm s ⟨x, hx⟩ ⟨y, hy⟩ h, smul_comm]

/-- The bracket holds for a pair. -/
abbrev HasBracket (x y : ℤ × ℤ) : Prop :=
  SatisfiesBracket s (wVec s) x y

/-- The bracket is antisymmetric. -/
theorem HasBracket.symm {x y : ℤ × ℤ} (h : HasBracket s x y) : HasBracket s y x :=
  SatisfiesBracket.symm h

/-- The bracket holds on a line. -/
theorem hasBracket_of_det_eq_zero {x y : ℤ × ℤ} (h : det x y = 0) : HasBracket s x y := by
  simp [HasBracket, SatisfiesBracket, h, qDiff_zero, w_comm s x y h]

/-- The bracket holds in an empty triangle with a primitive side. -/
theorem hasBracket_of_emptyTriangle {x y : ℤ × ℤ} (hx : deg x = 1) (h : IsEmptyTriangle x y) :
    HasBracket s x y := by
  have hxy : x + y ≠ 0 := fun hh => h.1 (by
    have : y = -x := eq_neg_of_add_eq_zero_right hh
    subst this; simp [det]; ring)
  have hx0 : x ≠ 0 := fun hh => by simp [hh, deg] at hx
  have hy0 : y ≠ 0 := fun hh => h.1 (by simp [hh, det])
  have hu := u_triangle s ⟨x, hx0⟩ ⟨y, hy0⟩ ⟨x + y, hxy⟩ hx h rfl
  unfold HasBracket SatisfiesBracket wVec
  rw [dif_neg hx0, dif_neg hy0, dif_neg hxy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, smul_smul,
    mul_comm (qDiff s (-(deg y : ℤ))), ← smul_sub,
    ← neg_sub (u s ⟨y, hy0⟩ * u s ⟨x, hx0⟩), hu, smul_neg, ← neg_smul, smul_smul]
  congr 1
  rw [triangle_coeff s hx h]
  ring

/-- The bracket with a primitive vector reduces to smaller determinants. -/
theorem hasBracket_of_deg_eq_one (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) {x y : ℤ × ℤ}
    (hx : deg x = 1) (ih : ∀ a b, (det a b).natAbs < (det x y).natAbs → HasBracket s a b) :
    HasBracket s x y := by
  by_cases hD : det x y = 0
  · exact hasBracket_of_det_eq_zero s hD
  by_cases he : IsEmptyTriangle x y
  · exact hasBracket_of_emptyTriangle s hx he
  · exact satisfiesBracket_of_not_empty (fun _ hn => (qDiff_ne_zero s hs hn).isUnit) hD ih he

/-- The bracket of a doubled triangle reduces to smaller determinants. -/
theorem hasBracket_two (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) {p q : ℤ × ℤ}
    (hk : det p q = 1 ∨ det p q = -1)
    (ih : ∀ a b, (det a b).natAbs < 4 → HasBracket s a b) :
    HasBracket s ((2 : ℤ) • p) ((2 : ℤ) • q) := by
  have e : (2 : ℤ) • p = (p + q) + (p - q) := by module
  rw [e]
  have d1 : det (p + q) (p - q) = -2 * det p q := by simp [det]; ring
  have d2 : det (p - q) ((2 : ℤ) • q) = 2 * det p q := by simp [det]; ring
  have d3 : det (p + q) ((2 : ℤ) • q) = 2 * det p q := by simp [det]; ring
  have d4 : det (p + q) (p - q + (2 : ℤ) • q) = 0 := by simp [det]; ring
  have d5 : det (p - q) (p + q + (2 : ℤ) • q) = 4 * det p q := by simp [det]; ring
  have d6 : det (p - q) q = det p q := by simp [det]; ring
  refine satisfiesBracket_of_split (qDiff_ne_zero s hs (by omega)).isUnit (ih _ _ (by omega))
    (ih _ _ (by omega)) (ih _ _ (by omega)) (hasBracket_of_det_eq_zero s d4)
    (hasBracket_of_deg_eq_one s hs (deg_eq_one_of_det (b := q) (by omega))
      fun a b hab => ih a b (by omega))

/-- The bracket of any two rescaled generators. -/
theorem w_mul_w_sub (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (x y : ℤ × ℤ) :
    HasBracket s x y := by
  induction hn : (det x y).natAbs using Nat.strong_induction_on generalizing x y with
  | _ n ihn =>
    have ih : ∀ a b, (det a b).natAbs < (det x y).natAbs → HasBracket s a b :=
      fun a b hab => ihn _ (hn ▸ hab) a b rfl
    by_cases hD : det x y = 0
    · exact hasBracket_of_det_eq_zero s hD
    by_cases he : IsEmptyTriangle x y
    swap
    · exact satisfiesBracket_of_not_empty (fun _ hn => (qDiff_ne_zero s hs hn).isUnit) hD ih he
    by_cases h1 : deg x = 1
    · exact hasBracket_of_deg_eq_one s hs h1 ih
    by_cases h2 : deg y = 1
    · refine (hasBracket_of_deg_eq_one s hs h2 fun a b hab => ih a b ?_).symm
      rwa [show det y x = -det x y by simp [det]; ring, Int.natAbs_neg] at hab
    have hx : x ≠ 0 := fun hh => hD (by simp [hh, det])
    have hy : y ≠ 0 := fun hh => hD (by simp [hh, det])
    have := deg_pos hx
    have := deg_pos hy
    have hE := he
    rw [← deg_zsmul_primitivePart x, ← deg_zsmul_primitivePart y] at hE
    obtain ⟨hd, hg, hk⟩ :=
      eq_two_of_emptyTriangle (by omega) (by omega) (deg_primitivePart hx) hE
    rw [← deg_zsmul_primitivePart x, ← deg_zsmul_primitivePart y, hd, hg] at ih ⊢
    refine hasBracket_two s hs hk fun a b hab => ih a b ?_
    rw [det_smul_left, det_smul_right]
    omega

end DiagonalAlgebra

end EllipticHall
