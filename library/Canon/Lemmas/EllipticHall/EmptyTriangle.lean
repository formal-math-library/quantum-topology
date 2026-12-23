/-
The shape of the lattice triangles without interior points which have a side of length one.
-/
import Canon.Lemmas.EllipticHall.Lattice

/-!
# Empty triangles with a primitive side

In coordinates in which the primitive side is `(1, 0)` the third vertex `(a + 1, h)` has `h ∣ a` or
`h ∣ a + 1`: otherwise the first lattice line above the side meets the interior.
-/

namespace EllipticHall

open Matrix

/-- If no integer lies strictly between `(a + 1) / n` and `(a + n) / n`, then `n` divides `a` or
`a + 1`. -/
theorem dvd_or_dvd_succ_of_forall {n a : ℤ} (hn : 0 < n)
    (h : ∀ m : ℤ, ¬(a + 1 < m * n ∧ m * n < a + n)) : n ∣ a ∨ n ∣ a + 1 := by
  have h1 := Int.emod_nonneg a hn.ne'
  have h2 := Int.emod_lt_of_pos a hn
  have h3 := Int.mul_ediv_add_emod a n
  by_contra hc
  push Not at hc
  have h4 : a % n ≠ 0 := fun e => hc.1 (Int.dvd_of_emod_eq_zero e)
  have h5 : a % n ≠ n - 1 := fun e => hc.2 ⟨a / n + 1, by linear_combination -h3 + e⟩
  have h1' : 0 < a % n := lt_of_le_of_ne h1 (Ne.symm h4)
  have h2' : a % n < n - 1 := lt_of_le_of_ne (by linarith) h5
  exact h (a / n + 1) ⟨by linarith [mul_comm (a / n) n, add_mul (a / n) 1 n],
    by linarith [mul_comm (a / n) n, add_mul (a / n) 1 n]⟩

/-- A primitive vector goes to `(1, 0)` under some matrix. -/
theorem exists_moveVec_eq_one_zero {x : ℤ × ℤ} (hx : deg x = 1) :
    ∃ γ : SpecialLinearGroup (Fin 2) ℤ, moveVec γ x = (1, 0) := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hx
  refine ⟨⟨!![u, v; -x.2, x.1], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩, ?_⟩
  ext
  · simpa [moveVec] using huv
  · simp [moveVec]
    ring

/-- In an empty triangle with a primitive side one of the other sides is primitive too and the
last one has the length `|det|`. -/
theorem IsEmptyTriangle.deg_cases {x y : ℤ × ℤ} (hx : deg x = 1) (h : IsEmptyTriangle x y) :
    (deg y = 1 ∧ deg (x + y) = (det x y).natAbs) ∨
      (deg (x + y) = 1 ∧ deg y = (det x y).natAbs) := by
  obtain ⟨γ, hγ⟩ := exists_moveVec_eq_one_zero hx
  have hd : det (1, 0) (EllipticHall.moveVec γ y) = det x y := by rw [← hγ, det_moveVec]
  have hs : deg ((1, 0) + EllipticHall.moveVec γ y) = deg (x + y) := by
    rw [← hγ, ← moveVec_add, deg_moveVec]
  have h' := h.moveVec γ
  rw [hγ] at h'
  rw [← hd, ← hs, ← deg_moveVec γ y]
  revert h'
  generalize EllipticHall.moveVec γ y = y'
  obtain ⟨a, b⟩ := y'
  rintro ⟨hne, hin⟩
  simp only [det, deg, Prod.mk_add_mk, one_mul, zero_mul, sub_zero, zero_add] at hne hin ⊢
  -- the first line of lattice points above the side has no interior point
  have key : ∀ m : ℤ, ¬(a + 1 < m * |b| ∧ m * |b| < a + |b|) := by
    rintro m ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hb | hb
    · rw [abs_of_neg hb] at h1 h2
      exact hin (m, -1) ⟨mul_pos_of_neg_of_neg (by linarith) hb, by linarith,
        mul_lt_mul_of_neg_right (by linarith) hb⟩
    · rw [abs_of_pos hb] at h1 h2
      exact hin (m, 1) ⟨mul_pos (by linarith) hb, by linarith,
        mul_lt_mul_of_pos_right (by linarith) hb⟩
  have hcop : Int.gcd a (a + 1) = 1 := Int.isCoprime_iff_gcd_eq_one.1 ⟨-1, 1, by ring⟩
  rcases dvd_or_dvd_succ_of_forall (abs_pos.2 hne) key with hd | hd <;> rw [abs_dvd] at hd
  · right
    refine ⟨?_, Nat.gcd_eq_right (Int.natAbs_dvd_natAbs.2 hd)⟩
    rw [add_comm 1 a]
    exact Int.isCoprime_iff_gcd_eq_one.1
      (((Int.isCoprime_iff_gcd_eq_one.2 hcop).symm).of_isCoprime_of_dvd_right hd)
  · left
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1
      ((Int.isCoprime_iff_gcd_eq_one.2 hcop).of_isCoprime_of_dvd_right hd), ?_⟩
    rw [add_comm 1 a]
    exact Nat.gcd_eq_right (Int.natAbs_dvd_natAbs.2 hd)

end EllipticHall
