/-
Gauss sums of one by one matrices at the primitive roots of unity of the abelian invariants.
-/
import Canon.Lemmas.AbelianInvariant.GaussSum
import Canon.QuantumInvariant.MOO

/-!
# The admissible roots of unity of the abelian invariants

A root of unity `q` normalises the Gauss sums modulo `N` if `q ^ (2 N) = q ^ (N N) = 1`, so that
the summands are periodic, and the Gauss sums of `(1)` and `(-1)` are not zero.  This holds for
the primitive roots of unity of order `N`, `N ≢ 2` modulo `4`, and for those of order `2 N`, `N`
even.

## Main results

* `MurakamiOhtsukiOkada.gaussSum_eq_sum_of_representatives`: any integers may represent the
  entries modulo `N`.
* `MurakamiOhtsukiOkada.gaussSum_one_eq`, `MurakamiOhtsukiOkada.gaussSum_neg_one_eq`.
* `MurakamiOhtsukiOkada.pow_eq_one_of_admissible`,
  `MurakamiOhtsukiOkada.gaussSum_ne_zero_of_admissible`: the facts above.
* `MurakamiOhtsukiOkada.gaussSum_one_mul_neg_one_of_isPrimitiveRoot`: the two Gauss sums multiply
  to `N` if the order of `q` is `N`, with `N` odd, or `2 N`, with `N` even.
-/

namespace MurakamiOhtsukiOkada

variable {N : ℕ} {q : ℂ}

open Matrix in
/-- **The Gauss sum does not depend on the representatives.**  If `q ^ N = 1`, or if `N` is even and
`q ^ (2 * N) = 1`, then the Gauss sum of a symmetric matrix is the sum over any integer vectors that
represent the vectors modulo `N`. -/
theorem gaussSum_eq_sum_of_representatives [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hq : q ^ N = 1 ∨ Even N ∧ q ^ (2 * N) = 1) {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (v : (ι → ZMod N) → ι → ℤ) (hv : ∀ x i, (v x i : ZMod N) = x i) :
    gaussSum N q A = ∑ x, q ^ (v x ⬝ᵥ A *ᵥ v x) := by
  have h : q ^ (2 * N) = 1 ∧ q ^ (N * N) = 1 := by
    rcases hq with h | ⟨⟨r, hr⟩, h⟩
    · exact ⟨by rw [mul_comm, pow_mul, h, one_pow], by rw [pow_mul, h, one_pow]⟩
    · exact ⟨h, by rw [show N * N = 2 * N * r by rw [mul_comm 2, mul_assoc, two_mul, ← hr],
        pow_mul, h, one_pow]⟩
  exact Finset.sum_congr rfl fun x _ => zpow_dotProduct_mulVec_eq_of_intCast_eq h.1 h.2 hA
    fun i => by simp [hv]

/-- The Gauss sum of the matrix `(1)`. -/
theorem gaussSum_one_eq [NeZero N] (q : ℂ) :
    gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) = ∑ y : ZMod N, q ^ (1 * (y.val : ℤ) ^ 2) := by
  rw [← ZMod.sum_zpow_dotProduct_unique (κ := Fin 1) (ζ := q) 1, gaussSum,
    show (Matrix.of fun _ _ => (1 : ℤ)) = (1 : Matrix (Fin 1) (Fin 1) ℤ) by
      ext i j; simp [Matrix.one_apply, Subsingleton.elim i j]]

/-- The Gauss sum of the matrix `(-1)`. -/
theorem gaussSum_neg_one_eq [NeZero N] (q : ℂ) :
    gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) = ∑ y : ZMod N, q ^ (-1 * (y.val : ℤ) ^ 2) := by
  rw [← ZMod.sum_zpow_dotProduct_unique (κ := Fin 1) (ζ := q) (-1), gaussSum,
    show (Matrix.of fun _ _ => (-1 : ℤ)) = (-1 : Matrix (Fin 1) (Fin 1) ℤ) by
      ext i j; simp [Subsingleton.elim i j]]

/-- A root of unity of order `N`, or of order `2 N` with `N` even, has `q ^ (2 N) = 1` and
`q ^ (N N) = 1`. -/
theorem pow_eq_one_of_admissible
    (hq : (N % 4 ≠ 2 ∧ IsPrimitiveRoot q N) ∨ (Even N ∧ IsPrimitiveRoot q (2 * N))) :
    q ^ (2 * N) = 1 ∧ q ^ (N * N) = 1 := by
  rcases hq with ⟨-, h⟩ | ⟨he, h⟩
  · exact ⟨(h.pow_eq_one_iff_dvd _).2 (dvd_mul_left N 2),
      (h.pow_eq_one_iff_dvd _).2 (dvd_mul_left N N)⟩
  · exact ⟨h.pow_eq_one, (h.pow_eq_one_iff_dvd _).2 (mul_dvd_mul_right he.two_dvd N)⟩

/-- At a primitive root of unity of order `N`, `N ≢ 2` modulo `4`, or of order `2 N`, `N` even,
the Gauss sums of `(1)` and `(-1)` are not zero. -/
theorem gaussSum_ne_zero_of_admissible [NeZero N]
    (hq : (N % 4 ≠ 2 ∧ IsPrimitiveRoot q N) ∨ (Even N ∧ IsPrimitiveRoot q (2 * N))) :
    gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
      gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [gaussSum_one_eq, gaussSum_neg_one_eq, ← mul_ne_zero_iff]
  rcases hq with ⟨h4, h⟩ | ⟨he, h⟩
  · rcases N.even_or_odd with he | ho
    · rw [ZMod.sum_zpow_sq_mul_sum_zpow_neg_sq_of_four_dvd h (by obtain ⟨k, hk⟩ := he; omega)]
      exact mul_ne_zero two_ne_zero hN
    · rwa [ZMod.sum_zpow_sq_mul_sum_zpow_neg_sq_of_odd h ho]
  · rwa [ZMod.sum_zpow_sq_mul_sum_zpow_neg_sq_of_even h he]

/-- A root whose order is `N` if `N` is odd, and otherwise twice `N`, is admissible. -/
theorem admissible_of_isPrimitiveRoot (hq : IsPrimitiveRoot q (if Odd N then N else 2 * N)) :
    (N % 4 ≠ 2 ∧ IsPrimitiveRoot q N) ∨ (Even N ∧ IsPrimitiveRoot q (2 * N)) := by
  split_ifs at hq with h
  · exact Or.inl ⟨by obtain ⟨k, hk⟩ := h; omega, hq⟩
  · exact Or.inr ⟨Nat.not_odd_iff_even.1 h, hq⟩

/-- The Gauss sums of `(1)` and `(-1)` multiply to `N` at a root whose order is `N` if `N` is odd,
and otherwise twice `N`. -/
theorem gaussSum_one_mul_neg_one_of_isPrimitiveRoot [NeZero N]
    (hq : IsPrimitiveRoot q (if Odd N then N else 2 * N)) :
    gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) *
      gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) = N := by
  rw [gaussSum_one_eq, gaussSum_neg_one_eq]
  split_ifs at hq with h
  · exact ZMod.sum_zpow_sq_mul_sum_zpow_neg_sq_of_odd hq h
  · exact ZMod.sum_zpow_sq_mul_sum_zpow_neg_sq_of_even hq (Nat.not_odd_iff_even.1 h)

end MurakamiOhtsukiOkada
