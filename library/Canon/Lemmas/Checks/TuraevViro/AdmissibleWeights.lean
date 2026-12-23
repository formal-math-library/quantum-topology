/-
The weights of the Turaev–Viro state sums at admissible colours.
-/
import Canon.Lemmas.TuraevViro.Coefficient

/-!
# The weights of the Turaev–Viro state sums at admissible colours

The trihedral and tetrahedral coefficients `TuraevViro.theta` and `TuraevViro.tet` are written in
natural numbers, with truncated differences, halves rounded down and `x / 0 = 0`.  None of this is
met at admissible colours.  A triple is admissible exactly when its colours are `a + b`, `b + c`,
`c + a` with `a + b + c + 2 ≤ r` (`admissible_iff_exists`), and then the trihedral coefficient is a
quotient of quantum factorials of these numbers (`theta_add`).  If `[1], …, [r - 1]` are not zero,
then it is invertible (`theta_ne_zero`), as the state sum needs, and no denominator in the
tetrahedral coefficient vanishes (`tet_denominator_ne_zero`).
-/

namespace Checks.TuraevViroWeights

open QuantumGroup TuraevViro

variable {K : Type*} [Field K]

/-- The admissible triples at the level `r` are the triples `(a + b, b + c, c + a)` with
`a + b + c + 2 ≤ r`. -/
theorem admissible_iff_exists {r i j k : ℕ} :
    Admissible r i j k ↔ ∃ a b c, i = a + b ∧ j = b + c ∧ k = c + a ∧ a + b + c + 2 ≤ r := by
  constructor
  · rintro ⟨-, -, -, h₁, h₂, h₃, h, h'⟩
    rw [Nat.even_iff] at h
    exact ⟨(k + i - j) / 2, (i + j - k) / 2, (j + k - i) / 2, by omega, by omega, by omega,
      by omega⟩
  · rintro ⟨a, b, c, rfl, rfl, rfl, h⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      ⟨a + b + c, by ring⟩, by omega⟩

/-- The trihedral coefficient of the colours `a + b`, `b + c`, `c + a`, with `a`, `b` and `c`
strands between the pairs of its edges. -/
theorem theta_add (A : Kˣ) {i j k a b c : ℕ} (hi : i = a + b) (hj : j = b + c) (hk : k = c + a) :
    theta A i j k =
      (-1) ^ (a + b + c) * qFactorial (A ^ 2) a * qFactorial (A ^ 2) b * qFactorial (A ^ 2) c *
          qFactorial (A ^ 2) (a + b + c + 1) /
        (qFactorial (A ^ 2) i * qFactorial (A ^ 2) j * qFactorial (A ^ 2) k) := by
  rw [theta, show (i + j + k) / 2 = a + b + c by omega, show (i + j - k) / 2 = b by omega,
    show (j + k - i) / 2 = c by omega, show (k + i - j) / 2 = a by omega]
  ring

/-- Where `[1], …, [r - 1]` are not zero, the trihedral coefficient of an admissible triple is not
zero, so the state sum may divide by it. -/
theorem theta_ne_zero {A : Kˣ} {r i j k : ℕ} (hA : QIntNeZero (A ^ 2) r)
    (h : Admissible r i j k) : theta A i j k ≠ 0 := by
  obtain ⟨a, b, c, rfl, rfl, rfl, h⟩ := admissible_iff_exists.1 h
  have H {n : ℕ} (hn : n < r) : qFactorial (A ^ 2) n ≠ (0 : K) := hA.qFactorial_ne_zero hn
  rw [theta_add A rfl rfl rfl]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp))
      (H (by omega))) (H (by omega))) (H (by omega))) (H (by omega)))
    (mul_ne_zero (mul_ne_zero (H (by omega)) (H (by omega))) (H (by omega)))

/-- Where `[1], …, [r - 1]` are not zero, no denominator vanishes in the tetrahedral coefficient of
colours whose four faces are admissible. -/
theorem tet_denominator_ne_zero {A : Kˣ} {r i j k l m n z : ℕ} (hA : QIntNeZero (A ^ 2) r)
    (h₁ : Admissible r i j k) (h₂ : Admissible r i m n) (h₃ : Admissible r j l n)
    (h₄ : Admissible r k l m)
    (hz : z ∈ Finset.Icc (max (max ((i + j + k) / 2) ((i + m + n) / 2))
        (max ((j + l + n) / 2) ((k + l + m) / 2)))
      (min (min ((i + j + l + m) / 2) ((i + k + l + n) / 2)) ((j + k + m + n) / 2))) :
    qFactorial (A ^ 2) i * qFactorial (A ^ 2) j * qFactorial (A ^ 2) k *
        qFactorial (A ^ 2) l * qFactorial (A ^ 2) m * qFactorial (A ^ 2) n ≠ (0 : K) ∧
      qFactorial (A ^ 2) (z - (i + j + k) / 2) * qFactorial (A ^ 2) (z - (i + m + n) / 2) *
        qFactorial (A ^ 2) (z - (j + l + n) / 2) * qFactorial (A ^ 2) (z - (k + l + m) / 2) *
        qFactorial (A ^ 2) ((i + j + l + m) / 2 - z) *
        qFactorial (A ^ 2) ((i + k + l + n) / 2 - z) *
        qFactorial (A ^ 2) ((j + k + m + n) / 2 - z) ≠ (0 : K) := by
  have H {n : ℕ} (hn : n < r) : qFactorial (A ^ 2) n ≠ (0 : K) := hA.qFactorial_ne_zero hn
  obtain ⟨a₁, a₂, a₃, -, -, -, ⟨s₁, e₁⟩, -⟩ := h₁
  obtain ⟨-, b₂, b₃, -, -, -, ⟨s₂, e₂⟩, -⟩ := h₂
  obtain ⟨-, c₂, -, -, -, -, ⟨s₃, e₃⟩, -⟩ := h₃
  obtain ⟨-, -, -, -, -, -, ⟨s₄, e₄⟩, -⟩ := h₄
  simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hz
  obtain ⟨⟨⟨z₁, z₂⟩, z₃, z₄⟩, ⟨z₅, z₆⟩, z₇⟩ := hz
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (H (by omega)) (H (by omega))) (H (by omega))) (H (by omega))) (H (by omega)))
    (H (by omega)), ?_⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (H (by omega)) (H (by omega))) (H (by omega))) (H (by omega))) (H (by omega)))
    (H (by omega))) (H (by omega))

end Checks.TuraevViroWeights
