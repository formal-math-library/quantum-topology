/-
The face symbol and the quantum 6j-symbol of admissible colours, without truncation.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.TuraevViro.Admissible
import Canon.TuraevViro.Coefficient
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The face symbol and the quantum 6j-symbol of admissible colours

`TuraevViro.faceSymbol` and `TuraevViro.sixJ` are written with natural numbers, truncated
subtraction and halves rounded down.  For admissible triples and admissible 6-tuples nothing is
truncated or rounded: the half sums are natural numbers, and the symbols are those built from the
factorials of `[n] = (A ^ (2 n) - A ^ (-2 n)) / (A ^ 2 - A ^ (-2))`, with the sign `(-1) ^ (-s)`.
-/

namespace Checks.SixJSource

open TuraevViro

open QuantumGroup

variable {K : Type*} [Field K]

/-- The quantum factorial at `A ^ 2` is the product of the quotients
`(A ^ (2 l) - A ^ (-2 l)) / (A ^ 2 - A ^ (-2))`. -/
theorem qFactorial_sq_eq_prod {A : Kˣ} (hA : (A : K) ^ 4 ≠ 1) (n : ℕ) :
    qFactorial (A ^ 2) n = ∏ l ∈ Finset.Icc 1 n,
      ((A : K) ^ (2 * l : ℤ) - (A : K) ^ (-2 * l : ℤ)) / ((A : K) ^ 2 - (A : K) ^ (-2 : ℤ)) := by
  have h : ((A ^ 2 : Kˣ) : K) - ((A ^ 2 : Kˣ) : K)⁻¹ ≠ 0 := fun h => hA <| by
    have h2 := mul_inv_cancel₀ (A ^ 2 : Kˣ).ne_zero
    rw [← sub_eq_zero.mp h, Units.val_pow_eq_pow_val] at h2
    linear_combination h2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ, ih, Finset.prod_Icc_succ_top (by omega), qInt_eq_div _ h,
      Units.val_pow_eq_pow_val, ← zpow_natCast (A : K) 2, ← zpow_mul, ← zpow_mul, ← zpow_neg]
    push_cast
    rw [mul_neg, neg_mul]

/-- The face symbol of an admissible triple `(i, j, k)`: the numbers `(i + j - k) / 2`,
`(j + k - i) / 2`, `(k + i - j) / 2` and `(i + j + k) / 2` are natural numbers `a`, `b`, `c`, `s`,
and the symbol is `(-1) ^ (-s) [a]! [b]! [c]! / [s + 1]!`. -/
theorem faceSymbol_eq_of_admissible {A : Kˣ} (hA : (A : K) ^ 4 ≠ 1) {f : ℕ → K}
    (hf : ∀ n, f n = ∏ l ∈ Finset.Icc 1 n,
      ((A : K) ^ (2 * l : ℤ) - (A : K) ^ (-2 * l : ℤ)) / ((A : K) ^ 2 - (A : K) ^ (-2 : ℤ)))
    {r i j k : ℕ} (h : Admissible r i j k) :
    ∃ a b c s : ℕ, (a : ℚ) = (i + j - k) / 2 ∧ (b : ℚ) = (j + k - i) / 2 ∧
      (c : ℚ) = (k + i - j) / 2 ∧ (s : ℚ) = (i + j + k) / 2 ∧
      faceSymbol A i j k = (-1) ^ (-(s : ℤ)) * (f a * f b * f c / f (s + 1)) := by
  obtain ⟨-, -, -, h1, h2, h3, ⟨s, hs⟩, -⟩ := h
  have hq : (i + j + k : ℚ) = s + s := by exact_mod_cast hs
  refine ⟨s - k, s - i, s - j, s, ?_, ?_, ?_, by linarith, ?_⟩
  · rw [Nat.cast_sub (by omega)]; linarith
  · rw [Nat.cast_sub (by omega)]; linarith
  · rw [Nat.cast_sub (by omega)]; linarith
  · rw [faceSymbol, zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one, mul_div_assoc',
      show (i + j - k) / 2 = s - k by omega, show (j + k - i) / 2 = s - i by omega,
      show (k + i - j) / 2 = s - j by omega, show (i + j + k) / 2 = s by omega]
    simp only [hf, qFactorial_sq_eq_prod hA, mul_assoc]

/-- The quantum `6j`-symbol of an admissible 6-tuple `(i, j, k, l, m, n)`: the half sums `T` of its
four triangles and `Q` of its three quadrilaterals are natural numbers, no `T` exceeds a `Q`, and
the symbol is the sum of `(-1) ^ z [z + 1]! / ([z - T₁]! ⋯ [z - T₄]! [Q₁ - z]! [Q₂ - z]! [Q₃ - z]!)`
over the integers `z` between the greatest `T` and the least `Q`. -/
theorem sixJ_eq_of_admissible {A : Kˣ} (hA : (A : K) ^ 4 ≠ 1) {f : ℕ → K}
    (hf : ∀ n, f n = ∏ l ∈ Finset.Icc 1 n,
      ((A : K) ^ (2 * l : ℤ) - (A : K) ^ (-2 * l : ℤ)) / ((A : K) ^ 2 - (A : K) ^ (-2 : ℤ)))
    {r i j k l m n : ℕ} (h₁ : Admissible r i j k) (h₂ : Admissible r i m n)
    (h₃ : Admissible r j l n) (h₄ : Admissible r k l m) :
    ∃ T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℕ,
      ((T₁ : ℚ) = (i + j + k) / 2 ∧ (T₂ : ℚ) = (i + m + n) / 2 ∧ (T₃ : ℚ) = (j + l + n) / 2 ∧
        (T₄ : ℚ) = (k + l + m) / 2) ∧
      ((Q₁ : ℚ) = (i + j + l + m) / 2 ∧ (Q₂ : ℚ) = (i + k + l + n) / 2 ∧
        (Q₃ : ℚ) = (j + k + m + n) / 2) ∧
      max (max T₁ T₂) (max T₃ T₄) ≤ min (min Q₁ Q₂) Q₃ ∧
      sixJ A i j k l m n =
        ∑ z ∈ Finset.Icc (max (max T₁ T₂) (max T₃ T₄)) (min (min Q₁ Q₂) Q₃),
          (-1) ^ z * f (z + 1) / (f (z - T₁) * f (z - T₂) * f (z - T₃) * f (z - T₄) *
            f (Q₁ - z) * f (Q₂ - z) * f (Q₃ - z)) := by
  obtain ⟨-, -, -, h11, h12, h13, ⟨s₁, hs₁⟩, -⟩ := h₁
  obtain ⟨-, -, -, h21, h22, h23, ⟨s₂, hs₂⟩, -⟩ := h₂
  obtain ⟨-, -, -, h31, h32, h33, ⟨s₃, hs₃⟩, -⟩ := h₃
  obtain ⟨-, -, -, h41, h42, h43, ⟨s₄, hs₄⟩, -⟩ := h₄
  have half : ∀ {a b : ℕ}, a = b + b → (b : ℚ) = a / 2 := fun {a b} h => by
    rw [h]; push_cast; ring
  refine ⟨s₁, s₂, s₃, s₄, s₁ + s₄ - k, s₁ + s₃ - j, s₁ + s₂ - i,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast half hs₁
  · exact_mod_cast half hs₂
  · exact_mod_cast half hs₃
  · exact_mod_cast half hs₄
  · exact_mod_cast half (show i + j + l + m = _ by omega)
  · exact_mod_cast half (show i + k + l + n = _ by omega)
  · exact_mod_cast half (show j + k + m + n = _ by omega)
  · omega
  · simp only [sixJ, hf, qFactorial_sq_eq_prod hA,
      show (i + j + k) / 2 = s₁ by omega, show (i + m + n) / 2 = s₂ by omega,
      show (j + l + n) / 2 = s₃ by omega, show (k + l + m) / 2 = s₄ by omega,
      show (i + j + l + m) / 2 = s₁ + s₄ - k by omega,
      show (i + k + l + n) / 2 = s₁ + s₃ - j by omega,
      show (j + k + m + n) / 2 = s₁ + s₂ - i by omega]

end Checks.SixJSource
