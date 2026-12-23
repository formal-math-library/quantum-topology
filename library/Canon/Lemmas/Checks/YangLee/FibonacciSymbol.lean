/-
The F-symbols of the string-net model among all solutions of the pentagon equation.
-/
import Canon.Lemmas.Anyon.Fibonacci
import Canon.YangLee.StringNet
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The solutions of the pentagon equation for the Fibonacci fusion rules

For the fusion rules `τ × τ = 1 + τ` the F-symbols are trivial except for one block of size two,
the change between the two trees of `τ τ τ` with total charge `τ`. This file finds every block
that solves the pentagon equation: it is `[[1/d, c/s], [1/(c s), -1/d]]` with `d = s²`,
`d² = d + 1` and any gauge `c ≠ 0`. The F-symbols `YangLee.StringNet.fSymbol` of the
string-net model are the solutions with a symmetric block, for either root `d`.

## Main results

* `Checks.FibonacciSymbol.pentagon_blockSymbol_iff`: all solutions, with the gauge `c`.
* `Checks.FibonacciSymbol.isSymm_and_pentagon_iff`: the symmetric solutions are the F-symbols of
  the string-net model at the roots `s` of `s⁴ = s² + 1`.
-/

noncomputable section

namespace Checks.FibonacciSymbol

open YangLee.StringNet

/-- The F-symbols of the Fibonacci fusion rules with the block `M`: zero unless all four vertices
are allowed, then an entry of `M` when the four outer labels are `τ`, and `1` otherwise. -/
def blockSymbol (M : Matrix Bool Bool ℂ) (a b c e m n : Bool) : ℂ :=
  if Anyon.fibN a b m ∧ Anyon.fibN m c e ∧ Anyon.fibN b c n ∧ Anyon.fibN a n e then
    if a ∧ b ∧ c ∧ e then M m n else 1
  else 0

/-- The F-symbols of the string-net model have the block `[[1/d, 1/s], [1/s, -1/d]]`. -/
theorem fSymbol_eq_blockSymbol (s : ℂ) :
    fSymbol s = blockSymbol (Matrix.of fun m n => fSymbol s true true true true m n) := by
  funext a b c e m n
  cases a <;> cases b <;> cases c <;> cases e <;> cases m <;> cases n <;>
    simp [fSymbol, blockSymbol, vertexAllowed, Anyon.fibN]

/-- The pentagon equation in terms of the four entries of the block. -/
theorem pentagon_blockSymbol_iff_entries (M : Matrix Bool Bool ℂ) :
    Anyon.Pentagon Anyon.fibN (blockSymbol M) ↔
      M false false ^ 2 + M false false = 1 ∧ M false true * M true false = M false false ∧
        M true true = -M false false := by
  constructor
  · intro h
    have h₁ := h true true true true false false true true false
    have h₂ := h true true true true true false true false true
    have h₃ := h true true true true false false true true true
    simp [Anyon.fibN, blockSymbol] at h₁ h₂ h₃
    have h₀ : M false true ≠ 0 := fun h₀ => by grind
    refine ⟨by grind, by grind, ?_⟩
    have : M false true * (M true true + M false false) = 0 := by grind
    grind
  · rintro ⟨h₁, h₂, h₃⟩ x y z w u q r t v e1 e2 e3 e4 e5 e6
    cases x <;> cases y <;> cases q <;> simp [Anyon.fibN] at e1 <;>
    cases z <;> cases r <;> simp [Anyon.fibN] at e2 <;>
    cases w <;> cases u <;> simp [Anyon.fibN] at e3 <;>
    cases t <;> simp [Anyon.fibN] at e4 <;>
    cases v <;> simp [Anyon.fibN] at e5 e6 <;>
    simp [Anyon.fibN, blockSymbol] <;>
    grind

/-- **All solutions of the pentagon equation**: the blocks `[[1/d, c/s], [1/(c s), -1/d]]` with
`d = s²`, a root `d` of `d² = d + 1` and any gauge `c`. -/
theorem pentagon_blockSymbol_iff (M : Matrix Bool Bool ℂ) :
    Anyon.Pentagon Anyon.fibN (blockSymbol M) ↔
      ∃ s c : ℂ, s ^ 4 = s ^ 2 + 1 ∧ c ≠ 0 ∧ M false false = 1 / s ^ 2 ∧ M false true = c / s ∧
        M true false = 1 / (c * s) ∧ M true true = -1 / s ^ 2 := by
  rw [pentagon_blockSymbol_iff_entries]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have h₀ : M false false ≠ 0 := fun h => by simp [h] at h₁
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (M false false)⁻¹ zero_lt_two
    have hs₀ : s ≠ 0 := fun h => h₀ (by simpa [h] using hs.symm)
    have hM : M false false = 1 / s ^ 2 := by rw [hs, one_div, inv_inv]
    refine ⟨s, M false true * s, ?_, mul_ne_zero (fun h => h₀ (by rw [← h₂, h, zero_mul])) hs₀,
      hM, by field_simp, ?_, by rw [h₃, hM, neg_div]⟩
    · rw [hM] at h₁
      field_simp at h₁
      linear_combination -h₁
    · have h₄ : M false true ≠ 0 := fun h => h₀ (by rw [← h₂, h, zero_mul])
      field_simp
      rw [hM] at h₂
      field_simp at h₂
      linear_combination h₂
  · rintro ⟨s, c, hs, hc, h₁, h₂, h₃, h₄⟩
    have hs₀ : s ≠ 0 := fun h => by simp [h] at hs
    rw [h₁, h₂, h₃, h₄]
    refine ⟨?_, by field_simp, by rw [neg_div]⟩
    field_simp
    linear_combination -hs

/-- **The F-symbols of the string-net model are the symmetric solutions** of the pentagon equation:
for the Fibonacci fusion rules, the solutions with a symmetric block are exactly `fSymbol s` for
the four roots `s` of `s⁴ = s² + 1`. -/
theorem isSymm_and_pentagon_iff (M : Matrix Bool Bool ℂ) :
    M.IsSymm ∧ Anyon.Pentagon Anyon.fibN (blockSymbol M) ↔
      ∃ s : ℂ, s ^ 4 = s ^ 2 + 1 ∧ blockSymbol M = fSymbol s := by
  constructor
  · rintro ⟨hM, h⟩
    obtain ⟨s, c, hs, hc, h₁, h₂, h₃, h₄⟩ := (pentagon_blockSymbol_iff M).1 h
    have hs₀ : s ≠ 0 := fun h => by simp [h] at hs
    have hc₂ : c ^ 2 = 1 := by
      have h₅ : c / s = 1 / (c * s) := by rw [← h₂, ← h₃, hM.apply]
      field_simp at h₅
      linear_combination h₅
    have hc₄ : c ^ 4 = 1 := by linear_combination (c ^ 2 + 1) * hc₂
    have hc₁ : c⁻¹ = c := inv_eq_of_mul_eq_one_left (by rw [← sq, hc₂])
    refine ⟨c * s, by rw [mul_pow, mul_pow, hc₂, hc₄, one_mul, one_mul, hs], ?_⟩
    rw [fSymbol_eq_blockSymbol]
    congr 1
    ext m n
    cases m <;> cases n <;>
      simp [fSymbol, vertexAllowed, h₁, h₂, h₃, h₄, mul_pow, hc₂, hc₁, div_eq_inv_mul]
  · rintro ⟨s, hs, h⟩
    have hM (m n) : M m n = fSymbol s true true true true m n := by
      rw [← h]
      cases m <;> cases n <;> simp [blockSymbol, Anyon.fibN]
    refine ⟨Matrix.IsSymm.ext fun m n => ?_, (pentagon_blockSymbol_iff M).2
      ⟨s, 1, hs, one_ne_zero, ?_⟩⟩
    · rw [hM, hM]
      cases m <;> cases n <;> simp [fSymbol, vertexAllowed]
    · simp [hM, fSymbol, vertexAllowed]

end Checks.FibonacciSymbol

end
