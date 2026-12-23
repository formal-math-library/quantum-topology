import Canon.RingTheory.KTheory.ExtendedBloch

/-!
# The five equations of a lifted five-term relation

Five pairs `(eᵢ, fᵢ)` with `exp eᵢ + exp fᵢ = 1` form a lifted five-term relation exactly when they
satisfy five linear equations. That the points `exp eᵢ` are then
`x, y, y/x, (1 - x⁻¹)/(1 - y⁻¹), (1 - x)/(1 - y)` for some `x ≠ y` in `ℂ ∖ {0, 1}` is a consequence.

## Main results

* `ExtendedBloch.isLiftedFiveTerm_mk_iff`
-/

open Complex

namespace ExtendedBloch

/-- A point of the cover does not lie over `1`. -/
theorem Cover.exp_ne_one (w : Cover) : exp w.1.1 ≠ 1 := fun h => by simpa [h] using w.2

/-- `ExtendedBloch.IsLiftedFiveTerm` **is the five equations of the printed definition**: five pairs
`(eᵢ, fᵢ)` with `exp eᵢ + exp fᵢ = 1` form a lifted five-term relation exactly when the equations
hold. -/
theorem isLiftedFiveTerm_mk_iff {e f : Fin 5 → ℂ} (h : ∀ i, exp (e i) + exp (f i) = 1) :
    IsLiftedFiveTerm (fun i => ⟨(e i, f i), h i⟩) ↔
      e 2 = e 1 - e 0 ∧ e 3 = e 1 - e 0 - f 1 + f 0 ∧ f 3 = f 2 - f 1 ∧ e 4 = f 0 - f 1 ∧
        f 4 = f 2 - f 1 + e 0 := by
  have hne (i) : exp (e i) ≠ 1 := Cover.exp_ne_one ⟨(e i, f i), h i⟩
  constructor
  · rintro ⟨-, h₂, h₃, h₄, k₃, k₄⟩
    exact ⟨h₂, by linear_combination h₃, k₃, h₄, k₄⟩
  · rintro ⟨h₂, h₃, k₃, h₄, k₄⟩
    refine ⟨⟨exp (e 0), exp (e 1), exp_ne_zero _, hne 0, exp_ne_zero _, hne 1, fun h₀ => hne 2 ?_,
      fun i => ?_⟩, h₂, by linear_combination h₃, h₄, k₃, k₄⟩
    · rw [h₂, exp_sub, h₀, div_self (exp_ne_zero _)]
    · have hf (i) : exp (f i) = 1 - exp (e i) := by linear_combination h i
      have h₀ := exp_ne_zero (e 0)
      have h₁ := exp_ne_zero (e 1)
      have h₁' : exp (e 1) - 1 ≠ 0 := sub_ne_zero.2 (hne 1)
      have h₁'' : 1 - exp (e 1) ≠ 0 := sub_ne_zero.2 (hne 1).symm
      fin_cases i
      · rfl
      · rfl
      · simp [Cover.proj, h₂, exp_sub]
      · simp only [Cover.proj, Fin.reduceFinMk, h₃, exp_sub, exp_add, hf, Matrix.cons_val]
        field_simp
        ring
      · simp [Cover.proj, h₄, exp_sub, hf]

end ExtendedBloch
