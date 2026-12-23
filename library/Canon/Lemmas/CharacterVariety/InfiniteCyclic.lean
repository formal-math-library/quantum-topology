import Canon.CharacterVariety.Character
import Canon.Lemmas.Matrix.TraceFinTwo
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Complex.Basic

/-!
# Characters of the infinite cyclic group

The trace functions on the set of `SL₂(ℂ)`-characters of the infinite cyclic group
`Multiplicative ℤ` obey the three-term recursion `t_(n+2) = t_(n+1) * t_1 - t_n`, with
`t_0 = 2` and `t_(-n) = t_n`.  Hence a character is determined by its value at the generator,
and that value can be any complex number.
-/

namespace CharacterVariety

open Matrix

/-- On the infinite cyclic group the trace functions obey the three-term recursion
`t_(n+2) = t_(n+1) * t_1 - t_n`. -/
theorem traceFunction_ofAdd_add_two (n : ℤ) :
    traceFunction (Multiplicative.ofAdd (n + 2)) =
      traceFunction (Multiplicative.ofAdd (n + 1)) * traceFunction (Multiplicative.ofAdd 1) -
        traceFunction (Multiplicative.ofAdd n) := by
  funext χ
  obtain ⟨ρ, hρ⟩ := χ.2
  have h : character ρ (Multiplicative.ofAdd (n + 1) * Multiplicative.ofAdd 1) +
      character ρ (Multiplicative.ofAdd (n + 1) * (Multiplicative.ofAdd 1)⁻¹) =
      character ρ (Multiplicative.ofAdd (n + 1)) * character ρ (Multiplicative.ofAdd 1) := by
    simp only [character, map_mul, map_inv, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_inv]
    exact Matrix.trace_mul_add_trace_mul_adjugate _ _
  rw [← ofAdd_add, ← ofAdd_neg, ← ofAdd_add] at h
  have e1 : n + 1 + 1 = n + 2 := by ring
  have e2 : n + 1 + -1 = n := by ring
  rw [e1, e2] at h
  simp only [traceFunction, Pi.sub_apply, Pi.mul_apply, ← hρ]
  linear_combination h

/-- On the infinite cyclic group the trace function of the unit element is the constant `2`. -/
theorem traceFunction_ofAdd_zero :
    traceFunction (Multiplicative.ofAdd (0 : ℤ)) = 2 := by
  funext χ
  obtain ⟨ρ, hρ⟩ := χ.2
  simp only [traceFunction, ← hρ, ofAdd_zero]
  simp [character]

/-- On the infinite cyclic group the trace functions of an element and of its inverse agree. -/
theorem traceFunction_ofAdd_neg (n : ℤ) :
    traceFunction (Multiplicative.ofAdd (-n)) = traceFunction (Multiplicative.ofAdd n) := by
  funext χ
  obtain ⟨ρ, hρ⟩ := χ.2
  simp only [traceFunction, ← hρ, ofAdd_neg]
  simp only [character, map_inv, SpecialLinearGroup.coe_inv, Matrix.trace_adjugate_fin_two]

/-- A property of functions on the set of characters of the infinite cyclic group holds for
every trace function as soon as it holds for `t_0` and `t_1` and passes from `a` and `b` to
`a * t_1 - b`. -/
theorem traceFunction_int_induction {P : (characterSet (Multiplicative ℤ) → ℂ) → Prop}
    (h0 : P (traceFunction (Multiplicative.ofAdd (0 : ℤ))))
    (h1 : P (traceFunction (Multiplicative.ofAdd (1 : ℤ))))
    (hstep : ∀ a b, P a → P b → P (a * traceFunction (Multiplicative.ofAdd (1 : ℤ)) - b))
    (g : Multiplicative ℤ) : P (traceFunction g) := by
  have hnat : ∀ n : ℕ, P (traceFunction (Multiplicative.ofAdd (n : ℤ))) ∧
      P (traceFunction (Multiplicative.ofAdd ((n : ℤ) + 1))) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have e : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
      rw [e, traceFunction_ofAdd_add_two]
      exact hstep _ _ ih.2 ih.1
  have hint : ∀ n : ℤ, P (traceFunction (Multiplicative.ofAdd n)) := by
    intro n
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg n
    · rw [hm]
      exact (hnat m).1
    · rw [hm, traceFunction_ofAdd_neg]
      exact (hnat m).1
  exact hint (Multiplicative.toAdd g)

/-- A character of the infinite cyclic group is determined by its value at the generator. -/
theorem eq_of_traceFunction_ofAdd_one_eq {χ χ' : characterSet (Multiplicative ℤ)}
    (h : traceFunction (Multiplicative.ofAdd (1 : ℤ)) χ =
      traceFunction (Multiplicative.ofAdd (1 : ℤ)) χ') : χ = χ' := by
  apply Subtype.ext
  funext g
  refine traceFunction_int_induction (P := fun a => a χ = a χ') ?_ h ?_ g
  · rw [traceFunction_ofAdd_zero]
    rfl
  · intro a b ha hb
    simp [ha, hb, h]

/-- Every complex number is the value at the generator of some character of the infinite
cyclic group. -/
theorem exists_traceFunction_ofAdd_one_eq (c : ℂ) :
    ∃ χ : characterSet (Multiplicative ℤ),
      traceFunction (Multiplicative.ofAdd (1 : ℤ)) χ = c := by
  let M : SpecialLinearGroup (Fin 2) ℂ := ⟨!![c, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  refine ⟨characterMapB (zpowersHom _ M), ?_⟩
  have h1 : zpowersHom _ M (Multiplicative.ofAdd (1 : ℤ)) = M := by
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  simp [traceFunction, characterMapB, character, h1, M, Matrix.trace_fin_two]

/-- On the infinite cyclic group, `t_2 = t_1 ^ 2 - 2`. -/
theorem traceFunction_ofAdd_two_apply (χ : characterSet (Multiplicative ℤ)) :
    traceFunction (Multiplicative.ofAdd (2 : ℤ)) χ =
      traceFunction (Multiplicative.ofAdd (1 : ℤ)) χ ^ 2 - 2 := by
  have h := congrFun (traceFunction_ofAdd_add_two 0) χ
  simp only [zero_add, Pi.sub_apply, Pi.mul_apply] at h
  rw [h, traceFunction_ofAdd_zero]
  simp [sq]

end CharacterVariety
