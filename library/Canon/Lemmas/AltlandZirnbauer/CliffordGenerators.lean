import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Real.Basic

/-!
# The operators of a class from Clifford generators

On a real vector space three anticommuting operators with squares `b, b, -ab` are the same as a
complex structure `i` with antilinear commuting `T`, `C` of squares `a, b`, by
`e₁ = C`, `e₂ = iC`, `e₃ = iTC`; an operator anticommutes with the three generators exactly when
it commutes with `i` and `T` and anticommutes with `C`, as a Hamiltonian of the class does.  With
two generators there is no `T`.

## Main results

* `AltlandZirnbauer.exists_complex_of_two_generators`: the classes D and C.
* `AltlandZirnbauer.exists_time_of_three_generators`: the classes BDI, DIII, CII and CI.
-/

namespace AltlandZirnbauer

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two anticommuting generators of equal squares give a complex structure and an antilinear
operator, and a Hamiltonian is what anticommutes with both. -/
theorem exists_complex_of_two_generators (b : ℤˣ) (e₁ e₂ : Module.End ℝ V)
    (h₁ : e₁ * e₁ = ((b : ℤ) : ℝ) • 1) (h₂ : e₂ * e₂ = ((b : ℤ) : ℝ) • 1)
    (h₁₂ : e₁ * e₂ = -(e₂ * e₁)) :
    ∃ J : Module.End ℝ V, J * J = -1 ∧ e₁ * J = -(J * e₁) ∧ e₂ = J * e₁ ∧
      ∀ X : Module.End ℝ V, (X * e₁ = -(e₁ * X) ∧ X * e₂ = -(e₂ * X)) ↔
        (X * J = J * X ∧ X * e₁ = -(e₁ * X)) := by
  have hb : ((b : ℤ) : ℝ) * ((b : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp
  have hJe : ((b : ℤ) : ℝ) • (e₂ * e₁) * e₁ = e₂ := by
    rw [smul_mul_assoc, mul_assoc, h₁, mul_smul_comm, mul_one, smul_smul, hb, one_smul]
  have hJ2 : e₂ * e₁ * (e₂ * e₁) = (-1 : Module.End ℝ V) := by
    rw [mul_assoc, ← mul_assoc e₁ e₂ e₁, h₁₂, neg_mul, mul_assoc e₂ e₁ e₁, h₁, mul_neg,
      ← mul_assoc, h₂, smul_mul_smul_comm, one_mul, hb, one_smul]
  refine ⟨((b : ℤ) : ℝ) • (e₂ * e₁), ?_, ?_, hJe.symm, fun X => ⟨?_, ?_⟩⟩
  · rw [smul_mul_smul_comm, hb, hJ2, one_smul]
  · rw [hJe, mul_smul_comm, ← mul_assoc, h₁₂, neg_mul, mul_assoc, h₁, mul_smul_comm, mul_one,
      smul_neg, smul_smul, hb, one_smul]
  · rintro ⟨hX₁, hX₂⟩
    refine ⟨?_, hX₁⟩
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hX₂, neg_mul, mul_assoc, hX₁, mul_neg,
      neg_neg, mul_assoc]
  · rintro ⟨hXJ, hX₁⟩
    refine ⟨hX₁, ?_⟩
    rw [← hJe, ← mul_assoc, hXJ, mul_assoc _ X e₁, hX₁, mul_neg, mul_assoc]

/-- Three anticommuting generators of squares `b, b, -ab` give a complex structure and commuting
antilinear operators of squares `a` and `b`, and a Hamiltonian is what anticommutes with all
three. -/
theorem exists_time_of_three_generators (a b : ℤˣ) (e₁ e₂ e₃ : Module.End ℝ V)
    (h₁ : e₁ * e₁ = ((b : ℤ) : ℝ) • 1) (h₂ : e₂ * e₂ = ((b : ℤ) : ℝ) • 1)
    (h₃ : e₃ * e₃ = (-((a : ℤ) : ℝ) * ((b : ℤ) : ℝ)) • 1)
    (h₁₂ : e₁ * e₂ = -(e₂ * e₁)) (h₁₃ : e₁ * e₃ = -(e₃ * e₁)) (h₂₃ : e₂ * e₃ = -(e₃ * e₂)) :
    ∃ J T : Module.End ℝ V, J * J = -1 ∧ e₁ * J = -(J * e₁) ∧ T * J = -(J * T) ∧
      T * T = ((a : ℤ) : ℝ) • 1 ∧ T * e₁ = e₁ * T ∧ e₂ = J * e₁ ∧ e₃ = J * (T * e₁) ∧
      ∀ X : Module.End ℝ V,
        (X * e₁ = -(e₁ * X) ∧ X * e₂ = -(e₂ * X) ∧ X * e₃ = -(e₃ * X)) ↔
          (X * J = J * X ∧ X * T = T * X ∧ X * e₁ = -(e₁ * X)) := by
  obtain ⟨J, hJ, h1J, h2J, hX⟩ := exists_complex_of_two_generators b e₁ e₂ h₁ h₂ h₁₂
  have hb : ((b : ℤ) : ℝ) * ((b : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp
  have hee : ∀ Y : Module.End ℝ V, Y * e₁ * e₁ = ((b : ℤ) : ℝ) • Y := fun Y => by
    rw [mul_assoc, h₁, mul_smul_comm, mul_one]
  have hJY : ∀ Y : Module.End ℝ V, J * (J * Y) = -Y := fun Y => by
    rw [← mul_assoc, hJ, neg_one_mul]
  have hJe : ((b : ℤ) : ℝ) • (e₂ * e₁) = J := by rw [h2J, hee, smul_smul, hb, one_smul]
  have h3J : e₃ * J = J * e₃ := by
    rw [← hJe, mul_smul_comm, smul_mul_assoc, ← mul_assoc e₃, ← neg_eq_iff_eq_neg.2 h₂₃, neg_mul,
      mul_assoc e₂ e₃ e₁, mul_assoc e₂ e₁ e₃, h₁₃, mul_neg]
  let T : Module.End ℝ V := (-((b : ℤ) : ℝ)) • (J * (e₃ * e₁))
  have hTe : T * e₁ = -(J * e₃) := by
    show (-((b : ℤ) : ℝ)) • (J * (e₃ * e₁)) * e₁ = _
    rw [smul_mul_assoc, ← mul_assoc J, hee, smul_smul, neg_mul, hb, neg_smul, one_smul]
  have hcomm : e₁ * (J * (e₃ * e₁)) = J * (e₃ * e₁) * e₁ := by
    rw [← mul_assoc, h1J, neg_mul, mul_assoc, ← mul_assoc e₁, h₁₃, neg_mul, mul_neg, neg_neg,
      mul_assoc J]
  have hJT : J * (e₃ * e₁) * J = -(J * (J * (e₃ * e₁))) := by
    rw [mul_assoc, mul_assoc, h1J, mul_neg, mul_neg, ← mul_assoc e₃, h3J, mul_assoc J e₃]
  refine ⟨J, T, hJ, h1J, ?_, ?_, ?_, h2J, ?_, fun X => ⟨?_, ?_⟩⟩
  · show (-((b : ℤ) : ℝ)) • (J * (e₃ * e₁)) * J = -(J * ((-((b : ℤ) : ℝ)) • (J * (e₃ * e₁))))
    rw [smul_mul_assoc, hJT, smul_neg, mul_smul_comm]
  · show (-((b : ℤ) : ℝ)) • (J * (e₃ * e₁)) * ((-((b : ℤ) : ℝ)) • (J * (e₃ * e₁))) = _
    rw [smul_mul_smul_comm, neg_mul_neg, hb, one_smul, ← mul_assoc (J * (e₃ * e₁)) J, hJT, hJY,
      neg_neg, mul_assoc e₃ e₁, ← mul_assoc e₁ e₃, h₁₃, neg_mul, mul_neg, mul_assoc e₃ e₁ e₁, h₁,
      mul_smul_comm, mul_one, mul_smul_comm, h₃, smul_smul, ← neg_smul]
    congr 1
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp
  · show (-((b : ℤ) : ℝ)) • (J * (e₃ * e₁)) * e₁ = e₁ * ((-((b : ℤ) : ℝ)) • (J * (e₃ * e₁)))
    rw [smul_mul_assoc, mul_smul_comm, hcomm]
  · rw [hTe, mul_neg, hJY, neg_neg]
  · rintro ⟨hX₁, hX₂, hX₃⟩
    have hXJ := ((hX X).1 ⟨hX₁, hX₂⟩).1
    refine ⟨hXJ, ?_, hX₁⟩
    show X * ((-((b : ℤ) : ℝ)) • (J * (e₃ * e₁))) = (-((b : ℤ) : ℝ)) • (J * (e₃ * e₁)) * X
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc X, hXJ, mul_assoc J X, ← mul_assoc X, hX₃,
      neg_mul, mul_assoc e₃ X e₁, hX₁, mul_neg, mul_neg, mul_neg, neg_neg, mul_assoc, mul_assoc]
  · rintro ⟨hXJ, hXT, hX₁⟩
    refine ⟨hX₁, ((hX X).2 ⟨hXJ, hX₁⟩).2, ?_⟩
    have h : e₃ = J * (T * e₁) := by rw [hTe, mul_neg, hJY, neg_neg]
    rw [h, ← mul_assoc X, hXJ, mul_assoc J X, ← mul_assoc X, hXT, mul_assoc T X, hX₁, mul_neg,
      mul_neg, mul_assoc, mul_assoc]

end AltlandZirnbauer
