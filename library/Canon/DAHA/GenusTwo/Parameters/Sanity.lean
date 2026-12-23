/-
Tests of the field of parameters.
-/
import Canon.DAHA.GenusTwo.Parameters
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Tests for the two formal parameters
-/

noncomputable section

namespace GenusTwoDAHA

namespace ParameterTests

variable (F : Type*) [Field F]

/-- The two parameters are algebraically independent over `F`. -/
theorem algebraicIndependent_parameters :
    AlgebraicIndependent F ![(qFourth F : ParameterField F), (tFourth F : ParameterField F)] := by
  have : ![(qFourth F : ParameterField F), (tFourth F : ParameterField F)] =
      IsScalarTower.toAlgHom F (MvPolynomial (Fin 2) F) (ParameterField F) ∘ MvPolynomial.X := by
    funext i
    fin_cases i <;> rfl
  rw [this]
  exact (MvPolynomial.algebraicIndependent_X (Fin 2) F).map' (IsFractionRing.injective _ _)

/-- No positive power of `q^{1/4}` is one. -/
theorem qFourth_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (qFourth F : ParameterField F) ^ n ≠ 1 := by
  intro h
  have h2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ n = 1 :=
    IsFractionRing.injective (MvPolynomial (Fin 2) F) (ParameterField F)
      (by rw [map_pow, map_one]; exact h)
  simpa [hn] using congrArg (MvPolynomial.eval (0 : Fin 2 → F)) h2

/-- No positive power of `t^{1/4}` is one. -/
theorem tFourth_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (tFourth F : ParameterField F) ^ n ≠ 1 := by
  intro h
  have h2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ n = 1 :=
    IsFractionRing.injective (MvPolynomial (Fin 2) F) (ParameterField F)
      (by rw [map_pow, map_one]; exact h)
  simpa [hn] using congrArg (MvPolynomial.eval (0 : Fin 2 → F)) h2

/-- The two parameters differ, as do all their powers. -/
theorem qFourth_pow_ne_tFourth_pow {m n : ℕ} (hm : m ≠ 0) :
    (qFourth F : ParameterField F) ^ m ≠ (tFourth F : ParameterField F) ^ n := by
  intro h
  have h2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ m = MvPolynomial.X 1 ^ n :=
    IsFractionRing.injective (MvPolynomial (Fin 2) F) (ParameterField F)
      (by rw [map_pow, map_pow]; exact h)
  simpa [hm] using congrArg (MvPolynomial.eval ![(0 : F), 1]) h2

/-- The parameters are the fourth roots themselves: neither has a square root in the field. -/
theorem not_isSquare_parameters (x : ParameterField F) :
    x ^ 2 ≠ qFourth F ∧ x ^ 2 ≠ tFourth F := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) F) x
  have hq0 := nonZeroDivisors.ne_zero hq
  suffices key : ∀ i : Fin 2, (algebraMap _ (ParameterField F) p / algebraMap _ _ q) ^ 2 ≠
      algebraMap (MvPolynomial (Fin 2) F) (ParameterField F) (MvPolynomial.X i) from
    ⟨key 0, key 1⟩
  intro i h
  rw [div_pow, div_eq_iff (pow_ne_zero _ ((map_ne_zero_iff _
    (IsFractionRing.injective (MvPolynomial (Fin 2) F) (ParameterField F))).2 hq0)),
    ← map_pow, ← map_pow, ← map_mul] at h
  have e := IsFractionRing.injective (MvPolynomial (Fin 2) F) (ParameterField F) h
  have hp : p ≠ 0 := by
    rintro rfl
    simp [MvPolynomial.X_ne_zero, hq0] at e
  have hd := congrArg MvPolynomial.totalDegree e
  rw [sq, sq, MvPolynomial.totalDegree_mul_of_isDomain hp hp,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i) (mul_ne_zero hq0 hq0),
    MvPolynomial.totalDegree_mul_of_isDomain hq0 hq0, MvPolynomial.totalDegree_X] at hd
  omega

/-- The field is generated over the constants by the two parameters. -/
theorem exists_aeval_div (f : ParameterField F) :
    ∃ p q : MvPolynomial (Fin 2) F, q ≠ 0 ∧
      f = MvPolynomial.aeval ![(qFourth F : ParameterField F), (tFourth F : ParameterField F)] p /
        MvPolynomial.aeval ![(qFourth F : ParameterField F), (tFourth F : ParameterField F)] q := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) F) f
  have h : ∀ r : MvPolynomial (Fin 2) F, MvPolynomial.aeval
      ![(qFourth F : ParameterField F), (tFourth F : ParameterField F)] r = algebraMap _ _ r :=
    fun r =>
    DFunLike.congr_fun (MvPolynomial.algHom_ext (f := MvPolynomial.aeval _)
      (g := IsScalarTower.toAlgHom F (MvPolynomial (Fin 2) F) (ParameterField F))
      fun i => by fin_cases i <;> simp [qFourth, tFourth, parameter]) r
  exact ⟨p, q, nonZeroDivisors.ne_zero hq, by rw [h, h]⟩

end ParameterTests

end GenusTwoDAHA

end
