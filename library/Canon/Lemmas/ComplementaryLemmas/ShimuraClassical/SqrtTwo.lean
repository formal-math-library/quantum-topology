import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Real.Irrational

/-!
# The field `ℚ(√2)`

The number field `ℚ(√2)` is totally real; it has a real place where `√2` is positive and one where
it is negative.
-/

open QuadraticAlgebra

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

/-- `2` is no square in `ℚ`. -/
instance fact_two : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) where
  out r h := by
    rw [zero_mul, add_zero] at h
    have h1 : (r : ℝ) ^ 2 = 2 := by exact_mod_cast h
    refine irrational_sqrt_two ⟨|r|, ?_⟩
    rw [← h1, Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-- The field `ℚ(√2)`. -/
abbrev SqrtTwo : Type := QuadraticAlgebra ℚ 2 0

instance : CharZero SqrtTwo := charZero_of_injective_algebraMap (algebraMap ℚ SqrtTwo).injective

instance : NumberField SqrtTwo where
  to_charZero := inferInstance
  to_finiteDimensional := by
    convert (inferInstance : Module.Finite ℚ (QuadraticAlgebra ℚ 2 0))

/-- The embedding of `ℚ(√2)` in a field with a chosen root of `2`. -/
def sqrtTwoHom {L : Type*} [Field L] [CharZero L] (s : L) (hs : s * s = 2) : SqrtTwo →+* L :=
  (lift (A := L) ⟨s, by rw [zero_smul, add_zero, hs, Algebra.smul_def, mul_one, map_ofNat]⟩ :
    SqrtTwo →ₐ[ℚ] L)

/-- `sqrtTwoHom` sends `√2` to the chosen root. -/
theorem sqrtTwoHom_omega {L : Type*} [Field L] [CharZero L] (s : L) (hs : s * s = 2) :
    sqrtTwoHom s hs ω = s := by
  simp [sqrtTwoHom, lift]

/-- An embedding of `ℚ(√2)` sends `√2` to a root of `2`. -/
theorem map_omega_mul_self {L : Type*} [Field L] (v : SqrtTwo →+* L) : v ω * v ω = 2 := by
  rw [← map_mul, omega_mul_omega_eq_mk, ← map_ofNat v]
  congr 1

instance : NumberField.IsTotallyReal SqrtTwo where
  isReal w := by
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    set φ := w.embedding
    have h1 : starRingEnd ℂ (φ ω) = φ ω := by
      have h2 : (φ ω - (√2 : ℝ)) * (φ ω + (√2 : ℝ)) = 0 := by
        have h3 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
        linear_combination map_omega_mul_self φ - h3
      rcases mul_eq_zero.1 h2 with h | h
      · rw [sub_eq_zero.1 h, Complex.conj_ofReal]
      · rw [eq_neg_of_add_eq_zero_left h, map_neg, Complex.conj_ofReal]
    have h := algHom_ext (f := ((starRingEnd ℂ).comp φ).toRatAlgHom) (g := φ.toRatAlgHom) h1
    exact RingHom.ext fun x => DFunLike.congr_fun h x

/-- `√2` is positive or negative at a real place of `ℚ(√2)`. -/
theorem omega_ne_zero_at (v : SqrtTwo →+* ℝ) : v ω ≠ 0 := fun h => by
  have h1 := map_omega_mul_self v
  rw [h, mul_zero] at h1
  exact two_ne_zero h1.symm

/-- The real place of `ℚ(√2)` where `√2` is positive. -/
def positivePlace : SqrtTwo →+* ℝ := sqrtTwoHom √2 (Real.mul_self_sqrt zero_le_two)

/-- The real place of `ℚ(√2)` where `√2` is negative. -/
def negativePlace : SqrtTwo →+* ℝ :=
  sqrtTwoHom (-√2) (by rw [neg_mul_neg, Real.mul_self_sqrt zero_le_two])

/-- `√2` is positive at `positivePlace`. -/
theorem positivePlace_omega : 0 < positivePlace ω := by
  rw [positivePlace, sqrtTwoHom_omega]
  exact Real.sqrt_pos.2 two_pos

/-- `√2` is negative at `negativePlace`. -/
theorem negativePlace_omega : negativePlace ω < 0 := by
  rw [negativePlace, sqrtTwoHom_omega]
  exact neg_neg_of_pos (Real.sqrt_pos.2 two_pos)

/-- `-1` is no square in `ℚ(√2)`. -/
instance fact_sqrtTwo : Fact (∀ r : SqrtTwo, r ^ 2 ≠ -1 + 0 * r) where
  out r h := by
    have h1 := congrArg positivePlace h
    rw [zero_mul, add_zero, map_pow, map_neg, map_one] at h1
    linarith [sq_nonneg (positivePlace r)]

end ComplementaryLemmas.ShimuraClassical
