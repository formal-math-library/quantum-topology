import Canon.Algebra.Star.PositiveTrace
import Canon.Algebra.Star.PositiveTrace.Widening.CheckStarModule
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for positive traces

The matrix trace on `M_n(ℂ)` is a positive trace; the zero functional, the negative of a positive
trace and a weighted trace on `M₂(ℂ)` are not; a positive trace is positive on `1`, faithful, and
stable under sums and positive real multiples; on `ℂ` the positive traces are the positive
multiples of the identity; and a positive trace forces the conjugate-linearity of the star.
-/

namespace LinearMap.PositiveTraceSanity

open scoped ComplexOrder ComplexConjugate Matrix

/-- The matrix trace on `M_n(ℂ)`, with the conjugate transpose as star, is a positive trace. -/
theorem isPositiveTrace_trace (n : Type*) [Fintype n] [DecidableEq n] :
    IsPositiveTrace (Matrix.traceLinearMap n ℂ ℂ) where
  map_mul_comm a b := Matrix.trace_mul_comm a b
  map_star a := Matrix.trace_conjTranspose a
  pos a ha :=
    lt_of_le_of_ne (Matrix.posSemidef_self_mul_conjTranspose a).trace_nonneg
      fun h => ha (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h.symm)

/-- The source's example: the trace on `M₂(ℂ)`. -/
theorem isPositiveTrace_trace_two :
    IsPositiveTrace (Matrix.traceLinearMap (Fin 2) ℂ ℂ) :=
  isPositiveTrace_trace (Fin 2)

/-- The positive trace `Tr` on `M₂(ℂ)` takes the value `2` at `1`. -/
theorem trace_two_one : Matrix.traceLinearMap (Fin 2) ℂ ℂ 1 = 2 := by
  simp

/-- The identity of `ℂ`, with complex conjugation as star, is a positive trace. -/
theorem isPositiveTrace_id : IsPositiveTrace (LinearMap.id : ℂ →ₗ[ℂ] ℂ) where
  map_mul_comm a b := mul_comm a b
  map_star a := rfl
  pos a ha := by
    rw [LinearMap.id_apply, Complex.star_def, Complex.mul_conj]
    exact_mod_cast Complex.normSq_pos.mpr ha

/-- The zero functional on `ℂ` is not a positive trace. -/
theorem not_isPositiveTrace_zero : ¬ IsPositiveTrace (0 : ℂ →ₗ[ℂ] ℂ) := fun h =>
  lt_irrefl (0 : ℂ) (by simpa using h.pos 1 one_ne_zero)

/-- A positive trace is positive on `1`. -/
theorem map_one_pos {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Nontrivial A]
    {l : A →ₗ[ℂ] ℂ} (h : IsPositiveTrace l) : 0 < l 1 := by
  simpa using h.pos 1 one_ne_zero

/-- The negative of a positive trace on a nonzero algebra is not a positive trace. -/
theorem not_isPositiveTrace_neg {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Nontrivial A]
    {l : A →ₗ[ℂ] ℂ} (h : IsPositiveTrace l) : ¬ IsPositiveTrace (-l) := fun h' =>
  lt_asymm (map_one_pos h) (by simpa using map_one_pos h')

/-- A positive trace is faithful: `l (a a*) = 0` only for `a = 0`. -/
theorem eq_zero_of_map_mul_star_self {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {l : A →ₗ[ℂ] ℂ} (h : IsPositiveTrace l) (a : A) (ha : l (a * star a) = 0) : a = 0 := by
  by_contra hne
  exact (h.pos a hne).ne' ha

/-- For a positive trace, `l (a* a)` is positive as well when `a ≠ 0`. -/
theorem map_star_mul_self_pos {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {l : A →ₗ[ℂ] ℂ} (h : IsPositiveTrace l) (a : A) (ha : a ≠ 0) : 0 < l (star a * a) := by
  rw [h.map_mul_comm]
  exact h.pos a ha

/-- The sum of two positive traces is a positive trace. -/
theorem isPositiveTrace_add {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {l m : A →ₗ[ℂ] ℂ} (hl : IsPositiveTrace l) (hm : IsPositiveTrace m) :
    IsPositiveTrace (l + m) where
  map_mul_comm a b := by rw [add_apply, add_apply, hl.map_mul_comm, hm.map_mul_comm]
  map_star a := by rw [add_apply, add_apply, hl.map_star, hm.map_star, map_add]
  pos a ha := by
    rw [add_apply]
    exact add_pos (hl.pos a ha) (hm.pos a ha)

/-- A positive real multiple of a positive trace is a positive trace. -/
theorem isPositiveTrace_smul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {l : A →ₗ[ℂ] ℂ} (hl : IsPositiveTrace l) (c : ℝ) (hc : 0 < c) :
    IsPositiveTrace ((c : ℂ) • l) where
  map_mul_comm a b := by rw [smul_apply, smul_apply, hl.map_mul_comm]
  map_star a := by
    rw [smul_apply, smul_apply, hl.map_star, smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  pos a ha := by
    rw [smul_apply, smul_eq_mul]
    exact mul_pos (by exact_mod_cast hc) (hl.pos a ha)

/-- On `ℂ` the positive traces are the functionals that are positive at `1`, that is the positive
real multiples of the identity. -/
theorem isPositiveTrace_complex_iff (l : ℂ →ₗ[ℂ] ℂ) : IsPositiveTrace l ↔ 0 < l 1 := by
  constructor
  · exact map_one_pos
  · intro h1
    have hl : ∀ a : ℂ, l a = a * l 1 := fun a => by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have him : conj (l 1) = l 1 := Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp h1).2.symm
    refine ⟨fun a b => by rw [mul_comm], fun a => ?_, fun a ha => ?_⟩
    · rw [hl, hl a, map_mul, him, Complex.star_def]
    · rw [hl, Complex.star_def, Complex.mul_conj]
      exact mul_pos (by exact_mod_cast Complex.normSq_pos.mpr ha) h1

/-- The weighted trace `a ↦ a₀₀ + 2 a₁₁` on `M₂(ℂ)`. -/
def weightedTrace : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun a := a 0 0 + 2 * a 1 1
  map_add' a b := by simp only [Matrix.add_apply]; ring
  map_smul' c a := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The weighted trace turns the conjugate transpose into complex conjugation. -/
theorem weightedTrace_star (a : Matrix (Fin 2) (Fin 2) ℂ) :
    weightedTrace (star a) = conj (weightedTrace a) := by
  simp [weightedTrace, Matrix.star_apply, map_ofNat]

/-- The weighted trace is positive on every `a a*` with `a ≠ 0`. -/
theorem weightedTrace_pos (a : Matrix (Fin 2) (Fin 2) ℂ) (ha : a ≠ 0) :
    0 < weightedTrace (a * star a) := by
  have key : weightedTrace (a * star a) =
      ((Complex.normSq (a 0 0) + Complex.normSq (a 0 1) +
        2 * (Complex.normSq (a 1 0) + Complex.normSq (a 1 1)) : ℝ) : ℂ) := by
    simp only [weightedTrace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply, Complex.star_def, Complex.mul_conj]
    push_cast
    ring
  rw [key]
  have hne : ¬ (a 0 0 = 0 ∧ a 0 1 = 0 ∧ a 1 0 = 0 ∧ a 1 1 = 0) := by
    rintro ⟨h00, h01, h10, h11⟩
    apply ha
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have h0 := Complex.normSq_nonneg (a 0 0)
  have h1 := Complex.normSq_nonneg (a 0 1)
  have h2 := Complex.normSq_nonneg (a 1 0)
  have h3 := Complex.normSq_nonneg (a 1 1)
  have hpos : 0 < Complex.normSq (a 0 0) + Complex.normSq (a 0 1) +
      2 * (Complex.normSq (a 1 0) + Complex.normSq (a 1 1)) := by
    by_contra hle
    apply hne
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← Complex.normSq_eq_zero] <;> linarith
  exact_mod_cast hpos

/-- The weighted trace is not a positive trace, although it is positive and turns the star into
conjugation: it takes different values on `e₀₁ e₁₀` and `e₁₀ e₀₁`. -/
theorem not_isPositiveTrace_weightedTrace : ¬ IsPositiveTrace weightedTrace := by
  intro h
  have := h.map_mul_comm (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  simp [weightedTrace] at this

/-- A positive trace on `M₂(ℂ)` takes one value on the two diagonal matrix units. -/
theorem map_single_zero_eq_map_single_one {l : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ}
    (h : IsPositiveTrace l) : l (Matrix.single 0 0 1) = l (Matrix.single 1 1 1) := by
  have := h.map_mul_comm (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  simpa using this

/-- The existence of a positive trace forces the star to be conjugate-linear, the law that the
source asks of a complex `*`-algebra and that `IsPositiveTrace` does not take as a hypothesis. -/
theorem starModule_of_isPositiveTrace {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {l : A →ₗ[ℂ] ℂ} (h : IsPositiveTrace l) : StarModule ℂ A :=
  h.starModule

/-- A functional that is positive on every `a a*` with `a ≠ 0` is real on self-adjoint elements
of the form `a a*`. -/
theorem map_mul_star_self_im {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {l : A →ₗ[ℂ] ℂ} (h : IsPositiveTrace l) (a : A) : (l (a * star a)).im = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Complex.pos_iff.mp (h.pos a ha)).2.symm

end LinearMap.PositiveTraceSanity
