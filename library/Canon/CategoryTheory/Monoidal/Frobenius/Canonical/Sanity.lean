import Canon.CategoryTheory.Monoidal.Frobenius.Canonical
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace NondegenerateTraceSanity

open LinearMap

/-- On a commutative algebra every linear functional is a trace. -/
theorem isAlgebraTrace_of_comm {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    (τ : A →ₗ[K] K) : τ.IsAlgebraTrace :=
  fun a b => by rw [mul_comm]

/-- A non-degenerate trace also separates points from the right: `tr(ba) ≠ 0` for some `b`. -/
theorem IsNondegenerateTrace.exists_mul_left_ne_zero {K A : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] {τ : A →ₗ[K] K} (h : τ.IsNondegenerateTrace) {a : A} (ha : a ≠ 0) :
    ∃ b : A, τ (b * a) ≠ 0 := by
  obtain ⟨b, hb⟩ := h.2 a ha
  exact ⟨b, by rwa [← h.1 a b]⟩

/-- A trace is non-degenerate exactly when `a ↦ tr(a ·)` is an injective map from `A` to its
dual. -/
theorem isNondegenerateTrace_iff_injective {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (τ : A →ₗ[K] K) :
    τ.IsNondegenerateTrace ↔
      τ.IsAlgebraTrace ∧ Function.Injective ((LinearMap.mul K A).compr₂ τ) := by
  refine and_congr_right fun _ => ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h a ha
    by_contra h0
    obtain ⟨b, hb⟩ := h a h0
    exact hb (by simpa using LinearMap.congr_fun (LinearMap.mem_ker.1 ha) b)
  · intro h a ha
    by_contra hb
    exact ha (h a (LinearMap.mem_ker.2 (LinearMap.ext fun b => by
      simpa using not_not.1 ((not_exists.1 hb) b))))

/-- Over a field, a non-degenerate trace on a finite-dimensional algebra identifies the algebra
with its dual space through `a ↦ tr(a ·)`. -/
theorem IsNondegenerateTrace.bijective {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {τ : A →ₗ[K] K} (h : τ.IsNondegenerateTrace) :
    Function.Bijective ((LinearMap.mul K A).compr₂ τ) := by
  have hinj := ((isNondegenerateTrace_iff_injective τ).1 h).2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := A)).symm).1 hinj⟩

/-- The matrix trace is a non-degenerate trace on the algebra of `n × n` matrices over a field. -/
theorem matrixTrace_isNondegenerateTrace (K : Type*) [Field K] (n : Type*) [Fintype n]
    [DecidableEq n] : (Matrix.traceLinearMap n K K).IsNondegenerateTrace := by
  refine ⟨fun a b => Matrix.trace_mul_comm a b, fun a ha => ?_⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, a i j ≠ 0 := by
    by_contra h
    exact ha (Matrix.ext fun i j => not_not.1 fun hij => h ⟨i, j, hij⟩)
  refine ⟨Matrix.single j i 1, ?_⟩
  rw [Matrix.traceLinearMap_apply, Matrix.trace_mul_single]
  simpa using hij

/-- The zero functional on `ℚ` is a trace, but it is degenerate. -/
theorem zero_not_isNondegenerateTrace : ¬ (0 : ℚ →ₗ[ℚ] ℚ).IsNondegenerateTrace := by
  rintro ⟨-, h⟩
  obtain ⟨b, hb⟩ := h 1 one_ne_zero
  exact hb rfl

/-- On `ℚ × ℚ` the sum of the coordinates is a non-degenerate trace. -/
theorem fst_add_snd_isNondegenerateTrace :
    (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).IsNondegenerateTrace := by
  refine ⟨isAlgebraTrace_of_comm _, fun a ha => ?_⟩
  by_cases h1 : a.1 = 0
  · refine ⟨(0, 1), ?_⟩
    have h2 : a.2 ≠ 0 := fun h2 => ha (Prod.ext h1 h2)
    simpa using h2
  · exact ⟨(1, 0), by simpa using h1⟩

/-- On the dual numbers `ℚ[ε]` the coefficient of `ε` is a non-degenerate trace, whereas the
constant coefficient is a trace that is degenerate: it vanishes on the ideal `(ε)`. -/
theorem dualNumber_snd_isNondegenerateTrace_and_fst_not :
    (TrivSqZeroExt.sndHom ℚ ℚ).IsNondegenerateTrace ∧
      ¬ (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.IsNondegenerateTrace := by
  refine ⟨⟨isAlgebraTrace_of_comm _, fun a ha => ?_⟩, ?_⟩
  · by_cases h1 : a.fst = 0
    · refine ⟨1, ?_⟩
      have h2 : a.snd ≠ 0 := fun h2 => ha (TrivSqZeroExt.ext h1 h2)
      simpa using h2
    · exact ⟨DualNumber.eps, by simpa using h1⟩
  · rintro ⟨-, h⟩
    obtain ⟨b, hb⟩ := h DualNumber.eps fun h0 => by
      simpa using congrArg TrivSqZeroExt.snd h0
    exact hb (by simp)

/-- On the `2 × 2` rational matrices the functional `a ↦ a₀₀ + 2 a₁₁` is not a trace, hence not a
non-degenerate trace, although it satisfies the separation condition. -/
theorem weightedDiagonal_not_isNondegenerateTrace :
    ¬ (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2) +
      (2 : ℚ) • Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (1 : Fin 2)).IsNondegenerateTrace := by
  rintro ⟨h, -⟩
  have := h (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  simp [Matrix.single_mul_single_same] at this

end NondegenerateTraceSanity

end
