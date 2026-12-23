import Canon.KZ.ReducedSolutionOn
import Canon.KZ.ReducedEquation.Sanity
import Canon.Lemmas.KZ.NormalisedSolutions
import Canon.Lemmas.KZ.WordCoeff

/-!
# Tests for the solutions of the reduced Knizhnik–Zamolodchikov equation on an open set

* The domain: a solution lives on an open set without the singular points `0` and `1`; it
  restricts to smaller open sets; on the domain `|z| < 1`, `|z - 1| < 1` the solutions are those
  of `KZ.IsSolution`, among them the two normalised solutions `KZ.IsSolutionAtZero` and
  `KZ.IsSolutionAtOne`.
* The equation, coefficient by coefficient: every coefficient of a solution is holomorphic; the
  constant term is locally constant; the coefficient of a word with first letter `A` has the
  derivative `1 / z` times the coefficient of the rest of the word, and with first letter `B`
  the derivative `1 / (z - 1)` times that coefficient.
* Examples: the function zero is a solution, the constant function `1` is not; on the domain
  between the singular points there is a solution with constant term `1`, and every solution is
  the solution normalised at `0` times a constant series on the right.
* The product: a solution times a constant series on the right is a solution; a constant series
  times a solution need not be one.
-/

namespace KZ

namespace ReducedSolutionOnSanity

open KZAssociator

variable {U V : Set ℂ} {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}

/-- On the domain `|z| < 1`, `|z - 1| < 1` between the singular points, the solutions of the
reduced equation are those of `KZ.IsSolution`, the equation of the two normalised solutions. -/
theorem isReducedSolutionOn_lens_iff : IsReducedSolutionOn lens G ↔ IsSolution G :=
  ⟨fun h => h.2.2.2, fun h => ⟨KZAssociator.isOpen_lens, zero_notMem_lens, one_notMem_lens, h⟩⟩

/-- A solution normalised at `0` is a solution on the domain between the singular points. -/
theorem isReducedSolutionOn_of_isSolutionAtZero (h : IsSolutionAtZero G) :
    IsReducedSolutionOn lens G :=
  isReducedSolutionOn_lens_iff.2 h.1

/-- A solution normalised at `1` is a solution on the domain between the singular points. -/
theorem isReducedSolutionOn_of_isSolutionAtOne (h : IsSolutionAtOne G) :
    IsReducedSolutionOn lens G :=
  isReducedSolutionOn_lens_iff.2 h.1

/-- A solution on `U` is a solution on every open subset of `U`. -/
theorem mono (h : IsReducedSolutionOn U G) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsReducedSolutionOn V G :=
  ⟨hV, fun h0 => h.2.1 (hVU h0), fun h1 => h.2.2.1 (hVU h1), fun z hz => h.2.2.2 z (hVU hz)⟩

/-- The function zero is not a solution on a disc around the singular point `0`, where the
equation is not defined. -/
theorem not_isReducedSolutionOn_ball_zero :
    ¬ IsReducedSolutionOn (Metric.ball (0 : ℂ) 2⁻¹)
      fun _ => (0 : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :=
  fun h => h.2.1 (Metric.mem_ball_self (by norm_num))

/-- The function zero is not a solution on a disc around the singular point `1`. -/
theorem not_isReducedSolutionOn_ball_one :
    ¬ IsReducedSolutionOn (Metric.ball (1 : ℂ) 2⁻¹)
      fun _ => (0 : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :=
  fun h => h.2.2.1 (Metric.mem_ball_self (by norm_num))

/-- The function zero is not a solution on a one-point set, which is not open. -/
theorem not_isReducedSolutionOn_singleton :
    ¬ IsReducedSolutionOn {(2⁻¹ : ℂ)}
      fun _ => (0 : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :=
  fun h => not_isOpen_singleton (2⁻¹ : ℂ) h.1

/-- Every coefficient of a solution is holomorphic on the open set. -/
theorem differentiableOn_wordCoeff (h : IsReducedSolutionOn U G) (w : FreeMonoid (Fin 2)) :
    DifferentiableOn ℂ (fun t => wordCoeff w (G t)) U :=
  fun z hz => (h.2.2.2 z hz w).differentiableAt.differentiableWithinAt

/-- Every coefficient of a solution is analytic on the open set. -/
theorem analyticOnNhd_wordCoeff (h : IsReducedSolutionOn U G) (w : FreeMonoid (Fin 2)) :
    AnalyticOnNhd ℂ (fun t => wordCoeff w (G t)) U :=
  (differentiableOn_wordCoeff h w).analyticOnNhd h.1

/-- The constant term of a solution has the derivative zero. -/
theorem hasDerivAt_wordCoeff_one (h : IsReducedSolutionOn U G) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun t => wordCoeff 1 (G t)) 0 z := by
  have h1 := h.2.2.2 z hz 1
  rwa [wordCoeff_one_smul_gen_add_mul] at h1

/-- **The equation, word by word.** In a solution the coefficient of a word `i v` with first
letter `i` has the derivative `1 / z` times the coefficient of `v` if the first letter is `A`,
and `1 / (z - 1)` times the coefficient of `v` if it is `B`: the coefficients are iterated
integrals of the two forms `dz / z` and `dz / (z - 1)`, read off the word from the left. -/
theorem hasDerivAt_wordCoeff_of_mul (h : IsReducedSolutionOn U G) {z : ℂ} (hz : z ∈ U)
    (i : Fin 2) (v : FreeMonoid (Fin 2)) :
    HasDerivAt (fun t => wordCoeff (FreeMonoid.of i * v) (G t))
      ((if i = 0 then z⁻¹ else (z - 1)⁻¹) * wordCoeff v (G z)) z := by
  have h1 := h.2.2.2 z hz (FreeMonoid.of i * v)
  rwa [wordCoeff_of_mul_smul_gen_add_mul] at h1

/-- In a solution the coefficient of the one-letter word `A` has the derivative `c / z` and the
coefficient of the one-letter word `B` the derivative `c / (z - 1)`, where `c` is the constant
term: the variable `A` belongs to the singular point `0` and `B` to the singular point `1`,
with `z - 1` and not `1 - z` in the denominator. -/
theorem hasDerivAt_wordCoeff_of (h : IsReducedSolutionOn U G) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun t => wordCoeff (FreeMonoid.of 0) (G t)) (z⁻¹ * wordCoeff 1 (G z)) z ∧
      HasDerivAt (fun t => wordCoeff (FreeMonoid.of 1) (G t))
        ((z - 1)⁻¹ * wordCoeff 1 (G z)) z := by
  have h0 := hasDerivAt_wordCoeff_of_mul h hz 0 1
  have h1 := hasDerivAt_wordCoeff_of_mul h hz 1 1
  rw [mul_one, if_pos rfl] at h0
  rw [mul_one, if_neg (by decide)] at h1
  exact ⟨h0, h1⟩

/-- The function zero is a solution on every open set without the singular points. -/
theorem isReducedSolutionOn_zero (hU : IsOpen U) (h0 : (0 : ℂ) ∉ U) (h1 : (1 : ℂ) ∉ U) :
    IsReducedSolutionOn U fun _ => (0 : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) := by
  refine ⟨hU, h0, h1, fun z _ w => ?_⟩
  simp only [mul_zero, wordCoeff_zero]
  exact hasDerivAt_const z (0 : ℂ)

/-- The constant function `1` is not a solution on an open set that is not empty: the
coefficient of the word `A` in `(A / z + B / (z - 1)) 1` is `1 / z`, not zero. -/
theorem not_isReducedSolutionOn_one {z : ℂ} (hz : z ∈ U) :
    ¬ IsReducedSolutionOn U
      fun _ => (1 : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) := by
  intro h
  have h1 := (hasDerivAt_wordCoeff_of h hz).1.unique (hasDerivAt_const _ _)
  rw [wordCoeff_one_one, mul_one, inv_eq_zero] at h1
  exact h.2.1 (h1 ▸ hz)

/-- A solution times a constant series on the right is a solution. -/
theorem mul_const (h : IsReducedSolutionOn U G)
    (C : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    IsReducedSolutionOn U fun z => G z * C :=
  ⟨h.1, h.2.1, h.2.2.1, fun z hz w =>
    free_hasDerivAt_mul_const (letter 0) (letter 1) (h.2.2.2 z hz) C w⟩

/-- **A solution that is not zero exists** on the domain between the singular points: one with
constant term `1` at every point. -/
theorem exists_isReducedSolutionOn_lens :
    ∃ G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)),
      IsReducedSolutionOn lens G ∧ ∀ z ∈ lens, wordCoeff 1 (G z) = 1 := by
  refine ⟨kzG0 (letter (0 : Fin 2)) (letter 1),
    isReducedSolutionOn_of_isSolutionAtZero isSolutionAtZero_kzG0, fun z _ => ?_⟩
  have hone : (1 : FreeAlgebra ℂ (Fin 2)) = FreeAlgebra.basisFreeMonoid ℂ (Fin 2) 1 := by
    rw [FreeAlgebra.basisFreeMonoid_apply, map_one]
  rw [wordCoeff, FreeMonoid.length_one, component_zero_kzG0, hone, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- Every solution on the domain between the singular points is the solution normalised at `0`
times a constant series on the right. -/
theorem exists_eq_mul_const (h : IsReducedSolutionOn lens G)
    {G₀ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h₀ : IsSolutionAtZero G₀) :
    ∃ C : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), ∀ z ∈ lens, G z = G₀ z * C :=
  (isReducedSolutionOn_lens_iff.1 h).exists_eq_mul_const h₀

/-- **The product is `(A / z + B / (z - 1)) G`, in this order**: a constant series times a
solution, on the left, need not be a solution. For the solution `G` with constant term `1`, the
coefficient of the word `A B` in `B G` is zero, and that of `(A / z + B / (z - 1)) B G` is
`1 / z`. -/
theorem not_forall_const_mul :
    ¬ ∀ (G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))
      (C : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))),
      IsReducedSolutionOn lens G → IsReducedSolutionOn lens fun z => C * G z := by
  intro H
  obtain ⟨G, hG, hc⟩ := exists_isReducedSolutionOn_lens
  have h1 := hasDerivAt_wordCoeff_of_mul (H G (gen 1) hG) half_mem_lens 0 (FreeMonoid.of 1)
  have e : (fun t => wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 1) (gen 1 * G t)) =
      fun _ => (0 : ℂ) :=
    funext fun t => by rw [wordCoeff_of_mul_gen_mul, if_neg (by decide)]
  have e2 : wordCoeff (FreeMonoid.of 1) (gen 1 * G 2⁻¹) = 1 := by
    have h2 := wordCoeff_of_mul_gen_mul 1 1 1 (G 2⁻¹)
    rwa [mul_one, if_pos rfl, hc _ half_mem_lens] at h2
  rw [e, if_pos rfl, e2, mul_one, inv_inv] at h1
  exact two_ne_zero (h1.unique (hasDerivAt_const _ _))

end ReducedSolutionOnSanity

end KZ
