/-
The q-series of a plumbing tree by contour integrals.
-/
import Canon.Lemmas.Plumbing.PrincipalValue
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The q-series of a plumbing by contour integrals

The series `Ẑ_a(q)` of a negative definite plumbing tree is an integral over unit circles, one for
each vertex, of a rational function with poles on the circles times a theta function; the value is a
principal value.  `Plumbing.Graph.zhatCoeff` computes its coefficients with formal expansions.  Here
they are the integrals themselves.

## Main definitions

* `ContourFormula.principalValue`: the average of the integrals over a slightly larger and a
  slightly smaller circle.

## Main results

* `ContourFormula.principalValue_vertex`: the integral at one vertex.
* `ContourFormula.zhatCoeff_eq_principalValue`: the coefficients of `Ẑ_a(q)`.
-/

open Complex Plumbing

open scoped Real

namespace Checks.ContourFormula

/-- The principal value of an integral over the unit circle: the average of the integrals over the
circles of radius `1 + ε` and `1 - ε`. -/
noncomputable def principalValue (ε : ℝ) (f : ℂ → ℂ) : ℂ :=
  ((∮ z in C(0, 1 + ε), f z) + ∮ z in C(0, 1 - ε), f z) / 2

/-- **The coefficient at a vertex is a principal value**: `∮ dz / (2πiz) (z - 1/z)^(2 - d) z^l`. -/
theorem principalValue_vertex (d : ℕ) (l : ℤ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    principalValue ε (fun z ↦ (z - z⁻¹) ^ (2 - d : ℤ) * z ^ l / (2 * π * I * z)) =
      (-1) ^ d * (vertexCoeff d l : ℂ) := by
  have h : vertexCoeff d l = (-1) ^ d * vertexCoeff d (-l) := by
    rw [← vertexCoeff_neg, neg_neg]
  have hsq : ((-1 : ℂ) ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [principalValue, circleIntegral_expansionCoeff _ _ false (by linarith) (by simpa),
    circleIntegral_expansionCoeff _ _ true (by linarith) (by simpa), h,
    vertexCoeff_eq_half_expansionCoeff]
  push_cast
  linear_combination (-1 / 2 : ℂ) * ((expansionCoeff (2 - d) true (-l) : ℂ) +
    expansionCoeff (2 - d) false (-l)) * hsq

/-- The degrees of a plumbing graph add up to an even number. -/
theorem even_sum_degree {s : ℕ} (Γ : Graph s) : Even (∑ v, Γ.degree v) := by
  classical
  have h (v : Fin s) : Γ.degree v = Γ.graph.degree v := by
    rw [Graph.degree, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree]
  simp only [h, Γ.graph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

/-- **The series `Ẑ_a(q)` of a plumbing by contour integrals**: the coefficient of `q ^ e` is
`(-1)^π` times the sum, over the vectors `ℓ = a + 2 M n` of exponent `e`, of the principal values of
`∮ ∏ dz_v / (2πi z_v) (z_v - 1 / z_v)^(2 - deg v) z_v^(ℓ_v)`. -/
theorem zhatCoeff_eq_principalValue {s : ℕ} (Γ : Graph s) (a : Fin s → ℤ) (e : ℚ) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) :
    (Γ.zhatCoeff a e : ℂ) = (-1) ^ (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
      ∑ᶠ n : Fin s → ℤ, if Γ.zhatExponent (a + 2 • Γ.linkingMatrix.mulVec n) = e then
        ∏ v, principalValue ε (fun z ↦ (z - z⁻¹) ^ (2 - Γ.degree v : ℤ) *
          z ^ (a + 2 • Γ.linkingMatrix.mulVec n) v / (2 * π * I * z)) else 0 := by
  have hprod (l : Fin s → ℤ) : ∏ v, principalValue ε (fun z ↦ (z - z⁻¹) ^ (2 - Γ.degree v : ℤ) *
      z ^ l v / (2 * π * I * z)) = ((∏ v, vertexCoeff (Γ.degree v) (l v) : ℚ) : ℂ) := by
    simp only [principalValue_vertex _ _ h0 h1, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, (even_sum_degree Γ).neg_one_pow, one_mul]
    push_cast
    rfl
  simp only [hprod]
  rw [Graph.zhatCoeff, Rat.cast_mul]
  congr 1
  · push_cast
    rfl
  · refine ((algebraMap ℚ ℂ).toAddMonoidHom.map_finsum_of_injective
      (algebraMap ℚ ℂ).injective _).trans (finsum_congr fun n ↦ ?_)
    split_ifs
    · rfl
    · exact Rat.cast_zero

end Checks.ContourFormula
