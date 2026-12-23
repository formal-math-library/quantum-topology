/-
Constant singular simplices and the values of constant cochains on them.
-/
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Constant simplices and constant cochains

The constant singular simplices at a point give the simplest chains with a boundary that can be
written down in any space: the boundary of the constant `2`-simplex is the constant
`1`-simplex.  With the constant cochains they give explicit values of cochains on chains and on
boundaries, for tests of notions that pair cochains with chains.

## Main definitions and results

* `FiniteGauge.constSimplex x n`: the constant singular `n`-simplex at the point `x`.
* `FiniteGauge.singularChainBoundary_single_constSimplex_two`: the boundary of the constant
  `2`-simplex is the constant `1`-simplex.
* `FiniteGauge.chainPhase_const_single`: the constant cochain with the value `ζ` has the value
  `ζ` on every simplex.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace FiniteGauge

variable {X : Type} [TopologicalSpace X]

/-- The constant singular `n`-simplex at the point `x`. -/
def constSimplex (x : X) (n : ℕ) : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  SingularSimplex.ofMap (ContinuousMap.const _ x)

/-- Every face of a constant simplex is the constant simplex one dimension lower. -/
theorem δ_constSimplex (x : X) (n : ℕ) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (constSimplex x (n + 1)) = constSimplex x n :=
  rfl

/-- The boundary of the constant `2`-simplex is the constant `1`-simplex: of its three faces,
all equal, two cancel. -/
theorem singularChainBoundary_single_constSimplex_two (x : X) :
    singularChainBoundary X 2 (Finsupp.single (constSimplex x 2) 1) =
      Finsupp.single (constSimplex x 1) 1 := by
  simp only [singularChainBoundary, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, δ_constSimplex]
  change ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (constSimplex x 1) (1 : ℤ) = _
  rw [Fin.sum_univ_three]
  simp

/-- The constant chain at a point is not zero. -/
theorem single_constSimplex_ne_zero (x : X) (n : ℕ) :
    (Finsupp.single (constSimplex x n) 1 : singularChain X n) ≠ 0 := fun h =>
  one_ne_zero (Finsupp.single_eq_zero.1 h)

/-- The constant cochain with the value `ζ` has the value `ζ` on every simplex. -/
theorem chainPhase_const_single (ζ : Circle) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    chainPhase (fun _ => Additive.ofMul ζ) (Finsupp.single σ 1) = ζ := by
  unfold chainPhase
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- The complex number `i` as an element of the circle group. -/
def circleI : Circle :=
  ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

/-- The element `i` of the circle group is not `1`. -/
theorem circleI_ne_one : circleI ≠ 1 := fun h => by
  have h2 : (Complex.I : ℂ) = 1 := congrArg (fun z : Circle => (z : ℂ)) h
  have h3 := congrArg Complex.re h2
  simp at h3

/-- The square of the element `i` of the circle group is not `1`. -/
theorem circleI_mul_self_ne_one : circleI * circleI ≠ 1 := fun h => by
  have h2 : (Complex.I * Complex.I : ℂ) = 1 := congrArg (fun z : Circle => (z : ℂ)) h
  rw [Complex.I_mul_I] at h2
  norm_num at h2

end FiniteGauge
