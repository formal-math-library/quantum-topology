/-
Constant cochains of degree one: their coboundary and their values on boundaries of simplices.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.ConstantSimplexPhase

/-!
# The coboundary of a constant cochain of degree one

The constant cochain of degree `1` with the value `ζ` in the circle group has as coboundary the
cochain with the value `ζ` on every singular `2`-simplex: of the three faces, two cancel.  So
the value of the constant cochain on a chain is multiplied by `ζ` when the boundary of a
`2`-simplex is added.  The pull-back of a constant cochain is the constant cochain.  These give
cocycles with explicit values on every space, for tests.

## Main results

* `FiniteGauge.singularCochainMap_const`: the pull-back of a constant cochain.
* `FiniteGauge.singularCoboundary_const_apply`: the coboundary of the constant cochain of
  degree `1`.
* `FiniteGauge.chainPhase_const_add_boundary_single`: the value on a chain plus the boundary of
  a `2`-simplex.
* `FiniteGauge.ne_circleI_inv_mul`: `i * u` is not `i⁻¹ * u`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

namespace FiniteGauge

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- The pull-back of a constant cochain is the constant cochain. -/
theorem singularCochainMap_const (g : C(X, X')) (c : Additive Circle) (n : ℕ) :
    singularCochainMap ℤ (Additive Circle) n g (fun _ => c) = fun _ => c :=
  rfl

/-- The coboundary of the constant cochain of degree `1` with the value `ζ` has the value `ζ`
on every singular `2`-simplex. -/
theorem singularCoboundary_const_apply (ζ : Circle)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    singularCoboundary ℤ X (Additive Circle) 1 (fun _ => Additive.ofMul ζ) σ =
      Additive.ofMul ζ := by
  change ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) • Additive.ofMul ζ = Additive.ofMul ζ
  rw [Fin.sum_univ_three]
  simp

/-- The value of the coboundary of the constant cochain of degree `1` with the value `ζ` on a
singular `2`-simplex is `ζ`. -/
theorem chainPhase_singularCoboundary_const_single (ζ : Circle)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    chainPhase (singularCoboundary ℤ X (Additive Circle) 1 fun _ => Additive.ofMul ζ)
      (Finsupp.single σ 1) = ζ := by
  unfold chainPhase
  rw [Finsupp.linearCombination_single, one_smul, singularCoboundary_const_apply]
  rfl

/-- The value of the constant cochain of degree `1` with the value `ζ` on a chain plus the
boundary of a singular `2`-simplex is `ζ` times its value on the chain. -/
theorem chainPhase_const_add_boundary_single (ζ : Circle) (y : singularChain X 1)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    chainPhase (fun _ => Additive.ofMul ζ)
        (HAdd.hAdd (β := singularChain X 1) y
          (singularChainBoundary X 2 (Finsupp.single σ 1))) =
      chainPhase (fun _ => Additive.ofMul ζ) y * ζ := by
  rw [chainPhase_add_right, ← chainPhase_singularCoboundary,
    chainPhase_singularCoboundary_const_single]

/-- A number of the circle group that is `i` times a number `u` is not `i⁻¹` times `u`. -/
theorem ne_circleI_inv_mul {u v : Circle} (h : v = u * circleI) : v ≠ circleI⁻¹ * u := by
  intro h'
  have e : circleI⁻¹ = circleI := mul_right_cancel ((h'.symm.trans h).trans (mul_comm _ _))
  refine circleI_mul_self_ne_one ?_
  nth_rewrite 1 [← e]
  exact inv_mul_cancel _

end FiniteGauge
