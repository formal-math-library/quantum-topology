/-
The chains of the real line as right modules over the group ring of the fundamental group of the
circle.
-/
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains.Witnesses.Basic
import Canon.Lemmas.Topology.CircleBundle

/-!
# The universal covering of the circle

The exponential map `Circle.exp : ℝ → Circle`, with the base point `0`, is a universal covering
of the circle.  The loop `t ↦ exp (2πkt)` lifts to the path `t ↦ 2πkt` from `0` to `2πk`, so
its covering transformation is the translation by `2πk`, and its class sends a singular simplex
`σ` of the line to `σ + 2πk`.
-/

universe u

open Real

noncomputable section

namespace IsUniversalCovering

attribute [local instance] Circle.locallyPathConnectedSpace

/-- The covering transformation of the class of the loop that runs `k` times counterclockwise
around the circle is the translation of the real line by `2πk`. -/
theorem deck_circle_loop (h : IsUniversalCovering Circle.exp 0 (Circle.exp 0)) (k : ℤ) :
    h.deck (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 k))) =
      Homeomorph.addRight ((k : ℝ) * (2 * π)) := by
  refine h.deck_fromPath_mk (Circle.loop 0 k) (Γ := fun t => 0 + k * t * (2 * π)) (by fun_prop)
    (fun t => rfl) (by simp) ?_ ?_
  · funext a
    simp [Circle.exp_add]
  · simp

/-- The class of the loop that runs `k` times counterclockwise around the circle sends the chain
of a singular simplex `σ` of the real line to the chain of `σ + 2πk`. -/
theorem op_of_loop_smul_simplexChain_circle (h : IsUniversalCovering Circle.exp 0 (Circle.exp 0))
    (k : ℤ) (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) :
    MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup Circle (Circle.exp 0))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 k)))) •
        h.simplexChain n σ =
      h.simplexChain n ((Homeomorph.addRight ((k : ℝ) * (2 * π)) : C(ℝ, ℝ)).comp σ) := by
  rw [op_of_smul_simplexChain, deck_circle_loop]

/-- A loop class of the circle of winding number `k` sends the chain of a singular simplex `σ`
of the real line to the chain of `σ + 2πk`. -/
theorem op_of_smul_simplexChain_circle (h : IsUniversalCovering Circle.exp 0 (Circle.exp 0))
    (g : FundamentalGroup Circle (Circle.exp 0)) (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) :
    MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup Circle (Circle.exp 0)) g) •
        h.simplexChain n σ =
      h.simplexChain n ((Homeomorph.addRight
        (((Circle.fundamentalGroupEquiv (Circle.exp 0) g).toAdd : ℤ) * (2 * π)) : C(ℝ, ℝ)).comp
          σ) := by
  have hg : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (Circle.loop 0 (Circle.fundamentalGroupEquiv (Circle.exp 0) g).toAdd)) := by
    apply (Circle.fundamentalGroupEquiv (Circle.exp 0)).injective
    rw [Circle.fundamentalGroupEquiv_loop]
    rfl
  conv_lhs => rw [hg]
  exact h.op_of_loop_smul_simplexChain_circle _ n σ

/-- The class of the loop that runs once counterclockwise around the circle moves the chain of
every singular simplex of the real line. -/
theorem op_of_loop_one_smul_simplexChain_circle_ne
    (h : IsUniversalCovering Circle.exp 0 (Circle.exp 0)) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) :
    MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup Circle (Circle.exp 0))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))) •
        h.simplexChain n σ ≠ h.simplexChain n σ := by
  intro hσ
  rw [op_of_smul_simplexChain_eq_self_iff] at hσ
  have h1 := congrArg (Circle.fundamentalGroupEquiv (Circle.exp 0)) hσ
  rw [Circle.fundamentalGroupEquiv_loop] at h1
  have h2 : Multiplicative.ofAdd (1 : ℤ) = 1 := h1.trans (map_one _)
  have h3 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h2
  exact one_ne_zero h3

end IsUniversalCovering
