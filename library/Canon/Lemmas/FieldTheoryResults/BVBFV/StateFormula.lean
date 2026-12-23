/-
The state of a BF-like theory by connected graphs, their automorphisms and their loops.
-/
import Canon.Lemmas.Supplements.BVBFV.GraphAutomorphisms
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateExponential

/-!
# The formula of the source for the state

Cattaneo, Mnev and Reshetikhin write the state of a BF-like theory, up to its torsion, as the
exponential of `(i/ħ) ∑ (-iħ) ^ loops(Γ) / |Aut Γ| ∫ ω_Γ`, a sum over the connected oriented graphs
`Γ`.  The state of the library is this exponential.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.loops`: the number of loops of a connected graph.
* `FieldTheoryResults.BVBFV.ResidualSpace.loopParity`: the exponent of the sign of its constants.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.graphWeight_eq_loops`: the weight of a graph by its loops.
* `FieldTheoryResults.BVBFV.ResidualSpace.state_eq_exp_loops`: **the formula for the state.**

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV BVBFV.FeynmanGraph Supplements QuantisationTheory.BVBFV
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpace

section

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W : ResidualSpace P}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}

/-- The number of loops of a connected graph: one more than the number of edges minus that of
vertices, where each letter of a composite boundary field counts as a vertex. -/
def loops (Γ : FeynmanGraph V k (boundaryWord l)) : ℤ :=
  Γ.edges.length + 1 - k - ∑ b, ((boundaryWord l b).2.length : ℤ)

/-- The exponent of the sign that the constants of a graph contribute: those of the edges and of the
boundary vertices. -/
def loopParity (Γ : FeynmanGraph V k (boundaryWord l)) : ℕ :=
  n * (Γ.edges.length + ∑ b, if (boundaryWord l b).1 then 0 else (boundaryWord l b).2.length) +
    (n + 1) * ∑ b, (boundaryWord l b).2.length.choose 2

/-- The constant of a boundary vertex. -/
theorem blockConstant_eq (inA : Bool) (p : ℕ) : blockConstant n inA p =
    I ^ p * (-1) ^ (n * (if inA then 0 else p) + (n + 1) * p.choose 2) := by
  rw [blockConstant, mul_comm (p.choose 2), pow_add, ← mul_assoc]
  congr 1
  cases inA
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, mul_pow, ← pow_mul, mul_comm]
  · rw [if_pos rfl, if_pos rfl, mul_zero, pow_zero, mul_one]

/-- **The weight of a graph by its loops.** -/
theorem graphWeight_eq_loops (Γ : FeynmanGraph V k (boundaryWord l)) (δ : Γ.Decoration) :
    W.graphWeight Γ δ = hbarMonomial (I * (-I) ^ loops Γ * ((-1) ^ loopParity Γ *
      configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (formValue (W.graphForm Γ δ x y) w : ℂ))) (loops Γ - 1) := by
  have h0 : (-I : ℂ) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have hI : (-I : ℂ)⁻¹ = I := by rw [inv_neg, Complex.inv_I, neg_neg]
  have h : I * (-I) ^ loops Γ = (-I) ^ Γ.edges.length *
      I ^ (k + ∑ b, (boundaryWord l b).2.length) := by
    rw [loops, sub_sub, zpow_sub₀ h0, zpow_add₀ h0, zpow_one, ← Nat.cast_sum, ← Nat.cast_add,
      zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow, hI]
    linear_combination (-(-I) ^ Γ.edges.length *
      I ^ (k + ∑ b, (boundaryWord l b).2.length)) * Complex.I_mul_I
  rw [graphWeight, h]
  congr 1
  · rw [← mul_assoc]
    congr 1
    simp only [blockConstant_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [show ((-1) ^ (n + 1) * I : ℂ) = (-1) ^ n * -I by ring, mul_pow, ← pow_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, loopParity, pow_add, mul_add,
      pow_add, pow_add, pow_add]
    ring
  · rw [loops]
    ring

end

open Classical in
/-- **The formula for the state `FieldTheoryResults.BVBFV.ResidualSpace.state`**: up to its torsion it is the
exponential of the action on residual fields and of `(i/ħ) ∑ (-iħ) ^ loops(Γ) / |Aut Γ| ∫ ω_Γ`.
The sum runs over the isomorphism classes of connected graphs, with the sign `(-1) ^ loopParity(Γ)`
of the constants at the edges and at the boundary vertices. -/
theorem state_eq_exp_loops {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} [Fintype ι]
    [DecidableEq ι] (W : ResidualSpace P) (V : BFLikeTheory (n + 1) P.M (1 : ι → ℤ))
    {S : List (W.fields ι).Point → StateRing}
    (hS : ∀ l k, PowerSeries.coeff k (S l) =
      ∑ c : Quotient (isomorphismSetoid
          (toFeynmanDiagram : FeynmanGraph V k (boundaryWord l) → FeynmanDiagram V k _)),
        if c.out.IsConnected then
          (Nat.card (FeynmanDiagram.Iso c.out.toFeynmanDiagram c.out.toFeynmanDiagram) : ℂ)⁻¹ •
            ∑ Γ : FeynmanGraph V k (boundaryWord l),
              Nat.card {φ : FeynmanDiagram.Iso c.out.toFeynmanDiagram Γ.toFeynmanDiagram //
                φ.vertex = 1} • ∑ δ : Γ.Decoration,
                  hbarMonomial (I * (-I) ^ loops Γ * ((-1) ^ loopParity Γ *
                    configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
                      (formValue (W.graphForm Γ δ x y) w : ℂ))) (loops Γ - 1)
        else 0) (l : List (W.fields ι).Point) :
    W.state V.toInteraction l = (PowerSeries.exp (LaurentPolynomial ℂ)).subst (S []) *
      exp (W.residualAction + S) l := by
  have h : S = connectedGraphSum W V := by
    refine funext fun l => PowerSeries.ext fun k => ?_
    rw [hS, coeff_connectedGraphSum]
    simp only [graphWeight_eq_loops]
  rw [h]
  exact state_eq_exp W V l

end FieldTheoryResults.BVBFV.ResidualSpace
