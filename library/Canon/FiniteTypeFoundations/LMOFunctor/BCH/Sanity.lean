/-
Tests for the series `λ(x, y; r)`.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.BCH
import Canon.KashiwaraVergne.FreeLie
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHLowDegree
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHStruts
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# Tests for the series `λ(x, y; r)`

* Its term of degree `0` is `1`.
* Without trivalent vertices its term of degree `n` is `(x–r + y–r) ^ n / n!`.
* Its term of degree `1` is the sum of the struts from `x` and from `y` to `r`.
* On the interval its term of degree `2` has the ends of `x` before those of `y`.
* Its term of degree `2` is half the square of this sum plus half the tree with the legs `x`, `y`
  and `r`, the tree being the value of `exp x exp y` at second order.
* On the interval it is the exponential of the Baker–Campbell–Hausdorff series `ch(x, y)` in the
  free algebra, each letter being a chord.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace BCHSanity

open Jacobi TangleSpace TangleDiagram BCHLowDegree

/-- The term of degree `0` is the empty diagram. -/
theorem component_zero : GradedCompletion.component _ 0 bchSeries = 1 :=
  BCHLowDegree.component_zero

/-- The term of degree `1`: the struts from `x` and from `y` to `r`. -/
theorem component_one :
    GradedCompletion.component _ 1 bchSeries = colouredStrut ℚ 0 2 + colouredStrut ℚ 1 2 :=
  BCHLowDegree.component_one

/-- On the interval the term of degree `2` is `½ xx + xy + ½ yy`, the ends of `x` before those
of `y`. -/
theorem component_two_line :
    lineEquiv (GradedCompletion.component _ 2 bchSeries) =
      (2 : ℚ)⁻¹ • of ℚ lineKinds
          ((SmallDiagram.strandChord 1 (2 : Colour 3)).stack (SmallDiagram.strandChord 1 2)) +
        of ℚ lineKinds
          ((SmallDiagram.strandChord 0 (2 : Colour 3)).stack (SmallDiagram.strandChord 1 2)) +
        (2 : ℚ)⁻¹ • of ℚ lineKinds
          ((SmallDiagram.strandChord 0 (2 : Colour 3)).stack (SmallDiagram.strandChord 0 2)) :=
  BCHLowDegree.component_two_line

/-- The term of degree `2`: the square of the two struts, and half the tree with the legs `x`, `y`
and `r`, with the sign of `½ [x, y]` in the logarithm of `exp x exp y`. -/
theorem component_two :
    GradedCompletion.component _ 2 bchSeries =
      (2 : ℚ)⁻¹ • ((colouredStrut ℚ 0 2 + colouredStrut ℚ 1 2) *
          (colouredStrut ℚ 0 2 + colouredStrut ℚ 1 2) +
        of ℚ (colourKinds 3)
          ((twoChords 0 1).fuse (firstEnd 0 1) (secondEnd 0 1) Sum.inl_ne_inr)) :=
  BCHLowDegree.component_two

/-- In every degree the part without trivalent vertices is a power of the two struts. -/
theorem strutPart_component (n : ℕ) :
    LMOExamples.strutPart (colourKinds 3) (GradedCompletion.component _ n bchSeries) =
      ((n.factorial : ℚ)⁻¹) •
        (DiagramSpace.strut ℚ (0 : Colour 3) 2 + DiagramSpace.strut ℚ 1 2) ^ n :=
  LMOExamples.strutPart_component_bchSeries n

/-- A word in `x` and `y` acts on the diagrams on the interval `r`: each letter adds a chord from
its colour to `r`, whose end comes before all others on `r`. -/
def wordAction : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] Module.End ℚ (TangleSpace ℚ lineKinds) :=
  FreeAlgebra.lift ℚ fun i => stack ℚ lineKinds lineKinds_free
    (of ℚ lineKinds (SmallDiagram.strandChord (i.castSucc : Colour 3) 2))

/-- **The series is the exponential of the Baker–Campbell–Hausdorff series** `ch(x, y)`: on the
interval `r` its term of degree `n` is that of `exp (ch(x, y))`, with a chord for each letter. -/
theorem lineEquiv_component (n : ℕ) :
    lineEquiv (GradedCompletion.component _ n bchSeries) =
      wordAction (GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) n
        (GradedCompletion.exp (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))))
          (of ℚ lineKinds (TangleDiagram.empty _)) := by
  have hpow (i : Fin 2) (n : ℕ) (v : TangleSpace ℚ lineKinds) :
      wordAction (FreeAlgebra.ι ℚ i ^ n) v =
        stack ℚ lineKinds lineKinds_free (chordPower i.castSucc n) v := by
    rw [map_pow, wordAction, FreeAlgebra.lift_ι_apply, Module.End.pow_apply]
    induction n with
    | zero => exact (stack_empty_left ℚ lineKinds lineKinds_free v).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, chordPower, chordPower, Function.iterate_succ_apply',
        stack_assoc]
  have hexp (i : Fin 2) (n : ℕ) :
      GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) n
          (GradedCompletion.exp (KV.Ass.gen i : KV.Ass ℚ (Fin 2))) =
        (n.factorial : ℚ)⁻¹ • FreeAlgebra.ι ℚ i ^ n := by
    have hmem : FreeAlgebra.ι ℚ i ∈ FreeAlgebra.gradedPart ℚ (Fin 2) 1 := by
      have h := (KV.Ass.gen i : KV.Ass ℚ (Fin 2)).2 1
      simpa [KV.Ass.gen, PowerSeries.coeff_monomial] using h
    exact GradedCompletion.component_exp_ofHomogeneous_one
      (𝒜 := FreeAlgebra.gradedPart ℚ (Fin 2)) ⟨FreeAlgebra.ι ℚ i, hmem⟩ n
  have hch : GradedCompletion.exp (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1)) =
      GradedCompletion.exp (KV.Ass.gen 0 : KV.Ass ℚ (Fin 2)) *
        GradedCompletion.exp (KV.Ass.gen 1) := KV.exp_ch _ _
  have h : GradedCompletion.component _ n bchSeries = lineEquiv.symm (lineExponential n) :=
    GradedCompletion.component_mk ..
  rw [h, LinearEquiv.apply_symm_apply, hch, GradedCompletion.component_mul, map_sum,
    LinearMap.sum_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, lineExponential]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hexp, hexp, smul_mul_smul_comm, map_smul, map_mul, LinearMap.smul_apply,
    Module.End.mul_apply, hpow, hpow, stack_empty_right, Nat.cast_mul, mul_inv]
  rfl

end BCHSanity

end FiniteTypeFoundations

end
