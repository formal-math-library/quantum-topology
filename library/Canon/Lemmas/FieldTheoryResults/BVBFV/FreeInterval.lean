/-
The graphs of the free theory on the interval with two residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GradedLinearMap
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.SegmentState
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.Lemmas.FieldTheoryResults.BVBFV.TorsionMonomial

/-!
# The free theory on the interval

On the interval relative to its left end the residual fields `t` and `dt` have an action.  For the
theory without vertices the sum over graphs is one without fields, zero on these residual fields and
the propagator on a `𝔹`-field and an `𝔸`-field at the ends.

## Main definitions

* `FieldTheoryResults.BVBFV.FreeInterval.free`: the theory without vertices.
* `FieldTheoryResults.BVBFV.FreeInterval.fields`: the residual fields `t` and `dt`.
* `FieldTheoryResults.BVBFV.FreeInterval.nothing`: the interval without residual fields.
* `FieldTheoryResults.BVBFV.FreeInterval.coordinates`: the coordinates of `t` and of the dual of `dt`.
* `FieldTheoryResults.BVBFV.FreeInterval.ends`: a `𝔹`-field and an `𝔸`-field.
-/

open scoped Manifold ContDiff
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.FreeInterval

open _root_.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV

/-- The theory with one component and without vertices. -/
def free {n : ℕ} (P : PolarisedManifold n) : BFLikeTheory n P.M (1 : Unit → ℤ) where
  Monomial := Empty
  arity := Empty.elim
  field t := t.elim
  coeffDegree := Empty.elim
  coeff t := t.elim
  degree_eq t := t.elim
  isSmooth t := t.elim
  closed t := t.elim
  masterEquation _ _ _ _ := rfl

instance {n : ℕ} {P : PolarisedManifold n} : IsEmpty (free P).toInteraction.Monomial :=
  inferInstanceAs (IsEmpty Empty)

/-- Its sum over graphs has order zero in the vertex variable. -/
theorem graphSum_eq_C {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
    (l : List (W.fields Unit).Point) :
    W.graphSum (free P) l = PowerSeries.C (PowerSeries.coeff 0 (W.graphSum (free P) l)) := by
  ext k : 1
  rcases k with _ | k
  · simp
  · rw [ResidualSpace.graphSum_eq_feynmanState, FreeModel.coeff_feynmanState_succ,
      PowerSeries.coeff_C, if_neg k.succ_ne_zero]

/-- Without fields it is one. -/
theorem graphSum_nil {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) :
    W.graphSum (free P) [] = 1 := by
  rw [graphSum_eq_C, ResidualSpace.graphSum_eq_feynmanState, coeff_zero_feynmanState_empty, map_one]

/-- The residual fields `t` and `dt` on the interval. -/
abbrev fields : ResidualSpace (interval leftEnd) :=
  IntervalWitness.residual

/-- The interval without residual fields. -/
abbrev nothing : ResidualSpace (interval leftEnd) :=
  ResidualSpace.ofBases IntervalWitness.acyclicBases

instance : IsEmpty nothing.Res :=
  inferInstanceAs (IsEmpty IntervalWitness.acyclicBases.gaugeData.Res)

/-- Every space of residual fields on the interval has a reduction to it. -/
theorem isResidualReduction_nothing (W : ResidualSpace (interval leftEnd))
    (M : Bool → nothing.Res → W.Res → ℝ) : IsResidualReduction W nothing M :=
  ⟨fun _ t => isEmptyElim t, fun t => isEmptyElim t, fun t => isEmptyElim t,
    fun u => isEmptyElim u, fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).1 _ _,
    fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).2 _ _⟩

/-- The torsion of the interval relative to its left end is one. -/
theorem isTorsionMonomial_one : IsTorsionMonomial IntervalWitness.acyclicBases.basisA 1 :=
  isTorsionMonomial_iff.2 ⟨IntervalEdge.bettiOne, IntervalWitness.acyclicClasses, 1,
    IntervalWitness.acyclicClasses_match, IntervalWitness.isRelativeTorsion_acyclic, by
      simp [IntervalEdge.bettiOne, phase, phaseExponent]⟩

/-- The coordinate of `t` and that of the dual of `dt`. -/
def coordinates : List (fields.fields Unit).Point :=
  [⟨Sum.inl (true, (), (0 : Fin 2)), (1 : ℝ)⟩, ⟨Sum.inl (false, (), (1 : Fin 2)), (1 : ℝ)⟩]

/-- The action of these two coordinates is one. -/
theorem actionCoefficient_coordinates : fields.actionCoefficient (ι := Unit)
    (true, (), (0 : Fin 2)) (false, (), (1 : Fin 2)) = 1 := by
  have h0 : fields.deg (0 : Fin 2) = 0 := rfl
  have h1 : fields.deg (1 : Fin 2) = 1 := rfl
  have hd : fields.differential (0 : Fin 2) (1 : Fin 2) = 1 :=
    IntervalWitness.residualDifferential_zero.2
  simp [ResidualSpace.actionCoefficient, koszulSign, h0, h1, hd]

/-- On residual fields alone the sum over graphs is zero. -/
theorem graphSum_coordinates : fields.graphSum (free _) coordinates = 0 := by
  rw [graphSum_eq_C, ResidualSpace.graphSum_eq_feynmanState]
  exact (congrArg PowerSeries.C (coeff_zero_eq_zero_of_residual _ _ (List.cons_ne_nil _ _)
    (by simp [CompositeIndex.block?]))).trans (map_zero _)

/-- A `𝔹`-field at the right end and an `𝔸`-field at the left end. -/
def ends (W : ResidualSpace (interval leftEnd)) (β : sideForms 0 (interval leftEnd).N leftEndᶜ 0)
    (α : sideForms 0 (interval leftEnd).N leftEnd 0) : List (W.fields Unit).Point :=
  [SegmentGluing.boundaryField W.gaugeData false β, SegmentGluing.boundaryField W.gaugeData true α]

/-- On these the sum over graphs is the propagator between the ends. -/
theorem graphSum_ends (β : sideForms 0 (interval leftEnd).N leftEndᶜ 0)
    (α : sideForms 0 (interval leftEnd).N leftEnd 0) :
    fields.graphSum (free _) (ends fields β α) = PowerSeries.C (hbarMonomial (-Complex.I *
      ((β.1 (Sum.inr 0 : Ends) ![] : ℂ) * (α.1 (Sum.inl 0 : Ends) ![] : ℂ))) (-1)) := by
  classical
  let : Fintype (interval leftEnd).N := inferInstanceAs (Fintype Ends)
  rw [graphSum_eq_C, ResidualSpace.graphSum_eq_feynmanState, ends]
  refine congrArg PowerSeries.C ((SegmentGluing.coeff_zero_state_pair
    (G := fields.gaugeData) (free (interval leftEnd)).toInteraction β α _ _).trans ?_)
  refine congrArg (hbarMonomial · (-1)) ((congrArg (-Complex.I * ·) (SegmentGluing.sum_ends β α
    fun z z' => (fields.propagator ((interval leftEnd).incl z,
      (interval leftEnd).incl z') ![] : ℂ))).trans ?_)
  have h : fields.propagator ((interval leftEnd).incl (Sum.inr 0 : Ends),
      (interval leftEnd).incl (Sum.inl 0 : Ends)) ![] = -1 := by
    show IntervalWitness.residualKernel ((1 : unitInterval), (0 : unitInterval)) = -1
    simp [IntervalWitness.residualKernel, Manifold.IntervalForms.stepAffine]
    norm_num
  rw [h]
  push_cast
  ring

/-- The exponential of a quadratic function times another function, on two variables. -/
theorem mul_exponential_pair {W : GradedSpace.{0}} {f : List W.Point → StateRing} (h0 : f [] = 0)
    (h1 : ∀ a, f [a] = 0) (g : List W.Point → StateRing) (a b : W.Point) :
    mul (exponential f h0) g [a, b] = g [a, b] + f [a, b] * g [] := by
  rw [exponential_eq_exp]
  simp [exp, pow, mul, splits, one, Finset.sum_range_succ, h1, GradedSpace.listDegree, koszulSign,
    add_comm]

end FieldTheoryResults.BVBFV.FreeInterval
