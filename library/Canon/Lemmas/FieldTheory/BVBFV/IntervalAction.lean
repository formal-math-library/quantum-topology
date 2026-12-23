/-
The effective action of the interval on two fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.PointIntegral
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.ConjugatePair
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# The effective action of the interval

On the interval with two ends in the `B`-representation the action pairs the field at the right
end with the constant residual field.

## Main results

* `BVBFV.IntervalAction.effectiveAction_interval_ne_zero`
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.IntervalAction

open ConjugatePair

/-- The interval with both ends in the `B`-representation. -/
abbrev ends : PolarisedManifold 0 := IntervalModel.interval (∅ : Set IntervalModel.Ends)

/-- A graded basis of the residual fields of the interval. -/
def someBasis : GradedBasis (ResidualFields ends) := fun g =>
  haveI : ∀ p, FiniteDimensional ℝ (ends.cohomologyA p) := fun p =>
    PolarisedManifold.finiteDimensional_cohomologyA (P := ends) p
  haveI : ∀ p, FiniteDimensional ℝ (ends.cohomologyB p) := fun p =>
    PolarisedManifold.finiteDimensional_cohomologyB (P := ends) p
  haveI : Subsingleton {k : ℕ // (k : ℤ) = 1 - g} :=
    ⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩
  haveI : Subsingleton {k : ℕ // (k : ℤ) = ((0 : ℕ) : ℤ) - 1 - g} :=
    ⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩
  haveI : Module.Finite ℝ (ResidualFields ends g) := inferInstanceAs (Module.Finite ℝ
    (((k : {k : ℕ // (k : ℤ) = 1 - g}) → ends.cohomologyA k.1) ×
      ((k : {k : ℕ // (k : ℤ) = ((0 : ℕ) : ℤ) - 1 - g}) → ends.cohomologyB k.1)))
  Module.finBasis ℝ (ResidualFields ends g)

/-- The field `𝔹` that is one at the right end and zero at the left one. -/
def rightForm : (boundaryFields ends).space (Sum.inr 0) :=
  ⟨fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) z) (Fin 0)
      ((Sum.elim (fun _ => 0) (fun _ => 1) (z : IntervalModel.Ends)) : ℝ),
    fun _ => contDiffOn_const.congr fun u _ => congrArg _ (Subsingleton.elim u 0),
    fun z hz => absurd (Set.notMem_empty z) hz⟩

/-- The residual field of the constant one. -/
def constantField : (stateFields ends).Point :=
  leftPoint (boundaryFields ends) (residualA ends 0 (ends.classA 0 IntervalModel.constantOne))

/-- On the interval the action of the two fields does not vanish, so the perturbative state is
not the constant `T`. -/
theorem effectiveAction_interval_ne_zero :
    effectiveAction IntervalModel.gauge [⟨Sum.inr (Sum.inr 0), rightForm⟩, constantField] ≠ 0 := by
  have hrep : IntervalModel.repA 0 (ends.classA 0 IntervalModel.constantOne) =
      IntervalModel.constantOne := by
    show IntervalModel.valueClass _ • IntervalModel.constantOne = _
    rw [IntervalModel.valueClass_classA]
    exact one_smul ℝ _
  simp only [effectiveAction, orderedAction, constantField, leftPoint]
  rw [finsum_eq_single _ (⟨0, by norm_num⟩ : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))})
    fun k hk => absurd (Subtype.ext (show k.1 = 0 by have := k.2; omega)) hk]
  have hx : ((residualA ends 0) (ends.classA 0 IntervalModel.constantOne)).1 ⟨0, by norm_num⟩ =
      ends.classA 0 IntervalModel.constantOne := by
    exact Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))} =>
      ends.cohomologyA k.1) ⟨0, by norm_num⟩ _
  rw [mul_zero, add_zero, hx]
  show (1 : ℝ) * 1 * boundaryWedgeIntegral rightForm.1 (Manifold.pullback (𝓡 0) (𝓡∂ 0 + 1)
    ends.incl (IntervalModel.repA 0 (ends.classA 0 IntervalModel.constantOne)).1.1) ≠ 0
  rw [hrep, one_mul, one_mul, boundaryWedgeIntegral]
  let _ : Fintype ends.N := inferInstanceAs
    (Fintype (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
  rw [Manifold.integral_eq_sum_of_dim_zero]
  have hw : ∀ x : ends.N, Manifold.wedgeForms rightForm.1
      (Manifold.pullback (𝓡 0) (𝓡∂ 0 + 1) ends.incl IntervalModel.constantOne.1.1) x ![] =
        rightForm.1 x ![] := by
    intro x
    refine (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
    have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
    simp only [Manifold.WedgeAlgebra.altSum]
    rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin (0 + 0)))]
    simp [rightForm, Manifold.pullback, IntervalModel.constantOne]
    exact mul_one _
  simp only [hw]
  refine ne_of_eq_of_ne (Fintype.sum_eq_single
    (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)) : IntervalModel.Ends) ?_) ?_
  swap
  · refine mul_ne_zero ?_ ?_
    · unfold Manifold.frameSign
      split_ifs <;> norm_num
    · show (1 : ℝ) ≠ 0
      exact one_ne_zero
  · rintro (z | z) hz
    · exact mul_eq_zero_of_right _ rfl
    · exact absurd (congrArg Sum.inr (Subsingleton.elim z 0)) hz

/-- Without residual fields the quantum operator of the interval kills every formal functional:
its boundary has no forms of positive degree. -/
theorem quantumOperator_eq_zero_of_ends
    (b : ∀ g h, noFields g →ₗ[ℝ] noFields h →ₗ[ℝ] ℝ) (ħ : ℝ)
    {f : List (fields ends noFields).Point → ℂ}
    (hform : f ∈ formalFunctionals (fields ends noFields) ℂ) :
    quantumOperator b ħ f = 0 := by
  have h0 : ∀ (pre post : List (fields ends noFields).Point) (i : (fields ends noFields).Index),
      f (pre ++ ⟨i, 0⟩ :: post) = 0 := fun pre post i => by
    simpa using hform.2.1 pre post i 0 0
  have hΩ : ∀ (l pre : List (fields ends noFields).Point),
      derivationAux (boundaryDerivative ends) (f) pre l = 0 := by
    intro l
    induction l with
    | nil => intro pre; rfl
    | cons x l ih =>
      intro pre
      show _ * _ + derivationAux _ (f) _ l = 0
      rw [ih, add_zero, List.sum_eq_zero fun z hz => ?_, mul_zero]
      obtain ⟨⟨j, w⟩, hy, rfl⟩ := List.mem_map.1 hz
      have hw : w = 0 := by
        obtain ⟨i, v⟩ := x
        rcases i with i | q | q
        · simp [GradedMap.apply, boundaryDerivative] at hy
        all_goals
          simp only [GradedMap.apply, boundaryDerivative, List.map_cons, List.map_nil,
            List.mem_singleton] at hy
          cases hy
          refine Subtype.ext (funext fun p => ?_)
          ext u
          exact ContinuousAlternatingMap.map_coord_zero _ 0 (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
      rw [hw]
      exact h0 pre l j
  have hΔ : laplacian b (f) = 0 := by
    funext l
    have : ∀ (g : ℤ) (v : noFields g) (w : noFields (-1 - g)),
        f (leftPoint (boundaryFields ends) w :: leftPoint (boundaryFields ends) v :: l) = 0 :=
      fun g v w => by
        rw [Subsingleton.elim w 0]
        exact h0 [] (leftPoint (boundaryFields ends) v :: l) (Sum.inl ⟨-1 - g⟩)
    simp [laplacian, this]
  funext l
  simp [quantumOperator, abelianBoundaryOperator_eq ends ħ hform, derivation, hΩ, hΔ]

end BVBFV.IntervalAction

end
