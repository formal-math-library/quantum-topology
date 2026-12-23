/-
A boundary term in the master equation of Chern–Simons theory on the line.
-/
import Canon.FieldTheory.BV.LocalLInfinity.Sanity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A boundary term

The classical master equation of Chern–Simons theory on the line holds up to boundary terms, so on
arrays with compact support alone.  On a step in one argument the left-hand side is not zero.

## Main definitions

* `BVTheory.BoundaryTerm.theory`: Chern–Simons theory on the line, given by an action.
* `BVTheory.BoundaryTerm.step`: the step in the first argument.
-/

namespace BVTheory.BoundaryTerm

open scoped Manifold ContDiff Topology
open MeasureTheory Finset
open FurtherTheory.LineChernSimons FurtherNotions.ClassicalObservables

noncomputable section

instance : LInfinityTests.chernSimonsTheory.HasFiniteOrder :=
  ⟨LInfinityTests.hasFiniteOrder_lineBracket⟩

/-- Chern–Simons theory on the line, given by an action. -/
abbrev theory : ClassicalTheory 1 (EuclideanSpace ℝ (Fin 1)) :=
  toClassicalTheory LInfinityTests.chernSimonsTheory

/-- The smooth step on the line. -/
def rise (x : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.smoothTransition (x 0)

/-- The step in a ghost, times a constant ghost and a constant antifield. -/
def step : Kernel fields 3 :=
  fun y α => rise (y 0) * if α = ![component 0 0, component 0 1, component 2 2] then 1 else 0

/-- The step is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  Real.smoothTransition.contDiff.comp (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).contDiff

/-- The array of the step is smooth. -/
theorem isSmoothKernel_step : IsSmoothKernel step :=
  (Models.isSmoothKernel_iff _).2 (contDiff_pi.2 fun _ =>
    (contDiff_rise.comp (contDiff_apply _ _ _)).mul contDiff_const)

/-- The derivative of a multiple. -/
theorem lineDeriv_const_mul (a : ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : lineDeriv (fun y => a * g y) x = a * lineDeriv g x :=
  deriv_const_mul_field _

/-- The differential in the first place. -/
theorem applyAt_zero_step (y : Fin 3 → EuclideanSpace ℝ (Fin 1)) (α : Fin 3 → Fin 12) :
    applyAt 1 (E := fields) differential 0 (parity step) y α = -lineDeriv rise (y 0) *
      if α = ![component 1 0, component 0 1, component 2 2] then 1 else 0 := by
  have h1 : ∀ a : Fin 12, diffMat a (component 0 0) = if a = component 1 0 then 1 else 0 := by
    decide +kernel
  have h2 : ∀ c : Fin 12, Function.update α 0 c =
      (![component 0 0, component 0 1, component 2 2] : Fin 3 → Fin 12) ↔
        c = component 0 0 ∧ α 1 = component 0 1 ∧ α 2 = component 2 2 := fun c => by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp
  have h3 : α = ![component 1 0, component 0 1, component 2 2] ↔
      α 0 = component 1 0 ∧ α 1 = component 0 1 ∧ α 2 = component 2 2 := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp
  have h4 : ∀ c : Fin 12, (fun z => parity step (Function.update y 0 z) (Function.update α 0 c)) =
      fun z => (-(if c = component 0 0 ∧ α 1 = component 0 1 ∧ α 2 = component 2 2 then 1 else 0 :
        ℝ)) * rise z := fun c => by
    funext z
    show (-1 : ℝ) ^ fields.wordDegree (Function.update α 0 c) * (rise (Function.update y 0 z 0) *
      if Function.update α 0 c = _ then 1 else 0) = _
    rw [Function.update_self]
    by_cases h : Function.update α 0 c =
      (![component 0 0, component 0 1, component 2 2] : Fin 3 → Fin 12)
    · rw [if_pos h, if_pos ((h2 c).1 h), h]
      simp [FieldBundle.wordDegree, Fin.sum_univ_three, deg, form_component]
    · rw [if_neg h, if_neg (mt (h2 c).2 h)]
      simp
  show (-1 : ℝ) ^ _ * ∑ c, (diffMat (α 0) c : ℝ) *
    lineDeriv (fun z => parity step (Function.update y 0 z) (Function.update α 0 c)) (y 0) = _
  simp only [h4, lineDeriv_const_mul]
  rw [Finset.sum_eq_single (component 0 0) (fun c _ hc => by simp [hc]) (by simp), h1]
  by_cases h : α 0 = component 1 0 ∧ α 1 = component 0 1 ∧ α 2 = component 2 2
  · rw [if_pos (h3.2 h), if_pos h.1, if_pos ⟨rfl, h.2⟩]
    simp
  · rw [if_neg (mt h3.1 h)]
    by_cases h5 : α 0 = component 1 0
    · rw [if_pos h5, if_neg fun h6 => h ⟨h5, h6.2⟩]
      simp
    · simp [h5]

/-- In the other places the step is constant, so the differential vanishes. -/
theorem applyAt_step {i : Fin 3} (hi : i ≠ 0) :
    applyAt 1 (E := fields) differential i (parity step) = 0 := by
  funext y α
  have h : ∀ c : Fin 12, (fun z => parity step (Function.update y i z) (Function.update α i c)) =
      fun _ => parity step y (Function.update α i c) := fun c => by
    funext z
    show _ * (rise (Function.update y i z 0) * _) = _ * (rise (y 0) * _)
    rw [Function.update_of_ne (Ne.symm hi)]
  show (-1 : ℝ) ^ _ * ∑ c, (diffMat (α i) c : ℝ) *
    lineDeriv (fun z => parity step (Function.update y i z) (Function.update α i c)) (y i) = _
  simp only [h]
  simp [FurtherTheory.LineChernSimons.lineDeriv]

/-- The differential of the step in the first place. -/
def slope : Kernel fields 3 := fun y α => -lineDeriv rise (y 0) *
  if α = ![component 1 0, component 0 1, component 2 2] then 1 else 0

/-- The derivative of the step. -/
theorem hasDerivAt_rise (t : ℝ) :
    HasDerivAt (fun t => rise (EuclideanSpace.single 0 t)) (deriv Real.smoothTransition t) t := by
  simpa [rise] using (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t
    |>.hasDerivAt

/-- The slope of the step. -/
theorem lineDeriv_rise (x : EuclideanSpace ℝ (Fin 1)) :
    lineDeriv rise x = deriv Real.smoothTransition (x 0) :=
  (hasDerivAt_rise (x 0)).deriv

/-- The step does not fall. -/
theorem lineDeriv_rise_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ lineDeriv rise x := by
  rw [lineDeriv_rise]
  exact Real.smoothTransition.monotone.deriv_nonneg

/-- The step is constant off the unit interval. -/
theorem lineDeriv_rise_eq_zero {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∉ Set.Icc (0 : ℝ) 1) :
    lineDeriv rise x = 0 := by
  rw [lineDeriv_rise]
  rcases lt_or_ge (x 0) 0 with h | h
  · have e : Real.smoothTransition =ᶠ[𝓝 (x 0)] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
    rw [e.deriv_eq, deriv_const]
  · have e : Real.smoothTransition =ᶠ[𝓝 (x 0)] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 fun h1 => hx ⟨h, h1⟩)] with t ht
      exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
    rw [e.deriv_eq, deriv_const]

/-- The step is not constant. -/
theorem exists_lineDeriv_rise_ne : ∃ x, lineDeriv rise x ≠ 0 := by
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope Real.smoothTransition zero_lt_one
    Real.smoothTransition.continuous.continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableOn
  refine ⟨EuclideanSpace.single 0 c, ?_⟩
  rw [lineDeriv_rise]
  simp [hc]

/-- The slope is continuous. -/
theorem continuous_lineDeriv_rise : Continuous (lineDeriv rise) := by
  simp only [funext lineDeriv_rise]
  exact ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp (by fun_prop)

/-- The diagonal over the interval where the step rises. -/
def riseSet : Set (Fin 3 → EuclideanSpace ℝ (Fin 1)) :=
  (fun t : ℝ => fun _ => Models.linePoint t) '' Set.Icc 0 1

/-- That part of the diagonal is compact. -/
theorem isCompact_riseSet : IsCompact riseSet :=
  isCompact_Icc.image (continuous_pi fun _ => Models.contDiff_linePoint.continuous)

/-- The array of the slope is smooth. -/
theorem isSmoothKernel_slope : IsSmoothKernel slope := by
  have h : ContDiff ℝ ∞ (lineDeriv rise) := by
    simp only [funext lineDeriv_rise]
    exact ((contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2).comp
      (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).contDiff
  exact (Models.isSmoothKernel_iff _).2 (contDiff_pi.2 fun _ =>
    (h.comp (contDiff_apply _ _ _)).neg.mul contDiff_const)

/-- The action on test arrays. -/
theorem actionTerm_eq (s : Kernel fields 3) :
    actionTerm LInfinityTests.chernSimonsTheory 2 s =
      -∫ x, ∑ p, ∑ q, ∑ r, (cubic p q r : ℝ) * s (fun _ => x) ![p, q, r] :=
  congrArg Neg.neg (LInfinityTests.pairingFunctional_lineBracket_two s)

/-- The slope meets the support of the action over the unit interval alone. -/
theorem tsupport_inter_subset : tsupport slope ∩
    distSupport (actionTerm LInfinityTests.chernSimonsTheory 2) ⊆ riseSet := by
  rintro y ⟨h1, h2⟩
  have hy : y ∈ {z : Fin 3 → EuclideanSpace ℝ (Fin 1) | ∀ i, z i = z 0} := by
    refine distSupport_subset_of_eq_zero ?_ (fun t _ hd => ?_) h2
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (continuous_apply i) (continuous_apply 0)
    have h0 : ∀ (x : EuclideanSpace ℝ (Fin 1)) (α : Fin 3 → Fin 12), t (fun _ => x) α = 0 :=
      fun x => congrFun (image_eq_zero_of_notMem_tsupport fun hx =>
        Set.disjoint_left.1 hd hx fun _ => rfl)
    exact (actionTerm_eq t).trans (by simp [h0])
  have h3 : tsupport slope ⊆ {z | z 0 0 ∈ Set.Icc (0 : ℝ) 1} := by
    refine closure_minimal (fun z hz => by_contra fun hn => hz (funext fun α => ?_))
      (isClosed_Icc.preimage (by fun_prop))
    simp [slope, lineDeriv_rise_eq_zero hn]
  refine ⟨y 0 0, h3 h1, funext fun i => ?_⟩
  rw [hy i]
  exact Models.linePoint_coord _

/-- The interaction on the differential of the step: the integral of the slope. -/
theorem interaction_slope : theory.interaction 3 slope ≠ 0 := by
  have hH := isTestFunctional_actionTerm LInfinityTests.chernSimonsTheory 2
  obtain ⟨χ, hχ, hc, -, h1⟩ :=
    exists_pow_cutoff (n := 1) isCompact_riseSet isOpen_univ (Set.subset_univ _)
  have hadm : IsAdmissible (actionTerm LInfinityTests.chernSimonsTheory 2) slope :=
    ⟨isSmoothKernel_slope, isCompact_riseSet.of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_distSupport _)) tsupport_inter_subset⟩
  have e : theory.interaction 3 slope =
      actionTerm LInfinityTests.chernSimonsTheory 2 (χ • slope) :=
    hH.extendTest_apply hadm hχ hc fun x hx => h1 x (tsupport_inter_subset hx)
  have hχ1 : ∀ x : EuclideanSpace ℝ (Fin 1),
      χ (fun _ => x) * lineDeriv rise x = lineDeriv rise x := fun x => by
    by_cases hx : x 0 ∈ Set.Icc (0 : ℝ) 1
    · have hm : (fun _ => x) ∈ riseSet := ⟨x 0, hx, funext fun _ => Models.linePoint_coord x⟩
      rw [(h1 _ hm).self_of_nhds, Pi.one_apply, one_mul]
    · rw [lineDeriv_rise_eq_zero hx, mul_zero]
  have hcub : cubic (component 1 0) (component 0 1) (component 2 2) = 1 := by decide +kernel
  have hint : ∀ x : EuclideanSpace ℝ (Fin 1), ∑ p, ∑ q, ∑ r,
      (cubic p q r : ℝ) * (χ • slope) (fun _ => x) ![p, q, r] = -lineDeriv rise x := fun x => by
    have hz : ∀ p q r : Fin 12, ¬(p = component 1 0 ∧ q = component 0 1 ∧ r = component 2 2) →
        (cubic p q r : ℝ) * (χ • slope) (fun _ => x) ![p, q, r] = 0 := fun p q r h => by
      refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
        (if_neg fun h' => h ?_)))
      exact ⟨congrFun h' 0, congrFun h' 1, congrFun h' 2⟩
    rw [Finset.sum_eq_single (component 1 0)
        (fun p _ hp => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ =>
          hz p q r fun h => hp h.1) (by simp),
      Finset.sum_eq_single (component 0 1)
        (fun q _ hq => Finset.sum_eq_zero fun r _ => hz _ q r fun h => hq h.2.1) (by simp),
      Finset.sum_eq_single (component 2 2) (fun r _ hr => hz _ _ r fun h => hr h.2.2) (by simp),
      hcub]
    show _ * (χ (fun _ => x) * (-lineDeriv rise x * if _ = _ then 1 else 0)) = _
    rw [if_pos rfl]
    linear_combination -hχ1 x
  obtain ⟨x₀, hx₀⟩ := exists_lineDeriv_rise_ne
  rw [e, actionTerm_eq, neg_ne_zero]
  simp only [hint, integral_neg]
  refine neg_ne_zero.2 (continuous_lineDeriv_rise.integral_pos_of_hasCompactSupport_nonneg_nonzero
    ?_ lineDeriv_rise_nonneg hx₀).ne'
  refine HasCompactSupport.intro
    (isCompact_Icc.image Models.contDiff_linePoint.continuous : IsCompact (_ '' Set.Icc (0 : ℝ) 1))
    fun x hx => lineDeriv_rise_eq_zero fun h => hx ⟨x 0, h, Models.linePoint_coord x⟩

/-- The differential of the interaction on the step. -/
theorem opDerivation_step :
    opDerivation theory.differential (theory.interaction 3) step = theory.interaction 3 slope := by
  have h0 : theory.interaction 3 0 = 0 := (theory.isDistribution_interaction 3).map_zero
  have h1 : applyAt 1 theory.differential 0 (parity step) = slope :=
    funext fun y => funext fun α => applyAt_zero_step y α
  have h2 : ∀ i : Fin 3, i ≠ 0 → applyAt 1 theory.differential i (parity step) = 0 :=
    fun i hi => applyAt_step hi
  show ∑ i : Fin 3, theory.interaction 3 (applyAt 1 theory.differential i (parity step)) = _
  rw [Fin.sum_univ_three, h1, h2 1 (by decide), h2 2 (by decide), h0, add_zero, add_zero]

/-- With three arguments the bracket of an interaction with itself vanishes. -/
theorem bracketId_interaction_three {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M] (T : ClassicalTheory n M)
    (w : Kernel T.bundle 3) :
    bracketId T.density T.coevaluation T.interaction T.interaction 3 w = 0 := by
  have := T.borelSpace
  have := T.isManifold
  have := T.t2Space
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  by_cases h : 1 + p.1.2 < 3
  · rw [T.interaction_eq_zero _ h]
    rfl
  · have hF : firstDerivative T.density (T.interaction (1 + p.1.1)) = 0 :=
      firstDerivative_eq_zero_of_eq_zero T.isSmoothPositiveDensity
        (T.isDistribution_interaction _) (T.interaction_eq_zero _ (by omega))
    simp only [hF, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact (T.isDistribution_interaction _).map_zero

/-- On the step the master equation fails. -/
theorem master_step_ne_zero :
    opDerivation theory.differential (theory.interaction 3) step + (1 / 2 : ℝ) *
      bracketId theory.density theory.coevaluation theory.interaction theory.interaction 3 step ≠
        0 := fun h => by
  have h1 : theory.interaction 3 slope + (1 / 2 : ℝ) * 0 = 0 :=
    (congrArg₂ (fun a b : ℝ => a + (1 / 2 : ℝ) * b) opDerivation_step
      (bracketId_interaction_three theory step)).symm.trans h
  exact interaction_slope (by linarith)

end

end BVTheory.BoundaryTerm
