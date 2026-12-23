/-
Spaces of residual fields on the mixed interval with several functions.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic

/-!
# Several functions on the mixed interval

Functions `f i` vanishing at `0` and functions `g i` vanishing at `1`, dual to the differentials
`d (f i)` for the integral, make a space of residual fields on the interval with the
`A`-representation at `0`: the `f i` with their differentials.  Its propagator is
`H (x - y) - Σ f i x * g i y`.

## Main definitions

* `FieldTheoryResults.BVBFV.IntervalWitness.DualFunctions`: the two families.
* `FieldTheoryResults.BVBFV.IntervalWitness.DualFunctions.space`: the space of residual fields.
* `FieldTheoryResults.BVBFV.IntervalWitness.powers`: the functions `t` and `t²`, with the matrices
  `powersMatrix c c'` of the fields `t` and `dt` among the four fields.

## Main results

* `FieldTheoryResults.BVBFV.IntervalWitness.powersMatrix_differential_dual_iff`: these matrices commute with
  the differential of the dual forms exactly for `c = c'`.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.IntervalWitness

open scoped Manifold ContDiff Topology
open Manifold Manifold.IntervalForms Filter Set

set_option maxSynthPendingDepth 3

open _root_.BVBFV IntervalModel IntervalPropagator

/-- Functions `f i` vanishing at `0` and `g i` vanishing at `1`, with primitives of the products of
`g i` with the derivative of `f j`: these products have integral one for `i = j` and zero
otherwise. -/
structure DualFunctions (m : ℕ) where
  /-- The functions. -/
  f : Fin m → ℝ → ℝ
  /-- The dual functions. -/
  g : Fin m → ℝ → ℝ
  /-- The primitives. -/
  primitive : Fin m → Fin m → ℝ → ℝ
  /-- The functions are smooth. -/
  contDiff_f : ∀ i, ContDiff ℝ ∞ (f i)
  /-- The dual functions are smooth. -/
  contDiff_g : ∀ i, ContDiff ℝ ∞ (g i)
  /-- The primitives are smooth. -/
  contDiff_primitive : ∀ i j, ContDiff ℝ ∞ (primitive i j)
  /-- The functions vanish at `0`. -/
  f_zero : ∀ i, f i 0 = 0
  /-- The dual functions vanish at `1`. -/
  g_one : ∀ i, g i 1 = 0
  /-- The derivatives of the primitives. -/
  deriv_primitive : ∀ i j t, deriv (primitive i j) t = g i t * deriv (f j) t
  /-- The functions are dual. -/
  duality : ∀ i j, primitive i j 1 - primitive i j 0 = if i = j then 1 else 0

/-- A smooth function of the parameter is a smooth form. -/
theorem isSmoothForm_ofFun_comp {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    IsSmoothForm (𝓡∂ 1) (ofFun fun z : unitInterval => F z) :=
  (isSmoothForm_ofFun_iff _).2 (hF.contMDiff.comp contMDiff_subtypeVal_Icc)

/-- The differential of a smooth function of the parameter. -/
theorem extDeriv_ofFun_eq {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (z : unitInterval)
    (v : Fin 1 → TangentSpace (𝓡∂ 1) z) :
    extDeriv (𝓡∂ 1) (ofFun fun w => F w) z v = deriv F z * dt z v := by
  rw [extDeriv_ofFun_comp_apply z ((hF.differentiable (by simp)) (z : ℝ)).hasDerivAt, dt_apply]
  ring

/-- A finite sum of differentiable functions. -/
theorem hasMFDerivAt_sum {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} {F : Fin m → M → ℝ} {x : M} {F' : Fin m → TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ i, HasMFDerivAt I 𝓘(ℝ, ℝ) (F i) x (F' i)) (s : Finset (Fin m)) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => ∑ i ∈ s, F i y) x
      (∑ i ∈ s, F' i : TangentSpace I x →L[ℝ] ℝ) := by
  induction s using Finset.induction_on with
  | empty => exact hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i).add ih).congr_of_eventuallyEq
      (Eventually.of_forall fun y => Finset.sum_insert hi)

namespace DualFunctions

variable {m : ℕ} (D : DualFunctions m)

/-- The form degrees: functions, then their differentials. -/
def deg : Fin m ⊕ Fin m → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- The functions and their differentials. -/
def chi : ∀ r : Fin m ⊕ Fin m, relativeForms (𝓡∂ 1) unitInterval (𝓡 0) ends leftEnd (deg r)
  | .inl i => ⟨ofFun fun z => D.f i z, ofFun_mem_relativeForms
      (isSmoothForm_ofFun_comp (D.contDiff_f i)) fun y hy => by
        obtain ⟨w, rfl⟩ := hy
        exact D.f_zero i⟩
  | .inr i => ⟨extDeriv (𝓡∂ 1) (ofFun fun z => D.f i z),
      (isSmoothForm_ofFun_comp (D.contDiff_f i)).extDeriv, fun y _ => pullback_ends_eq_zero _ y⟩

/-- Minus the differentials of the dual functions, and these functions. -/
def chiDual : ∀ r : Fin m ⊕ Fin m,
    relativeForms (𝓡∂ 1) unitInterval (𝓡 0) ends leftEndᶜ (0 + 1 - deg r)
  | .inl i => -⟨extDeriv (𝓡∂ 1) (ofFun fun z => D.g i z),
      (isSmoothForm_ofFun_comp (D.contDiff_g i)).extDeriv, fun y _ => pullback_ends_eq_zero _ y⟩
  | .inr i => ⟨ofFun fun z => D.g i z, ofFun_mem_relativeForms
      (isSmoothForm_ofFun_comp (D.contDiff_g i)) fun y hy => by
        rcases y with y | y
        · exact absurd ⟨y, rfl⟩ hy
        · exact D.g_one i⟩

/-- The differential sends each function to its differential. -/
def differential : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ℝ
  | .inl i, .inr j => if i = j then 1 else 0
  | _, _ => 0

/-- The kernel `H (x - y) - Σ f i x * g i y`. -/
def kernel (z : unitInterval × unitInterval) : ℝ :=
  stepAffine 0 0 0 z + -∑ i, D.f i z.1 * D.g i z.2

/-- The kernel as a form on pairs of points. -/
def propagator : (interval leftEnd).PairForm 0 :=
  pairFun D.kernel

/-- The sum of products is smooth. -/
theorem contMDiff_sum :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun z : unitInterval × unitInterval => -∑ i, D.f i z.1 * D.g i z.2 :=
  (contMDiff_finsetSum fun i _ =>
    (((D.contDiff_f i).contMDiff.comp contMDiff_subtypeVal_Icc).comp contMDiff_fst).mul
      (((D.contDiff_g i).contMDiff.comp contMDiff_subtypeVal_Icc).comp contMDiff_snd)).neg

/-- The kernel is smooth on the blown-up pairs. -/
theorem isSmoothOnTwoPoints_propagator :
    IsSmoothOnTwoPoints (interval leftEnd) D.propagator := by
  have h : D.propagator = IntervalPropagator.kernel leftEnd 0 0 0 +
      (show (interval leftEnd).PairForm 0 from
        pairFun fun z => -∑ i, D.f i z.1 * D.g i z.2) := by
    funext z
    ext v
    rfl
  rw [h]
  exact isSmoothOnTwoPointsIn_univ_iff.1
    ((isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_kernel leftEnd 0 0 0)).add
      (isSmoothOnTwoPointsIn_of_isSmoothFormOn
        (((isSmoothForm_constOfIsEmpty_iff _).2 D.contMDiff_sum).isSmoothFormOn _)))

/-- The differential of the kernel off the diagonal. -/
theorem extDeriv_propagator {x : unitInterval × unitInterval} (hx : x.1 ≠ x.2)
    (v : Fin 1 → TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) x) :
    extDeriv ((𝓡∂ 1).prod (𝓡∂ 1)) (pairFun D.kernel) x v =
      -∑ i, (D.f i x.1 * extDeriv (𝓡∂ 1) (ofFun fun z => D.g i z) x.2 ![(v 0).2] +
        D.g i x.2 * extDeriv (𝓡∂ 1) (ofFun fun z => D.f i z) x.1 ![(v 0).1]) := by
  have hv : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hval : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → ∀ z : unitInterval,
      MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun w : unitInterval => F w) z := fun hF z =>
    (hF.contMDiff.comp contMDiff_subtypeVal_Icc).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 := fun i => (hval (D.contDiff_f i) x.1).hasMFDerivAt.comp x
    (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (x := x))
  have h2 := fun i => (hval (D.contDiff_g i) x.2).hasMFDerivAt.comp x
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (x := x))
  have hsum := (hasMFDerivAt_const (I := (𝓡∂ 1).prod (𝓡∂ 1)) (I' := 𝓘(ℝ, ℝ))
    ((if (x.2 : ℝ) < x.1 then (1 : ℝ) else 0) + 0) x).add
      (hasMFDerivAt_sum (fun i => (h1 i).mul (h2 i)) Finset.univ).neg
  have hd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) D.kernel x _ :=
    hsum.congr_of_eventuallyEq ((stepAffine_eventuallyEq 0 0 0 hx).mono fun y hy => by
      simp [kernel, hy])
  rw [hv]
  refine (extDeriv_constOfIsEmpty_apply _ x hd.mdifferentiableAt (v 0)).trans ?_
  refine (congrArg (fun L => L (v 0)) hd.mfderiv).trans ?_
  have e : ∀ {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (z : unitInterval) (w : TangentSpace (𝓡∂ 1) z),
      extDeriv (𝓡∂ 1) (ofFun fun w => F w) z ![w] =
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun w : unitInterval => F w) z w := fun hF z w =>
    extDeriv_constOfIsEmpty_apply _ z (hval hF z) w
  show (0 : ℝ) + -((∑ i, _ : TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) x →L[ℝ] ℝ) (v 0)) = _
  rw [zero_add, sum_apply]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg₂ (fun a b : ℝ => D.f i x.1 * a + D.g i x.2 * b)
    (e (D.contDiff_g i) x.2 _).symm (e (D.contDiff_f i) x.1 _).symm

/-- The functions and their differentials are dual to the dual forms. -/
theorem wedgeIntegral_eq (r s : Fin m ⊕ Fin m) (h : deg r = deg s) :
    (r = s → (interval leftEnd).wedgeIntegral (D.chiDual r).1 (D.chi s).1 = 1) ∧
      (r ≠ s → (interval leftEnd).wedgeIntegral (D.chiDual r).1 (D.chi s).1 = 0) := by
  have key : ∀ i j,
      (interval leftEnd).wedgeIntegral (D.chiDual (.inl i)).1 (D.chi (.inl j)).1 =
        (if i = j then 1 else 0) ∧
      (interval leftEnd).wedgeIntegral (D.chiDual (.inr i)).1 (D.chi (.inr j)).1 =
        (if i = j then 1 else 0) := by
    intro i j
    constructor
    · refine (wedgeIntegral_eq_of_primitive (F := fun t => D.primitive i j t - D.g i t * D.f j t)
        rfl _ _ ?_ fun z v => ?_).trans ?_
      · exact ((D.contDiff_primitive i j).sub
          ((D.contDiff_g i).mul (D.contDiff_f j))).contMDiff.comp contMDiff_subtypeVal_Icc
      · refine (wedgeAt_one_zero_apply _ _ _).trans ?_
        refine Eq.trans ?_ (extDeriv_ofFun_eq ((D.contDiff_primitive i j).sub
          ((D.contDiff_g i).mul (D.contDiff_f j))) z _).symm
        have hd : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → HasDerivAt F (deriv F z) (z : ℝ) := fun hF =>
          (hF.differentiable (by simp) (z : ℝ)).hasDerivAt
        have h := ((hd (D.contDiff_primitive i j)).sub
          ((hd (D.contDiff_g i)).mul (hd (D.contDiff_f j)))).deriv
        refine Eq.trans ?_ (congrArg (· * dt z _) h.symm)
        refine (congrArg (fun a : ℝ => -a * D.f j z)
          (extDeriv_ofFun_eq (D.contDiff_g i) z _)).trans ?_
        rw [D.deriv_primitive]
        show -(deriv (D.g i) z * dt z v) * D.f j z = (D.g i z * deriv (D.f j) z -
          (deriv (D.g i) z * D.f j z + D.g i z * deriv (D.f j) z)) * dt z v
        ring
      · rw [← D.duality i j, D.g_one, D.f_zero]
        ring
    · refine (wedgeIntegral_eq_of_primitive (F := D.primitive i j) rfl _ _
        ((D.contDiff_primitive i j).contMDiff.comp contMDiff_subtypeVal_Icc)
          fun z v => ?_).trans (D.duality i j)
      refine (LocalCohomology.wedgeAt_degree_zero _ _ _).trans ?_
      refine Eq.trans ?_ (extDeriv_ofFun_eq (D.contDiff_primitive i j) z _).symm
      refine (congrArg (D.g i z * ·) (extDeriv_ofFun_eq (D.contDiff_f j) z _)).trans ?_
      rw [D.deriv_primitive]
      exact (mul_assoc _ _ _).symm
  obtain i | i := r <;> obtain j | j := s
  · exact ⟨fun e => ((key i j).1).trans (if_pos (Sum.inl_injective e)),
      fun e => ((key i j).1).trans (if_neg fun e' => e (congrArg _ e'))⟩
  · exact absurd h (by simp [deg])
  · exact absurd h (by simp [deg])
  · exact ⟨fun e => ((key i j).2).trans (if_pos (Sum.inr_injective e)),
      fun e => ((key i j).2).trans (if_neg fun e' => e (congrArg _ e'))⟩

/-- The differential raises the form degree by one. -/
theorem differential_eq_zero (r s : Fin m ⊕ Fin m) (h : deg s ≠ deg r + 1) :
    differential r s = 0 := by
  obtain i | i := r <;> obtain j | j := s
  · rfl
  · exact absurd rfl h
  · rfl
  · rfl

/-- It is the differential of the forms. -/
theorem extDeriv_chi (r : Fin m ⊕ Fin m) (x : unitInterval)
    (w : Fin (deg r + 1) → EuclideanSpace ℝ (Fin 1)) :
    Manifold.extDeriv (𝓡∂ 1) (D.chi r).1 x w =
      ∑ s, differential r s * wedgeValue [⟨deg s, (D.chi s).1 x⟩] w := by
  rw [Fintype.sum_sum_type]
  obtain i | i := r
  · simp only [differential, zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (wedgeValue_singleton_apply ((D.chi (.inr i)).1 x) w).symm
  · simp only [differential, zero_mul, Finset.sum_const_zero, zero_add]
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 1) [⋀^Fin 2]→L[ℝ] ℝ => f w)
      (ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin 1)) (by simp) _)

/-- Its transpose is the differential of the dual forms. -/
theorem extDeriv_chiDual (s : Fin m ⊕ Fin m) (x : unitInterval)
    (w : Fin (0 + 1 - deg s + 1) → EuclideanSpace ℝ (Fin 1)) :
    Manifold.extDeriv (𝓡∂ 1) (D.chiDual s).1 x w =
      ∑ r, (-1) ^ (0 + 1 + deg r) * differential r s *
        wedgeValue [⟨0 + 1 - deg r, (D.chiDual r).1 x⟩] w := by
  rw [Fintype.sum_sum_type]
  obtain i | i := s
  · simp only [differential, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 1) [⋀^Fin 2]→L[ℝ] ℝ => f w)
      (ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin 1)) (by simp) _)
  · simp only [differential, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
      ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e : ∀ (δ : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ)
        (u : Fin 1 → EuclideanSpace ℝ (Fin 1)), δ u = (-1 : ℝ) ^ (0 + 1 + 0) *
          wedgeValue [(⟨1, -δ⟩ : HomForm (EuclideanSpace ℝ (Fin 1)))] u := fun δ u => by
      refine Eq.trans ?_ (congrArg ((-1 : ℝ) ^ (0 + 1 + 0) * ·)
        (wedgeValue_singleton_apply (-δ) u).symm)
      simp
    exact e (extDeriv (𝓡∂ 1) (ofFun fun z => D.g i z) x) w

/-- A closed function is constant. -/
theorem apply_eq_of_closed {β : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin 0]→L[ℝ] ℝ}
    (hs : IsSmoothForm (𝓡∂ 1) β) (hd : Manifold.extDeriv (𝓡∂ 1) β = 0) (z : unitInterval) :
    β z ![] = β 0 ![] :=
  eq_of_extDeriv_eq_zero hs hd z 0

/-- A cycle is a boundary. -/
theorem exists_primitive (q : ℕ) (a : Fin m ⊕ Fin m → ℝ) (β : (interval leftEnd).closedA q)
    (ha : ∀ r, deg r ≠ q → a r = 0)
    (hβ : ∀ (x : (interval leftEnd).M) (w : Fin q → EuclideanSpace ℝ (Fin (0 + 1))),
      β.1.1 x w = ∑ r, a r * wedgeValue [⟨deg r, (D.chi r).1 x⟩] w) :
    ∃ c : Fin m ⊕ Fin m → ℝ, ∀ s, ∑ r, c r * differential r s = a s := by
  refine ⟨Sum.elim (fun i => a (.inr i)) 0, fun s => ?_⟩
  rw [Fintype.sum_sum_type]
  obtain j | j := s
  · simp only [differential, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases hq : q = 0
    swap; · exact (ha (.inl j) fun h => hq h.symm).symm
    subst hq
    have h0 : ∀ z : unitInterval, ∑ i, a (.inl i) * D.f i z = 0 := by
      have hz : ∀ z : unitInterval, β.1.1 z ![] = ∑ i, a (.inl i) * D.f i z := fun z => by
        refine (hβ z ![]).trans ((Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_eq_zero fun i _ => ?_)).trans
            (add_zero _)))
        · exact congrArg (a (.inl i) * ·) (wedgeValue_singleton_apply _ _)
        · exact mul_eq_zero_of_left (ha (.inr i) one_ne_zero) _
      intro z
      refine (hz z).symm.trans ((apply_eq_of_closed β.1.2.1 (LinearMap.mem_ker.1 β.2) z).trans
        ((hz 0).trans (Finset.sum_eq_zero fun i _ => ?_)))
      exact mul_eq_zero_of_right _ (D.f_zero i)
    have hdf : ∀ i, Differentiable ℝ (D.f i) := fun i => (D.contDiff_f i).differentiable (by simp)
    have hdp : ∀ i, Differentiable ℝ (D.primitive j i) := fun i =>
      (D.contDiff_primitive j i).differentiable (by simp)
    have hP : ∀ t, HasDerivAt (fun t => ∑ i, a (.inl i) * D.primitive j i t)
        (∑ i, a (.inl i) * deriv (D.primitive j i) t) t := fun t =>
      HasDerivAt.fun_sum fun i _ => ((hdp i t).hasDerivAt).const_mul _
    obtain ⟨t, ht, hs⟩ := exists_deriv_eq_slope (fun t => ∑ i, a (.inl i) * D.primitive j i t)
      zero_lt_one (fun t _ => (hP t).continuousAt.continuousWithinAt)
      (fun t _ => (hP t).differentiableAt.differentiableWithinAt)
    have hd : ∑ i, a (.inl i) * deriv (D.f i) t = 0 := by
      have h1 : HasDerivAt (fun t => ∑ i, a (.inl i) * D.f i t)
          (∑ i, a (.inl i) * deriv (D.f i) t) t :=
        HasDerivAt.fun_sum fun i _ => ((hdf i t).hasDerivAt).const_mul _
      refine h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using h0 ⟨u, hu⟩
    rw [(hP t).deriv] at hs
    simp only [D.deriv_primitive, sub_zero, div_one, ← Finset.sum_sub_distrib, ← mul_sub,
      D.duality, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hs
    rw [← hs]
    calc (0 : ℝ) = D.g j t * ∑ i, a (.inl i) * deriv (D.f i) t := by rw [hd, mul_zero]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  · simp [differential]

/-- The kernel vanishes with the first point at the left end. -/
theorem kernel_left (y : unitInterval) : D.kernel (0, y) = 0 := by
  simp [kernel, stepAffine, D.f_zero, not_lt.2 y.2.1]

/-- The kernel vanishes with the second point at the right end. -/
theorem kernel_right (x : unitInterval) : D.kernel (x, 1) = 0 := by
  simp [kernel, stepAffine, D.g_one, not_lt.2 x.2.2]

/-- The differential of the kernel is that of the projection onto the complex. -/
theorem extDeriv_propagator_eq (x : unitInterval × unitInterval) (hx : x.1 ≠ x.2)
    (w : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    Manifold.extDeriv ((𝓡∂ 1).prod (𝓡∂ 1)) D.propagator x w =
      ∑ r, (-1) ^ (0 + (0 + 1) * deg r) * crossValue ((D.chi r).1 x.1) ((D.chiDual r).1 x.2) w := by
  refine (D.extDeriv_propagator hx w).trans ?_
  have h1 : (fun i => (w i).1) = ![(w 0).1] := funext fun i => by fin_cases i; rfl
  have h2 : (fun i => (w i).2) = ![(w 0).2] := funext fun i => by fin_cases i; rfl
  refine Eq.trans ?_ (Fintype.sum_sum_type _).symm
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (congrArg₂ (fun a b => (-1 : ℝ) ^ (0 + (0 + 1) * 0) * a +
    (-1 : ℝ) ^ (0 + (0 + 1) * 1) * b) (wedgeValue_zero_one _ _ w).symm
      (wedgeValue_one_zero _ _ w).symm)
  show _ = (-1 : ℝ) ^ (0 + (0 + 1) * 0) * (D.f i x.1 *
      -(extDeriv (𝓡∂ 1) (ofFun fun z => D.g i z) x.2 fun i => (w i).2)) +
    (-1 : ℝ) ^ (0 + (0 + 1) * 1) *
      ((extDeriv (𝓡∂ 1) (ofFun fun z => D.f i z) x.1 fun i => (w i).1) * D.g i x.2)
  rw [h1, h2]
  have alg : ∀ A B c e : ℝ, -(c * B + e * A) =
      (-1 : ℝ) ^ (0 + (0 + 1) * 0) * (c * -B) + (-1 : ℝ) ^ (0 + (0 + 1) * 1) * (A * e) :=
    fun A B c e => by ring
  exact alg _ _ _ _

/-- The kernel is normalised on small spheres. -/
theorem propagator_sphere (y : (interval leftEnd).M) (hy : (𝓡∂ (0 + 1)).IsInteriorPoint y) :
    Tendsto (fun r => chartSign (interval leftEnd) y *
      Manifold.integral (𝓡 0) (Manifold.sphereOrientation 0)
        (Manifold.pullback (𝓡 0) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
          (spherePair (interval leftEnd) y r) D.propagator))
      (𝓝[>] 0) (𝓝 1) := by
  set b := ((show unitInterval from y) : ℝ)
  have hval : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 - ∑ i, (D.f i (b + r) - D.f i (b - r)) * D.g i b =
      chartSign (interval leftEnd) y *
        Manifold.integral (𝓡 0) (Manifold.sphereOrientation 0)
          (Manifold.pullback (𝓡 0) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
            (spherePair (interval leftEnd) y r) D.propagator) := by
    filter_upwards [eventually_spherePair hy northPoint, eventually_spherePair hy southPoint,
      self_mem_nhdsWithin] with r hn hs hr
    rw [chartSign_eq_one hy, one_mul, integral_sphereZero]
    show _ = D.kernel (spherePair (interval leftEnd) y r northPoint) -
      D.kernel (spherePair (interval leftEnd) y r southPoint)
    have hr0 : (0 : ℝ) < r := hr
    simp only [northPoint, southPoint, PiLp.single_eq_same, PiLp.neg_apply, mul_one,
      mul_neg] at hn hs
    have key : ∀ (z : unitInterval × unitInterval) (u : ℝ), (z.1 : ℝ) = u → (z.2 : ℝ) = b →
        D.kernel z = (if b < u then 1 else 0) - ∑ i, D.f i u * D.g i b := by
      rintro z u rfl h
      simp [kernel, stepAffine, h, sub_eq_add_neg]
    have hn' : D.kernel (spherePair (interval leftEnd) y r northPoint) =
        1 - ∑ i, D.f i (b + r) * D.g i b := (key _ (b + r) hn rfl).trans (by
      rw [if_pos (by linarith)])
    have hs' : D.kernel (spherePair (interval leftEnd) y r southPoint) =
        0 - ∑ i, D.f i (b - r) * D.g i b := (key _ (b - r) (hs.trans (sub_eq_add_neg b r).symm)
      rfl).trans (by rw [if_neg (by linarith)])
    refine Eq.trans ?_ (congrArg₂ (· - ·) hn' hs').symm
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  refine Tendsto.congr' hval (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
  have hc : Continuous fun r : ℝ => 1 - ∑ i, (D.f i (b + r) - D.f i (b - r)) * D.g i b :=
    continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (((D.contDiff_f i).continuous.comp (continuous_const.add continuous_id)).sub
        ((D.contDiff_f i).continuous.comp (continuous_const.sub continuous_id))).mul
          continuous_const)
  simpa using hc.tendsto (0 : ℝ)

/-- The space of residual fields made of the functions and their differentials. -/
def space : ResidualSpace (interval leftEnd) where
  Res := Fin m ⊕ Fin m
  deg := deg
  deg_le := Sum.rec (fun _ => zero_le_one) fun _ => le_rfl
  chi := D.chi
  chiDual := D.chiDual
  duality := D.wedgeIntegral_eq
  differential := differential
  differential_eq_zero := differential_eq_zero
  extDeriv_chi := D.extDeriv_chi
  extDeriv_chiDual := D.extDeriv_chiDual
  exists_cycle q α := by
    have := (subsingleton_left q).1
    exact ⟨0, fun _ _ => rfl, fun _ => by simp, 0, Subsingleton.elim _ _, fun x w => by simp; rfl⟩
  exists_primitive q a β ha hβ _ := D.exists_primitive q a β ha hβ
  propagator := D.propagator
  smooth_propagator := D.isSmoothOnTwoPoints_propagator
  propagator_aPart z hz y _ _ _ := by
    obtain ⟨z, rfl⟩ := hz
    exact D.kernel_left y
  propagator_bPart z hz x _ _ _ := by
    rcases z with z | z
    · exact absurd ⟨z, rfl⟩ hz
    · exact D.kernel_right x
  extDeriv_propagator := D.extDeriv_propagator_eq
  propagator_sphere := D.propagator_sphere

end DualFunctions

/-! ### The functions `t` and `t²` -/

/-- The functions `t` and `t²` with the dual functions `6 - 18 t + 12 t²` and
`-6 + 24 t - 18 t²`. -/
def powers : DualFunctions 2 where
  f := ![fun t => t, fun t => t ^ 2]
  g := ![fun t => 6 - 18 * t + 12 * t ^ 2, fun t => -6 + 24 * t - 18 * t ^ 2]
  primitive := ![![fun t => 6 * t - 9 * t ^ 2 + 4 * t ^ 3,
      fun t => 6 * t ^ 2 - 12 * t ^ 3 + 6 * t ^ 4],
    ![fun t => -6 * t + 12 * t ^ 2 - 6 * t ^ 3, fun t => -6 * t ^ 2 + 16 * t ^ 3 - 9 * t ^ 4]]
  contDiff_f i := by fin_cases i <;> simp <;> fun_prop
  contDiff_g i := by fin_cases i <;> simp <;> fun_prop
  contDiff_primitive i j := by fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  f_zero i := by fin_cases i <;> simp
  g_one i := by fin_cases i <;> norm_num
  deriv_primitive i j t := by
    fin_cases i <;> fin_cases j <;>
      simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add] <;> ring
  duality i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The matrices of the fields `t`, `dt` among the fields `t`, `t²`, `dt`, `d (t²)`: the forms stay,
and to the dual forms of `t` and `dt` are added `c` times that of `t²` and `c'` times that of
`d (t²)`. -/
def powersMatrix (c c' : ℝ) : Bool → residual.Res → powers.space.Res → ℝ := fun b (t : Fin 2) =>
  Sum.elim (fun i => if t = 0 then ![1, bif b then 0 else c] i else 0)
    fun i => if t = 1 then ![1, bif b then 0 else c'] i else 0

/-- A sum over the four fields. -/
theorem sum_powers (F : powers.space.Res → ℝ) :
    ∑ r, F r = F (.inl 0) + F (.inl 1) + (F (.inr 0) + F (.inr 1)) :=
  (Fintype.sum_sum_type F).trans (congrArg₂ (· + ·)
    (Fin.sum_univ_two fun i : Fin 2 => F (.inl i)) (Fin.sum_univ_two fun i : Fin 2 => F (.inr i)))

/-- The differential of the two fields. -/
theorem sum_residualDifferential (F : residual.Res → ℝ) (u : Fin 2) :
    (∑ t, residual.differential u t * F t = if u = 0 then F (1 : Fin 2) else 0) ∧
      ∑ t, residual.differential t u * F t = if u = 1 then F (0 : Fin 2) else 0 := by
  constructor
  · refine (Fin.sum_univ_two fun t : Fin 2 => residualDifferential u t * F t).trans ?_
    fin_cases u <;> simp [residualDifferential]
  · refine (Fin.sum_univ_two fun t : Fin 2 => residualDifferential t u * F t).trans ?_
    fin_cases u <;> simp [residualDifferential]

/-- The matrices keep the form degree. -/
theorem powersMatrix_eq_zero (c c' : ℝ) (b : Bool) (t : Fin 2) (r : Fin 2 ⊕ Fin 2)
    (h : powers.space.deg r ≠ residual.deg t) : powersMatrix c c' b t r = 0 := by
  obtain r | r := r <;> fin_cases t
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

/-- They keep the pairing. -/
theorem powersMatrix_pairing (c c' : ℝ) (t t' : Fin 2) :
    ∑ r, powersMatrix c c' true t r * powersMatrix c c' false t' r = if t = t' then 1 else 0 := by
  rw [sum_powers]
  fin_cases t <;> fin_cases t' <;> simp [powersMatrix]

/-- They commute with the differential of the forms. -/
theorem powersMatrix_differential (c c' : ℝ) (t : Fin 2) (s : Fin 2 ⊕ Fin 2) :
    ∑ r, powersMatrix c c' true t r * powers.space.differential r s =
      ∑ u, residual.differential t u * powersMatrix c c' true u s := by
  rw [sum_powers, (sum_residualDifferential _ t).1]
  obtain s | s := s <;> fin_cases t <;> fin_cases s <;>
    simp [powersMatrix, DualFunctions.space, DualFunctions.differential]

/-- They commute with the differential of the dual forms exactly for `c = c'`. -/
theorem powersMatrix_differential_dual_iff (c c' : ℝ) :
    (∀ (u : Fin 2) (s : Fin 2 ⊕ Fin 2),
      ∑ r, powersMatrix c c' false u r * powers.space.differential s r =
        ∑ t, residual.differential t u * powersMatrix c c' false t s) ↔ c = c' := by
  simp only [sum_powers, fun F u => (sum_residualDifferential F u).2]
  constructor
  · intro h
    simpa [powersMatrix, DualFunctions.space, DualFunctions.differential] using (h 1 (.inl 1)).symm
  · rintro rfl u (s | s) <;> fin_cases u <;> fin_cases s <;>
      simp [powersMatrix, DualFunctions.space, DualFunctions.differential]

end FieldTheoryResults.BVBFV.IntervalWitness

end
