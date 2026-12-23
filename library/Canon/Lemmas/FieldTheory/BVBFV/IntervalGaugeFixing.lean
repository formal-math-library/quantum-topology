/-
A gauge fixing of abelian BF theory on the unit interval.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Interval
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.IntervalIntegral
import Canon.Lemmas.FieldTheory.BVBFV.PointIntegral
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.Manifold.Orientation.Sphere.Basic

/-!
# A gauge fixing on the interval

On the interval whose two ends carry the `B`-representation the residual fields are the constants
and the classes of one-forms relative to both ends.  They are represented by the constants and
the multiples of the length form, and the propagator is `η (x, y) = y - [x ≤ y]`.

## Main definitions

* `BVBFV.IntervalModel.free`: the interval without an end in the `A`-representation.
* `BVBFV.IntervalModel.gauge`: its gauge fixing.
-/

noncomputable section

namespace BVBFV.IntervalModel

open scoped Manifold ContDiff Topology
open Module Set Filter

set_option maxSynthPendingDepth 3

open Manifold

local instance : ChartedSpace (EuclideanHalfSpace 1) unitInterval := instIccChartedSpace 0 1
local instance : IsManifold (𝓡∂ 1) ∞ unitInterval := instIsManifoldIcc 0 1

/-! ## Forms and classes -/

/-- The interval without an end in the `A`-representation. -/
abbrev free : PolarisedManifold 0 := interval (∅ : Set Ends)

/-- The constant one. -/
def constantOne : free.closedA 0 :=
  ⟨⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (0 + 1)) x) (Fin 0)
      (1 : ℝ), isSmoothForm_constOfIsEmpty_const 1, fun _ hy => absurd hy (notMem_empty _)⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩

theorem smooth_val :
    ContMDiff (𝓡∂ (0 + 1)) 𝓘(ℝ, ℝ) ∞ (fun x : free.M => (x : unitInterval).1) := by
  exact contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)

/-- The differential of the coordinate, a form vanishing on both ends. -/
def lengthForm : free.closedB 1 :=
  ⟨⟨extDeriv (𝓡∂ (0 + 1)) fun x : free.M =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (0 + 1)) x) (Fin 0)
        (x : unitInterval).1,
    ((isSmoothForm_constOfIsEmpty_iff _).mpr smooth_val).extDeriv, fun y _ => by
      ext v
      rw [pullback_apply]
      refine (_ : TangentSpace (𝓡∂ (0 + 1)) (free.incl y) [⋀^Fin 1]→L[ℝ]
        ℝ).toContinuousMultilinearMap.map_coord_zero (0 : Fin 1) ?_
      have hv : v 0 = 0 := @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance (v 0) 0
      rw [hv]
      exact map_zero _⟩,
    LinearMap.mem_ker.2 (extDeriv_extDeriv ((isSmoothForm_constOfIsEmpty_iff _).mpr smooth_val))⟩

/-- The interval has length one. -/
theorem integral_lengthForm :
    Manifold.integral (𝓡∂ (0 + 1)) free.orientation lengthForm.1.1 = 1 := by
  show Manifold.integral (𝓡∂ 1) (Orientation.icc 0 1) _ = 1
  rw [integral_unitInterval lengthForm.1.2.1.continuousInCharts]
  have h : ∀ t ∈ Ioo (0 : ℝ) 1, lengthForm.1.1 (projIcc 0 1 zero_le_one t)
      (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
    intro t ht
    have hlt : ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ) < 1 := by
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]; exact ht.2
    have hd := hasMFDerivAt_subtypeVal_Icc_of_lt (0 : ℝ) 1 hlt
    have e : (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        ![EuclideanSpace.single (0 : Fin 1) (1 : ℝ)] := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    rw [e]
    refine (extDeriv_constOfIsEmpty_apply (I := 𝓡∂ 1) (fun x : unitInterval => x.1)
      (projIcc 0 1 zero_le_one t) hd.mdifferentiableAt _).trans ?_
    rw [hd.mfderiv]
    exact (by simp : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 1)
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h).trans ?_
  simp

/-- A function whose pull-back to a part vanishes is zero at its points. -/
theorem apply_incl_eq_zero {n : ℕ} (P : PolarisedManifold n) {s : Set P.N}
    (η : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s 0) {y : P.N} (hy : y ∈ s) :
    η.1 (P.incl y) ![] = 0 := by
  have h0 := congrArg (fun a : TangentSpace (𝓡 n) y [⋀^Fin 0]→L[ℝ] ℝ => a ![]) (η.2.2 y hy)
  rw [pullback_apply] at h0
  exact (congrArg _ (Subsingleton.elim _ _)).trans h0

/-- A closed function vanishing at an end of the interval is zero. -/
theorem closedB_zero (β : free.closedB 0) : β = 0 := by
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  have hy : (Sum.inl 0 : Ends) ∈ free.bPart := fun h => notMem_empty _ h
  ext v
  have : PreconnectedSpace free.M := inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1))
  have hc := eq_of_extDeriv_eq_zero β.1.2.1 (LinearMap.mem_ker.1 β.2) x (free.incl (Sum.inl 0))
  rw [Subsingleton.elim v ![]]
  exact hc.trans (apply_incl_eq_zero free β.1 hy)

theorem isBoundaryPoint_iff_mem_range {n : ℕ} (P : PolarisedManifold n) (x : P.M) :
    x ∈ (𝓡∂ (n + 1)).boundary P.M ↔ x ∈ range P.incl := by
  rw [P.isBoundary.2.2.1]

/-- The value of a constant class. -/
def valueClass : free.cohomologyA 0 →ₗ[ℝ] ℝ :=
  Submodule.liftQ _
    ({ toFun := fun α => α.1.1 (0 : unitInterval) ![]
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : free.closedA 0 →ₗ[ℝ] ℝ) <| by
    intro α hα
    rw [Submodule.mem_comap] at hα
    refine LinearMap.mem_ker.2 ?_
    show α.1.1 (0 : unitInterval) ![] = 0
    have h : (α.1.1 : (x : free.M) → _) = 0 := hα
    rw [h]; rfl

theorem wedgeAt_one_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 1]→L[ℝ] ℝ) (b : E [⋀^Fin 0]→L[ℝ] ℝ) (v : Fin 1 → E) :
    wedgeAt a b v = a v * b ![] := by
  have : Subsingleton (Fin (1 + 0)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum,
    Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin (1 + 0))) (Finset.mem_univ _)
      fun σ _ hσ => absurd (Equiv.ext fun i => Subsingleton.elim _ _) hσ]
  simp only [Equiv.Perm.sign_one, Nat.factorial]
  norm_num
  exact Or.inl (congrArg b (Subsingleton.elim _ _))

theorem wedgeForms_constant {β : (x : free.M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ}
    (α : free.closedA 0) :
    wedgeForms β α.1.1 = fun x => α.1.1 (0 : unitInterval) ![] • β x := by
  have : PreconnectedSpace free.M := inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1))
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (wedgeAt_one_zero _ _ _).trans ?_
  refine (congrArg (fun t => β x v * t)
    (eq_of_extDeriv_eq_zero α.1.2.1 (LinearMap.mem_ker.1 α.2) x (0 : unitInterval))).trans ?_
  exact mul_comm _ _

/-- The product with a constant integrates to the constant times the integral. -/
theorem wedgeIntegral_eq_value_mul (α : free.closedA 0) (β : free.closedB 1) :
    free.wedgeIntegral β.1.1 α.1.1 =
      α.1.1 (0 : unitInterval) ![] * Manifold.integral (𝓡∂ (0 + 1)) free.orientation β.1.1 := by
  have h : 1 + 0 = finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1))) := finrank_euclideanSpace_fin.symm
  rw [PolarisedManifold.wedgeIntegral, wedgeForms_constant]
  unfold integral
  rw [dif_pos h, dif_pos h]
  exact chartSum_smul (𝓡∂ (0 + 1)) free.orientation _ β.1.1 h _ _
    (fun c => ⇑((chartPartition (𝓡∂ (0 + 1)) free.M).1 c)) id

/-- The integral of the classes relative to both ends: their pairing with the constant one. -/
def integralClass : free.cohomologyB 1 →ₗ[ℝ] ℝ :=
  (free.exists_cohomologyPairing 0 1).choose.flip (free.classA 0 constantOne)

theorem integralClass_classB (β : free.closedB 1) :
    integralClass (free.classB 1 β) =
      Manifold.integral (𝓡∂ (0 + 1)) free.orientation β.1.1 :=
  ((free.exists_cohomologyPairing 0 1).choose_spec β constantOne).trans
    ((wedgeIntegral_eq_value_mul constantOne β).trans (one_mul _))

theorem valueClass_classA (α : free.closedA 0) :
    valueClass (free.classA 0 α) = α.1.1 (0 : unitInterval) ![] := rfl

/-- The pairing of a class relative to both ends with a constant. -/
theorem wedgeIntegral_one_zero (α : free.closedA 0) (β : free.closedB 1) :
    free.wedgeIntegral β.1.1 α.1.1 =
      integralClass (free.classB 1 β) * valueClass (free.classA 0 α) := by
  rw [wedgeIntegral_eq_value_mul, integralClass_classB, valueClass_classA, mul_comm]

/-! ## The cohomology of the interval -/

theorem valueClass_bijective : Function.Bijective valueClass := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun t =>
    ⟨t • free.classA 0 constantOne, ?_⟩⟩
  · obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
    refine free.eq_zero_of_wedgeIntegral_left (q := 1) rfl α fun β => ?_
    rw [wedgeIntegral_one_zero]
    exact mul_eq_zero_of_right _ hx
  · rw [map_smul]
    show t * (1 : ℝ) = t
    exact mul_one t

theorem integralClass_bijective : Function.Bijective integralClass := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun t =>
    ⟨t • free.classB 1 lengthForm, ?_⟩⟩
  · obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective _ x
    refine free.eq_zero_of_wedgeIntegral_right (p := 0) rfl β fun α => ?_
    rw [wedgeIntegral_one_zero]
    exact mul_eq_zero_of_left hx _
  · rw [map_smul]
    rw [integralClass_classB, integral_lengthForm]
    exact mul_one t

theorem subsingleton_cohomologyB_zero : Subsingleton (free.cohomologyB 0) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [closedB_zero α, closedB_zero β]

theorem subsingleton_cohomologyA_succ (p : ℕ) : Subsingleton (free.cohomologyA (p + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  cases p with
  | zero =>
    obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
    refine free.eq_zero_of_wedgeIntegral_left (q := 0) rfl α fun β => ?_
    have : Subsingleton (free.cohomologyB 0) := subsingleton_cohomologyB_zero
    obtain ⟨Φ, hΦ⟩ := free.exists_cohomologyPairing (0 + 1) 0
    rw [← hΦ, Subsingleton.elim (free.classB 0 β) 0, map_zero, LinearMap.zero_apply]
  | succ m => exact free.cohomologyA_eq_zero (by omega) x

theorem subsingleton_cohomologyB_succ (q : ℕ) : Subsingleton (free.cohomologyB (q + 2)) :=
  subsingleton_of_forall_eq 0 fun x => free.cohomologyB_eq_zero (by omega) x

/-- Constants represent the classes relative to no end. -/
def repA : ∀ p, free.cohomologyA p →ₗ[ℝ] free.closedA p
  | 0 => valueClass.smulRight constantOne
  | _ + 1 => 0

/-- Multiples of the length form represent the classes relative to both ends. -/
def repB : ∀ q, free.cohomologyB q →ₗ[ℝ] free.closedB q
  | 0 => 0
  | 1 => integralClass.smulRight lengthForm
  | _ + 2 => 0

theorem classA_repA : ∀ p x, free.classA p (repA p x) = x
  | 0, x => valueClass_bijective.1 <| by
      show valueClass (free.classA 0 (valueClass x • constantOne)) = valueClass x
      rw [map_smul, map_smul, valueClass_classA]
      exact mul_one _
  | p + 1, x => (subsingleton_cohomologyA_succ p).elim _ _

theorem classB_repB : ∀ q x, free.classB q (repB q x) = x
  | 0, x => subsingleton_cohomologyB_zero.elim _ _
  | 1, x => integralClass_bijective.1 <| by
      show integralClass (free.classB 1 (integralClass x • lengthForm)) = integralClass x
      rw [map_smul, map_smul]
      rw [integralClass_classB, integral_lengthForm]
      exact mul_one _
  | q + 2, x => (subsingleton_cohomologyB_succ q).elim _ _

/-! ## The step kernel -/

/-- The coordinate of a point of the interval. -/
def pos (x : free.M) : ℝ := (x : unitInterval).1

/-- The value of the propagator: the second coordinate, lowered by one unless it is the smaller
one. -/
def step (a b : ℝ) : ℝ := b - if b < a then 0 else 1

/-- The propagator. -/
def kernel : free.PairForm 0 := fun x =>
  ContinuousAlternatingMap.constOfIsEmpty ℝ
    (TangentSpace ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) x) (Fin 0) (step (pos x.1) (pos x.2))

theorem pos_injective : Function.Injective pos := fun _ _ h => Subtype.ext h

theorem step_eventuallyEq {a b : ℝ} (h : a ≠ b) :
    (fun z : ℝ × ℝ => step z.1 z.2) =ᶠ[𝓝 (a, b)] fun z => z.2 - if b < a then 0 else 1 := by
  rcases h.lt_or_gt with hab | hab
  · filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds (x := (a, b)) hab]
      with z hz
    rw [step, if_neg (not_lt.2 (le_of_lt hz)), if_neg (not_lt.2 hab.le)]
  · filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds (x := (a, b)) hab]
      with z hz
    rw [step, if_pos hz, if_pos hab]

theorem step_contDiffAt {a b : ℝ} (h : a ≠ b) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => step z.1 z.2) (a, b) :=
  (contDiffAt_snd.sub contDiffAt_const).congr_of_eventuallyEq (step_eventuallyEq h)

/-- In each chart the coordinate of the interval is affine. -/
theorem exists_val_extChartAt_symm (c : unitInterval) :
    ∃ α β : ℝ, β ≠ 0 ∧ ∀ z ∈ (extChartAt (𝓡∂ 1) c).target,
      (((extChartAt (𝓡∂ 1) c).symm z : unitInterval) : ℝ) = α + β * z 0 := by
  by_cases hc : (c : ℝ) < 1
  · refine ⟨0, 1, one_ne_zero, fun z hz => ?_⟩
    simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hc, OpenPartialHomeomorph.extend,
      PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply] at hz ⊢
    simp [IccLeftChart, modelWithCornersEuclideanHalfSpace] at hz ⊢
    simp [hz.1, hz.2.le]
  · refine ⟨1, -1, by norm_num, fun z hz => ?_⟩
    simp only [extChartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hc),
      OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply] at hz ⊢
    simp [IccRightChart, modelWithCornersEuclideanHalfSpace] at hz ⊢
    simp [hz.1, hz.2.le]
    ring

theorem exists_pos_extChartAt_symm (x₀ : free.M) :
    ∃ α β : ℝ, β ≠ 0 ∧ ∀ z ∈ (extChartAt (𝓡∂ (0 + 1)) x₀).target,
      pos ((extChartAt (𝓡∂ (0 + 1)) x₀).symm z) = α + β * z 0 :=
  exists_val_extChartAt_symm x₀

theorem nearbyPairMap_fst (c : NearbyPair 0) :
    (nearbyPairMap c).1 0 = c.2.1 * c.2.2.1 0 := by
  simp [nearbyPairMap]

theorem nearbyPairMap_snd (c : NearbyPair 0) :
    (nearbyPairMap c).2 0 = c.2.1 * (c.2.2.1 0 + c.2.2.2.1 * c.2.2.2.2 0) := by
  simp [nearbyPairMap, mul_add]

/-- The kernel is smooth on the blown-up two-point space. -/
theorem isSmooth_kernel : IsSmoothOnTwoPoints free kernel := by
  refine ⟨fun x₀ => ?_, fun x₀ => ?_⟩
  · obtain ⟨α₁, β₁, -, h₁⟩ := exists_pos_extChartAt_symm x₀.1
    obtain ⟨α₂, β₂, -, h₂⟩ := exists_pos_extChartAt_symm x₀.2
    rw [show kernel = fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) x) (Fin 0)
        (step (pos x.1) (pos x.2)) from rfl, formInChart_constOfIsEmpty]
    intro z hz
    obtain ⟨hzt, hne⟩ := hz
    rw [extChartAt_prod] at hzt
    refine ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ _ ℝ (Fin 0)).contDiff.contDiffAt
      |>.comp_contDiffWithinAt z ?_)
    have hd : α₁ + β₁ * z.1 0 ≠ α₂ + β₂ * z.2 0 := by
      rw [← h₁ _ hzt.1, ← h₂ _ hzt.2]
      rw [mem_preimage, extChartAt_prod] at hne
      exact fun h => hne (pos_injective h)
    refine ContDiffWithinAt.congr_of_mem ((step_contDiffAt hd).comp z
      (f := fun w : EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1)) =>
        (α₁ + β₁ * w.1 0, α₂ + β₂ * w.2 0)) ?_).contDiffWithinAt (fun w hw => ?_) ⟨by
          rwa [extChartAt_prod], hne⟩
    · fun_prop
    · have hw1 := hw.1
      rw [extChartAt_prod] at hw1 ⊢
      show step _ _ = step (α₁ + β₁ * w.1 0) (α₂ + β₂ * w.2 0)
      rw [← h₁ _ hw1.1, ← h₂ _ hw1.2]
      rfl
  · obtain ⟨α, β, hβ, hch⟩ := exists_pos_extChartAt_symm x₀
    refine ⟨fun c => ContinuousAlternatingMap.constOfIsEmpty ℝ (NearbyPair 0) (Fin 0)
      (α + β * (nearbyPairMap c).2 0 - if β * c.2.2.2.2 0 < 0 then 0 else 1), fun c hc => ?_,
      fun c hc ht hr => ?_⟩
    · refine ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ _ ℝ (Fin 0)).contDiff.contDiffAt
        |>.comp_contDiffWithinAt c (ContDiffAt.contDiffWithinAt ?_))
      have hw : β * c.2.2.2.2 0 ≠ 0 := mul_ne_zero hβ fun h => hc.2.2.1 <| by
        ext i; rw [@Subsingleton.elim (Fin 1) inferInstance i 0]; exact h
      refine ContDiffAt.sub ?_ ((contDiffAt_const (c := if β * c.2.2.2.2 0 < 0 then (0 : ℝ)
        else 1)).congr_of_eventuallyEq ?_)
      · simp only [nearbyPairMap_snd]; fun_prop
      · have hcont : Continuous fun d : NearbyPair 0 => β * d.2.2.2.2 0 := by fun_prop
        rcases hw.lt_or_gt with h | h
        · filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds h] with d hd
          rw [if_pos h, if_pos (mem_Iio.1 hd)]
        · filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds h] with d hd
          rw [if_neg (not_lt.2 h.le), if_neg (not_lt.2 (le_of_lt (mem_Ioi.1 hd)))]
    · obtain ⟨-, -, -, -, -, -, hm1, hm2⟩ := hc
      ext v
      show α + β * (nearbyPairMap c).2 0 - (if β * c.2.2.2.2 0 < 0 then (0 : ℝ) else 1) =
        step (pos ((extChartAt ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) (x₀, x₀)).symm
          (nearbyPairMap c)).1) (pos ((extChartAt ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
            (x₀, x₀)).symm (nearbyPairMap c)).2)
      rw [extChartAt_prod]
      show _ = step (pos ((extChartAt (𝓡∂ (0 + 1)) x₀).symm (nearbyPairMap c).1))
        (pos ((extChartAt (𝓡∂ (0 + 1)) x₀).symm (nearbyPairMap c).2))
      rw [hch _ hm1, hch _ hm2, step, nearbyPairMap_fst, nearbyPairMap_snd]
      congr 1
      refine if_congr ?_ rfl rfl
      have htr : 0 < c.2.1 * c.2.2.2.1 := mul_pos ht hr
      constructor <;> intro h
      · nlinarith [mul_neg_of_pos_of_neg htr h]
      · by_contra h'
        nlinarith [mul_nonneg htr.le (not_lt.1 h')]

theorem pos_inclLeft (z : EuclideanSpace ℝ (Fin 0)) : pos (free.incl (Sum.inl z)) = 0 := rfl

theorem pos_inclRight (z : EuclideanSpace ℝ (Fin 0)) : pos (free.incl (Sum.inr z)) = 1 := rfl

theorem kernel_boundary (z : free.N) (x : free.M) (h : x ≠ free.incl z) :
    step (pos x) (pos (free.incl z)) = 0 := by
  have h0 : 0 ≤ pos x := (x : unitInterval).2.1
  have h1 : pos x ≤ 1 := (x : unitInterval).2.2
  have hne : pos x ≠ pos (free.incl z) := fun e => h (pos_injective e)
  obtain z | z := z
  · rw [pos_inclLeft] at hne ⊢
    rw [step, if_pos (lt_of_le_of_ne h0 (Ne.symm hne)), sub_zero]
  · rw [pos_inclRight] at hne ⊢
    rw [step, if_neg (not_lt.2 h1), sub_self]

theorem extDeriv_kernel (x : free.M × free.M) (h : x.1 ≠ x.2)
    (v : TangentSpace ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) x) :
    Manifold.extDeriv ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) kernel x ![v] =
      mfderiv (𝓡∂ (0 + 1)) 𝓘(ℝ, ℝ) pos x.2 v.2 := by
  set C : ℝ := if pos x.2 < pos x.1 then 0 else 1
  have hp : MDifferentiableAt (𝓡∂ (0 + 1)) 𝓘(ℝ, ℝ) pos x.2 :=
    smooth_val.mdifferentiableAt (by simp)
  have hcont : Continuous fun y : free.M × free.M => (pos y.1, pos y.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have he : (fun y : free.M × free.M => step (pos y.1) (pos y.2)) =ᶠ[𝓝 x]
      fun y => pos y.2 - C :=
    hcont.continuousAt.eventually (step_eventuallyEq fun e => h (pos_injective e))
  have hd := (hp.hasMFDerivAt.comp x (hasMFDerivAt_snd x)).sub
    (hasMFDerivAt_const (I := (𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) (I' := 𝓘(ℝ, ℝ)) C x)
  have hd' := hd.congr_of_eventuallyEq he
  refine (extDeriv_constOfIsEmpty_apply _ x hd'.mdifferentiableAt v).trans ?_
  rw [hd'.mfderiv]
  exact sub_zero _

theorem lengthForm_apply (x : free.M) (v : TangentSpace (𝓡∂ (0 + 1)) x) :
    lengthForm.1.1 x ![v] = mfderiv (𝓡∂ (0 + 1)) 𝓘(ℝ, ℝ) pos x v :=
  extDeriv_constOfIsEmpty_apply pos x (smooth_val.mdifferentiableAt (by simp)) v

theorem wedgeAt_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 0]→L[ℝ] ℝ) (b : E [⋀^Fin (1 + 0)]→L[ℝ] ℝ) (v : Fin (0 + (1 + 0)) → E) :
    wedgeAt a b v = a ![] * b (v ∘ Fin.natAdd 0) := by
  have : Subsingleton (Equiv.Perm (Fin (0 + (1 + 0)))) :=
    inferInstanceAs (Subsingleton (Equiv.Perm (Fin 1)))
  rw [WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum,
    Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin (0 + (1 + 0)))) (Finset.mem_univ _)
      fun σ _ hσ => absurd (Subsingleton.elim _ _) hσ]
  simp only [Equiv.Perm.sign_one, Nat.factorial]
  norm_num
  exact Or.inl (congrArg a (Subsingleton.elim _ _))

theorem crossValue_zero_one (a : EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ)
    (w : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    crossValue (n := 0) a b w = a ![] * b ![(w 0).2] := by
  rw [crossValue, wedgeValue]
  refine (dif_pos rfl).trans ((wedgeAt_zero_left _ _ _).trans ?_)
  refine congrArg₂ (· * ·) (congrArg a (Subsingleton.elim _ _)) ?_
  refine (wedgeAt_one_zero _ _ _).trans ((mul_one _).trans (congrArg b (funext fun i => ?_)))
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst hi
  rfl

/-- The rank of the cohomology of degree `p` relative to no end. -/
def rankA : Fin (0 + 2) → ℕ := ![1, 0]

/-- The class of the constant one as a basis. -/
def basisA : ∀ p : Fin (0 + 2), Basis (Fin (rankA p)) ℝ (free.cohomologyA p) :=
  Fin.cases ((Basis.singleton (Fin 1) ℝ).map
      (LinearEquiv.ofBijective valueClass valueClass_bijective).symm)
    (Fin.cases (haveI : Subsingleton (free.cohomologyA ((Fin.succ (0 : Fin 1)) : ℕ)) :=
      subsingleton_cohomologyA_succ 0; Basis.empty (ι := Fin 0) _)
      (fun i => i.elim0))

/-- The class of the length form as a basis. -/
def basisB : ∀ p : Fin (0 + 2), Basis (Fin (rankA p)) ℝ (free.cohomologyB (0 + 1 - p)) :=
  Fin.cases ((Basis.singleton (Fin 1) ℝ).map
      (LinearEquiv.ofBijective integralClass integralClass_bijective).symm)
    (Fin.cases (haveI : Subsingleton (free.cohomologyB (0 + 1 - ((Fin.succ (0 : Fin 1)) : ℕ))) :=
      subsingleton_cohomologyB_zero; Basis.empty (ι := Fin 0) _)
      (fun i => i.elim0))

theorem repA_basisA_zero (i : Fin (rankA 0)) : repA 0 (basisA 0 i) = constantOne := by
  show valueClass ((LinearEquiv.ofBijective valueClass valueClass_bijective).symm
    (Basis.singleton (Fin 1) ℝ i)) • constantOne = _
  exact ((congrArg (fun t => valueClass ((LinearEquiv.ofBijective valueClass valueClass_bijective).symm t) • constantOne)
    (Basis.singleton_apply (Fin 1) ℝ i)).trans (congrArg (· • constantOne)
      ((LinearEquiv.ofBijective valueClass valueClass_bijective).apply_symm_apply 1))).trans
        (one_smul ℝ constantOne)

theorem repB_basisB_zero (i : Fin (rankA 0)) : repB 1 (basisB 0 i) = lengthForm := by
  show integralClass ((LinearEquiv.ofBijective integralClass integralClass_bijective).symm
    (Basis.singleton (Fin 1) ℝ i)) • lengthForm = _
  exact ((congrArg (fun t => integralClass ((LinearEquiv.ofBijective integralClass integralClass_bijective).symm t) • lengthForm)
    (Basis.singleton_apply (Fin 1) ℝ i)).trans (congrArg (· • lengthForm)
      ((LinearEquiv.ofBijective integralClass integralClass_bijective).apply_symm_apply 1))).trans
        (one_smul ℝ lengthForm)

theorem duality_basis (p : Fin (0 + 2)) (i j : Fin (rankA p)) :
    free.wedgeIntegral (repB _ (basisB p i)).1.1 (repA _ (basisA p j)).1.1 =
      if i = j then 1 else 0 := by
  fin_cases p
  · have hij : i = j := @Subsingleton.elim (Fin 1) inferInstance i j
    rw [if_pos hij]
    show free.wedgeIntegral (repB 1 (basisB 0 i)).1.1 (repA 0 (basisA 0 j)).1.1 = 1
    rw [repA_basisA_zero, repB_basisB_zero, wedgeIntegral_one_zero]
    rw [integralClass_classB, valueClass_classA, integral_lengthForm]
    exact one_mul 1
  · exact (show Fin 0 from i).elim0

theorem sphereZero_positive_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x)) :
    b.orientation = (sphereOrientation 0).toFun x ↔ 0 < (x : EuclideanSpace ℝ (Fin 1)) 0 := by
  rw [basis_orientation_eq_sphereOrientation_iff, Basis.det_apply]
  simp [Basis.toMatrix_apply]

theorem frameSign_sphereZero (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    frameSign ((sphereOrientation 0).toFun u) (chartFrame (𝓡 0) u u) =
      (u : EuclideanSpace ℝ (Fin 1)) 0 := by
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]; infer_instance
  have hu : (u : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (u : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
    have h := mem_sphere_zero_iff_norm.1 u.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simpa [sq_eq_one_iff] using h
  rw [frameSign]
  rcases hu with h | h
  · have : Subsingleton (TangentSpace (𝓡 0) u) :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    rw [if_pos ⟨Basis.empty _, funext fun i => isEmptyElim i,
      (sphereZero_positive_iff u _).2 (by rw [h]; exact one_pos)⟩, h]
  · rw [if_neg, h]
    rintro ⟨b, -, hb⟩
    have := (sphereZero_positive_iff u b).1 hb
    linarith

theorem chartSign_interior {y : free.M} (h : pos y < 1) : chartSign free y = 1 := by
  unfold chartSign
  rw [show free.orientation.toFun y = Orientation.line from
    Orientation.icc_toFun_of_lt (x := 0) (y := 1) h]
  exact if_pos ⟨lineBasis, funext fun i => (lineBasis_apply i).trans
    (congrArg (fun j : Fin 1 => EuclideanSpace.single j (1 : ℝ)) (Subsingleton.elim _ _)), rfl⟩

theorem pos_interior {y : free.M} (hy : (𝓡∂ (0 + 1)).IsInteriorPoint y) :
    0 < pos y ∧ pos y < 1 := by
  have hne : ∀ z, y ≠ free.incl z := fun z h => by
    have : y ∈ (𝓡∂ (0 + 1)).boundary free.M :=
      (isBoundaryPoint_iff_mem_range free y).2 ⟨z, h.symm⟩
    exact ((𝓡∂ (0 + 1)).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy this
  refine ⟨lt_of_le_of_ne (y : unitInterval).2.1 fun e => hne (Sum.inl 0) (Subtype.ext e.symm),
    lt_of_le_of_ne (y : unitInterval).2.2 fun e => hne (Sum.inr 0) (Subtype.ext e)⟩

theorem val_chart_shift {c : unitInterval} (h1 : (c : ℝ) < 1)
    (v : EuclideanSpace ℝ (Fin 1)) (hlo : 0 ≤ (c : ℝ) + v 0) (hhi : (c : ℝ) + v 0 ≤ 1) :
    (((extChartAt (𝓡∂ 1) c).symm (extChartAt (𝓡∂ 1) c c + v) : unitInterval) : ℝ) =
      c + v 0 := by
  simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top h1, OpenPartialHomeomorph.extend,
    PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, OpenPartialHomeomorph.toFun_eq_coe,
    ModelWithCorners.toPartialEquiv_coe, ModelWithCorners.toPartialEquiv_coe_symm,
    Function.comp_apply]
  simp [IccLeftChart, modelWithCornersEuclideanHalfSpace, hlo, hhi]

theorem pos_spherePair {y : free.M} (h1 : pos y < 1) {r : ℝ} (hr : 0 < r) (hr0 : r < pos y)
    (hr1 : r < 1 - pos y) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)
    (hu : |(u : EuclideanSpace ℝ (Fin (0 + 1))) 0| ≤ 1) :
    pos (spherePair free y r u).1 = pos y + r * (u : EuclideanSpace ℝ (Fin (0 + 1))) 0 := by
  obtain ⟨hl, hh⟩ := abs_le.1 hu
  refine val_chart_shift (c := y) h1 (r • (u : EuclideanSpace ℝ (Fin (0 + 1)))) ?_ ?_
  · show 0 ≤ pos y + r * (u : EuclideanSpace ℝ (Fin (0 + 1))) 0
    nlinarith [mul_le_mul_of_nonneg_left hl hr.le]
  · show pos y + r * (u : EuclideanSpace ℝ (Fin (0 + 1))) 0 ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hh hr.le]

/-- The two points of the sphere of dimension zero. -/
def spherePoint (b : Bool) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨EuclideanSpace.single 0 (if b then 1 else -1), by cases b <;> simp⟩

theorem spherePoint_bijective : Function.Bijective spherePoint := by
  refine ⟨fun a b h => ?_, fun u => ?_⟩
  · have := congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 =>
      (u : EuclideanSpace ℝ (Fin 1)) 0) h
    cases a <;> cases b <;> simp [spherePoint] at this ⊢ <;> linarith
  · have h := mem_sphere_zero_iff_norm.1 u.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    have h' : (u : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (u : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
      simpa [sq_eq_one_iff] using h
    rcases h' with h' | h'
    · exact ⟨true, Subtype.ext (PiLp.ext fun i => by
        rw [Subsingleton.elim i 0]; simp [spherePoint, h'])⟩
    · exact ⟨false, Subtype.ext (PiLp.ext fun i => by
        rw [Subsingleton.elim i 0]; simp [spherePoint, h'])⟩

/-- About an interior point the kernel jumps by one. -/
theorem tendsto_kernel (y : free.M) (hy : (𝓡∂ (0 + 1)).IsInteriorPoint y) :
    Tendsto (fun r => chartSign free y *
      Manifold.integral (𝓡 0) (Manifold.sphereOrientation 0)
        (Manifold.pullback (𝓡 0) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) (spherePair free y r) kernel))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨h0, h1⟩ := pos_interior hy
  let e : Bool ≃ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Equiv.ofBijective _ spherePoint_bijective
  let _ : Fintype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := Fintype.ofEquiv Bool e
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min h0 (sub_pos.2 h1))] with r ⟨hr, hrlt⟩
  rw [chartSign_interior h1, one_mul, integral_eq_sum_of_dim_zero, ← e.sum_comp,
    Fintype.sum_bool]
  have hr0 := lt_of_lt_of_le hrlt (min_le_left _ _)
  have hr1 := lt_of_lt_of_le hrlt (min_le_right _ _)
  have hval : ∀ b : Bool, Manifold.pullback (𝓡 0) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1)))
      (spherePair free y r) kernel (e b) ![] =
      step (pos y + r * (if b then (1 : ℝ) else -1)) (pos y) := fun b => by
    have hs : ((spherePoint b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
        EuclideanSpace ℝ (Fin (0 + 1))) 0 = if b then 1 else -1 := by
      simp [spherePoint]
    show step (pos (spherePair free y r (spherePoint b)).1) (pos y) = _
    rw [pos_spherePair h1 hr hr0 hr1 (spherePoint b) (by rw [hs]; cases b <;> simp), hs]
  rw [hval, hval, frameSign_sphereZero, frameSign_sphereZero]
  simp [e, spherePoint, step, hr, hr.le]

/-- The gauge fixing of the interval. -/
def gauge : GaugeFixing free where
  repA := repA
  classA_repA := classA_repA
  repB := repB
  classB_repB := classB_repB
  propagator := kernel
  isPropagator := by
    refine ⟨isSmooth_kernel, fun z hz => absurd hz (notMem_empty z),
      fun z _ x hx u w => kernel_boundary z x hx, ⟨rankA, basisA, basisB, duality_basis, ?_⟩,
      tendsto_kernel⟩
    intro x hx w
    rw [Fin.sum_univ_two, show w = ![w 0] from funext fun i => by fin_cases i; rfl,
      extDeriv_kernel x hx]
    show _ = (-1 : ℝ) ^ 0 * ∑ i : Fin 1, _ + (-1 : ℝ) ^ 1 * ∑ i : Fin 0, _
    rw [pow_zero, one_mul, Fin.sum_univ_zero, mul_zero, add_zero, Fin.sum_univ_one]
    show _ = crossValue (n := 0) ((repA 0 (basisA 0 (0 : Fin 1))).1.1 x.1)
      ((repB 1 (basisB 0 (0 : Fin 1))).1.1 x.2) ![w 0]
    refine ((congrArg₂ (fun (α : free.closedA 0) (β : free.closedB 1) =>
      crossValue (n := 0) (α.1.1 x.1) (β.1.1 x.2) ![w 0]) (repA_basisA_zero (0 : Fin 1))
        (repB_basisB_zero (0 : Fin 1))).trans ((crossValue_zero_one _ _ _).trans ?_)).symm
    exact (one_mul _).trans (lengthForm_apply x.2 (w 0).2)

end BVBFV.IntervalModel
