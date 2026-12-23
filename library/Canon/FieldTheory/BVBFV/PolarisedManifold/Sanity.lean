import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Models.BVBFV.Interval
import Canon.Lemmas.FieldTheory.BVBFV.CylinderCohomology
import Canon.Lemmas.FieldTheory.BVBFV.IntervalIntegral
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Manifold.OrientedBoundary.Sanity
import Canon.Manifold.Integral.Sanity
import Canon.Manifold.RelativeDeRham.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.TorusModel
import Canon.Lemmas.Manifold.IntervalForms
import Canon.Lemmas.Checks.ResidualFields.Dimension
import Canon.Lemmas.Checks.ResidualFields.Exchange
import Canon.Lemmas.Checks.ResidualFields.OneForms
import Canon.Lemmas.FieldTheory.BVBFV.ResidualBasis
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Representatives
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.HandleCalculus.StandardBalls
import Canon.Lemmas.Manifold.DeRhamPeriods.Dirichlet
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for polarised manifolds and their residual fields

The unit interval, whose boundary is the negative point `0` and the positive point `1`, is a
polarised manifold.  If no end carries the `A`-representation, the residual `a` is a constant of
degree one and the residual `b` the class of a one-form relative to both ends, of degree minus
two; their pairing is `-∫ β`.  If both ends carry it there is no residual field of degree one,
and none at all if one end does.  Every polarised manifold has exactly one pairing of its residual
fields, and on the torus the constant and a form of top degree pair to its integral.

In every dimension `d` the residual fields are computed for a ball and for a cylinder with each of
the polarisations of the boundary.  The two polarisations of a ball give isomorphic residual fields
only for `d = 3`, where the exchange of the representations preserves the pairing on every
manifold; for the shift `k` in place of one they do so only for `2k = d - 1`.  The classes are the
singular cohomology of pairs, by periods.  The pairing is odd symplectic, and on dual bases of
classes it has the source's signs.
-/

noncomputable section

namespace BVBFV.PolarisedManifoldSanity

open scoped Manifold ContDiff Topology
open Module Set Filter

set_option maxSynthPendingDepth 3

open Manifold IntervalModel TorusModel AlgebraicTopology
open BordismB (ClosedOrientedManifold)

local instance : ChartedSpace (EuclideanHalfSpace 1) unitInterval := instIccChartedSpace 0 1
local instance : IsManifold (𝓡∂ 1) ∞ unitInterval := instIsManifoldIcc 0 1

/-- The interval without an end in the `A`-representation. -/
abbrev free : PolarisedManifold 0 := interval (∅ : Set Ends)

/-- The interval is a segment with two end points. -/
theorem range_incl_free : range free.incl = ({0, 1} : Set unitInterval) := by
  show range endMap = _
  rw [endMap, Sum.elim_range, range_const, range_const]
  rfl

/-- The parts in the two representations fill the boundary and do not meet. -/
theorem aPart_union_bPart {n : ℕ} (P : PolarisedManifold n) :
    P.aPart ∪ P.bPart = univ ∧ Disjoint P.aPart P.bPart :=
  ⟨union_compl_self _, disjoint_compl_right⟩

/-- The orientation of the boundary is not a choice. -/
theorem boundary_orientation_forced {n : ℕ} (P : PolarisedManifold n) [Nonempty P.N] :
    ¬ (-P.boundaryOrientation).IsBoundary P.incl P.orientation :=
  Orientation.IsBoundary.not_neg P.isBoundary

/-- The part in the `B`-representation is a union of components. -/
theorem isClopen_bPart {n : ℕ} (P : PolarisedManifold n) : IsClopen P.bPart :=
  P.isClopen_aPart.compl

/-- The constant one. -/
def constantOne : free.closedA 0 :=
  ⟨⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (0 + 1)) x) (Fin 0)
      (1 : ℝ), isSmoothForm_constOfIsEmpty_const 1, fun _ hy => absurd hy (notMem_empty _)⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩

theorem isBoundaryPoint_iff_mem_range {n : ℕ} (P : PolarisedManifold n) (x : P.M) :
    x ∈ (𝓡∂ (n + 1)).boundary P.M ↔ x ∈ range P.incl := by
  rw [P.isBoundary.2.2.1]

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

/-- The integral over the interval of the classes relative to both ends. -/
def integralClass : free.cohomologyB 1 →ₗ[ℝ] ℝ :=
  Submodule.liftQ _
    ({ toFun := fun β => Manifold.integral (𝓡∂ (0 + 1)) free.orientation β.1.1
       map_add' := fun β γ => integral_add_of_isSmoothForm (𝓡∂ (0 + 1)) free.orientation
         β.1.2.1 γ.1.2.1
       map_smul' := fun c β => integral_smul (𝓡∂ (0 + 1)) free.orientation c β.1.1 } :
      free.closedB 1 →ₗ[ℝ] ℝ) <| by
    rintro β ⟨η, hη⟩
    refine LinearMap.mem_ker.2 ((congrArg (Manifold.integral (𝓡∂ (0 + 1)) free.orientation)
      hη).symm.trans ?_)
    refine integral_extDeriv_eq_zero_of_tangential (k := 0) free.orientation η.2.1 fun x hx v _ => ?_
    obtain ⟨y, rfl⟩ := (isBoundaryPoint_iff_mem_range free x).1 hx
    exact (congrArg _ (Subsingleton.elim _ _)).trans
      (apply_incl_eq_zero free η fun h => notMem_empty _ h)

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

/-- The coordinate of the residual `b` of degree minus two. -/
def coordB (g : ℤ) : ResidualFields free g →ₗ[ℝ] ℝ :=
  if h : g = -2 then
    integralClass ∘ₗ LinearMap.proj (φ := fun k : {k : ℕ // (k : ℤ) = ((0 : ℕ) : ℤ) - 1 - g} =>
      free.cohomologyB k.1) ⟨1, by omega⟩ ∘ₗ LinearMap.snd ℝ _ _
  else 0

/-- The coordinate of the residual `a` of degree one. -/
def coordA (g : ℤ) : ResidualFields free g →ₗ[ℝ] ℝ :=
  if h : g = 1 then
    valueClass ∘ₗ LinearMap.proj (φ := fun k : {k : ℕ // (k : ℤ) = 1 - g} => free.cohomologyA k.1)
      ⟨0, by omega⟩ ∘ₗ LinearMap.fst ℝ _ _
  else 0

theorem coordA_eq_zero {g : ℤ} (h : g ≠ 1) : coordA g = 0 := by
  rw [coordA, dif_neg h]

theorem coordB_eq_zero {g : ℤ} (h : g ≠ -2) : coordB g = 0 := by
  rw [coordB, dif_neg h]

theorem coordB_residualA (p : ℕ) (x : free.cohomologyA p) :
    coordB (1 - p) (residualA free p x) = 0 := by
  rw [coordB]
  split_ifs with h
  · exact map_zero integralClass
  · rfl

theorem coordA_residualB (q : ℕ) (x : free.cohomologyB q) :
    coordA ((0 : ℕ) - 1 - q) (residualB free q x) = 0 := by
  rw [coordA]
  split_ifs with h
  · exact map_zero valueClass
  · rfl

theorem coordA_residualA (x : free.cohomologyA 0) :
    coordA (1 - (0 : ℕ)) (residualA free 0 x) = valueClass x := by
  rw [coordA, dif_pos (by norm_num)]
  refine congrArg valueClass ?_
  exact Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))} =>
    free.cohomologyA k.1) ⟨0, by norm_num⟩ x

theorem coordB_residualB (x : free.cohomologyB 1) :
    coordB ((0 : ℕ) - 1 - (1 : ℕ)) (residualB free 1 x) = integralClass x := by
  rw [coordB, dif_pos (by norm_num)]
  refine congrArg integralClass ?_
  exact Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) =
    ((0 : ℕ) : ℤ) - 1 - (((0 : ℕ) : ℤ) - 1 - ((1 : ℕ) : ℤ))} => free.cohomologyB k.1)
    ⟨1, by norm_num⟩ x

theorem coordA_residualA_eq_zero {p : ℕ} (hp : p ≠ 0) (x : free.cohomologyA p) :
    coordA (1 - p) (residualA free p x) = 0 :=
  LinearMap.congr_fun (coordA_eq_zero (g := (1 : ℤ) - p) (by omega)) _

theorem coordB_residualB_eq_zero {q : ℕ} (hq : q ≠ 1) (x : free.cohomologyB q) :
    coordB ((0 : ℕ) - 1 - q) (residualB free q x) = 0 :=
  LinearMap.congr_fun (coordB_eq_zero (g := ((0 : ℕ) : ℤ) - 1 - q) (by omega)) _

/-- The pairing of the residual fields of the interval. -/
def intervalPairing (g h : ℤ) : ResidualFields free g →ₗ[ℝ] ResidualFields free h →ₗ[ℝ] ℝ :=
  -((coordB g).smulRight (coordA h) + (coordA g).smulRight (coordB h))

theorem intervalPairing_apply (g h : ℤ) (v : ResidualFields free g) (w : ResidualFields free h) :
    intervalPairing g h v w = -(coordB g v * coordA h w + coordA g v * coordB h w) := rfl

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

theorem wedgeIntegral_one_zero (α : free.closedA 0) (β : free.closedB 1) :
    free.wedgeIntegral β.1.1 α.1.1 =
      integralClass (free.classB 1 β) * valueClass (free.classA 0 α) := by
  rw [PolarisedManifold.wedgeIntegral, wedgeForms_constant, integral_smul]
  show α.1.1 (0 : unitInterval) ![] * _ = _
  rw [mul_comm]; rfl

/-- **The interval example:** this is the pairing of the residual fields. -/
theorem isResidualPairing_interval : IsResidualPairing free intervalPairing := by
  refine ⟨fun g h v w => ?_, fun g h hgh => ?_, fun p p' x y => ?_, fun q q' x y => ?_,
    fun p q α β => ?_⟩
  · rw [intervalPairing_apply, intervalPairing_apply]; ring
  · refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    rw [intervalPairing_apply]
    have h1 : coordB g v * coordA h w = 0 := by
      by_cases hg : g = -2
      · rw [coordA_eq_zero (g := h) (by omega), LinearMap.zero_apply, mul_zero]
      · rw [coordB_eq_zero hg, LinearMap.zero_apply, zero_mul]
    have h2 : coordA g v * coordB h w = 0 := by
      by_cases hg : g = 1
      · rw [coordB_eq_zero (g := h) (by omega), LinearMap.zero_apply, mul_zero]
      · rw [coordA_eq_zero hg, LinearMap.zero_apply, zero_mul]
    rw [h1, h2]; simp
  · rw [intervalPairing_apply, coordB_residualA, coordB_residualA]; simp
  · rw [intervalPairing_apply, coordA_residualB, coordA_residualB]; simp
  · rw [intervalPairing_apply, coordA_residualB, zero_mul, add_zero]
    by_cases hpq : p = 0 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := hpq
      rw [coordA_residualA, coordB_residualB, wedgeIntegral_one_zero]
      norm_num
    · have hw : free.wedgeIntegral β.1.1 α.1.1 = 0 := by
        by_cases hd : q + p = 1
        · obtain rfl : q = 0 := by omega
          rw [closedB_zero β]
          show Manifold.integral (𝓡∂ (0 + 1)) free.orientation _ = 0
          refine (congrArg _ (funext fun x => ?_)).trans (integral_zero (𝓡∂ (0 + 1)) free.orientation _)
          refine ContinuousAlternatingMap.ext fun v => ?_
          refine (WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
          refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
          exact mul_eq_zero_of_right _ (mul_eq_zero_of_left rfl _)
        · exact integral_of_degree_ne (𝓡∂ (0 + 1)) free.orientation _
            (by rw [finrank_euclideanSpace_fin]; omega)
      rw [hw]
      refine Eq.trans ?_ (mul_zero ((-1 : ℝ) ^ (1 + 0 * (1 + p)))).symm
      refine (neg_eq_zero (α := ℝ)).2 ?_
      by_cases hq : q = 1
      · exact mul_eq_zero_of_right _ (coordA_residualA_eq_zero (fun h => hpq ⟨h, hq⟩) _)
      · exact mul_eq_zero_of_left (coordB_residualB_eq_zero hq _) _

/-- The pairing of the length form with the constant one is minus one. -/
theorem pairing_length_one
    (b : ∀ g h, ResidualFields free g →ₗ[ℝ] ResidualFields free h →ₗ[ℝ] ℝ)
    (hb : IsResidualPairing free b) :
    b ((0 : ℕ) - 1 - (1 : ℕ)) (1 - (0 : ℕ)) (residualB free 1 (free.classB 1 lengthForm))
      (residualA free 0 (free.classA 0 constantOne)) = -1 := by
  rw [hb.2.2.2.2 0 1 constantOne lengthForm, wedgeIntegral_one_zero]
  show _ * (Manifold.integral (𝓡∂ (0 + 1)) free.orientation lengthForm.1.1 * (1 : ℝ)) = -1
  rw [integral_lengthForm]
  norm_num

/-- The zero form is not the pairing. -/
theorem not_isResidualPairing_zero :
    ¬ IsResidualPairing free fun g h =>
      (0 : ResidualFields free g →ₗ[ℝ] ResidualFields free h →ₗ[ℝ] ℝ) := fun hb =>
  by simpa using pairing_length_one _ hb

/-- Without an end in the `A`-representation there is a residual field of degree one, a constant. -/
theorem nontrivial_degree_one : Nontrivial (ResidualFields free 1) := by
  refine ⟨⟨residualA free 0 (free.classA 0 constantOne), 0, fun h => ?_⟩⟩
  have h1 := congrArg (coordA (1 - (0 : ℕ))) h
  rw [coordA_residualA] at h1
  exact one_ne_zero (α := ℝ) (h1.trans (map_zero _))

/-- It has a partner of degree minus two. -/
theorem nontrivial_degree_neg_two : Nontrivial (ResidualFields free (-2)) := by
  refine ⟨⟨residualB free 1 (free.classB 1 lengthForm), 0, fun h => ?_⟩⟩
  have h1 := congrArg (coordB ((0 : ℕ) - 1 - (1 : ℕ))) h
  rw [coordB_residualB] at h1
  exact one_ne_zero (α := ℝ) (integral_lengthForm.symm.trans (h1.trans (map_zero _)))

/-- With both ends in the `A`-representation there is no residual field of degree one. -/
theorem subsingleton_degree_one :
    Subsingleton (ResidualFields (interval (univ : Set Ends)) 1) := by
  have : PreconnectedSpace (interval (univ : Set Ends)).M :=
    inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1))
  refine ⟨fun v w => Prod.ext (funext fun k => ?_) (funext fun k => ?_)⟩
  · obtain ⟨k, hk⟩ := k
    obtain rfl : k = 0 := by omega
    exact (RelativeDeRhamSanity.subsingleton_zero (𝓡∂ (0 + 1)) _ (𝓡 0) _
      (s := ⟨univ, isOpen_univ⟩) (univ_nonempty (α := Ends))).elim _ _
  · exact absurd k.2 (by omega)

/-- A residual field has a degree from `-d` to `1` or from `-1` to `d - 2`: none has degree
greater than both `1` and `d - 2`. -/
theorem subsingleton_high_degree {n : ℕ} (P : PolarisedManifold n) {g : ℤ} (h1 : 1 < g)
    (hn : (n : ℤ) - 1 < g) : Subsingleton (ResidualFields P g) :=
  ⟨fun v w => Prod.ext (funext fun k => absurd k.2 (by omega))
    (funext fun k => absurd k.2 (by omega))⟩

variable {n : ℕ}

/-! ### The boundary -/

/-- **Stokes' theorem**: the boundary carries the outward orientation. -/
theorem stokes (P : PolarisedManifold n)
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin n]→L[ℝ] ℝ)
    (hη : IsSmoothForm (𝓡∂ (n + 1)) η) :
    Manifold.integral (𝓡∂ (n + 1)) P.orientation (Manifold.extDeriv (𝓡∂ (n + 1)) η) =
      Manifold.integral (𝓡 n) P.boundaryOrientation (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl η) :=
  Orientation.IsBoundary.integral_extDeriv_eq P.isBoundary P.smooth_incl hη

/-- The two parts split the boundary of the manifold into two disjoint compact sets. -/
theorem parts_split (P : PolarisedManifold n) :
    IsCompact (P.incl '' P.aPart) ∧ IsCompact (P.incl '' P.bPart) ∧
      Disjoint (P.incl '' P.aPart) (P.incl '' P.bPart) ∧
      P.incl '' P.aPart ∪ P.incl '' P.bPart = (𝓡∂ (n + 1)).boundary P.M := by
  obtain ⟨-, hemb, hrange, -, -⟩ := P.isBoundary
  obtain ⟨h₁, h₂, hd, hb⟩ :=
    isClosed_image_and_boundary_eq hrange hemb P.aPart P.isClopen_aPart
  exact ⟨h₁.isCompact, h₂.isCompact, hd, hb.symm⟩

/-- The segment with both ends positive is not bounded by them. -/
theorem not_isBoundary_both_positive :
    ¬ ((Orientation.euclidean 0).sum (Orientation.euclidean 0)).IsBoundary IntervalForms.ends
      (Orientation.icc (0 : ℝ) 1) := by
  intro h
  let _ : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval := instIccChartedSpace 0 1
  let _ : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval := instIsManifoldIcc 0 1
  have hs : IsSmoothForm (𝓡∂ 1) (IntervalForms.ofFun fun _ => 1) :=
    isSmoothForm_constOfIsEmpty_const 1
  have h1 := Orientation.IsBoundary.integral_extDeriv_eq h
    (ContMDiff.sumElim contMDiff_const contMDiff_const) hs
  have h0 := IntervalForms.integral_extDeriv_ofFun hs
  rw [sub_self] at h0
  have : Fintype (EuclideanSpace ℝ (Fin 0)) := Fintype.ofSubsingleton 0
  rw [integral_eq_sum_of_zero_dim, Fintype.sum_sum_type, Fintype.sum_subsingleton _ 0,
    Fintype.sum_subsingleton _ 0] at h1
  have hl : frameSign (((Orientation.euclidean 0).sum (Orientation.euclidean 0)).toFun
      (Sum.inl 0)) (chartFrame (𝓡 0) (Sum.inl 0 : IntervalForms.Points) (Sum.inl 0)) = 1 :=
    (frameSign_euclidean_zero 0 _).1
  have hr : frameSign (((Orientation.euclidean 0).sum (Orientation.euclidean 0)).toFun
      (Sum.inr 0)) (chartFrame (𝓡 0) (Sum.inr 0 : IntervalForms.Points) (Sum.inr 0)) = 1 :=
    (frameSign_euclidean_zero 0 _).1
  rw [hl, hr] at h1
  have h2 : (0 : ℝ) = 1 * 1 + 1 * 1 := h0.symm.trans h1
  norm_num at h2

/-! ### Residual fields -/

/-- The residual fields of a degree vanish when the classes of the two degrees do. -/
theorem subsingleton_residualFields (P : PolarisedManifold n) (g : ℤ)
    (hA : ∀ k : ℕ, (k : ℤ) = 1 - g → Subsingleton (P.cohomologyA k))
    (hB : ∀ k : ℕ, (k : ℤ) = (n : ℤ) - 1 - g → Subsingleton (P.cohomologyB k)) :
    Subsingleton (ResidualFields P g) := by
  have := fun k : {k : ℕ // (k : ℤ) = 1 - g} => hA k.1 k.2
  have := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} => hB k.1 k.2
  unfold ResidualFields
  infer_instance

/-- The residual fields of degree `g` are the classes of degree `1 - g` relative to the
`A`-part, when the other family is zero. -/
theorem finrank_residualFields_left (P : PolarisedManifold n) (g : ℤ) (p : ℕ)
    (hp : (p : ℤ) = 1 - g)
    (hB : ∀ k : ℕ, (k : ℤ) = (n : ℤ) - 1 - g → Subsingleton (P.cohomologyB k)) :
    finrank ℝ (ResidualFields P g) = finrank ℝ (P.cohomologyA p) := by
  have := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} => hB k.1 k.2
  let f : ResidualFields P g →ₗ[ℝ] P.cohomologyA p :=
    (LinearMap.proj (R := ℝ) (φ := fun k : {k : ℕ // (k : ℤ) = 1 - g} => P.cohomologyA k.1)
      ⟨p, hp⟩) ∘ₗ LinearMap.fst ℝ _ _
  refine (LinearEquiv.ofBijective f ⟨fun v w h => ?_, fun x => ?_⟩).finrank_eq
  · refine Prod.ext (funext fun k => ?_) (Subsingleton.elim _ _)
    obtain ⟨k, hk⟩ := k
    obtain rfl : k = p := by omega
    exact h
  · refine ⟨(fun k => (show k.1 = p from by omega) ▸ x, 0), rfl⟩

/-- The residual fields of degree `g` are the classes of degree `n - 1 - g` relative to the
`B`-part, when the other family is zero. -/
theorem finrank_residualFields_right (P : PolarisedManifold n) (g : ℤ) (q : ℕ)
    (hq : (q : ℤ) = (n : ℤ) - 1 - g)
    (hA : ∀ k : ℕ, (k : ℤ) = 1 - g → Subsingleton (P.cohomologyA k)) :
    finrank ℝ (ResidualFields P g) = finrank ℝ (P.cohomologyB q) := by
  have := fun k : {k : ℕ // (k : ℤ) = 1 - g} => hA k.1 k.2
  let f : ResidualFields P g →ₗ[ℝ] P.cohomologyB q :=
    (LinearMap.proj (R := ℝ)
      (φ := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} => P.cohomologyB k.1) ⟨q, hq⟩) ∘ₗ
      LinearMap.snd ℝ _ _
  refine (LinearEquiv.ofBijective f ⟨fun v w h => ?_, fun x => ?_⟩).finrank_eq
  · refine Prod.ext (Subsingleton.elim _ _) (funext fun k => ?_)
    obtain ⟨k, hk⟩ := k
    obtain rfl : k = q := by omega
    exact h
  · refine ⟨(0, fun k => (show k.1 = q from by omega) ▸ x), rfl⟩

/-- The cohomology of the interval relative to a part, outside degree one. -/
theorem subsingleton_interval {s t : Set Ends} (k : ℕ)
    (h : (k = 0 ∧ t.Nonempty) ∨ (k = 1 ∧ t ≠ univ) ∨ 2 ≤ k) :
    Subsingleton ((interval s).dirichletCohomology ⟨t, isOpen_discrete t⟩ k) := by
  rcases h with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | hk
  · exact IntervalForms.subsingleton_cohomology_zero ht
  · exact IntervalForms.subsingleton_cohomology_one ht
  · exact IntervalForms.subsingleton_cohomology_of_two_le hk

/-- **The mixed polarisations of the interval have no residual fields.** -/
theorem interval_mixed_residualFields {s : Set Ends} (hs : s.Nonempty) (hs' : s ≠ univ) (g : ℤ) :
    Subsingleton (ResidualFields (interval s) g) := by
  refine subsingleton_residualFields _ g (fun k _ => ?_) (fun k _ => ?_)
  · exact subsingleton_interval (s := s) k <| match k with
      | 0 => Or.inl ⟨rfl, hs⟩
      | 1 => Or.inr (Or.inl ⟨rfl, hs'⟩)
      | k + 2 => Or.inr (Or.inr (Nat.le_add_left 2 k))
  · have hc : sᶜ.Nonempty := nonempty_compl.2 hs'
    have hc' : sᶜ ≠ univ := fun h => hs.ne_empty (compl_univ_iff.1 h)
    exact subsingleton_interval (s := s) k <| match k with
      | 0 => Or.inl ⟨rfl, hc⟩
      | 1 => Or.inr (Or.inl ⟨rfl, hc'⟩)
      | k + 2 => Or.inr (Or.inr (Nat.le_add_left 2 k))

/-- The interval has a line of classes of degree one relative to both ends. -/
theorem finrank_classes_one {t : Set IntervalForms.Points} (ht : t = univ) :
    finrank ℝ (relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap
      (IntervalForms.part t) 1) = 1 := by
  refine Eq.trans ?_ (finrank_self ℝ)
  exact ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _
    (relativeClass (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap (IntervalForms.part t) 1
      (IntervalForms.closedDt t))) (IntervalForms.bijective_smul_classDt ht)).finrank_eq).symm

/-- The interval has a line of classes of degree zero relative to nothing. -/
theorem finrank_classes_zero {t : Set IntervalForms.Points} (ht : t = ∅) :
    finrank ℝ (relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap
      (IntervalForms.part t) 0) = 1 := by
  refine Eq.trans ?_ (finrank_self ℝ)
  exact ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _
    (relativeClass (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap (IntervalForms.part t) 0
      (IntervalForms.closedOne ht))) (IntervalForms.bijective_smul_classOne ht)).finrank_eq).symm

/-- **Two `A`-ends give a coordinate of degree `0` and one of degree `-1`.** -/
theorem interval_A_residualFields :
    finrank ℝ (ResidualFields (interval univ) 0) = 1 ∧
      finrank ℝ (ResidualFields (interval univ) (-1)) = 1 ∧
      ∀ g : ℤ, g ≠ 0 → g ≠ -1 → Subsingleton (ResidualFields (interval univ) g) := by
  have hA : ∀ k : ℕ, k ≠ 1 → Subsingleton ((interval univ).cohomologyA k) := fun k hk =>
    subsingleton_interval k <| match k, hk with
      | 0, _ => Or.inl ⟨rfl, univ_nonempty⟩
      | k + 2, _ => Or.inr (Or.inr (Nat.le_add_left 2 k))
  have hB : ∀ k : ℕ, k ≠ 0 → Subsingleton ((interval univ).cohomologyB k) := fun k hk =>
    subsingleton_interval k <| match k, hk with
      | 1, _ => Or.inr (Or.inl ⟨rfl, compl_ne_univ.2 (univ_nonempty (α := Ends))⟩)
      | k + 2, _ => Or.inr (Or.inr (Nat.le_add_left 2 k))
  refine ⟨?_, ?_, fun g h0 h1 => ?_⟩
  · rw [finrank_residualFields_left _ 0 1 (by norm_num) fun k hk => hB k (by omega)]
    exact finrank_classes_one rfl
  · rw [finrank_residualFields_right _ (-1) 0 (by norm_num) fun k hk => hA k (by omega)]
    exact finrank_classes_zero compl_univ
  · exact subsingleton_residualFields _ g (fun k hk => hA k (by omega))
      fun k hk => hB k (by omega)

/-- **Two `B`-ends give a coordinate of degree `1` and one of degree `-2`.** -/
theorem interval_B_residualFields :
    finrank ℝ (ResidualFields (interval ∅) 1) = 1 ∧
      finrank ℝ (ResidualFields (interval ∅) (-2)) = 1 := by
  have hA : ∀ k : ℕ, k ≠ 0 → Subsingleton ((interval ∅).cohomologyA k) := fun k hk =>
    subsingleton_interval k <| match k, hk with
      | 1, _ => Or.inr (Or.inl ⟨rfl, empty_ne_univ⟩)
      | k + 2, _ => Or.inr (Or.inr (Nat.le_add_left 2 k))
  have hB : ∀ k : ℕ, k ≠ 1 → Subsingleton ((interval ∅).cohomologyB k) := fun k hk =>
    subsingleton_interval k <| match k, hk with
      | 0, _ => Or.inl ⟨rfl, Sum.inl 0, fun h => h⟩
      | k + 2, _ => Or.inr (Or.inr (Nat.le_add_left 2 k))
  constructor
  · rw [finrank_residualFields_left _ 1 0 (by norm_num) fun k hk => hB k (by omega)]
    exact finrank_classes_zero rfl
  · rw [finrank_residualFields_right _ (-2) 1 (by norm_num) fun k hk => hA k (by omega)]
    exact finrank_classes_one compl_empty

/-- The component of a residual field given by a class relative to the `A`-part. -/
theorem residualA_fst (P : PolarisedManifold n) (p : ℕ) (x : P.cohomologyA p)
    (hp : (p : ℤ) = 1 - (1 - p)) : (residualA P p x).1 ⟨p, hp⟩ = x :=
  Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))} => P.cohomologyA k.1) ⟨p, hp⟩ x

/-- The component of a residual field given by a class relative to the `B`-part. -/
theorem residualB_snd (P : PolarisedManifold n) (q : ℕ) (y : P.cohomologyB q)
    (hq : (q : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)) : (residualB P q y).2 ⟨q, hq⟩ = y :=
  Pi.single_eq_same
    (M := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)} => P.cohomologyB k.1) ⟨q, hq⟩ y

/-- A class is determined by its residual field. -/
theorem residualA_injective (P : PolarisedManifold n) (p : ℕ) :
    Function.Injective (residualA P p) := fun x y h => by
  rw [← residualA_fst P p x (by ring), h, residualA_fst]

/-! ### The cohomology of pairs -/

/-- **The classes relative to a part of the boundary are the cohomology of the pair**, a closed
form going to its periods. -/
theorem exists_pairEquiv (P : PolarisedManifold n) (q : ℕ) :
    (∃ e : P.cohomologyA q ≃ₗ[ℝ] relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) q,
      ∀ η : P.closedA q, DeRhamPeriods.HasPeriods (P.incl '' P.aPart) η.1.1 (e (P.classA q η))) ∧
    ∃ e : P.cohomologyB q ≃ₗ[ℝ] relativeCohomology ℝ P.M ℝ (P.incl '' P.bPart) q,
      ∀ η : P.closedB q, DeRhamPeriods.HasPeriods (P.incl '' P.bPart) η.1.1 (e (P.classB q η)) := by
  have hj := DeRhamPeriods.IsBoundaryEmbedding.of_isBoundary P.smooth_incl P.isBoundary
  exact ⟨⟨hj.deRhamEquiv P.isClopen_aPart q, hj.hasPeriods_deRhamEquiv P.isClopen_aPart⟩,
    hj.deRhamEquiv (isClopen_bPart P) q, hj.hasPeriods_deRhamEquiv (isClopen_bPart P)⟩

/-- **The residual fields are the cohomology of two pairs**: in degree `g` they are
`H^p(M, ∂₁M) ⊕ H^q(M, ∂₂M)` for `p = 1 - g` and `q = d - 2 - g`. -/
theorem residualFields_pairs (P : PolarisedManifold n) {g : ℤ} {p q : ℕ} (hp : (p : ℤ) = 1 - g)
    (hq : (q : ℤ) = (n : ℤ) - 1 - g) :
    Nonempty (ResidualFields P g ≃ₗ[ℝ] relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) p ×
      relativeCohomology ℝ P.M ℝ (P.incl '' P.bPart) q) := by
  obtain ⟨⟨e, -⟩, -⟩ := exists_pairEquiv P p
  obtain ⟨-, e', -⟩ := exists_pairEquiv P q
  let _ : Unique {k : ℕ // (k : ℤ) = 1 - g} :=
    ⟨⟨⟨p, hp⟩⟩, fun k => Subtype.ext (Int.natCast_inj.1 (k.2.trans hp.symm))⟩
  let _ : Unique {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} :=
    ⟨⟨⟨q, hq⟩⟩, fun k => Subtype.ext (Int.natCast_inj.1 (k.2.trans hq.symm))⟩
  exact ⟨((LinearEquiv.piUnique ℝ fun k : {k : ℕ // (k : ℤ) = 1 - g} =>
    P.cohomologyA k.1).trans e).prodCongr ((LinearEquiv.piUnique ℝ
      fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} => P.cohomologyB k.1).trans e')⟩

/-! ### The pairing -/

/-- The product of a constant and a form integrates as its multiple. -/
theorem wedgeIntegral_const (P : PolarisedManifold n) {t : ℝ}
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin 0]→L[ℝ] ℝ) (h : ∀ x, η x ![] = t)
    (θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    P.wedgeIntegral η θ = t * Manifold.integral (𝓡∂ (n + 1)) P.orientation θ :=
  LocalCohomology.pairing_degree_zero
    (by rw [finrank_euclideanSpace_fin, Nat.zero_add]) fun x => Or.inl (h x)

/-- **Every polarised manifold has exactly one pairing of its residual fields.** -/
theorem existsUnique_isResidualPairing (P : PolarisedManifold n) :
    ∃! b, IsResidualPairing P b :=
  exists_unique_isResidualPairing P

/-- The pairing vanishes off total degree `-1` because of its values on classes: the integral of a
form of another degree is zero. -/
theorem pairing_eq_zero_of_values {P : PolarisedManifold n}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : ∀ g h v w, b g h v w = b h g w v)
    (hA : ∀ (p p' : ℕ) x y, b (1 - p) (1 - p') (residualA P p x) (residualA P p' y) = 0)
    (hB : ∀ (q q' : ℕ) x y,
      b ((n : ℤ) - 1 - q) ((n : ℤ) - 1 - q') (residualB P q x) (residualB P q' y) = 0)
    (hBA : ∀ (p q : ℕ) (α : P.closedA p) (β : P.closedB q),
      b ((n : ℤ) - 1 - q) (1 - p) (residualB P q (P.classB q β)) (residualA P p (P.classA p α)) =
        (-1) ^ (1 + n * (1 + p)) * P.wedgeIntegral β.1.1 α.1.1)
    {g h : ℤ} (hgh : g + h ≠ -1) : b g h = 0 := by
  have h₀ (p q : ℕ) (x : P.cohomologyA p) (y : P.cohomologyB q)
      (e : (n : ℤ) - 1 - q + (1 - p) ≠ -1) :
      b ((n : ℤ) - 1 - q) (1 - p) (residualB P q y) (residualA P p x) = 0 := by
    obtain ⟨α, rfl⟩ := classA_surjective P _ x
    obtain ⟨β, rfl⟩ := classB_surjective P _ y
    rw [hBA, P.wedgeIntegral_eq_zero_of_ne (by omega), mul_zero]
  have hv {g : ℤ} (v : ResidualFields P g)
      (h₁ : ∀ (p : ℕ) x, g + (1 - p) ≠ -1 → b g (1 - p) v (residualA P p x) = 0)
      (h₂ : ∀ (q : ℕ) y, g + ((n : ℤ) - 1 - q) ≠ -1 →
        b g ((n : ℤ) - 1 - q) v (residualB P q y) = 0) (h : ℤ) (hgh : g + h ≠ -1) :
      b g h v = 0 := by
    have := congrFun (residual_ext P (X := fun _ => ℝ)
      (f := fun h => if g + h = -1 then 0 else b g h v) (f' := fun _ => 0)
      (fun p x => by split_ifs with e <;> [rfl; exact h₁ p x e])
      fun q y => by split_ifs with e <;> [rfl; exact h₂ q y e]) h
    rwa [if_neg hgh] at this
  have := congrFun (residual_ext P (X := fun _ => ResidualFields P h →ₗ[ℝ] ℝ)
    (f := fun g => if g + h = -1 then 0 else b g h) (f' := fun _ => 0)
    (fun p x => by
      split_ifs with e
      · rfl
      · exact hv _ (fun p' y _ => hA p p' x y)
          (fun q y e => (hb _ _ _ _).trans (h₀ p q x y (by omega))) h e)
    fun q y => by
      split_ifs with e
      · rfl
      · exact hv _ (fun p x e => h₀ p q x y e) (fun q' y' _ => hB q q' y y') h e) g
  rwa [if_neg hgh] at this

/-- The constant one relative to nothing on the interval. -/
def oneB : (interval univ).closedB 0 :=
  IntervalForms.closedOne (s := (univ : Set Ends)ᶜ) compl_univ

/-- The differential of the parameter relative to both ends. -/
def dtA : (interval univ).closedA 1 :=
  IntervalForms.closedDt univ

/-- The product of the two classes of the interval has integral one. -/
theorem wedgeIntegral_oneB_dtA : (interval univ).wedgeIntegral oneB.1.1 dtA.1.1 = 1 := by
  rw [wedgeIntegral_const (interval univ) (t := 1) _ (fun _ => rfl), one_mul]
  exact IntervalForms.integral_dt

/-- **On the interval the constant and `dt` pair to `-1`, in both orders.** -/
theorem interval_pairing_value
    (b : ∀ g h, ResidualFields (interval univ) g →ₗ[ℝ] ResidualFields (interval univ) h →ₗ[ℝ] ℝ)
    (hb : IsResidualPairing (interval univ) b) :
    b _ _ (residualB (interval univ) 0 ((interval univ).classB 0 oneB))
        (residualA (interval univ) 1 ((interval univ).classA 1 dtA)) = -1 ∧
      b _ _ (residualA (interval univ) 1 ((interval univ).classA 1 dtA))
        (residualB (interval univ) 0 ((interval univ).classB 0 oneB)) = -1 := by
  have h := hb.2.2.2.2 1 0 dtA oneB
  rw [wedgeIntegral_oneB_dtA] at h
  norm_num at h
  exact ⟨h, (hb.1 _ _ _ _).trans h⟩

/-- With no residual fields the zero form is the pairing. -/
theorem isResidualPairing_zero_mixed {s : Set Ends} (hs : s.Nonempty) (hs' : s ≠ univ) :
    IsResidualPairing (interval s) (fun _ _ => 0) := by
  obtain ⟨b, hb, -⟩ := existsUnique_isResidualPairing (interval s)
  have := fun g => interval_mixed_residualFields hs hs' g
  have he : b = fun _ _ => 0 := funext fun g => funext fun h => LinearMap.ext fun v => by
    rw [Subsingleton.elim v 0, map_zero, map_zero]
  exact he ▸ hb

/-- The constant one relative to nothing on the torus. -/
def oneTorus : torus.closedB 0 :=
  ⟨⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1,
    isSmoothForm_constOfIsEmpty_const 1, fun y hy => absurd (mem_univ y) hy⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩

/-- **On the torus the constant and a form of degree two pair to its integral.** -/
theorem torus_pairing : ∃ α : torus.closedA 2,
    Manifold.integral (𝓡∂ (1 + 1)) torus.orientation α.1.1 ≠ 0 ∧
      ∀ b, IsResidualPairing torus b →
        b _ _ (residualB torus 0 (torus.classB 0 oneTorus)) (residualA torus 2 (torus.classA 2 α)) =
          Manifold.integral (𝓡∂ (1 + 1)) torus.orientation α.1.1 := by
  obtain ⟨θ, hθ, hne⟩ := exists_integral_torus_ne_zero
  refine ⟨⟨⟨θ, hθ, fun y _ =>
      ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin 1)) (by simp) _⟩,
    LinearMap.mem_ker.2 (eq_zero_of_finrank_lt (by simp) _)⟩, hne, fun b hb => ?_⟩
  rw [hb.2.2.2.2, wedgeIntegral_const torus (t := 1) _ (fun _ => rfl)]
  norm_num

/-! ### Balls -/

/-- The manifold `P` with the part `s` of its boundary in the `A`-representation. -/
abbrev withPart (P : PolarisedManifold n) {s : Set P.N} (hs : IsClopen s) : PolarisedManifold n :=
  { P with aPart := s, isClopen_aPart := hs }

/-- A connected boundary has only two polarisations. -/
theorem aPart_of_connected (P : PolarisedManifold n) [PreconnectedSpace P.N] :
    P.aPart = univ ∨ P.aPart = ∅ :=
  (isClopen_iff.1 P.isClopen_aPart).symm

/-- **In every dimension `d ≥ 2` the closed unit ball, bounded by the unit sphere, is a polarised
manifold.** -/
theorem exists_ball [NeZero n] : ∃ (P : PolarisedManifold n)
    (ι : P.M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
    range (fun y => (ι (P.incl y)).1) = Metric.sphere 0 1 := by
  obtain ⟨W, ι, ⟨hi, hs, -⟩, hr, ho⟩ := HandleCalculus.exists_standardBall (NeZero.one_le (n := n))
  let e : W.carrier ≃ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    (Equiv.ofInjective ι hi).trans (Equiv.setCongr hr)
  have he : Continuous e := Continuous.subtype_mk hs.continuous _
  refine ⟨ofBordism W, he.homeoOfEquivCompactToT2, ?_⟩
  ext z
  constructor
  · rintro ⟨x | y, rfl⟩
    · exact isEmptyElim x
    · have hy := y.2
      rw [← ho y] at hy
      exact hy
  · exact fun hz => ⟨Sum.inr ⟨z, hz⟩, ho ⟨z, hz⟩⟩

/-- A ball is contractible. -/
theorem contractibleSpace_of_ball (P : PolarisedManifold n)
    (ι : P.M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContractibleSpace P.M := by
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact ι.contractibleSpace

/-- **A ball with its sphere in the `A`-representation**: one coordinate has degree `d - 2` and one
has degree `1 - d`. -/
theorem ball_A_residualFields (P : PolarisedManifold n)
    (ι : P.M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (g : ℤ) :
    finrank ℝ (ResidualFields (withPart P isClopen_univ) g) =
      (if g = (n : ℤ) - 1 then 1 else 0) + if g = -n then 1 else 0 := by
  have := contractibleSpace_of_ball P ι
  have : ContractibleSpace (withPart P isClopen_univ).M := this
  have h : ∀ q, finrank ℝ ((withPart P isClopen_univ).cohomologyB q) = if q = 0 then 1 else 0 :=
    Checks.finrank_cohomology_contractible (withPart P isClopen_univ) compl_univ
  rw [Checks.finrank_residualFields_eq_B, h, h]
  split_ifs <;> first | rfl | omega

/-- **A ball with its sphere in the `B`-representation**: one coordinate has degree `1` and one has
degree `-2`. -/
theorem ball_B_residualFields (P : PolarisedManifold n)
    (ι : P.M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (g : ℤ) :
    finrank ℝ (ResidualFields (withPart P isClopen_empty) g) =
      (if g = 1 then 1 else 0) + if g = -2 then 1 else 0 := by
  have := contractibleSpace_of_ball P ι
  have : ContractibleSpace (withPart P isClopen_empty).M := this
  have h : ∀ q, finrank ℝ ((withPart P isClopen_empty).cohomologyA q) = if q = 0 then 1 else 0 :=
    Checks.finrank_cohomology_contractible (withPart P isClopen_empty) rfl
  rw [Checks.finrank_residualFields_eq_A, h, h]
  split_ifs <;> first | rfl | omega

/-! ### The exchange of the representations -/

/-- The residual fields of two manifolds are isomorphic as BV vector spaces: an isomorphism
preserves the degrees and the pairings. -/
def AreBVIsomorphic (P P' : PolarisedManifold n) : Prop :=
  ∃ f : ∀ g, ResidualFields P g ≃ₗ[ℝ] ResidualFields P' g,
    ∀ b b', IsResidualPairing P b → IsResidualPairing P' b' →
      ∀ g h v w, b' g h (f g v) (f h w) = b g h v w

/-- **In dimension `d = 3` the exchange of the representations gives isomorphic residual
fields**: this is the case `2k = d - 1` of the source. -/
theorem exchange_dimension_three (P : PolarisedManifold 2) :
    AreBVIsomorphic P (withPart P P.isClopen_aPart.compl) := by
  refine ⟨Checks.exchangeResidual P rfl, fun b b' hb hb' g h v w => ?_⟩
  rw [hb.eq_residualPairing, hb'.eq_residualPairing]
  exact Checks.residualPairing_exchange rfl v w

/-- **The two polarisations of a ball have isomorphic residual fields only in dimension three.** -/
theorem ball_exchange_iff (P : PolarisedManifold n)
    (ι : P.M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    AreBVIsomorphic (withPart P isClopen_univ) (withPart P isClopen_empty) ↔ n + 1 = 3 := by
  constructor
  · rintro ⟨f, -⟩
    have h := (f (n - 1)).finrank_eq
    rw [ball_A_residualFields P ι, ball_B_residualFields P ι, if_pos rfl] at h
    split_ifs at h <;> omega
  · intro h
    obtain rfl : n = 2 := by omega
    have e : ∀ {s t : Set P.N} (hs : IsClopen s) (ht : IsClopen t), s = t →
        withPart P hs = withPart P ht := by
      rintro s _ _ _ rfl
      rfl
    have h := exchange_dimension_three (withPart P isClopen_univ)
    exact e isClopen_univ.compl isClopen_empty compl_univ ▸ h

/-! ### Other shifts -/

/-- The residual fields of degree `g` for the shift `k` of the source,
`H(M, ∂₁M)[k] ⊕ H(M, ∂₂M)[d - 1 - k]`. -/
abbrev shiftedFields (P : PolarisedManifold n) (k g : ℤ) : Type :=
  ((p : {p : ℕ // (p : ℤ) = k - g}) → P.cohomologyA p.1) ×
    ((q : {q : ℕ // (q : ℤ) = (n : ℤ) - k - g}) → P.cohomologyB q.1)

/-- **The residual fields are those of the shift one.** -/
theorem shiftedFields_one (P : PolarisedManifold n) (g : ℤ) :
    shiftedFields P 1 g = ResidualFields P g := rfl

/-- They are counted by the classes relative to the two parts. -/
theorem finrank_shiftedFields (P : PolarisedManifold n) (k g : ℤ) :
    finrank ℝ (shiftedFields P k g) =
      (if 0 ≤ k - g then finrank ℝ (P.cohomologyA (k - g).toNat) else 0) +
        if 0 ≤ (n : ℤ) - k - g then finrank ℝ (P.cohomologyB ((n : ℤ) - k - g).toNat) else 0 := by
  have := P.finiteDimensional_cohomologyA
  have := P.finiteDimensional_cohomologyB
  rw [finrank_prod, Checks.finrank_pi_natCast_eq _ P.cohomologyA,
    Checks.finrank_pi_natCast_eq _ P.cohomologyB]

/-- **The two polarisations of a ball have isomorphic residual fields only for `2k = d - 1`.** -/
theorem ball_shift_iff (P : PolarisedManifold n)
    (ι : P.M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (k : ℤ) :
    (∀ g, Nonempty (shiftedFields (withPart P isClopen_univ) k g ≃ₗ[ℝ]
      shiftedFields (withPart P isClopen_empty) k g)) ↔ 2 * k = n := by
  have := contractibleSpace_of_ball P ι
  have : ContractibleSpace (withPart P isClopen_univ).M := this
  have : ContractibleSpace (withPart P isClopen_empty).M := this
  have hB : ∀ q, finrank ℝ ((withPart P isClopen_univ).cohomologyB q) = if q = 0 then 1 else 0 :=
    Checks.finrank_cohomology_contractible (withPart P isClopen_univ) compl_univ
  have hA : ∀ q, finrank ℝ ((withPart P isClopen_empty).cohomologyA q) = if q = 0 then 1 else 0 :=
    Checks.finrank_cohomology_contractible (withPart P isClopen_empty) rfl
  have h₁ (g : ℤ) : finrank ℝ (shiftedFields (withPart P isClopen_univ) k g) =
      (if g = k - n - 1 then 1 else 0) + if g = n - k then 1 else 0 := by
    rw [finrank_shiftedFields, Checks.finrank_cohomologyA_toNat (withPart P isClopen_univ)
      (b := (n : ℤ) + 1 - k + g) (by ring), hB, hB]
    split_ifs <;> first | rfl | omega
  have h₂ (g : ℤ) : finrank ℝ (shiftedFields (withPart P isClopen_empty) k g) =
      (if g = k then 1 else 0) + if g = -k - 1 then 1 else 0 := by
    rw [finrank_shiftedFields, ← Checks.finrank_cohomologyA_toNat (withPart P isClopen_empty)
      (a := k + 1 + g) (by ring), hA, hA]
    split_ifs <;> first | rfl | omega
  have := fun P : PolarisedManifold n => P.finiteDimensional_cohomologyA
  have := fun P : PolarisedManifold n => P.finiteDimensional_cohomologyB
  refine ⟨fun h => ?_, fun h g => ?_⟩
  · have h' := (h (n - k)).some.finrank_eq
    rw [h₁, h₂, if_pos rfl] at h'
    split_ifs at h' <;> omega
  · have : ∀ a : ℤ, Subsingleton {k : ℕ // (k : ℤ) = a} := fun a =>
      ⟨fun k l => Subtype.ext (Int.natCast_inj.1 (k.2.trans l.2.symm))⟩
    have := fun a : ℤ => Finite.of_subsingleton (α := {k : ℕ // (k : ℤ) = a})
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    rw [h₁, h₂]
    split_ifs <;> omega

/-! ### Cylinders -/

/-- The cylinder `[0, 1] × M` over a closed manifold, whose boundary is `M ⊕ M`. -/
abbrev cylinder [NeZero n] (M : ClosedOrientedManifold n) : PolarisedManifold n :=
  ofBordism (BordismB.cylinder M)

/-- The Betti number of a closed manifold in degree `k`, zero for negative `k`. -/
def betti (M : ClosedOrientedManifold n) (k : ℤ) : ℕ :=
  if 0 ≤ k then finrank ℝ (relativeCohomology ℝ M.carrier ℝ ∅ k.toNat) else 0

variable [NeZero n] (M : ClosedOrientedManifold n)

/-- The classes of a cylinder relative to nothing are those of its base. -/
theorem finrank_cohomology_cylinder {s : Set (cylinder M).N} (hs : s = ∅) (h : IsOpen s) (q : ℕ) :
    finrank ℝ ((cylinder M).dirichletCohomology ⟨s, h⟩ q) =
      finrank ℝ (relativeCohomology ℝ M.carrier ℝ ∅ q) := by
  subst hs
  refine ((DeRhamPeriods.IsBoundaryEmbedding.of_isBoundary (cylinder M).smooth_incl
    (cylinder M).isBoundary).deRhamEquiv isClopen_empty q).finrank_eq.trans ?_
  exact Checks.finrank_relativeCohomology_cylinder M.carrier (image_empty _) q

/-- **A cylinder with both ends in the `A`-representation** has the residual fields
`T*[-1](H(M)[d - 2])`: a class of degree `k` of the base gives a coordinate of degree `d - 2 - k`
and a conjugate one of degree `k + 1 - d`. -/
theorem cylinder_A_residualFields (g : ℤ) :
    finrank ℝ (ResidualFields (withPart (cylinder M) isClopen_univ) g) =
      betti M (n - 1 - g) + betti M (n + g) := by
  have h : ∀ q, finrank ℝ ((withPart (cylinder M) isClopen_univ).cohomologyB q) =
      finrank ℝ (relativeCohomology ℝ M.carrier ℝ ∅ q) :=
    finrank_cohomology_cylinder M compl_univ _
  rw [Checks.finrank_residualFields_eq_B, h, h]
  rfl

/-- **A cylinder with both ends in the `B`-representation** has the residual fields
`T*[-1](H(M)[1])`: a class of degree `k` of the base gives a coordinate of degree `1 - k` and a
conjugate one of degree `k - 2`. -/
theorem cylinder_B_residualFields (g : ℤ) :
    finrank ℝ (ResidualFields (withPart (cylinder M) isClopen_empty) g) =
      betti M (1 - g) + betti M (2 + g) := by
  have h : ∀ q, finrank ℝ ((withPart (cylinder M) isClopen_empty).cohomologyA q) =
      finrank ℝ (relativeCohomology ℝ M.carrier ℝ ∅ q) :=
    finrank_cohomology_cylinder M rfl _
  rw [Checks.finrank_residualFields_eq_A, h, h]
  rfl

/-- **A cylinder with one end in each representation has no residual fields**, whichever end is in
the `A`-representation. -/
theorem cylinder_mixed_residualFields (g : ℤ) :
    Subsingleton (ResidualFields (withPart (cylinder M) isClopen_range_inl) g) ∧
      Subsingleton (ResidualFields (withPart (cylinder M) isClopen_range_inr) g) := by
  have hA := fun k => (subsingleton_cohomology_cylinder M k).1
  have hB := fun k => (subsingleton_cohomology_cylinder M k).2
  have e : ∀ {s t : TopologicalSpace.Opens (cylinder M).N} {k : ℕ}, (s : Set (cylinder M).N) = t →
      Subsingleton ((cylinder M).dirichletCohomology s k) →
        Subsingleton ((cylinder M).dirichletCohomology t k) :=
    fun h => SetLike.coe_injective h ▸ id
  refine ⟨subsingleton_residualFields _ g (fun k _ => hA k) fun k _ => hB k,
    subsingleton_residualFields _ g (fun k _ => ?_) fun k _ => ?_⟩
  · exact e isCompl_range_inl_range_inr.compl_eq (hB k)
  · exact e isCompl_range_inl_range_inr.symm.compl_eq.symm (hA k)

omit [NeZero n]

/-! ### Dual bases -/

/-- **The residual fields are a BV vector space**: their pairing is odd symplectic. -/
theorem isOddSymplectic_residualPairing (P : PolarisedManifold n)
    (b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ) (hb : IsResidualPairing P b) :
    IsOddSymplectic b :=
  hb.isOddSymplectic

/-- **The residual fields of each degree have finite dimension.** -/
theorem finite_residualFields (P : PolarisedManifold n) (g : ℤ) :
    Module.Finite ℝ (ResidualFields P g) := by
  have h (z : ℤ) : Subsingleton {k : ℕ // (k : ℤ) = z} :=
    ⟨fun k l => Subtype.ext (by have := k.2; have := l.2; omega)⟩
  have := fun k : {k : ℕ // (k : ℤ) = 1 - g} => P.finiteDimensional_cohomologyA k.1
  have := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} => P.finiteDimensional_cohomologyB k.1
  exact Module.Finite.prod

/-- **The source's coordinates**: a basis `χⱼ` of `H^p(M, ∂₁M)`, whose coordinates have degree
`z = 1 - p`, has a dual basis `χⁱ` of `H^(d - p)(M, ∂₂M)`, with `∫ χⁱ χⱼ = δ`, and on the two bases
the pairing is `(-1) ^ (1 + (d - 1) z) δ`. -/
theorem exists_dual_basis (P : PolarisedManifold n)
    (b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ) (hb : IsResidualPairing P b)
    {p q : ℕ} (hpq : q + p = n + 1) {z : ℤ} (hz : z = 1 - p) {ι : Type} [Fintype ι] [DecidableEq ι]
    (χ : Basis ι ℝ (P.cohomologyA p)) :
    ∃ χ' : Basis ι ℝ (P.cohomologyB q),
      (∀ i j (β : P.closedB q) (α : P.closedA p), P.classB q β = χ' i → P.classA p α = χ j →
        P.wedgeIntegral β.1.1 α.1.1 = if i = j then 1 else 0) ∧
      ∀ i j, b _ _ (residualB P q (χ' i)) (residualA P p (χ j)) =
        if i = j then (-1) ^ (1 + n * z) else 0 := by
  have := P.finiteDimensional_cohomologyA p
  have := P.finiteDimensional_cohomologyB q
  have hinj : Function.Injective (classPairing P p q) := (injective_iff_map_eq_zero _).2 fun y hy =>
    eq_zero_of_classPairing_right P hpq y (LinearMap.congr_fun hy)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Checks.finrank_cohomologyA P hpq).symm.trans Subspace.dual_finrank_eq.symm)).1 hinj
  choose v hv using fun i => hsurj (χ.coord i)
  have hδ : ∀ i j, classPairing P p q (v i) (χ j) = if i = j then 1 else 0 := fun i j => by
    rw [hv, Basis.coord_apply, χ.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  obtain ⟨χ', rfl⟩ := exists_basis_of_dual (classPairing P p q) χ hδ fun y hy => hinj (by simp [hy])
  refine ⟨χ', fun i j β α hβ hα => ?_, fun i j => ?_⟩
  · rw [← classPairing_apply, hβ, hα, hδ]
  · obtain ⟨β, hβ⟩ := classB_surjective P q (χ' i)
    obtain ⟨α, hα⟩ := classA_surjective P p (χ j)
    rw [← hβ, ← hα, hb.2.2.2.2, ← classPairing_apply, hβ, hα, hδ]
    have hs : ((-1 : ℝ) ^ (1 + n * (1 + p))) = (-1) ^ (1 + n * z) := by
      rw [← zpow_natCast, show (1 + n * z : ℤ) = ((1 + n * (1 + p) : ℕ) : ℤ) - 2 * (n * p) by
        rw [hz]; push_cast; ring, zpow_sub₀ (by norm_num), zpow_mul]
      norm_num
    rw [hs]
    split_ifs <;> simp

/-- **On a manifold with all of its boundary in the `A`-representation** the constant one and a
form `α` of top degree pair to `(-1) ^ d ∫ α`. -/
theorem pairing_one_top (P : PolarisedManifold n)
    (b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ) (hb : IsResidualPairing P b)
    (one : P.closedB 0) (h1 : ∀ x, one.1.1 x ![] = 1) (α : P.closedA (n + 1)) :
    b _ _ (residualB P 0 (P.classB 0 one)) (residualA P (n + 1) (P.classA (n + 1) α)) =
      (-1) ^ (n + 1) * Manifold.integral (𝓡∂ (n + 1)) P.orientation α.1.1 := by
  rw [hb.2.2.2.2, wedgeIntegral_const P _ h1, one_mul]
  congr 1
  rcases Nat.even_or_odd n with h | h
  · rw [(h.add_one).neg_one_pow, Odd.neg_one_pow]
    exact odd_one.add_even (h.mul_right _)
  · rw [(h.add_one).neg_one_pow, Even.neg_one_pow]
    exact odd_one.add_odd (h.mul (by rw [← add_assoc, add_comm 1 n]; exact (h.add_one).add_one))

/-- **The order of the factors**: on an annulus there are closed one-forms `α`, zero on the
boundary, and `β` with `∫ α ∧ β = 1`, and they pair to `1`. -/
theorem annulus_pairing : ∃ (P : PolarisedManifold 1) (α : P.closedA 1) (β : P.closedB 1),
    P.wedgeIntegral α.1.1 β.1.1 = 1 ∧ ∃ b, IsResidualPairing P b ∧
      b _ _ (residualB P 1 (P.classB 1 β)) (residualA P 1 (P.classA 1 α)) = 1 := by
  let P := withPart (cylinder (.sphere 1)) isClopen_univ
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  have : PreconnectedSpace P.M := inferInstanceAs (PreconnectedSpace
    (unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1))
  let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨α, β, h⟩ := Checks.exists_wedgeIntegral_one P rfl (s := range Sum.inl)
    isClopen_range_inl ⟨_, y, rfl⟩ ⟨Sum.inr y, fun ⟨_, h⟩ => Sum.inl_ne_inr h⟩
  obtain ⟨b, hb, -⟩ := exists_unique_isResidualPairing P
  have h' : P.wedgeIntegral (-β).1.1 α.1.1 = -1 := by
    rw [← classPairing_apply, map_neg, map_neg, LinearMap.neg_apply, classPairing_apply, h]
  refine ⟨P, α, -β, ?_, b, hb, ?_⟩
  · rw [Checks.wedgeIntegral_comm, h']
    norm_num
  · rw [hb.2.2.2.2, h']
    norm_num

end BVBFV.PolarisedManifoldSanity

namespace Supplements.PolarisedManifold

open Module BVBFV BVBFV.PolarisedManifoldSanity
open scoped Topology

set_option maxSynthPendingDepth 3

variable {n : ℕ} (P : PolarisedManifold n) (k : ℤ)

/-! ### The pairing for every shift -/

/-- A class of `H^p(M, ∂₁M)` as residual field for the shift `k`, of degree `k - p`. -/
def shiftedA (p : ℕ) (x : P.cohomologyA p) : shiftedFields P k (k - p) :=
  (Pi.single (M := fun p' : {p' : ℕ // (p' : ℤ) = k - (k - (p : ℤ))} => P.cohomologyA p'.1)
    ⟨p, by ring⟩ x, 0)

/-- A class of `H^q(M, ∂₂M)` as residual field for the shift `k`, of degree `d - 1 - k - q`. -/
def shiftedB (q : ℕ) (y : P.cohomologyB q) : shiftedFields P k ((n : ℤ) - k - q) :=
  (0, Pi.single (M := fun q' : {q' : ℕ // (q' : ℤ) = (n : ℤ) - k - ((n : ℤ) - k - (q : ℤ))} =>
    P.cohomologyB q'.1) ⟨q, by ring⟩ y)

/-- The form `b` is the BV pairing of the residual fields for the shift `k`: on closed forms `β` and
`α` of degrees `q` and `p` it is `(-1) ^ (k + (d - k) z) ∫ β ∧ α`, with the degree `z = k - p`. -/
def IsShiftedPairing
    (b : ∀ g h, shiftedFields P k g →ₗ[ℝ] shiftedFields P k h →ₗ[ℝ] ℝ) : Prop :=
  (∀ g h v w, b g h v w = b h g w v) ∧ (∀ g h, g + h ≠ -1 → b g h = 0) ∧
    (∀ (p p' : ℕ) x y, b _ _ (shiftedA P k p x) (shiftedA P k p' y) = 0) ∧
    (∀ (q q' : ℕ) x y, b _ _ (shiftedB P k q x) (shiftedB P k q' y) = 0) ∧
    ∀ (p q : ℕ) (α : P.closedA p) (β : P.closedB q),
      b _ _ (shiftedB P k q (P.classB q β)) (shiftedA P k p (P.classA p α)) =
        (-1) ^ (k + (n + 1 - k) * (k - p)) * P.wedgeIntegral β.1.1 α.1.1

/-- The source's sign for the shift one. -/
theorem sign_one (p : ℕ) :
    (-1 : ℝ) ^ (1 + ((n : ℤ) + 1 - 1) * (1 - p)) = (-1) ^ (1 + n * (1 + p)) := by
  rw [← zpow_natCast, show (1 + ((n : ℤ) + 1 - 1) * (1 - p) : ℤ) =
    ((1 + n * (1 + p) : ℕ) : ℤ) - 2 * (n * p) by push_cast; ring, zpow_sub₀ (by norm_num), zpow_mul]
  norm_num

/-- **The pairing of the library is that of the shift one.** -/
theorem isShiftedPairing_one_iff
    (b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ) :
    IsShiftedPairing P 1 b ↔ IsResidualPairing P b := by
  unfold IsShiftedPairing IsResidualPairing
  simp only [sign_one]
  exact Iff.rfl

variable {P k} in
/-- Linear maps out of the residual fields agree when they agree on classes. -/
theorem shifted_ext {X : ℤ → Type*} [∀ g, AddCommGroup (X g)] [∀ g, Module ℝ (X g)]
    {f f' : ∀ g, shiftedFields P k g →ₗ[ℝ] X g}
    (hA : ∀ p x, f _ (shiftedA P k p x) = f' _ (shiftedA P k p x))
    (hB : ∀ q y, f _ (shiftedB P k q y) = f' _ (shiftedB P k q y)) : f = f' := by
  funext g
  refine LinearMap.prod_ext (LinearMap.pi_ext' fun ⟨p, hp⟩ => ?_)
    (LinearMap.pi_ext' fun ⟨q, hq⟩ => ?_)
  · obtain rfl : g = k - p := by omega
    exact LinearMap.ext (hA p)
  · obtain rfl : g = (n : ℤ) - k - q := by omega
    exact LinearMap.ext (hB q)

local instance (a : ℤ) : Fintype {p : ℕ // (p : ℤ) = a} := Fintype.ofFinite _

/-- One order of the pairing: the class relative to `∂₂M` of the first argument with the class
relative to `∂₁M` of the second. -/
def ordered (g h : ℤ) : shiftedFields P k g →ₗ[ℝ] shiftedFields P k h →ₗ[ℝ] ℝ :=
  ∑ i : {p : ℕ // (p : ℤ) = k - h} × {q : ℕ // (q : ℤ) = (n : ℤ) - k - g},
    (-1 : ℝ) ^ (k + (n + 1 - k) * h) • (classPairing P i.1.1 i.2.1).compl₁₂
      (LinearMap.proj i.2 ∘ₗ LinearMap.snd ℝ _ _) (LinearMap.proj i.1 ∘ₗ LinearMap.fst ℝ _ _)

variable {P k} in
theorem ordered_apply {g h : ℤ} (v : shiftedFields P k g) (w : shiftedFields P k h) :
    ordered P k g h v w =
      ∑ i : {p : ℕ // (p : ℤ) = k - h} × {q : ℕ // (q : ℤ) = (n : ℤ) - k - g},
        (-1) ^ (k + (n + 1 - k) * h) * classPairing P i.1.1 i.2.1 (v.2 i.2) (w.1 i.1) := by
  simp [ordered]

/-- The pairing for the shift `k`. -/
def shiftedPairing (g h : ℤ) : shiftedFields P k g →ₗ[ℝ] shiftedFields P k h →ₗ[ℝ] ℝ :=
  ordered P k g h + (ordered P k h g).flip

variable {P k} in
theorem shiftedPairing_apply {g h : ℤ} (v : shiftedFields P k g) (w : shiftedFields P k h) :
    shiftedPairing P k g h v w = ordered P k g h v w + ordered P k h g w v := rfl

variable {P k} in
theorem ordered_shiftedB {q : ℕ} (y : P.cohomologyB q) {h : ℤ} (w : shiftedFields P k h)
    (i : {p : ℕ // (p : ℤ) = k - h}) : ordered P k _ _ (shiftedB P k q y) w =
      (-1) ^ (k + (n + 1 - k) * h) * classPairing P i.1 q y (w.1 i) := by
  have hB : (shiftedB P k q y).2 ⟨q, by ring⟩ = y := Pi.single_eq_same _ _
  rw [ordered_apply, Fintype.sum_subsingleton _ ((i, ⟨q, by ring⟩) :
    {p : ℕ // (p : ℤ) = k - h} × {q' : ℕ // (q' : ℤ) = (n : ℤ) - k - ((n : ℤ) - k - q)}), hB]

variable {P k} in
theorem ordered_shiftedA {p : ℕ} (x : P.cohomologyA p) {g : ℤ} (v : shiftedFields P k g)
    (i : {q : ℕ // (q : ℤ) = (n : ℤ) - k - g}) : ordered P k _ _ v (shiftedA P k p x) =
      (-1) ^ (k + (n + 1 - k) * (k - p)) * classPairing P p i.1 (v.2 i) x := by
  have hA : (shiftedA P k p x).1 ⟨p, by ring⟩ = x := Pi.single_eq_same _ _
  rw [ordered_apply, Fintype.sum_subsingleton _ ((⟨p, by ring⟩, i) :
    {p' : ℕ // (p' : ℤ) = k - (k - p)} × {q : ℕ // (q : ℤ) = (n : ℤ) - k - g}), hA]

/-- It is the BV pairing. -/
theorem isShiftedPairing_shiftedPairing : IsShiftedPairing P k (shiftedPairing P k) := by
  refine ⟨fun g h v w => add_comm _ _, fun g h hgh => ?_, fun p p' x y => ?_, fun q q' x y => ?_,
    fun p q α β => ?_⟩
  · have key : ∀ g h : ℤ, g + h ≠ -1 → ordered P k g h = 0 := fun g h hgh => by
      refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
      rw [ordered_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [classPairing_eq_zero P (by have := i.1.2; have := i.2.2; omega)]
      simp
    rw [shiftedPairing, key g h hgh, key h g (by omega), zero_add]
    rfl
  · simp [shiftedPairing_apply, ordered_apply, shiftedA]
  · simp [shiftedPairing_apply, ordered_apply, shiftedB]
  · have h0 : ordered P k _ _ (shiftedA P k p (P.classA p α)) (shiftedB P k q (P.classB q β)) = 0 :=
      by simp [ordered_apply, shiftedB]
    have hB : (shiftedB P k q (P.classB q β)).2 ⟨q, by ring⟩ = P.classB q β :=
      Pi.single_eq_same _ _
    rw [shiftedPairing_apply, h0, add_zero, ordered_shiftedA _ _ ⟨q, by ring⟩, hB,
      classPairing_apply]

variable {P k} in
/-- A pairing is determined by its values on classes. -/
theorem IsShiftedPairing.eq {b b' : ∀ g h, shiftedFields P k g →ₗ[ℝ] shiftedFields P k h →ₗ[ℝ] ℝ}
    (hb : IsShiftedPairing P k b) (hb' : IsShiftedPairing P k b') : b = b' := by
  have hBA : ∀ p q x y, b _ _ (shiftedB P k q y) (shiftedA P k p x) =
      b' _ _ (shiftedB P k q y) (shiftedA P k p x) := fun p q x y => by
    obtain ⟨α, rfl⟩ := classA_surjective P _ x
    obtain ⟨β, rfl⟩ := classB_surjective P _ y
    rw [hb.2.2.2.2, hb'.2.2.2.2]
  have hA : ∀ p x, (fun h => b _ h (shiftedA P k p x)) = fun h => b' _ h (shiftedA P k p x) :=
    fun p x => shifted_ext (X := fun _ => ℝ) (fun p' x' => by rw [hb.2.2.1, hb'.2.2.1])
      fun q y => by rw [hb.1, hb'.1, hBA]
  have hB : ∀ q y, (fun h => b _ h (shiftedB P k q y)) = fun h => b' _ h (shiftedB P k q y) :=
    fun q y => shifted_ext (X := fun _ => ℝ) (fun p x => hBA p q x y)
      fun q' y' => by rw [hb.2.2.2.1, hb'.2.2.2.1]
  funext g h
  exact congrFun (shifted_ext (X := fun _ => shiftedFields P k h →ₗ[ℝ] ℝ) (f := fun g => b g h)
    (f' := fun g => b' g h) (fun p x => congrFun (hA p x) h) fun q y => congrFun (hB q y) h) g

/-- **For every shift the residual fields have exactly one pairing.** -/
theorem existsUnique_isShiftedPairing : ∃! b, IsShiftedPairing P k b :=
  ⟨_, isShiftedPairing_shiftedPairing P k, fun _ hb => hb.eq (isShiftedPairing_shiftedPairing P k)⟩

variable {P k} in
/-- **For every shift the residual fields are a BV vector space**: their pairing is odd
symplectic. -/
theorem IsShiftedPairing.isOddSymplectic
    {b : ∀ g h, shiftedFields P k g →ₗ[ℝ] shiftedFields P k h →ₗ[ℝ] ℝ}
    (hb : IsShiftedPairing P k b) : IsOddSymplectic b := by
  obtain rfl := hb.eq (isShiftedPairing_shiftedPairing P k)
  have hs (s : ℤ) : (-1 : ℝ) ^ s ≠ 0 := zpow_ne_zero _ (by norm_num)
  have := P.finiteDimensional_cohomologyA
  have := P.finiteDimensional_cohomologyB
  refine ⟨fun g => Module.Finite.prod, ?_, hb.2.1, hb.1, fun g v hv => Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · refine ((Set.finite_Icc (k - n - 1) k).union (Set.finite_Icc (-k - 1) (n - k))).subset
      fun g hg => ?_
    by_contra hout
    obtain ⟨v, hv⟩ := @exists_ne _ hg (0 : shiftedFields P k g)
    refine hv (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have := i.2
      exact P.cohomologyA_eq_zero (by simp only [Set.mem_union, Set.mem_Icc] at hout; omega) _
    · have := i.2
      exact P.cohomologyB_eq_zero (by simp only [Set.mem_union, Set.mem_Icc] at hout; omega) _
  · by_cases hp : i.1 ≤ n + 1
    · refine eq_zero_of_classPairing_left P (q := n + 1 - i.1) (by omega) _ fun y => ?_
      have h := hv _ (shiftedB P k (n + 1 - i.1) y)
      rw [hb.1, shiftedPairing_apply, ordered_shiftedB y v i] at h
      have h0 : ordered P k _ _ v (shiftedB P k (n + 1 - i.1) y) = 0 := by
        simp [ordered_apply, shiftedB]
      rw [h0, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (hs _)
    · exact P.cohomologyA_eq_zero (by omega) _
  · by_cases hq : i.1 ≤ n + 1
    · refine eq_zero_of_classPairing_right P (p := n + 1 - i.1) (by omega) _ fun x => ?_
      have h := hv _ (shiftedA P k (n + 1 - i.1) x)
      have h0 : ordered P k _ _ (shiftedA P k (n + 1 - i.1) x) v = 0 := by
        simp [ordered_apply, shiftedA]
      rw [shiftedPairing_apply, ordered_shiftedA x v i, h0, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (hs _)
    · exact P.cohomologyB_eq_zero (by omega) _

/-! ### The exchange of the representations for every shift -/

/-- The residual fields of two manifolds for the shift `k` are isomorphic as BV vector spaces. -/
def AreBVIsomorphic (P' : PolarisedManifold n) : Prop :=
  ∃ f : ∀ g, shiftedFields P k g ≃ₗ[ℝ] shiftedFields P' k g,
    ∀ b b', IsShiftedPairing P k b → IsShiftedPairing P' k b' →
      ∀ g h v w, b' g h (f g v) (f h w) = b g h v w

theorem neg_one_zpow_congr {s t : ℤ} (h : Even (s - t)) : (-1 : ℝ) ^ s = (-1) ^ t := by
  rw [← sub_add_cancel s t, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]

variable {k} in
/-- **For `2k = d - 1` the exchange of the representations gives isomorphic residual fields.** -/
theorem areBVIsomorphic_exchange (hk : 2 * k = n) :
    AreBVIsomorphic P k (withPart P P.isClopen_aPart.compl) := by
  let f (g : ℤ) : shiftedFields P k g ≃ₗ[ℝ] shiftedFields (Checks.exchange P) k g :=
    (LinearEquiv.prodComm ℝ _ _).trans (LinearEquiv.prodCongr
      (Checks.piNatCastCongr (by omega) fun _ => LinearEquiv.refl ℝ _)
      ((Checks.piNatCastCongr (by omega) (Checks.exchangeClass P)).trans
        (LinearEquiv.smulOfNeZero ℝ _ ((-1 : ℝ) ^ (k + 1)) (zpow_ne_zero _ (by norm_num)))))
  refine ⟨f, fun b b' hb hb' g h v w => ?_⟩
  by_cases hgh : g + h = -1
  swap
  · rw [hb.2.1 g h hgh, hb'.2.1 g h hgh]
    rfl
  obtain rfl := hb.eq (isShiftedPairing_shiftedPairing P k)
  obtain rfl := hb'.eq (isShiftedPairing_shiftedPairing _ k)
  have key (g h : ℤ) (hgh : g + h = -1) (v : shiftedFields P k g) (w : shiftedFields P k h) :
      ordered (Checks.exchange P) k g h (f g v) (f h w) = ordered P k h g w v := by
    rw [ordered_apply, ordered_apply]
    refine Fintype.sum_equiv
      ⟨fun i => (⟨i.2.1, by have := i.2.2; omega⟩, ⟨i.1.1, by have := i.1.2; omega⟩),
        fun i => (⟨i.2.1, by have := i.2.2; omega⟩, ⟨i.1.1, by have := i.1.2; omega⟩),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ => ?_
    have hc : classPairing (Checks.exchange P) p q ((f g v).2 ⟨q, hq⟩) ((f h w).1 ⟨p, hp⟩) =
        (-1) ^ (k + 1) * ((-1) ^ (p * q) *
          classPairing P q p (w.2 ⟨p, by omega⟩) (v.1 ⟨q, by omega⟩)) :=
      (LinearMap.map_smul₂ (classPairing (Checks.exchange P) p q) _ _ _).trans
        (congrArg (_ * ·) (Checks.classPairing_exchange P _ _))
    refine (congrArg (_ * ·) hc).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]
    refine congrArg (· * _) (neg_one_zpow_congr ?_)
    have hp : (p : ℤ) = k - h := hp
    have hq : (q : ℤ) = k + 1 + h := by omega
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self (k - h)
    refine ⟨r + (k + 1) * (1 + h) + h * (k - h), ?_⟩
    push_cast
    rw [hp, hq, ← hk, show g = -1 - h by omega]
    linear_combination hr
  exact (congrArg₂ (· + ·) (key g h hgh v w) (key h g (by omega) w v)).trans (add_comm _ _)

/-- **The two polarisations of a ball have isomorphic residual fields exactly for `2k = d - 1`.** -/
theorem ball_areBVIsomorphic_iff
    (ι : P.M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    AreBVIsomorphic (withPart P isClopen_univ) k (withPart P isClopen_empty) ↔ 2 * k = n := by
  refine ⟨fun ⟨f, _⟩ => (ball_shift_iff P ι k).1 fun g => ⟨f g⟩, fun h => ?_⟩
  have e {s t : Set P.N} (hs : IsClopen s) (ht : IsClopen t) (h : s = t) :
      withPart P hs = withPart P ht := by
    subst h
    rfl
  exact e isClopen_univ.compl isClopen_empty Set.compl_univ ▸
    areBVIsomorphic_exchange (withPart P isClopen_univ) h

/-! ### Representatives -/

/-- **Every class relative to a part of the boundary has a representative that vanishes near this
part**, so that it also satisfies the stronger Dirichlet condition of harmonic representatives. -/
theorem exists_representative (p : ℕ) :
    (∀ x : P.cohomologyA p, ∃ α : P.closedA p, P.classA p α = x ∧
      ∀ z ∈ P.incl '' P.aPart, ∀ᶠ y in 𝓝 z, α.1.1 y = 0) ∧
    ∀ x : P.cohomologyB p, ∃ β : P.closedB p, P.classB p β = x ∧
      ∀ z ∈ P.incl '' P.bPart, ∀ᶠ y in 𝓝 z, β.1.1 y = 0 :=
  ⟨P.exists_vanishing_representative P.isClopen_aPart p,
    P.exists_vanishing_representative (isClopen_bPart P) p⟩

end Supplements.PolarisedManifold

end
