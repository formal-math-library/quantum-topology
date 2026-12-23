import Canon.FieldTheory.BV.Fields
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Density
import Canon.Lemmas.FieldTheory.BV.Localisation
import Canon.Lemmas.FurtherTheory.BVFields.Circle
import Canon.Lemmas.FurtherTheory.BVFields.Density
import Canon.Lemmas.FurtherTheory.BVFields.Elliptic
import Canon.Lemmas.FurtherTheory.BV.BundleFields
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham
import Canon.Lemmas.FurtherTheory.BVFields.Tensor
import Canon.Lemmas.FurtherTheory.BVFields.Transfer
import Canon.Lemmas.FurtherNotions.BV.PolyDifferential
import Canon.Lemmas.FurtherNotions.SmoothDensity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the spaces of fields

The line with the trivial bundle, the de Rham complex and minus the second derivative; a bundle
that turns along the line; the de Rham complex of the plane and the square of its Dirac operator;
arc length on the circle; operators, densities, projectors and kernels that fail the definitions;
every graded vector bundle as a bundle of fields, whatever the embedding.
-/

namespace BVTheory.FieldsTests

open MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Topology TensorProduct

noncomputable section

abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The unit vector of the line. -/
def unit : Line := EuclideanSpace.single 0 1

/-- The trivial bundle on the line with basis vectors of the given degrees. -/
abbrev trivialBundle {N : ℕ} (deg : Fin N → ℤ) : FieldBundle 1 Line where
  size := N
  degree := deg
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

@[simp]
theorem projectField_trivialBundle {N : ℕ} (deg : Fin N → ℤ) (u : Line → Fin N → ℝ) :
    (trivialBundle deg).projectField u = u := by
  funext x
  exact Matrix.one_mulVec _

/-- A line bundle in the trivial plane bundle, turning along the line. -/
def turningBundle : FieldBundle 1 Line where
  size := 2
  degree _ := 0
  proj x := !![Real.cos (x 0) * Real.cos (x 0), Real.cos (x 0) * Real.sin (x 0);
    Real.sin (x 0) * Real.cos (x 0), Real.sin (x 0) * Real.sin (x 0)]
  contMDiff_proj a b := by
    refine contMDiff_iff_contDiff.mpr ?_
    have h : ContDiff ℝ ∞ fun x : Line => x 0 := contDiff_euclidean.mp contDiff_id 0
    fin_cases a <;> fin_cases b <;> simp <;>
      first
        | exact (Real.contDiff_cos.comp h).mul (Real.contDiff_cos.comp h)
        | exact (Real.contDiff_cos.comp h).mul (Real.contDiff_sin.comp h)
        | exact (Real.contDiff_sin.comp h).mul (Real.contDiff_cos.comp h)
        | exact (Real.contDiff_sin.comp h).mul (Real.contDiff_sin.comp h)
  proj_mul_proj x := by
    have h := Real.sin_sq_add_cos_sq (x 0)
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (Real.cos (x 0) * Real.cos (x 0)) * h
    · linear_combination (Real.cos (x 0) * Real.sin (x 0)) * h
    · linear_combination (Real.sin (x 0) * Real.cos (x 0)) * h
    · linear_combination (Real.sin (x 0) * Real.sin (x 0)) * h
  proj_transpose x := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_comm]
  proj_eq_zero _ _ _ h := absurd rfl h

/-- A constant map is not a section of the turning bundle: it is a section at `0` alone. -/
theorem turningBundle_projectField_const :
    turningBundle.projectField (fun _ => ![1, 0]) 0 = ![1, 0] ∧
      turningBundle.projectField (fun _ => ![1, 0])
        (EuclideanSpace.single 0 (Real.pi / 2)) = ![0, 0] := by
  constructor <;> (funext a; fin_cases a <;>
    simp [FieldBundle.projectField, turningBundle, Matrix.mulVec, dotProduct]) <;>
      exact (Fin.sum_univ_two _).trans (by simp)

/-- Projecting twice is projecting once. -/
theorem projectField_projectField {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M)
    (u : M → Fin E.size → ℝ) : E.projectField (E.projectField u) = E.projectField u := by
  funext x
  simp [FieldBundle.projectField, Matrix.mulVec_mulVec, E.proj_mul_proj x]

/-- The projector of every bundle is symmetric. -/
theorem proj_comm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M) (x : M)
    (a b : Fin E.size) : E.proj x a b = E.proj x b a := by
  conv_lhs => rw [← E.proj_transpose x]
  rfl

/-- The projection keeps the degree. -/
theorem projectField_eq_zero_of_degree {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M)
    (u : M → Fin E.size → ℝ) (p : ℤ) (hu : ∀ x a, E.degree a ≠ p → u x a = 0) (x : M)
    (a : Fin E.size) (ha : E.degree a ≠ p) : E.projectField u x a = 0 := by
  change ∑ b, E.proj x a b * u x b = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : E.degree b = p
  · rw [E.proj_eq_zero x a b (fun h => ha (h.trans hb))]
    exact zero_mul _
  · rw [hu x b hb]
    exact mul_zero _

/-- A compactly supported bump is a test kernel and is not zero; the constant `1` is none. -/
theorem isTestKernel_values :
    (∃ s : Kernel (trivialBundle ![0]) 0, IsTestKernel s ∧ s ≠ 0) ∧
      ¬IsTestKernel (fun _ _ => 1 : Kernel (trivialBundle ![0]) 1) := by
  constructor
  · refine ⟨fun _ _ => 1, ⟨contMDiff_const, (isCompact_univ (X := Fin 0 → Line)).of_isClosed_subset
      ?_ (Set.subset_univ _)⟩, fun h => ?_⟩
    · exact isClosed_tsupport _
    · exact one_ne_zero (congrFun (congrFun h Fin.elim0) Fin.elim0)
  · rintro ⟨-, h⟩
    have hc : IsCompact (Set.univ : Set (Fin 1 → Line)) := by
      refine h.of_isClosed_subset isClosed_univ ?_
      refine (Set.univ_subset_iff.mpr ?_)
      refine Set.eq_univ_of_forall fun x => subset_tsupport _ ?_
      exact fun hx => one_ne_zero (congrFun hx fun _ => ⟨0, Nat.one_pos⟩)
    exact noncompact_univ (Fin 1 → Line) hc

/-- The derivative along the line. -/
def dOne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : Line → V) : Line → V :=
  fun x => fderiv ℝ u x unit

theorem dOne_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : Line → V}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : dOne (u + v) = dOne u + dOne v := by
  funext x
  simp [dOne, fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]

theorem dOne_smul_fun {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Line → ℝ}
    {u : Line → V} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u) :
    dOne (f • u) = f • dOne u + dOne f • u := by
  funext x
  simp [dOne, fderiv_smul (hf.differentiable (by simp) x) (hu.differentiable (by simp) x)]

theorem dOne_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ)
    {u : Line → V} (hu : ContDiff ℝ ∞ u) : dOne (c • u) = c • dOne u := by
  funext x
  simp [dOne, fderiv_const_smul (hu.differentiable (by simp) x)]

theorem contDiff_dOne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : Line → V}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dOne u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

/-- Multiplication by a smooth function has order zero. -/
theorem isDiffOpOfOrder_mul (g : Line → ℝ) (hg : ContDiff ℝ ∞ g) :
    IsDiffOpOfOrder (𝓡 1) 0 (fun u : Line → ℝ => g * u) where
  contMDiff_apply u hu :=
    contMDiff_iff_contDiff.mpr (hg.mul (contMDiff_iff_contDiff.mp hu))
  map_add u v _ _ := mul_add g u v
  map_smul c u _ := mul_smul_comm c g u
  iteratedCommutator_eq_zero fs hlen _ u _ := by
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hlen
    funext x
    simp [iteratedCommutator, commutator]
    ring

/-- The derivative has order one. -/
theorem isDiffOpOfOrder_dOne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsDiffOpOfOrder (𝓡 1) 1 (dOne (V := V)) where
  contMDiff_apply u hu := contMDiff_iff_contDiff.mpr (contDiff_dOne (contMDiff_iff_contDiff.mp hu))
  map_add u v hu hv := dOne_add (contMDiff_iff_contDiff.mp hu) (contMDiff_iff_contDiff.mp hv)
  map_smul c u hu := dOne_smul c (contMDiff_iff_contDiff.mp hu)
  iteratedCommutator_eq_zero fs hlen hfs u hu := by
    obtain ⟨f, g, rfl⟩ := List.length_eq_two.mp hlen
    have hf := contMDiff_iff_contDiff.mp (hfs f (by simp))
    have hg := contMDiff_iff_contDiff.mp (hfs g (by simp))
    have hu' := contMDiff_iff_contDiff.mp hu
    simp only [iteratedCommutator, List.foldr_cons, List.foldr_nil, commutator]
    rw [dOne_smul_fun hg (hf.smul hu'), dOne_smul_fun hg hu', dOne_smul_fun hf hu']
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', Pi.zero_apply]
    module

/-- The coordinate of the line. -/
def coord : Line → ℝ := fun x => x 0

theorem contDiff_coord : ContDiff ℝ ∞ coord :=
  contDiff_euclidean.mp contDiff_id 0

theorem dOne_coord : dOne coord = 1 := by
  funext x
  have : HasFDerivAt coord (PiLp.proj 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1)) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt
  simp [dOne, this.fderiv, unit]

/-- The derivative of scalar functions has order one. -/
theorem isDiffOpOfOrder_dOne_real : IsDiffOpOfOrder (𝓡 1) 1 (dOne (V := ℝ)) :=
  isDiffOpOfOrder_dOne

/-- The derivative has not order zero. -/
theorem not_isDiffOpOfOrder_dOne : ¬IsDiffOpOfOrder (𝓡 1) 0 (dOne (V := ℝ)) := by
  intro h
  have := h.iteratedCommutator_eq_zero [coord] rfl
    (by simpa using contMDiff_iff_contDiff.mpr contDiff_coord) 1
    (contMDiff_const (c := (1 : ℝ)))
  have h0 := congrFun this 0
  simp only [iteratedCommutator, List.foldr_cons, List.foldr_nil, commutator] at h0
  have hc : ContDiff ℝ ∞ (fun _ : Line => (1 : ℝ)) := contDiff_const
  rw [show (1 : Line → ℝ) = fun _ => (1 : ℝ) from rfl, dOne_smul_fun contDiff_coord hc] at h0
  simp [dOne_coord] at h0

/-- On a point the differential operators of order zero are the linear maps. -/
theorem isDiffOpOfOrder_zero_point_iff {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) :
    IsDiffOpOfOrder (𝓡 0) 0 (fun (u : EuclideanSpace ℝ (Fin 0) → V) x => f (u x)) ↔
      IsLinearMap ℝ f := by
  refine ⟨fun h => ⟨fun v w => congrFun (h.map_add (fun _ => v) (fun _ => w) contMDiff_const
    contMDiff_const) 0, fun c v => congrFun (h.map_smul c (fun _ => v) contMDiff_const) 0⟩,
    fun h => ⟨fun u _ => ?_, fun u v _ _ => funext fun x => h.map_add (u x) (v x),
      fun c u _ => funext fun x => h.map_smul c (u x), fun fs hlen _ u _ => ?_⟩⟩
  · have e : (fun x => f (u x)) = fun _ => f (u 0) :=
      funext fun x => by rw [Subsingleton.elim x 0]
    exact e ▸ contMDiff_const
  · obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hlen
    funext x
    exact sub_eq_zero.2 (h.map_smul (g x) (u x))

/-- On a point the differential operators of every order are the linear maps. -/
theorem isDiffOpOfOrder_point_iff (r : ℕ) {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) :
    IsDiffOpOfOrder (𝓡 0) r (fun (u : EuclideanSpace ℝ (Fin 0) → V) x => f (u x)) ↔
      IsLinearMap ℝ f := by
  refine ⟨fun h => ⟨fun v w => congrFun (h.map_add (fun _ => v) (fun _ => w) contMDiff_const
    contMDiff_const) 0, fun c v => congrFun (h.map_smul c (fun _ => v) contMDiff_const) 0⟩,
    fun h => ?_⟩
  have h₀ := (isDiffOpOfOrder_zero_point_iff f).2 h
  refine ⟨h₀.contMDiff_apply, h₀.map_add, h₀.map_smul, fun fs hlen _ u _ => ?_⟩
  suffices ∀ fs : List (EuclideanSpace ℝ (Fin 0) → ℝ), fs ≠ [] → ∀ u,
      iteratedCommutator fs (fun (u : EuclideanSpace ℝ (Fin 0) → V) x => f (u x)) u = 0 from
    this fs (List.ne_nil_of_length_eq_add_one hlen) u
  intro fs
  induction fs with
  | nil => simp
  | cons g fs ih =>
    intro _ u
    rcases eq_or_ne fs [] with rfl | hfs
    · exact funext fun x => sub_eq_zero.2 (h.map_smul (g x) (u x))
    · exact (congrArg₂ (· - ·) (ih hfs _) (congrArg (g • ·) (ih hfs u))).trans (by simp)

/-- A translation is no differential operator of any order. -/
theorem not_isDiffOpOfOrder_translation (r : ℕ) :
    ¬IsDiffOpOfOrder (𝓡 1) r (fun (u : Line → ℝ) x => u (x + unit)) := by
  intro h
  have hA : ∀ m : ℕ, iteratedCommutator (List.replicate m coord)
      (fun (u : Line → ℝ) x => u (x + unit)) = fun u x => u (x + unit) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have : iteratedCommutator (List.replicate (m + 1) coord)
          (fun (u : Line → ℝ) x => u (x + unit)) = commutator coord
            (iteratedCommutator (List.replicate m coord)
              (fun (u : Line → ℝ) x => u (x + unit))) := rfl
      rw [this, ih]
      funext u x
      simp [commutator, coord, unit]
      ring
  have := congrFun (h.iteratedCommutator_eq_zero (List.replicate (r + 1) coord)
    (by simp) (fun f hf => by
      rw [List.eq_of_mem_replicate hf]
      exact contMDiff_iff_contDiff.mpr contDiff_coord) 1 (contMDiff_const (c := (1 : ℝ)))) 0
  rw [hA] at this
  exact one_ne_zero this

/-- Linear maps on the values before and after an operator commute with the commutators. -/
theorem iteratedCommutator_linear {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (A : (Line → V) → Line → W) (L : W →L[ℝ] W')
    (R : V' →L[ℝ] V) (fs : List (Line → ℝ)) (u : Line → V') :
    iteratedCommutator fs (fun u x => L (A (fun y => R (u y)) x)) u =
      fun x => L (iteratedCommutator fs A (fun y => R (u y)) x) := by
  induction fs generalizing u with
  | nil => rfl
  | cons f fs ih =>
    have h : ∀ v : Line → V', iteratedCommutator fs (fun u x => L (A (fun y => R (u y)) x)) v =
        fun x => L (iteratedCommutator fs A (fun y => R (v y)) x) := ih
    change commutator f (iteratedCommutator fs _) u = fun x =>
      L (commutator f (iteratedCommutator fs A) (fun y => R (u y)) x)
    unfold commutator
    funext x
    have e : (f • fun y => R (u y)) = fun y => R ((f • u) y) := by funext y; simp
    rw [h, h, e]
    simp only [Pi.sub_apply, Pi.smul_apply', map_sub, map_smul]

theorem IsDiffOpOfOrder.linear_comp {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {r : ℕ} {A : (Line → V) → Line → W}
    (hA : IsDiffOpOfOrder (𝓡 1) r A) (L : W →L[ℝ] W') (R : V' →L[ℝ] V) :
    IsDiffOpOfOrder (𝓡 1) r (fun u x => L (A (fun y => R (u y)) x)) where
  contMDiff_apply u hu := L.contMDiff.comp (hA.contMDiff_apply _ (R.contMDiff.comp hu))
  map_add u v hu hv := by
    have h := hA.map_add _ _ (R.contMDiff.comp hu) (R.contMDiff.comp hv)
    funext x
    have e : (fun y => R ((u + v) y)) = (R ∘ u) + (R ∘ v) := by funext y; simp
    show L (A (fun y => R ((u + v) y)) x) = _
    rw [e, h]
    simp [Function.comp_def]
  map_smul c u hu := by
    have h := hA.map_smul c _ (R.contMDiff.comp hu)
    funext x
    have e : (fun y => R ((c • u) y)) = c • (R ∘ u) := by funext y; simp
    show L (A (fun y => R ((c • u) y)) x) = _
    rw [e, h]
    simp [Function.comp_def]
  iteratedCommutator_eq_zero fs hl hfs u hu := by
    rw [iteratedCommutator_linear,
      hA.iteratedCommutator_eq_zero fs hl hfs (fun y => R (u y)) (R.contMDiff.comp hu)]
    funext x
    simp

/-- The part of a pair of components of degree `p` in the degrees `0`, `1`. -/
def degreePart (p : ℤ) : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi fun a : Fin 2 =>
    if (![0, 1] : Fin 2 → ℤ) a = p then ContinuousLinearMap.proj (R := ℝ) a else 0

/-- The component of degree `0` moved to degree `1`. -/
def shift : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi fun a : Fin 2 =>
    if a = 1 then ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) else 0

/-- Functions and one-forms on the line. -/
abbrev formsBundle : FieldBundle 1 Line := trivialBundle ![0, 1]

/-- The de Rham differential on the line. -/
def deRham : FieldOp formsBundle := fun u x => shift (dOne u x)

theorem isDiffOpOfOrder_deRham : IsDiffOpOfOrder (𝓡 1) 1 deRham :=
  IsDiffOpOfOrder.linear_comp (isDiffOpOfOrder_dOne (V := Fin 2 → ℝ)) shift
    (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))

theorem dOne_apply {u : Line → Fin 2 → ℝ} (hu : ContDiff ℝ ∞ u) (x : Line) (a : Fin 2) :
    dOne u x a = dOne (fun y => u y a) x := by
  have := (hu.differentiable (by simp) x)
  simp [dOne, fderiv_apply this a]

theorem dOne_deRham_zero {u : Line → Fin 2 → ℝ} (hu : ContDiff ℝ ∞ u) :
    deRham (deRham u) = 0 := by
  have h : ContDiff ℝ ∞ (deRham u) := shift.contDiff.comp (contDiff_dOne hu)
  funext x a
  fin_cases a
  · simp [deRham, shift]
  · have h0 : (fun y => deRham u y (0 : Fin 2)) = fun _ => (0 : ℝ) := by
      funext y; simp [deRham, shift]
    show shift (dOne (deRham u) x) 1 = 0
    have := dOne_apply h x 0
    simp only [shift, ContinuousLinearMap.pi_apply, if_true, ContinuousLinearMap.proj_apply]
    rw [this, h0]
    simp [dOne]

/-- The de Rham differential is an operator of degree `1` on the fields. -/
theorem isFieldOperator_deRham : IsFieldOperator 1 deRham where
  isDiffOp := ⟨1, isDiffOpOfOrder_deRham⟩
  apply_projectField u _ := by rw [projectField_trivialBundle]
  projectField_apply u _ := projectField_trivialBundle _ _
  apply_eq_zero u hu a x h := by
    fin_cases a
    · simp [deRham, shift]
    · have h0 : (fun y => u y (0 : Fin 2)) = fun _ => (0 : ℝ) :=
        funext fun y => h y (0 : Fin 2) (by rfl)
      show shift (dOne u x) 1 = 0
      simp only [shift, ContinuousLinearMap.pi_apply, if_true, ContinuousLinearMap.proj_apply]
      rw [dOne_apply (contMDiff_iff_contDiff.mp hu) x 0, h0]
      simp [dOne]

theorem onDegree_deRham (p : ℤ) : FieldOp.onDegree deRham p =
    fun u x => shift (dOne (fun y => degreePart p (u y)) x) := by
  funext u
  have : (fun x a => if formsBundle.degree a = p then u x a else 0) =
      fun y => degreePart p (u y) := by
    funext x a
    show (if (![0, 1] : Fin 2 → ℤ) a = p then u x a else 0) = degreePart p (u x) a
    by_cases ha : (![0, 1] : Fin 2 → ℤ) a = p <;> simp [degreePart, ha]
  show deRham _ = _
  rw [this]
  rfl

theorem symbol_deRham {f : Line → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℤ) (x : Line)
    (v : Fin 2 → ℝ) :
    (FieldOp.onDegree deRham p).symbol 1 f x v = dOne f x • shift (degreePart p v) := by
  rw [onDegree_deRham]
  show iteratedCommutator [f] _ (fun _ => v) x = _
  rw [iteratedCommutator_linear (dOne (V := Fin 2 → ℝ)) shift (degreePart p)]
  simp only [iteratedCommutator, List.foldr_cons, List.foldr_nil, commutator]
  rw [dOne_smul_fun hf (contDiff_const (c := degreePart p v))]
  simp [dOne]

theorem dOne_ne_zero {f : Line → ℝ} {x : Line} (hf : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f x ≠ 0) :
    dOne f x ≠ 0 := by
  intro h
  refine hf ?_
  rw [mfderiv_eq_fderiv]
  ext y
  have hy : y = y 0 • unit := by
    ext i; fin_cases i; simp [unit]
  show fderiv ℝ f x y = 0
  rw [hy, map_smul]
  simp [show fderiv ℝ f x unit = 0 from h]

/-- The de Rham complex of the line is elliptic. -/
theorem isEllipticComplex_deRham : IsEllipticComplex deRham where
  isFieldOperator := isFieldOperator_deRham
  apply_apply u hu := dOne_deRham_zero (contMDiff_iff_contDiff.mp hu)
  exists_orders := by
    refine ⟨fun _ => 1, fun p => ?_, fun x f hf hdf p v _ hv h0 => ?_⟩
    · rw [onDegree_deRham]
      exact IsDiffOpOfOrder.linear_comp (isDiffOpOfOrder_dOne (V := Fin 2 → ℝ)) shift _
    · have hne := dOne_ne_zero hdf
      rw [symbol_deRham (contMDiff_iff_contDiff.mp hf) p x v] at h0
      have h1 : ∀ a : Fin 2, shift (degreePart p v) a = 0 := fun a =>
        (mul_eq_zero.mp (congrFun h0 a)).resolve_left hne
      refine ⟨![v 1 / dOne f x, 0], ?_⟩
      rw [symbol_deRham (contMDiff_iff_contDiff.mp hf) (p - 1) x _]
      funext a
      fin_cases a
      · show dOne f x * shift _ (0 : Fin 2) = v (0 : Fin 2)
        by_cases hp : (0 : ℤ) = p
        · have := h1 1
          simp [shift, degreePart, hp] at this
          simp [shift, this]
        · simp [shift, hv (0 : Fin 2) hp]
      · show dOne f x * shift _ (1 : Fin 2) = v (1 : Fin 2)
        by_cases hp : (1 : ℤ) = p
        · subst hp
          simp [shift, degreePart]
          field_simp
        · simp [shift, degreePart, hv (1 : Fin 2) hp, sub_eq_zero, eq_comm (a := (0 : ℤ))]
          right
          split <;> simp

/-- The zero operator does not make an elliptic complex on the line. -/
theorem not_isEllipticComplex_zero : ¬IsEllipticComplex (fun _ => 0 : FieldOp formsBundle) := by
  rintro ⟨-, -, r, -, h⟩
  have hz : ∀ (fs : List (Line → ℝ)) (u : Line → Fin 2 → ℝ),
      iteratedCommutator fs (fun _ : Line → Fin 2 → ℝ => (0 : Line → Fin 2 → ℝ)) u = 0 := by
    intro fs
    induction fs with
    | nil => intro u; rfl
    | cons f fs ih =>
      intro u
      change commutator f (iteratedCommutator fs _) u = 0
      simp [commutator, ih]
  have hne : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) coord 0 ≠ 0 := by
    rw [mfderiv_eq_fderiv]
    intro h
    have : dOne coord 0 = 0 := by
      show fderiv ℝ coord 0 unit = 0
      rw [h]; rfl
    simp [dOne_coord] at this
  obtain ⟨w, hw⟩ := h 0 coord (contMDiff_iff_contDiff.mpr contDiff_coord) hne 0
    (![1, 0] : Fin 2 → ℝ) (Matrix.one_mulVec _)
    (fun a ha => by fin_cases a <;> first | exact absurd rfl ha | rfl) (congrFun (hz _ _) 0)
  have h2 : (0 : Fin 2 → ℝ) = ![1, 0] := (congrFun (hz _ (fun _ => w)) 0).symm.trans hw
  exact zero_ne_one (congrFun h2 0)

/-- Minus the second derivative on the line. -/
def laplace : FieldOp (trivialBundle ![0]) := fun u => -dOne (dOne u)

theorem commutator_laplace {f : Line → ℝ} {u : Line → Fin 1 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hu : ContDiff ℝ ∞ u) :
    iteratedCommutator [f, f] laplace u = fun x => (-2 * (dOne f x * dOne f x)) • u x := by
  simp only [iteratedCommutator, List.foldr_cons, List.foldr_nil, commutator, laplace]
  rw [dOne_smul_fun hf (hf.smul hu), dOne_smul_fun hf hu]
  rw [dOne_add (u := f • (f • dOne u + dOne f • u)) (v := dOne f • f • u)
      (hf.smul ((hf.smul (contDiff_dOne hu)).add ((contDiff_dOne hf).smul hu)))
      ((contDiff_dOne hf).smul (hf.smul hu)),
    dOne_smul_fun (u := f • dOne u + dOne f • u) hf
      ((hf.smul (contDiff_dOne hu)).add ((contDiff_dOne hf).smul hu)),
    dOne_smul_fun (u := f • u) (contDiff_dOne hf) (hf.smul hu), dOne_smul_fun hf hu,
    dOne_add (u := f • dOne u) (v := dOne f • u) (hf.smul (contDiff_dOne hu))
      ((contDiff_dOne hf).smul hu),
    dOne_smul_fun hf (contDiff_dOne hu), dOne_smul_fun (contDiff_dOne hf) hu]
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', Pi.neg_apply]
  module

theorem isDiffOpOfOrder_laplace : IsDiffOpOfOrder (𝓡 1) 2 laplace where
  contMDiff_apply u hu := contMDiff_iff_contDiff.mpr
    (contDiff_dOne (contDiff_dOne (contMDiff_iff_contDiff.mp hu))).neg
  map_add u v hu hv := by
    show -dOne (dOne (u + v)) = -dOne (dOne u) + -dOne (dOne v)
    rw [dOne_add (contMDiff_iff_contDiff.mp hu) (contMDiff_iff_contDiff.mp hv),
      dOne_add (contDiff_dOne (contMDiff_iff_contDiff.mp hu))
        (contDiff_dOne (contMDiff_iff_contDiff.mp hv)), neg_add]
  map_smul c u hu := by
    show -dOne (dOne (c • u)) = c • -dOne (dOne u)
    rw [dOne_smul c (contMDiff_iff_contDiff.mp hu),
      dOne_smul c (contDiff_dOne (contMDiff_iff_contDiff.mp hu)), smul_neg]
  iteratedCommutator_eq_zero fs hl hfs u hu := by
    obtain ⟨f, g, h, rfl⟩ := List.length_eq_three.mp hl
    have hf := contMDiff_iff_contDiff.mp (hfs f (by simp))
    have hg := contMDiff_iff_contDiff.mp (hfs g (by simp))
    have hh := contMDiff_iff_contDiff.mp (hfs h (by simp))
    have hu' := contMDiff_iff_contDiff.mp hu
    have e : ∀ v : Line → Fin 1 → ℝ, ContDiff ℝ ∞ v → iteratedCommutator [g, h] laplace v =
        fun x => (-2 * (dOne g x * dOne h x)) • v x := by
      intro v hv
      simp only [iteratedCommutator, List.foldr_cons, List.foldr_nil, commutator, laplace]
      rw [dOne_smul_fun hh (hg.smul hv), dOne_smul_fun hg hv, dOne_smul_fun hh hv,
        dOne_add (u := h • (g • dOne v + dOne g • v)) (v := dOne h • g • v)
          (hh.smul ((hg.smul (contDiff_dOne hv)).add ((contDiff_dOne hg).smul hv)))
          ((contDiff_dOne hh).smul (hg.smul hv)),
        dOne_smul_fun (u := g • dOne v + dOne g • v) hh
          ((hg.smul (contDiff_dOne hv)).add ((contDiff_dOne hg).smul hv)),
        dOne_smul_fun (u := g • v) (contDiff_dOne hh) (hg.smul hv), dOne_smul_fun hg hv,
        dOne_add (u := g • dOne v) (v := dOne g • v) (hg.smul (contDiff_dOne hv))
          ((contDiff_dOne hg).smul hv),
        dOne_add (u := h • dOne v) (v := dOne h • v) (hh.smul (contDiff_dOne hv))
          ((contDiff_dOne hh).smul hv),
        dOne_smul_fun hg (contDiff_dOne hv), dOne_smul_fun (contDiff_dOne hg) hv,
        dOne_smul_fun hh (contDiff_dOne hv), dOne_smul_fun (contDiff_dOne hh) hv]
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', Pi.neg_apply]
      module
    change commutator f (iteratedCommutator [g, h] laplace) u = 0
    simp only [commutator]
    rw [e _ (hf.smul hu'), e _ hu']
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply', Pi.zero_apply]
    module

/-- The square of the value on the unit vector, as an inner product on covectors of the line. -/
def coordForm (x : Line) : QuadraticForm ℝ (TangentSpace (𝓡 1) x →L[ℝ] ℝ) :=
  (QuadraticMap.sq (R := ℝ)).comp (ContinuousLinearMap.apply ℝ ℝ (unit : Line)).toLinearMap

theorem coordForm_apply (x : Line) (φ : Line →L[ℝ] ℝ) :
    coordForm x φ = φ unit * φ unit :=
  rfl

/-- Minus the second derivative is a generalised Laplacian on the line. -/
theorem isGeneralisedLaplacian_laplace : IsGeneralisedLaplacian laplace where
  isFieldOperator :=
    { isDiffOp := ⟨2, isDiffOpOfOrder_laplace⟩
      apply_projectField := fun u _ => by rw [projectField_trivialBundle]
      projectField_apply := fun u _ => projectField_trivialBundle _ _
      apply_eq_zero := fun u hu a x h => by
        have hz : u = 0 := funext fun y => funext fun c => h y c (by fin_cases a; fin_cases c; simp)
        have h0 := isDiffOpOfOrder_laplace.map_smul 0 u hu
        rw [zero_smul, zero_smul] at h0
        rw [hz, h0]
        rfl }
  isDiffOp := isDiffOpOfOrder_laplace
  exists_metric x := by
    refine ⟨coordForm x, fun φ hφ => ?_, fun f hf v => ?_⟩
    · have hne : (φ : Line →L[ℝ] ℝ) unit ≠ 0 := by
        intro h
        refine hφ ?_
        refine ContinuousLinearMap.ext fun (y : Line) => ?_
        have hy : y = y 0 • unit := by ext i; fin_cases i; simp [unit]
        have e : (φ : Line →L[ℝ] ℝ) (y 0 • unit) = 0 :=
          (ContinuousLinearMap.map_smul (φ : Line →L[ℝ] ℝ) (y 0) unit).trans (by rw [h, smul_zero])
        exact (congrArg (φ : Line →L[ℝ] ℝ) hy).trans e
      exact mul_self_pos.mpr hne
    · show iteratedCommutator [f, f] laplace (fun _ => v) x = _
      rw [commutator_laplace (contMDiff_iff_contDiff.mp hf) contDiff_const]
      rw [show (trivialBundle ![(0 : ℤ)]).proj x = 1 from rfl, Matrix.one_mulVec]
      rw [mfderiv_eq_fderiv]
      rfl

/-- The second derivative, with the other sign, is no generalised Laplacian. -/
theorem not_isGeneralisedLaplacian_neg :
    ¬IsGeneralisedLaplacian (fun u => -laplace u : FieldOp (trivialBundle ![0])) := by
  rintro ⟨-, -, h⟩
  obtain ⟨g, hg, hs⟩ := h 0
  have hv := congrFun (hs coord (contMDiff_iff_contDiff.mpr contDiff_coord) fun _ => (1 : ℝ))
    (⟨0, Nat.one_pos⟩ : Fin 1)
  have e : FieldOp.symbol (fun u => -laplace u : FieldOp (trivialBundle ![0])) 2 coord 0
      (fun _ => (1 : ℝ)) = fun _ => (2 : ℝ) := by
    have h := iteratedCommutator_linear (V := Fin 1 → ℝ) (W := Fin 1 → ℝ) laplace
      (-ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) (ContinuousLinearMap.id ℝ (Fin 1 → ℝ))
      [coord, coord] (fun _ => fun _ => (1 : ℝ))
    refine (congrFun h 0).trans ?_
    simp only [ContinuousLinearMap.id_apply, _root_.neg_apply]
    rw [commutator_laplace contDiff_coord contDiff_const]
    funext a
    simp [dOne_coord]
  rw [e] at hv
  have hne : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) coord 0 ≠ 0 := by
    rw [mfderiv_eq_fderiv]
    intro h
    have : dOne coord 0 = 0 := by
      show fderiv ℝ coord 0 unit = 0
      rw [h]; rfl
    simp [dOne_coord] at this
  have hp := hg _ hne
  rw [show (trivialBundle ![(0 : ℤ)]).proj 0 = 1 from rfl, Matrix.one_mulVec] at hv
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hv
  linarith

/-- A translation on scalar fields. -/
def translation : FieldOp (trivialBundle ![0]) := fun u x => u (x + unit)

/-- A translation is no operator on the fields, though it keeps degrees and fibres. -/
theorem not_isFieldOperator_translation : ¬IsFieldOperator 0 translation := by
  intro h
  obtain ⟨r, hr⟩ := h.isDiffOp
  have hA : ∀ m : ℕ, iteratedCommutator (List.replicate m coord) translation = translation := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have : iteratedCommutator (List.replicate (m + 1) coord) translation =
          commutator coord (iteratedCommutator (List.replicate m coord) translation) := rfl
      rw [this, ih]
      funext u x a
      simp [commutator, translation, coord, unit]
      ring
  have := hr.iteratedCommutator_eq_zero (List.replicate (r + 1) coord) (by simp)
    (fun f hf => by
      rw [List.eq_of_mem_replicate hf]
      exact contMDiff_iff_contDiff.mpr contDiff_coord) (fun _ _ => (1 : ℝ)) contMDiff_const
  rw [hA] at this
  exact one_ne_zero (congrFun (congrFun this 0) (⟨0, Nat.one_pos⟩ : Fin 1))

/-- The de Rham differential plus a product of the two components: not linear. -/
def perturbedDeRham : FieldOp formsBundle :=
  fun u x => deRham u x + (u x (0 : Fin 2) * u x (1 : Fin 2)) • ![0, 1]

theorem perturbedDeRham_eq {u : Line → Fin 2 → ℝ}
    (h : ∀ x, u x 0 * u x 1 = 0) : perturbedDeRham u = deRham u := by
  funext x
  simp [perturbedDeRham, h x]

/-- With the degrees taken one at a time it looks elliptic, but it is no operator on the fields. -/
theorem not_isEllipticComplex_perturbedDeRham : ¬IsEllipticComplex perturbedDeRham := by
  intro h
  obtain ⟨r, hr⟩ := h.isFieldOperator.isDiffOp
  have hd : deRham (fun _ => (![1, 1] : Fin 2 → ℝ)) = 0 := by
    funext x; simp [deRham, dOne]
  have hd2 : deRham ((2 : ℝ) • fun _ => (![1, 1] : Fin 2 → ℝ)) = 0 := by
    funext x; simp [deRham, dOne, Pi.smul_def]
  have := congrFun (congrFun (hr.map_smul 2 (fun _ => (![1, 1] : Fin 2 → ℝ)) contMDiff_const) 0)
    (1 : Fin 2)
  simp [perturbedDeRham, hd, hd2] at this

/-- Two components in degrees `0` and `1` over a point. -/
abbrev pointBundle : FieldBundle 0 (EuclideanSpace ℝ (Fin 0)) where
  size := 2
  degree := ![0, 1]
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

/-- The map of the component of degree `0` to that of degree `1`. -/
def raising : FieldOp pointBundle := fun u x => ![0, u x (0 : Fin 2)]

/-- An operator of order zero of degree `1` is no generalised Laplacian, even on a point, where
every symbol is zero. -/
theorem not_isGeneralisedLaplacian_raising : ¬IsGeneralisedLaplacian raising := fun h => by
  have := h.isFieldOperator.apply_eq_zero (fun _ => ![1, 0]) contMDiff_const (1 : Fin 2) 0
    fun y c hc => by fin_cases c <;> simp at hc ⊢
  simp [raising] at this

/-- Minus the second derivative with the Wronskian of the two components added. -/
def wronskianLaplace : FieldOp (trivialBundle ![0, 0]) := fun u x => -dOne (dOne u) x +
  (u x (0 : Fin 2) * dOne u x (1 : Fin 2) - u x (1 : Fin 2) * dOne u x (0 : Fin 2)) • ![1, 0]

/-- Its symbol is that of the Laplacian, but it is no operator of order two. -/
theorem not_isGeneralisedLaplacian_wronskian : ¬IsGeneralisedLaplacian wronskianLaplace := by
  intro h
  let u : Line → Fin 2 → ℝ := fun x => ![1, coord x]
  have hu : ContDiff ℝ ∞ u := contDiff_pi.mpr fun a => by
    fin_cases a
    · exact contDiff_const
    · exact contDiff_coord
  have hd : ∀ x, dOne u x = ![0, 1] := fun x => by
    funext a
    rw [dOne_apply hu]
    fin_cases a
    · simp [u, dOne]
    · exact congrFun dOne_coord x
  have hdd : dOne (dOne u) = 0 := by
    funext x
    rw [show dOne u = fun _ => ![0, 1] from funext hd]
    simp [dOne]
  have hs : dOne ((2 : ℝ) • u) = (2 : ℝ) • dOne u := dOne_smul 2 hu
  have hss : dOne ((2 : ℝ) • dOne u) = (2 : ℝ) • dOne (dOne u) := dOne_smul 2 (contDiff_dOne hu)
  have := congrFun (congrFun (h.isDiffOp.map_smul 2 u (contMDiff_iff_contDiff.mpr hu)) 0)
    (0 : Fin 2)
  simp [wronskianLaplace, hs, hss, hdd, hd, u] at this

/-- Lebesgue measure on the line is a smooth positive density. -/
theorem isSmoothPositiveDensity_volume :
    IsSmoothPositiveDensity 1 (volume : Measure Line) := by
  intro x
  refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
  simp [chartAt_self_eq]

/-- A smooth positive function times Lebesgue measure is a smooth positive density. -/
theorem isSmoothPositiveDensity_withDensity {f : Line → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ y, 0 < f y) :
    IsSmoothPositiveDensity 1
      ((volume : Measure Line).withDensity fun y => ENNReal.ofReal (f y)) := by
  intro x
  refine ⟨f, hf.contDiffOn, fun y _ => hpos y, ?_⟩
  simp [chartAt_self_eq]

/-- A point mass is no smooth positive density: it is singular to Lebesgue measure. -/
theorem not_isSmoothPositiveDensity_dirac :
    ¬IsSmoothPositiveDensity 1 (Measure.dirac (0 : Line)) := by
  intro h
  obtain ⟨ρ, hs, hp, he⟩ := h 0
  simp [chartAt_self_eq] at hs hp he
  have h0 := congrArg (fun μ : Measure Line => μ {0}) he
  simp [withDensity_apply _ (measurableSet_singleton (0 : Line))] at h0

/-- The zero measure is no positive density. -/
theorem not_isSmoothPositiveDensity_zero :
    ¬IsSmoothPositiveDensity 1 (0 : Measure Line) := by
  intro h
  obtain ⟨ρ, hs, hp, he⟩ := h 0
  simp [chartAt_self_eq] at hs hp he
  have hm : AEMeasurable (fun y : Line => ENNReal.ofReal (ρ y)) volume :=
    (contDiffOn_univ.mp hs).continuous.measurable.ennreal_ofReal.aemeasurable
  have h0 := (withDensity_eq_zero_iff hm).mp (id he.symm)
  have hf : ∀ᵐ y : Line ∂volume, False := by
    filter_upwards [h0] with y hy
    exact absurd (ENNReal.ofReal_eq_zero.mp hy) (not_le.mpr (hp y))
  simp [ae_iff] at hf

/-- A continuous positive function with a kink times Lebesgue measure is no smooth positive
density. -/
theorem not_isSmoothPositiveDensity_kink :
    ¬IsSmoothPositiveDensity 1
      ((volume : Measure Line).withDensity fun y => ENNReal.ofReal (1 + |y 0|)) := by
  intro h
  obtain ⟨ρ, hs, hp, he⟩ := h 0
  simp [chartAt_self_eq] at hs hp he
  have hρ : ContDiff ℝ ∞ ρ := contDiffOn_univ.mp hs
  have hf : Continuous fun y : Line => 1 + |y 0| :=
    continuous_const.add ((contDiff_coord.continuous).abs)
  have hae := (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
    hρ.continuous.measurable.ennreal_ofReal.aemeasurable).mp he
  have e : (fun y : Line => 1 + |y 0|) = ρ := (hf.ae_eq_iff_eq volume hρ.continuous).mp <| by
    filter_upwards [hae] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (hp y).le).mp hy
  have h1 : ContDiff ℝ ∞ fun t : ℝ => 1 + |(t • unit : Line) 0| := by
    rw [show (fun t : ℝ => 1 + |(t • unit : Line) 0|) = fun t => ρ (t • unit) from
      funext fun t => congrFun e (t • unit)]
    exact hρ.comp (contDiff_id.smul contDiff_const)
  refine not_differentiableAt_abs_zero
    (((h1.differentiable (by simp)).differentiableAt.sub_const 1).congr_of_eventuallyEq ?_)
  filter_upwards with t
  simp [unit]

/-- Smoothness on a power of the line is that on the Euclidean space. -/
theorem contMDiff_powModel_line_iff {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin k → Line) → V) :
    ContMDiff (powModel 1 k) 𝓘(ℝ, V) ∞ f ↔ ContDiff ℝ ∞ f := by
  have hc : ∀ x : Fin k → Line, extChartAt (powModel 1 k) x = PartialEquiv.refl _ := fun x => by
    ext <;> simp [extChartAt, ModelWithCorners.pi, piChartedSpace_chartAt,
      OpenPartialHomeomorph.pi, powModel, PartialEquiv.pi, chartAt_self_eq]
  have hr : Set.range (powModel 1 k) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  have key : ∀ x, ContMDiffAt (powModel 1 k) 𝓘(ℝ, V) ∞ f x ↔
      ContinuousAt f x ∧ ContDiffAt ℝ ∞ f x := fun x => by
    rw [contMDiffAt_iff, hc x, hr]
    simp [contDiffWithinAt_univ, chartAt_self_eq]
  exact ⟨fun h => contDiff_iff_contDiffAt.mpr fun x => ((key x).mp (h x)).2,
    fun h x => (key x).mpr ⟨h.continuous.continuousAt, h.contDiffAt⟩⟩

/-- The smooth functions on the square of the line are those of the plane. -/
theorem contMDiff_powModel_iff (f : (Fin 2 → Line) → ℝ) :
    ContMDiff (powModel 1 2) 𝓘(ℝ, ℝ) ∞ f ↔ ContDiff ℝ ∞ f :=
  contMDiff_powModel_line_iff f

/-- Class `C¹` on a power of the line is that on the Euclidean space. -/
theorem contMDiff_powModel_one_iff {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin k → Line) → V) :
    ContMDiff (powModel 1 k) 𝓘(ℝ, V) 1 f ↔ ContDiff ℝ 1 f := by
  have hc : ∀ x : Fin k → Line, extChartAt (powModel 1 k) x = PartialEquiv.refl _ := fun x => by
    ext <;> simp [extChartAt, ModelWithCorners.pi, piChartedSpace_chartAt,
      OpenPartialHomeomorph.pi, powModel, PartialEquiv.pi, chartAt_self_eq]
  have hr : Set.range (powModel 1 k) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  have key : ∀ x, ContMDiffAt (powModel 1 k) 𝓘(ℝ, V) 1 f x ↔
      ContinuousAt f x ∧ ContDiffAt ℝ 1 f x := fun x => by
    rw [contMDiffAt_iff, hc x, hr]
    simp [contDiffWithinAt_univ, chartAt_self_eq]
  exact ⟨fun h => contDiff_iff_contDiffAt.mpr fun x => ((key x).mp (h x)).2,
    fun h x => (key x).mpr ⟨h.continuous.continuousAt, h.contDiffAt⟩⟩

/-- A bump in one variable is a test kernel equal to `1` at the origin; a hat, which is continuous
with compact support, is none, as it is not smooth. -/
theorem isTestKernel_bump_not_hat :
    (∃ s : Kernel (trivialBundle ![0]) 1, IsTestKernel s ∧ s 0 0 = 1) ∧
      ¬IsTestKernel
        (fun x _ => max (1 - ‖x 0‖) 0 : Kernel (trivialBundle ![0]) 1) := by
  constructor
  · let b : ContDiffBump (0 : Line) := ⟨1, 2, one_pos, one_lt_two⟩
    refine ⟨fun x _ => b (x 0), ⟨(contMDiff_powModel_line_iff _).2 (contDiff_pi.2 fun _ => ?_), ?_⟩,
      b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)⟩
    · exact b.contDiff.comp (contDiff_apply ℝ Line (0 : Fin 1))
    · exact (b.hasCompactSupport.comp_homeomorph (Homeomorph.funUnique (Fin 1) Line)).mono
        fun x hx hz => hx (funext fun _ => hz)
  · rintro ⟨h, -⟩
    have h1 : ContDiff ℝ ∞ fun (x : Fin 1 → Line) (_ : Fin 1 → Fin 1) => max (1 - ‖x 0‖) 0 :=
      (contMDiff_powModel_line_iff _).1 h
    have h2 : ContDiff ℝ ∞ fun x : Fin 1 → Line => max (1 - ‖x 0‖) 0 := contDiff_pi.1 h1 0
    have hc : ContDiff ℝ ∞ fun t : ℝ => (fun _ : Fin 1 => t • unit) :=
      contDiff_pi.2 fun _ => contDiff_id.smul contDiff_const
    have h3 : ContDiff ℝ ∞ fun t : ℝ => max (1 - ‖t • unit‖) 0 := by
      simpa only [Function.comp_def] using h2.comp hc
    have h4 : DifferentiableAt ℝ (fun t : ℝ => max (1 - ‖t • unit‖) 0) 0 :=
      (h3.differentiable (by simp)).differentiableAt
    refine not_differentiableAt_abs_zero ((h4.const_sub 1).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos one_pos) (one_pos : (0 : ℝ) < 1)] with t ht
    have hn : ‖unit‖ = 1 := by simp [unit]
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs,
      max_eq_left (sub_nonneg.2 (abs_le.2 ⟨ht.1.le, ht.2.le⟩)), sub_sub_cancel]

/-- Projecting in every argument keeps test kernels and is idempotent: its fixed test kernels are
the test sections of the external powers of the bundle. -/
theorem isTestKernel_projectKernel {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {k : ℕ} {s : Kernel E k}
    (hs : IsTestKernel s) :
    IsTestKernel (E.projectKernel s) ∧
      E.projectKernel (E.projectKernel s) = E.projectKernel s :=
  ⟨⟨hs.1.projectKernel, hs.2.mono fun x hx hz => hx (by
    funext α
    simp [FieldBundle.projectKernel, hz])⟩, projectKernel_projectKernel s⟩

/-! ### Bundles of fields -/

/-- The residual of the projection is orthogonal to every fibre vector: the projection is the
nearest field. -/
theorem dotProduct_sub_projectField {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M)
    (u : M → Fin E.size → ℝ) (x : M) (w : Fin E.size → ℝ) (hw : E.proj x *ᵥ w = w) :
    dotProduct (u x - E.projectField u x) w = 0 := by
  show dotProduct (u x - E.proj x *ᵥ u x) w = 0
  rw [sub_dotProduct, dotProduct_comm (E.proj x *ᵥ u x), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, E.proj_transpose, hw, dotProduct_comm w, sub_self]

/-- The fibre determines the projector: no other symmetric idempotent has the same range. -/
theorem proj_eq_of_fixed_iff {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M) (x : M)
    {Q : Matrix (Fin E.size) (Fin E.size) ℝ} (hQ : Q * Q = Q) (hQt : Qᵀ = Q)
    (h : ∀ w, Q *ᵥ w = w ↔ E.proj x *ᵥ w = w) : Q = E.proj x := by
  have h1 : E.proj x * Q = Q := Matrix.ext_iff_mulVec.2 fun w => by
    rw [← Matrix.mulVec_mulVec]
    exact (h _).1 (by rw [Matrix.mulVec_mulVec, hQ])
  have h2 : Q * E.proj x = E.proj x := Matrix.ext_iff_mulVec.2 fun w => by
    rw [← Matrix.mulVec_mulVec]
    exact (h _).2 (by rw [Matrix.mulVec_mulVec, E.proj_mul_proj])
  have h3 := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul, hQt, E.proj_transpose, h2] at h3
  exact h3.symm

/-- The fibre is graded: the part of one degree of a fibre vector is in the fibre. -/
theorem proj_mulVec_degree_part {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M) (x : M) (p : ℤ)
    (w : Fin E.size → ℝ) (hw : E.proj x *ᵥ w = w) :
    E.proj x *ᵥ (fun a => if E.degree a = p then w a else 0) =
      fun a => if E.degree a = p then w a else 0 := by
  have h := FurtherTheory.BV.proj_mulVec_degreePart (E := E) x p w
  rw [hw] at h
  exact h

/-- The projection of a smooth map is smooth. -/
theorem contMDiff_projectField {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M)
    (u : M → Fin E.size → ℝ) (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (E.projectField u) :=
  FurtherTheory.BV.contMDiff_projectField hu

/-- The rank is locally constant and at most the rank of the trivial bundle. -/
theorem exists_rank_eventually {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M) (x : M) :
    ∃ r : ℕ, r ≤ E.size ∧ ∀ᶠ y in 𝓝 x, (E.proj y).trace = r := by
  have hr : ∀ y, ∃ r : ℕ, r ≤ E.size ∧ (E.proj y).trace = r := fun y => by
    have h : IsIdempotentElem (Matrix.toLin' (E.proj y)) := by
      show Matrix.toLin' (E.proj y) * Matrix.toLin' (E.proj y) = _
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, E.proj_mul_proj]
    refine ⟨_, (Submodule.finrank_le (LinearMap.range (Matrix.toLin' (E.proj y)))).trans_eq
      (Module.finrank_fin_fun ℝ), ?_⟩
    rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h).trace]
  obtain ⟨r, hle, hx⟩ := hr x
  refine ⟨r, hle, ?_⟩
  have hc : Continuous fun y => (E.proj y).trace :=
    continuous_finsetSum _ fun a _ => (E.contMDiff_proj a a).continuous
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds ((E.proj x).trace) one_half_pos)] with y hy
  obtain ⟨r', -, hy'⟩ := hr y
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, hy', hx] at hy
  have hab := abs_lt.1 hy
  have : r' = r := by
    rcases lt_trichotomy r' r with h | h | h
    · have : (r' : ℝ) + 1 ≤ r := by exact_mod_cast h
      linarith
    · exact h
    · have : (r : ℝ) + 1 ≤ r' := by exact_mod_cast h
      linarith
  rw [hy', this]

/-- No bundle of fields has rank one at the origin and rank zero elsewhere. -/
theorem not_exists_fieldBundle_jump :
    ¬∃ E : FieldBundle 1 Line, ∀ x, (E.proj x).trace = if x = 0 then 1 else 0 := by
  rintro ⟨E, hE⟩
  obtain ⟨r, -, hr⟩ := exists_rank_eventually E 0
  have h0 := hr.self_of_nhds
  have hev : ∀ᶠ y in 𝓝 (0 : Line), y = 0 := hr.mono fun y hy => by
    by_contra hy0
    rw [hE, if_neg hy0, ← h0, hE, if_pos rfl] at hy
    exact zero_ne_one hy
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h := hball (y := (ε / 2) • unit) (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    simp [unit]
    linarith)
  have h' := congrArg (fun z : Line => z 0) h
  simp [unit] at h'
  linarith

/-- **Every finite family of smooth vector bundles in distinct degrees is a bundle of fields**, on
every second countable Hausdorff manifold, compact or not: each bundle is mapped smoothly and
isomorphically onto the part of its degree of the fibres, and there are no other degrees. -/
theorem exists_fieldBundle_of_vectorBundles {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SecondCountableTopology M] {ι : Type} [Fintype ι] {F : ι → Type}
    [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    {V : ι → M → Type} [∀ d x, AddCommGroup (V d x)] [∀ d x, Module ℝ (V d x)]
    [∀ d x, TopologicalSpace (V d x)] [∀ d, TopologicalSpace (TotalSpace (F d) (V d))]
    [∀ d, FiberBundle (F d) (V d)] [∀ d, VectorBundle ℝ (F d) (V d)]
    [∀ d, ContMDiffVectorBundle ∞ (F d) (V d) (𝓡 n)] (δ : ι → ℤ) (hδ : Function.Injective δ) :
    ∃ (B : FieldBundle n M) (Φ : ∀ d x, V d x →ₗ[ℝ] (Fin B.size → ℝ)),
      (∀ d, ContMDiff ((𝓡 n).prod 𝓘(ℝ, F d)) 𝓘(ℝ, Fin B.size → ℝ) ∞
        fun v : TotalSpace (F d) (V d) => Φ d v.1 v.2) ∧
      (∀ d x, Function.Injective (Φ d x)) ∧
      (∀ d x w, w ∈ Set.range (Φ d x) ↔ B.proj x *ᵥ w = w ∧ ∀ a, B.degree a ≠ δ d → w a = 0) ∧
      ∀ a, ∃ d, B.degree a = δ d := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨B, Φ, h⟩ := FurtherTheory.exists_fieldBundle (n := n) F V hδ
  exact ⟨B, Φ, h.smooth, h.injective, h.mem_range_iff, h.exists_degree⟩

/-- The tangent bundle of any manifold, in any degree, is a bundle of fields. -/
theorem exists_fieldBundle_tangent {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SecondCountableTopology M] (d : ℤ) :
    ∃ (B : FieldBundle n M) (ι : ∀ x, TangentSpace (𝓡 n) x →ₗ[ℝ] (Fin B.size → ℝ)),
      (∀ x, Function.Injective (ι x)) ∧ (∀ a, B.degree a = d) ∧
      ∀ x w, B.proj x *ᵥ w = w ↔ ∃ v, w = ι x v := by
  obtain ⟨B, Φ, -, hinj, hrange, hdeg⟩ := exists_fieldBundle_of_vectorBundles (n := n) (M := M)
    (F := fun _ : Unit => EuclideanSpace ℝ (Fin n)) (V := fun _ x => TangentSpace (𝓡 n) x)
    (fun _ => d) (fun _ _ _ => rfl)
  have hd : ∀ a, B.degree a = d := fun a => (hdeg a).elim fun _ h => h
  refine ⟨B, fun x => Φ () x, fun x => hinj () x, hd, fun x w => ⟨fun hw => ?_, ?_⟩⟩
  · obtain ⟨v, hv⟩ := (hrange () x w).2 ⟨hw, fun a ha => absurd (hd a) ha⟩
    exact ⟨v, hv.symm⟩
  · rintro ⟨v, rfl⟩
    exact ((hrange () x _).1 ⟨v, rfl⟩).1

/-- **The embedding does not matter**: two bundles of fields for the same graded bundle are
isomorphic, and the isomorphism carries elliptic complexes and generalised Laplacians along. -/
theorem exists_iso_of_embeddings {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {ι : Type} [Fintype ι] {F : ι → Type}
    [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    {V : ι → M → Type} [∀ d x, AddCommGroup (V d x)] [∀ d x, Module ℝ (V d x)]
    [∀ d x, TopologicalSpace (V d x)] [∀ d, TopologicalSpace (TotalSpace (F d) (V d))]
    [∀ d, FiberBundle (F d) (V d)] [∀ d, VectorBundle ℝ (F d) (V d)]
    [∀ d, ContMDiffVectorBundle ∞ (F d) (V d) (𝓡 n)] {δ : ι → ℤ} (hδ : Function.Injective δ)
    {B B' : FieldBundle n M} {Φ : ∀ d x, V d x →ₗ[ℝ] (Fin B.size → ℝ)}
    {Φ' : ∀ d x, V d x →ₗ[ℝ] (Fin B'.size → ℝ)}
    (h : FurtherTheory.IsRealisation (F := F) δ B Φ)
    (h' : FurtherTheory.IsRealisation (F := F) δ B' Φ') :
    ∃ A A', FurtherTheory.BV.IsBundleIso (E := B) (E' := B') A A' ∧
      (∀ d x v, A x *ᵥ Φ d x v = Φ' d x v) ∧
      (∀ Q, IsEllipticComplex Q → IsEllipticComplex (FurtherTheory.BV.transport A A' Q)) ∧
      ∀ D, IsGeneralisedLaplacian D →
        IsGeneralisedLaplacian (FurtherTheory.BV.transport A A' D) := by
  obtain ⟨A, hA, hAΦ, hAP, hPA, hAd⟩ := h.exists_comparison h' hδ
  obtain ⟨A', hA', hAΦ', hAP', hPA', hAd'⟩ := h'.exists_comparison h hδ
  have hiso : FurtherTheory.BV.IsBundleIso A A' :=
    ⟨hA, hA', hPA, hPA',
      fun x => h.mul_eq_proj hδ (fun d v => hAΦ d x v) (fun d v => hAΦ' d x v) (hAP x),
      fun x => h'.mul_eq_proj hδ (fun d v => hAΦ' d x v) (fun d v => hAΦ d x v) (hAP' x),
      hAd, hAd'⟩
  exact ⟨A, A', hiso, hAΦ, fun _ => hiso.isEllipticComplex, fun _ => hiso.isGeneralisedLaplacian⟩

/-! ### Arrays and test kernels -/

/-- **The arrays fixed by the projection are the tensors of fibre vectors.** -/
theorem projectKernel_fixed_iff_tensor {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M) (s : Kernel E k)
    (x : Fin k → M) :
    E.projectKernel s x = s x ↔
      ∃! t : ⨂[ℝ] i, FurtherTheory.BV.fibre E (x i),
        FurtherTheory.BV.tensorArray E x t = s x := by
  have h := FurtherTheory.BV.range_tensorArray E x (s x)
  rw [show E.projectKernel (fun _ => s x) x = E.projectKernel s x from rfl] at h
  refine ⟨fun hs => ?_, fun ⟨t, ht, _⟩ => h.1 ⟨t, ht⟩⟩
  obtain ⟨t, ht⟩ := h.2 hs
  exact ⟨t, ht, fun t' ht' => FurtherTheory.BV.tensorArray_injective E x (ht'.trans ht.symm)⟩

/-- The projection of a product of maps is the product of their projections, each at its own
point. -/
theorem projectKernel_product {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (E : FieldBundle n M)
    (u : Fin k → M → Fin E.size → ℝ) :
    E.projectKernel (fun x α => ∏ i, u i (x i) (α i)) =
      fun x α => ∏ i, E.projectField (u i) (x i) (α i) := by
  funext x α
  simp only [FieldBundle.projectKernel, FieldBundle.projectField, Matrix.mulVec, dotProduct,
    ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- On the turning bundle, at the points `0` and `π/2`, the fibre of the square is spanned by the
word `(0, 1)`. -/
theorem projectKernel_turning_pair :
    let x : Fin 2 → Line := ![0, (Real.pi / 2) • unit]
    let a₀ : Fin turningBundle.size := ⟨0, Nat.two_pos⟩
    let a₁ : Fin turningBundle.size := ⟨1, Nat.one_lt_two⟩
    turningBundle.projectKernel (k := 2) (fun _ _ => 1) x ![a₀, a₁] = 1 ∧
      turningBundle.projectKernel (k := 2) (fun _ _ => 1) x ![a₁, a₀] = 0 := by
  intro x a₀ a₁
  have e := projectKernel_product turningBundle (k := 2) (fun _ _ _ => 1)
  simp only [Finset.prod_const_one] at e
  have hrow : ∀ (y : Line) (a : Fin turningBundle.size),
      turningBundle.projectField (fun _ _ => 1) y a =
        turningBundle.proj y a a₀ * 1 + turningBundle.proj y a a₁ * 1 :=
    fun y a => Fin.sum_univ_two (fun b : Fin 2 => turningBundle.proj y a b * 1)
  rw [e]
  simp only [Fin.prod_univ_two, hrow]
  constructor <;> simp [x, a₀, a₁, unit, turningBundle]

/-- Test kernels form a subspace, stable under smooth multipliers. -/
theorem isTestKernel_closure {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {s t : Kernel E k}
    (hs : IsTestKernel s) (ht : IsTestKernel t) (c : ℝ) {φ : (Fin k → M) → ℝ}
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) :
    IsTestKernel (0 : Kernel E k) ∧ IsTestKernel (s + t) ∧ IsTestKernel (c • s) ∧
      IsTestKernel (φ • s : Kernel E k) :=
  ⟨⟨isSmoothKernel_zero, HasCompactSupport.zero⟩, ⟨hs.1.add ht.1, hs.2.add ht.2⟩,
    ⟨hs.1.const_smul c, hs.2.smul_left (f := fun _ => c)⟩,
    ⟨hs.1.mul_fun hφ, hs.2.smul_left⟩⟩

/-- The kernel `b(x₀ - x₁)` of a convolution on the line is a test kernel for `b = 0` only, even if
`b` has compact support. -/
theorem isTestKernel_convolution_iff (b : Line → ℝ) :
    IsTestKernel (fun x _ => b (x 0 - x 1) : Kernel (trivialBundle ![0]) 2) ↔ b = 0 := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hb
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hb
    have hc := h.isCompact.image (continuous_apply (1 : Fin 2))
    refine noncompact_univ Line (hc.of_isClosed_subset isClosed_univ fun z _ =>
      ⟨![y + z, z], subset_tsupport _ fun h0 => hy ?_, rfl⟩)
    simpa using congrFun h0 fun _ => ⟨0, Nat.one_pos⟩
  · rintro rfl
    exact ⟨isSmoothKernel_zero, HasCompactSupport.zero⟩

/-- The signed square times a bump in one variable. -/
def signedSquareKernel : Kernel (trivialBundle ![0]) 1 :=
  fun x _ => (x 0 0 * |x 0 0|) *
    (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : Line)) (x 0)

/-- A compactly supported kernel of class `C¹` that is not `C²` is no test kernel. -/
theorem signedSquareKernel_not_test :
    ContMDiff (powModel 1 1) 𝓘(ℝ, (Fin 1 → Fin 1) → ℝ) 1 signedSquareKernel ∧
      HasCompactSupport signedSquareKernel ∧ ¬IsTestKernel signedSquareKernel := by
  let b : ContDiffBump (0 : Line) := ⟨1, 2, one_pos, one_lt_two⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := fun t => by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine ((((hasDerivAt_id t).mul (hasDerivAt_id t)).neg).congr_of_eventuallyEq ?_).congr_deriv
        (by rw [abs_of_neg ht]; simp; ring)
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
      simp
    · rw [hasDerivAt_iff_isLittleO]
      simp only [sub_zero, abs_zero, mul_zero, smul_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with s hs
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      nlinarith [abs_nonneg s]
    · refine (((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_of_eventuallyEq ?_).congr_deriv
        (by rw [abs_of_pos ht]; simp; ring)
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
      rfl
  have hc1 : ContDiff ℝ 1 fun t : ℝ => t * |t| := contDiff_one_iff_deriv.2
    ⟨fun t => (hd t).differentiableAt, by
      rw [funext fun t => (hd t).deriv]
      exact continuous_const.mul continuous_abs⟩
  refine ⟨?_, ?_, fun h => ?_⟩
  · have hx : ContDiff ℝ 1 fun x : Fin 1 → Line => x 0 := contDiff_apply ℝ Line (0 : Fin 1)
    have h1 : ContDiff ℝ 1 fun x : Fin 1 → Line => (x 0 0 * |x 0 0|) * b (x 0) :=
      (hc1.comp ((contDiff_euclidean.1 contDiff_id 0).comp hx)).mul (b.contDiff.comp hx)
    exact (contMDiff_powModel_one_iff _).2 (contDiff_pi.2 fun _ => h1)
  · exact (b.hasCompactSupport.comp_homeomorph (Homeomorph.funUnique (Fin 1) Line)).mono
      fun x hx hz => hx (funext fun _ => show (x 0 0 * |x 0 0|) * b (x 0) = 0 by
        rw [show b (x 0) = 0 from hz, mul_zero])
  · have h1 : ContDiff ℝ ∞ signedSquareKernel := (contMDiff_powModel_line_iff _).1 h.1
    have hline : ContDiff ℝ ∞ fun t : ℝ => (fun _ : Fin 1 => t • unit) :=
      contDiff_pi.2 fun _ => contDiff_id.smul contDiff_const
    have h2 : ContDiff ℝ ∞ fun t : ℝ => signedSquareKernel (fun _ => t • unit) 0 :=
      (contDiff_pi.1 h1 0).comp hline
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, signedSquareKernel (fun _ => t • unit) 0 = t * |t| := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
      have hb : b (t • unit) = 1 := b.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, norm_smul] at *
        simpa [unit] using ht)
      show (t • unit : Line) 0 * |(t • unit : Line) 0| * b (t • unit) = _
      rw [hb, mul_one]
      simp [unit]
    have h4 : DifferentiableAt ℝ (deriv fun t : ℝ => t * |t|) 0 := by
      have h5 := ((contDiff_infty_iff_deriv.1 h2).2.differentiable (by simp)).differentiableAt
        (x := (0 : ℝ))
      refine h5.congr_of_eventuallyEq ?_
      exact (Filter.EventuallyEq.deriv h3).symm
    rw [funext fun t => (hd t).deriv] at h4
    exact not_differentiableAt_abs_zero (by simpa using h4.const_mul (1 / 2))

/-! ### Densities -/

/-- The zero measure is a positive density on no nonempty manifold. -/
theorem not_isSmoothPositiveDensity_zero_general {n : ℕ} {M : Type} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [Nonempty M] :
    ¬IsSmoothPositiveDensity n (0 : Measure M) := by
  intro h
  exact h.isOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty rfl

/-- **The law of the absolute Jacobian determinant**: the functions that present a density in two
charts differ by it on the overlap. -/
theorem density_change_of_coordinates {n : ℕ} {M : Type} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {μ : Measure M} (hμ : IsSmoothPositiveDensity n μ) :
    ∃ ρ : M → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x, FurtherTheory.BV.IsChartDensity μ x (ρ x)) ∧
        ∀ x₀ x₁, ∀ y ∈ (extChartAt (𝓡 n) x₁).target,
          (extChartAt (𝓡 n) x₁).symm y ∈ (extChartAt (𝓡 n) x₀).source →
            ρ x₁ y = ρ x₀ (extChartAt (𝓡 n) x₀ ((extChartAt (𝓡 n) x₁).symm y)) *
              |(fderiv ℝ (extChartAt (𝓡 n) x₀ ∘ (extChartAt (𝓡 n) x₁).symm) y).det| := by
  choose ρ hρ using hμ
  exact ⟨ρ, hρ, fun x₀ x₁ y hy hy' =>
    FurtherTheory.BV.chartDensity_eq_mul_abs_det (hρ x₀) (hρ x₁) hy hy'⟩

/-- **The charts do not matter**: on a smooth manifold a measure is a smooth positive density if and
only if it has a smooth positive function in every chart of the smooth structure, preferred or
not. -/
theorem isSmoothPositiveDensity_iff_forall_chart {n : ℕ} {M : Type} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (μ : Measure M) :
    IsSmoothPositiveDensity n μ ↔
      ∀ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, 0 < ρ y) ∧
          μ.restrict e.source = Measure.map e.symm
            ((volume.restrict e.target).withDensity fun y => ENNReal.ofReal (ρ y)) :=
  FurtherNotions.SmoothDensity.isSmoothPositiveDensity_iff_maximalAtlas

/-- Diffeomorphisms carry smooth positive densities to smooth positive densities, and no other
measures. -/
theorem isSmoothPositiveDensity_map_diffeomorph {n : ℕ} {M N : Type} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] (Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (μ : Measure M) :
    IsSmoothPositiveDensity n (μ.map Φ) ↔ IsSmoothPositiveDensity n μ :=
  FurtherNotions.SmoothDensity.isSmoothPositiveDensity_map_iff Φ

/-- The functions in the charts determine a density. -/
theorem density_determined {n : ℕ} {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SecondCountableTopology M] {μ ν : Measure M}
    {ρ : M → EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ : ∀ x, FurtherTheory.BV.IsChartDensity μ x (ρ x))
    (hν : ∀ x, FurtherTheory.BV.IsChartDensity ν x (ρ x)) : μ = ν :=
  FurtherTheory.BV.measure_eq_of_chartDensity ρ hμ hν

/-- Arc length on the circle, covered by more than one chart and invariant under rotations, is a
smooth positive density; a point mass is none. -/
theorem isSmoothPositiveDensity_circle [MeasurableSpace Circle] [BorelSpace Circle] :
    IsSmoothPositiveDensity 1 FurtherTheory.BV.circleLength ∧
      (∀ u : Circle, Measure.map (fun z => u * z) FurtherTheory.BV.circleLength =
        FurtherTheory.BV.circleLength) ∧
      ¬IsSmoothPositiveDensity 1 (Measure.dirac (1 : Circle)) := by
  refine ⟨FurtherTheory.BV.isSmoothPositiveDensity_circleLength,
    FurtherTheory.BV.map_mul_circleLength, fun h => ?_⟩
  have hne : ({1}ᶜ : Set Circle).Nonempty := ⟨Circle.exp Real.pi, fun h1 => by
    have h2 := congrArg (fun z : Circle => (z : ℂ)) (Set.mem_singleton_iff.1 h1)
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
    norm_num at h2⟩
  exact h.isOpenPosMeasure.open_pos _ isOpen_compl_singleton hne (by simp)

/-! ### Complexes of three degrees -/

/-- A constant matrix as an operator of order zero on maps of the line into `ℝ^N`. -/
def matrixOp {N : ℕ} (deg : Fin N → ℤ) (A : Matrix (Fin N) (Fin N) ℝ) :
    FieldOp (trivialBundle deg) :=
  fun u x => A *ᵥ u x

/-- Two isomorphisms in a row. -/
def twoSteps : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- The symbols of two isomorphisms in a row are exact, but their composite is not zero: they make
no elliptic complex. -/
theorem not_isEllipticComplex_twoSteps :
    ¬IsEllipticComplex (matrixOp ![0, 1, 2] twoSteps) := by
  intro h
  have := congrFun (congrFun (h.apply_apply (fun _ => (![1, 0, 0] : Fin 3 → ℝ)) contMDiff_const) 0)
    (⟨2, Nat.lt_succ_self 2⟩ : Fin 3)
  simp [matrixOp, twoSteps, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this

/-- An isomorphism from degree `0` to degree `1` and one from `1` to `2`, beside a third component
of degree `1` which they leave out. -/
def leftOut : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 1, 0, 0]

/-- A complex of three degrees that is exact at the bottom and at the top but not in the middle is
not elliptic, whatever orders are taken. -/
theorem not_isEllipticComplex_leftOut :
    ¬IsEllipticComplex (matrixOp ![0, 1, 1, 1, 2] leftOut) := by
  rintro ⟨-, -, r, hr, h⟩
  have hne : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) coord 0 ≠ 0 := by
    rw [mfderiv_eq_fderiv]
    intro h
    have : dOne coord 0 = 0 := by
      show fderiv ℝ coord 0 unit = 0
      rw [h]; rfl
    simp [dOne_coord] at this
  let v : Fin 5 → ℝ := ![0, 0, 0, 1, 0]
  have hv : ∀ a : Fin 5, (![0, 1, 1, 1, 2] : Fin 5 → ℤ) a ≠ 1 → v a = 0 := fun a ha => by
    fin_cases a <;> simp [v] at ha ⊢
  have hker : ∀ (fs : List (Line → ℝ)) (g : Line → ℝ), iteratedCommutator fs
      (FieldOp.onDegree (matrixOp ![0, 1, 1, 1, 2] leftOut) 1) (g • fun _ => v) = 0 := by
    intro fs
    induction fs with
    | nil =>
      intro g
      funext x a
      fin_cases a <;> simp [iteratedCommutator, FieldOp.onDegree, matrixOp, leftOut, v,
        Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    | cons k fs ih =>
      intro g
      show commutator k (iteratedCommutator fs
        (FieldOp.onDegree (matrixOp ![0, 1, 1, 1, 2] leftOut) 1)) (g • fun _ => v) = 0
      simp only [commutator]
      rw [← smul_assoc, ih (k • g), ih g, smul_zero, sub_zero]
  have him : ∀ (fs : List (Line → ℝ)) (u : Line → Fin 5 → ℝ) (x : Line),
      iteratedCommutator fs (FieldOp.onDegree (matrixOp ![0, 1, 1, 1, 2] leftOut) (1 - 1)) u x
        (⟨3, by decide⟩ : Fin 5) = 0 := by
    intro fs
    induction fs with
    | nil =>
      intro u x
      simp [iteratedCommutator, FieldOp.onDegree, matrixOp, leftOut, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five]
    | cons k fs ih =>
      intro u x
      show commutator k (iteratedCommutator fs
        (FieldOp.onDegree (matrixOp ![0, 1, 1, 1, 2] leftOut) (1 - 1))) u x _ = 0
      simp only [commutator, Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
      rw [ih, ih, mul_zero, sub_zero]
  obtain ⟨w, hw⟩ := h 0 coord (contMDiff_iff_contDiff.2 contDiff_coord) hne 1 v
    (Matrix.one_mulVec _) hv (by
      show iteratedCommutator _ (FieldOp.onDegree (matrixOp ![0, 1, 1, 1, 2] leftOut) 1)
        (fun _ => v) 0 = 0
      rw [show (fun _ : Line => v) = (1 : Line → ℝ) • fun _ => v from (one_smul _ _).symm, hker]
      rfl)
  have := (him _ (fun _ => w) 0).symm.trans (congrFun hw _)
  simp [v] at this

/-- On the plane the de Rham complex is elliptic; at one-forms this is exactness in the middle. -/
theorem isEllipticComplex_deRham_plane :
    IsEllipticComplex FurtherTheory.BVExamples.planeDeRham :=
  FurtherTheory.BVExamples.isEllipticComplex_planeDeRham

/-- Without the differential on one-forms it is not. -/
theorem not_isEllipticComplex_deRham_plane_truncated :
    ¬IsEllipticComplex (FurtherTheory.BVExamples.deRhamScaled 0) :=
  FurtherTheory.BVExamples.not_isEllipticComplex_truncatedDeRham

/-- At every nonzero covector the symbol of `Q + Q^*` of an elliptic complex is injective on the
fibres, and this characterises elliptic complexes. -/
theorem isEllipticComplex_iff_rolledUp {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {Q : FieldOp E} :
    IsEllipticComplex Q ↔ IsFieldOperator 1 Q ∧
      (∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0) ∧
      ∃ r : ℤ → ℕ, (∀ p, IsDiffOpOfOrder (𝓡 n) (r p) (Q.onDegree p)) ∧
        ∀ (x : M) (f : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
          mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 → ∀ v, E.proj x *ᵥ v = v →
            (FurtherTheory.BV.rolledSymbol Q r f x +
              (FurtherTheory.BV.rolledSymbol Q r f x)ᵀ) *ᵥ v = 0 → v = 0 :=
  FurtherTheory.BV.isEllipticComplex_iff_injective_rolledSymbol

/-! ### Laplacians with other metrics -/

/-- Positive coefficients on the plane, not constant. -/
def planeMetric : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun x => 1 + x 0 ^ 2, fun _ => 2]

theorem planeMetric_smooth_pos :
    (∀ i, ContDiff ℝ ∞ (planeMetric i)) ∧ ∀ i x, 0 < planeMetric i x := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  refine ⟨fun i => ?_, fun i x => ?_⟩
  · fin_cases i
    · exact contDiff_const.add (h0.pow 2)
    · exact contDiff_const
  · fin_cases i
    · exact add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    · exact two_pos

/-- `-((1 + x₀²) ∂₀² + 2 ∂₁²)` is a generalised Laplacian on the plane. -/
theorem isGeneralisedLaplacian_planeMetric :
    IsGeneralisedLaplacian (FurtherTheory.BVExamples.diagLaplace ![0] planeMetric) :=
  FurtherTheory.BVExamples.isGeneralisedLaplacian_diagLaplace planeMetric_smooth_pos.1
    planeMetric_smooth_pos.2

/-- Its inner product can only be the one of its coefficients: it varies with the point, and is
the Euclidean one nowhere. -/
theorem planeMetric_inner (x : EuclideanSpace ℝ (Fin 2)) :
    ∀ g : QuadraticForm ℝ (TangentSpace (𝓡 2) x →L[ℝ] ℝ),
      (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f → ∀ v : Fin 1 → ℝ,
        (FurtherTheory.BVExamples.diagLaplace ![0] planeMetric).symbol 2 f x v =
          (-2 * g (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x)) • v) →
      g (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
          1 + x 0 ^ 2 ∧
        g (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = 2 :=
  fun g hg => ⟨FurtherTheory.BVExamples.metric_diagLaplace x 0 0 g hg,
    FurtherTheory.BVExamples.metric_diagLaplace x 1 0 g hg⟩

/-- On the line `-(1 + x²) u''` is a generalised Laplacian. -/
theorem isGeneralisedLaplacian_variable :
    IsGeneralisedLaplacian
      (FurtherTheory.BVExamples.diagLaplace ![0] fun _ : Fin 1 => fun x => 1 + coord x ^ 2) :=
  FurtherTheory.BVExamples.isGeneralisedLaplacian_diagLaplace
    (fun _ => contDiff_const.add (contDiff_coord.pow 2))
    fun _ _ => add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)

/-- The degenerate operator `-∂₀²` and the wave operators `-(∂₀² + t ∂₁²)`, `t < 0`, are no
generalised Laplacians on the plane. -/
theorem not_isGeneralisedLaplacian_degenerate {t : ℝ} (ht : t ≤ 0) :
    ¬IsGeneralisedLaplacian
      (FurtherTheory.BVExamples.diagLaplace (n := 2) ![0] ![fun _ => 1, fun _ => t]) := by
  rintro ⟨-, -, h⟩
  obtain ⟨g, hg, hs⟩ := h 0
  have he := FurtherTheory.BVExamples.metric_diagLaplace 0 1 (0 : Fin 1) g fun f hf v =>
    (hs f hf v).trans (congrArg _ (Matrix.one_mulVec v))
  let φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hne : φ ≠ 0 := fun e => by
    simpa [φ] using congrArg
      (fun ψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => ψ (EuclideanSpace.single 1 1)) e
  have hp := hg φ hne
  simp at he
  linarith

/-- The zero operator is no generalised Laplacian. -/
theorem not_isGeneralisedLaplacian_zero :
    ¬IsGeneralisedLaplacian (fun _ => 0 : FieldOp (trivialBundle ![0])) := by
  rintro ⟨-, -, h⟩
  obtain ⟨g, hg, hs⟩ := h 0
  have hz : ∀ (fs : List (Line → ℝ)) (u : Line → Fin 1 → ℝ),
      iteratedCommutator fs (fun _ : Line → Fin 1 → ℝ => (0 : Line → Fin 1 → ℝ)) u = 0 := by
    intro fs
    induction fs with
    | nil => intro u; rfl
    | cons f fs ih =>
      intro u
      change commutator f (iteratedCommutator fs _) u = 0
      simp [commutator, ih]
  have hne : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) coord 0 ≠ 0 := by
    rw [mfderiv_eq_fderiv]
    intro h
    have : dOne coord 0 = 0 := by
      show fderiv ℝ coord 0 unit = 0
      rw [h]; rfl
    simp [dOne_coord] at this
  have hv := congrFun ((hs coord (contMDiff_iff_contDiff.2 contDiff_coord) fun _ => 1).symm.trans
    (congrFun (hz _ _) 0)) (⟨0, Nat.one_pos⟩ : Fin 1)
  rw [show (trivialBundle ![(0 : ℤ)]).proj 0 = 1 from rfl, Matrix.one_mulVec] at hv
  simp at hv
  exact (hg _ hne).ne' (by rw [mfderiv_eq_fderiv]; exact hv)

/-- A generalised Laplacian is elliptic, and its symbol varies smoothly: the double commutator with
a smooth function takes a constant vector to a smooth map, which is not zero where neither the
differential of the function nor the projected vector is. -/
theorem isGeneralisedLaplacian_elliptic_smooth {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {D : FieldOp E}
    (hD : IsGeneralisedLaplacian D) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (v : Fin E.size → ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (fun x => D.symbol 2 f x v) ∧
      ∀ x, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 → E.proj x *ᵥ v ≠ 0 → D.symbol 2 f x v ≠ 0 := by
  refine ⟨(FurtherTheory.BV.isDiffOpOfOrder_iteratedCommutator hD.isDiffOp hf).contMDiff_apply
    (fun _ => v) contMDiff_const, fun x hx hv => ?_⟩
  obtain ⟨g, hg, hs⟩ := hD.exists_metric x
  rw [hs f hf v]
  exact smul_ne_zero (mul_ne_zero (by norm_num) (hg _ hx).ne') hv

/-- The square of the Dirac operator `d + d^*` of the plane is a generalised Laplacian. -/
theorem isGeneralisedLaplacian_dirac_sq :
    IsGeneralisedLaplacian (fun u => FurtherTheory.BVExamples.planeDirac
      (FurtherTheory.BVExamples.planeDirac u) : FieldOp FurtherTheory.BVExamples.planeForms) :=
  FurtherTheory.BVExamples.isGeneralisedLaplacian_planeDirac_sq

/-! ### Operators on a bundle that turns, and the space of kernels -/

namespace OperatorExamples

/-- The derivative along the line between two projections to the turning bundle. -/
def turningDeriv : FieldOp turningBundle := fun u =>
  turningBundle.projectField (dOne (turningBundle.projectField u))

/-- The projected derivative is an operator of degree zero on the turning bundle, of order one. -/
theorem isFieldOperator_turningDeriv : IsFieldOperator 0 turningDeriv where
  isDiffOp := by
    have hP : IsDiffOpOfOrder (𝓡 1) 0 turningBundle.projectField :=
      FurtherTheory.BV.isDiffOpOfOrder_mulVec turningBundle.contMDiff_proj
    exact ⟨_, hP.comp ((isDiffOpOfOrder_dOne (V := Fin turningBundle.size → ℝ)).comp hP)⟩
  apply_projectField u _ := by
    simp only [turningDeriv, projectField_projectField]
  projectField_apply u _ := projectField_projectField _ _
  apply_eq_zero u hu a x h := by
    have h0 : u = 0 := funext fun y => funext fun c => h y c rfl
    subst h0
    have hP : turningBundle.projectField 0 = 0 := by
      funext y
      exact Matrix.mulVec_zero _
    have hd : dOne (0 : Line → Fin turningBundle.size → ℝ) = 0 := by
      funext y
      simp [dOne]
    simp [turningDeriv, hP, hd]

/-- Only the values on smooth maps count: an operator that agrees there with an operator on the
fields is one itself. -/
theorem isFieldOperator_congr {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {d : ℤ} {A B : FieldOp E}
    (hA : IsFieldOperator d A)
    (h : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → B u = A u) : IsFieldOperator d B where
  isDiffOp := hA.isDiffOp.imp fun _ hr => FurtherNotions.PolyDifferential.isDiffOpOfOrder_congr hr h
  apply_projectField u hu := by
    have hP : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (E.projectField u) :=
      (FurtherTheory.BV.isDiffOpOfOrder_mulVec E.contMDiff_proj).contMDiff_apply u hu
    rw [h u hu, h _ hP, hA.apply_projectField u hu]
  projectField_apply u hu := by rw [h u hu, hA.projectField_apply u hu]
  apply_eq_zero u hu := by rw [h u hu]; exact hA.apply_eq_zero u hu

/-- The first component times the unit vector along the fibre. -/
def intoFibre : FieldOp turningBundle := fun u x =>
  u x (0 : Fin 2) • ![Real.cos (x 0), Real.sin (x 0)]

/-- The component along the fibre times a constant vector. -/
def outOfFibre : FieldOp turningBundle := fun u x =>
  (Real.cos (x 0) * u x (0 : Fin 2) + Real.sin (x 0) * u x (1 : Fin 2)) • ![1, 0]

/-- Each projector clause matters: an operator with values in the fields that sees more than the
fields, and one that sees only the fields with values outside them, are no operators on the
turning bundle; nor is the identity of the ambient plane. -/
theorem not_isFieldOperator_turning :
    ¬IsFieldOperator 0 intoFibre ∧ ¬IsFieldOperator 0 outOfFibre ∧
      ¬IsFieldOperator 0 (id : FieldOp turningBundle) := by
  set y : Line := (Real.pi / 4) • unit
  have hy : y 0 = Real.pi / 4 := by simp [y, unit]
  let u₀ : Line → Fin turningBundle.size → ℝ := fun _ => (![1, 0] : Fin 2 → ℝ)
  have hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin turningBundle.size → ℝ) ∞ u₀ := contMDiff_const
  have hP : ∀ (u : Line → Fin turningBundle.size → ℝ) (z : Line) (a : Fin 2),
      turningBundle.projectField u z a =
        turningBundle.proj z a (0 : Fin 2) * u z (0 : Fin 2) +
          turningBundle.proj z a (1 : Fin 2) * u z (1 : Fin 2) := fun u z a =>
    Fin.sum_univ_two fun b : Fin 2 => turningBundle.proj z a b * u z b
  have hs : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h₁ := congrFun (congrFun (h.apply_projectField _ hu) y) (0 : Fin 2)
    have h₂ : turningBundle.projectField u₀ y (0 : Fin 2) * Real.cos (y 0) =
        u₀ y (0 : Fin 2) * Real.cos (y 0) := h₁
    rw [hP] at h₂
    simp [u₀, turningBundle, hy, hs] at h₂
  · have h₁ := (hP (outOfFibre u₀) y 1).symm.trans
      (congrFun (congrFun (h.projectField_apply _ hu) y) (1 : Fin 2))
    simp [u₀, outOfFibre, turningBundle, hy] at h₁
  · have h₁ := (hP u₀ y 1).symm.trans
      (congrFun (congrFun (h.projectField_apply _ hu) y) (1 : Fin 2))
    simp [u₀, turningBundle, hy] at h₁

/-- The de Rham differential raises the degree by one: it is no operator of degree `0` or `-1`. -/
theorem not_isFieldOperator_deRham_degree {d : ℤ} (hd : d ≠ 1) : ¬IsFieldOperator d deRham := by
  intro h
  have hu : ContDiff ℝ ∞ fun y : Line => ![coord y, 0] := contDiff_pi.2 fun a => by
    fin_cases a
    · simpa using contDiff_coord
    · simpa using contDiff_const
  have := h.apply_eq_zero (fun y => ![coord y, 0]) (contMDiff_iff_contDiff.2 hu) (1 : Fin 2) 0
    fun y c hc => by
      fin_cases c
      · exact absurd (by simpa using hc) hd
      · simp
  have he : dOne (fun y : Line => ![coord y, 0]) 0 (0 : Fin 2) = 1 := by
    rw [dOne_apply hu]
    exact congrFun dOne_coord 0
  simp [deRham, shift, he] at this

/-- The values of an array fill one real line: a smooth array of one variable on the line, with
one field, takes every value. -/
theorem exists_smoothKernel_surjective :
    ∃ s : Kernel (trivialBundle ![0]) 1, IsSmoothKernel s ∧
      ∀ t : Kernel (trivialBundle ![0]) 1, ∃ x,
        @Eq (Kernel (trivialBundle ![0]) 1) (fun _ _ => s x (fun _ => (0 : Fin 1)))
          (fun _ _ => t 0 (fun _ => (0 : Fin 1))) := by
  refine ⟨fun x _ => coord (x 0), (contMDiff_powModel_line_iff _).2 ?_,
    fun t => ⟨fun _ => t 0 (fun _ => (0 : Fin 1)) • unit, ?_⟩⟩
  · exact contDiff_pi.2 fun _ => contDiff_coord.comp (contDiff_apply ℝ Line (0 : Fin 1))
  · funext _ _
    simp [coord, unit]

/-- Over a point the arrays in `k` variables make the `k`-th tensor power of the ambient fibre: a
real vector space of dimension `N ^ k`. -/
theorem finrank_kernel_point (E : FieldBundle 0 (EuclideanSpace ℝ (Fin 0))) (k : ℕ) :
    Module.finrank ℝ (Kernel E k) = E.size ^ k := by
  have : Unique (Fin k → EuclideanSpace ℝ (Fin 0)) := uniqueOfSubsingleton 0
  show Module.finrank ℝ ((Fin k → EuclideanSpace ℝ (Fin 0)) → (Fin k → Fin E.size) → ℝ) = _
  rw [(LinearEquiv.funUnique (Fin k → EuclideanSpace ℝ (Fin 0)) ℝ
    ((Fin k → Fin E.size) → ℝ)).finrank_eq]
  simp

end OperatorExamples

/-! ### Smooth coefficients, orders, ranks and bundles in larger trivial ones -/

/-- Multiplication by the absolute value of the coordinate is linear and commutes with functions,
but it is no differential operator of any order: it does not keep smooth functions. -/
theorem not_isDiffOpOfOrder_abs (r : ℕ) :
    ¬IsDiffOpOfOrder (𝓡 1) r (fun (u : Line → ℝ) x => |x 0| * u x) := by
  intro h
  have h1 : ContDiff ℝ ∞ fun x : Line => |x 0| * (1 : ℝ) :=
    contMDiff_iff_contDiff.mp (h.contMDiff_apply (fun _ => 1) contMDiff_const)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => |(t • unit : Line) 0| * (1 : ℝ) :=
    h1.comp (contDiff_id.smul contDiff_const)
  have h3 : (fun t : ℝ => |(t • unit : Line) 0| * (1 : ℝ)) = fun t => |t| := by
    funext t
    simp [unit]
  rw [h3] at h2
  exact not_differentiableAt_abs_zero ((h2.differentiable (by simp)) 0)

/-- The line without its origin. -/
def puncturedLine : TopologicalSpace.Opens Line :=
  ⟨{x | x 0 ≠ 0}, isOpen_ne_fun contDiff_coord.continuous continuous_const⟩

/-- The rank may differ from component to component: on the line without its origin there is a
bundle of fields of rank one on the positive half and of rank zero on the negative half. -/
theorem exists_fieldBundle_half : ∃ E : FieldBundle 1 puncturedLine,
    ∀ x, (E.proj x).trace = if 0 < x.1 0 then 1 else 0 := by
  refine ⟨⟨1, fun _ => 0, fun x => if 0 < x.1 0 then 1 else 0, fun a b x => ?_, fun x => ?_,
    fun x => ?_, fun _ _ _ h => absurd rfl h⟩, fun x => ?_⟩
  · have hc : Continuous fun y : puncturedLine => y.1 0 :=
      contDiff_coord.continuous.comp continuous_subtype_val
    obtain hx | hx := lt_or_gt_of_ne x.2
    · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hx] with y hy
      change (if 0 < y.1 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) a b = 0
      rw [if_neg hy.le.not_gt]
      rfl
    · refine contMDiffAt_const.congr_of_eventuallyEq
        (f := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ) a b) ?_
      filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hx] with y hy
      simp [hy]
  · split <;> simp
  · split <;> simp
  · dsimp only
    split <;> simp

/-- Minus the second derivative, with two different factors on two components. -/
def twoSpeeds : FieldOp (trivialBundle ![0, 0]) := fun u x =>
  ![-dOne (dOne fun y => u y (0 : Fin 2)) x, -(2 * dOne (dOne fun y => u y (1 : Fin 2)) x)]

/-- The inner product is the same for all components: though it is elliptic with a positive symbol,
the sum of two Laplacians with different factors is no generalised Laplacian. -/
theorem not_isGeneralisedLaplacian_twoSpeeds : ¬IsGeneralisedLaplacian twoSpeeds := by
  intro h
  obtain ⟨g, hg, hs⟩ := h.exists_metric 0
  have hf := contMDiff_iff_contDiff.mpr contDiff_coord
  have h1 : dOne (fun y => coord y * coord y) = (2 : ℝ) • coord := by
    refine (dOne_smul_fun contDiff_coord contDiff_coord).trans ?_
    rw [dOne_coord]
    funext y
    simp [two_mul]
  have h2 : dOne (dOne fun y => coord y * coord y) 0 = 2 := by
    rw [h1, dOne_smul 2 contDiff_coord, dOne_coord]
    simp
  have h0 : coord 0 = 0 := rfl
  have hv := hs coord hf ![1, 1]
  have e0 := congrFun hv (0 : Fin 2)
  have e1 := congrFun hv (1 : Fin 2)
  simp [FieldOp.symbol, iteratedCommutator, commutator, twoSpeeds, h0, h2] at e0 e1
  linarith

/-- The derivative from degree `0` to degree `1`, and the identity from degree `2` to degree
`3`. -/
def mixedOrders : FieldOp (trivialBundle ![0, 1, 2, 3]) := fun u x =>
  ![0, dOne (fun y => u y (0 : Fin 4)) x, 0, u x (2 : Fin 4)]

/-- The two parts of it. -/
def mixedPart (s t : ℝ) : FieldOp (trivialBundle ![0, 1, 2, 3]) := fun u x =>
  ![0, s * dOne (fun y => u y (0 : Fin 4)) x, 0, t * u x (2 : Fin 4)]

theorem isDiffOpOfOrder_mixedPart_zero (t : ℝ) : IsDiffOpOfOrder (𝓡 1) 0 (mixedPart 0 t) where
  contMDiff_apply u hu := by
    have h := contDiff_pi.mp (contMDiff_iff_contDiff.mp hu)
    refine contMDiff_iff_contDiff.mpr (contDiff_pi.mpr fun a => ?_)
    fin_cases a <;> simp [mixedPart] <;>
      first | exact contDiff_const | exact contDiff_const.mul (h 2)
  map_add u v _ _ := by
    funext x a
    fin_cases a <;> simp [mixedPart, mul_add]
  map_smul c u _ := by
    funext x a
    fin_cases a <;> simp [mixedPart, mul_left_comm]
  iteratedCommutator_eq_zero fs hl _ u _ := by
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
    funext x a
    fin_cases a <;> simp [iteratedCommutator, commutator, mixedPart, mul_left_comm]

theorem isDiffOpOfOrder_mixedPart (s t : ℝ) : IsDiffOpOfOrder (𝓡 1) 1 (mixedPart s t) := by
  have h := (IsDiffOpOfOrder.linear_comp isDiffOpOfOrder_dOne_real
    (ContinuousLinearMap.pi fun a : Fin 4 => if a = 1 then s • ContinuousLinearMap.id ℝ ℝ else 0)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)).add
      (isDiffOpOfOrder_mixedPart_zero t)
  refine (congrArg (IsDiffOpOfOrder (𝓡 1) 1) ?_).mp h
  funext u x a
  fin_cases a <;> simp [mixedPart]

theorem mixedOrders_eq : mixedOrders = mixedPart 1 1 := by
  funext u x a
  fin_cases a <;> simp [mixedOrders, mixedPart]

theorem onDegree_mixedOrders (p : ℤ) : FieldOp.onDegree mixedOrders p =
    mixedPart (if p = 0 then 1 else 0) (if p = 2 then 1 else 0) := by
  funext u x a
  by_cases h0 : p = 0
  · subst h0
    fin_cases a <;> simp [FieldOp.onDegree, mixedOrders, mixedPart]
  · by_cases h2 : p = 2
    · subst h2
      fin_cases a <;> simp [FieldOp.onDegree, mixedOrders, mixedPart, dOne]
    · fin_cases a <;> simp [FieldOp.onDegree, mixedOrders, mixedPart, dOne, h0, h2, Ne.symm h0,
        Ne.symm h2]

/-- The symbols, of order one in degree `0` and of order zero in the others. -/
theorem symbol_mixedOrders {f : Line → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℤ) (x : Line)
    (v : Fin 4 → ℝ) :
    (FieldOp.onDegree mixedOrders p).symbol (if p = 0 then 1 else 0) f x v =
      ![0, if p = 0 then dOne f x * v 0 else 0, 0, if p = 2 then v 2 else 0] := by
  rw [onDegree_mixedOrders]
  by_cases h0 : p = 0
  · subst h0
    have h1 : dOne (fun y => f y * v 0) x = dOne f x * v 0 := by
      have h := congrFun (dOne_smul_fun (V := ℝ) hf (contDiff_const (c := v 0))) x
      have hc : dOne (fun _ : Line => v 0) = 0 := by
        funext y
        simp [dOne]
      rw [hc, smul_zero, zero_add] at h
      exact h
    funext a
    fin_cases a <;> simp [FieldOp.symbol, iteratedCommutator, commutator, mixedPart, h1]
    simp [dOne]
  · funext a
    fin_cases a <;> simp [FieldOp.symbol, iteratedCommutator, mixedPart, h0]

/-- **The orders may differ from degree to degree**: the derivative from degree `0` to degree `1`
beside the identity from degree `2` to degree `3` is an elliptic complex. -/
theorem isEllipticComplex_mixedOrders : IsEllipticComplex mixedOrders where
  isFieldOperator := by
    refine ⟨⟨1, mixedOrders_eq ▸ isDiffOpOfOrder_mixedPart 1 1⟩, fun u _ => ?_, fun u _ => ?_,
      fun u hu a x h => ?_⟩
    · rw [projectField_trivialBundle]
    · rw [projectField_trivialBundle]
    · fin_cases a
      · simp [mixedOrders]
      · have h0 : (fun y => u y (0 : Fin 4)) = fun _ => 0 :=
          funext fun y => h y (0 : Fin 4) (by simp)
        simp [mixedOrders, h0, dOne]
      · simp [mixedOrders]
      · have h2 := h x (2 : Fin 4) (by simp)
        simpa [mixedOrders] using h2
  apply_apply u _ := by
    funext x a
    fin_cases a <;> simp [mixedOrders, dOne]
  exists_orders := by
    refine ⟨fun p => if p = 0 then 1 else 0, fun p => ?_, fun x f hf hx p v _ hv h0 => ?_⟩
    · rw [onDegree_mixedOrders]
      by_cases h0 : p = 0
      · simpa [h0] using isDiffOpOfOrder_mixedPart 1 _
      · simpa [h0] using isDiffOpOfOrder_mixedPart_zero _
    · have hd := dOne_ne_zero hx
      have hf' := contMDiff_iff_contDiff.mp hf
      have hv0 : (0 : ℤ) ≠ p → v 0 = 0 := hv (0 : Fin 4)
      have hv1 : (1 : ℤ) ≠ p → v 1 = 0 := hv (1 : Fin 4)
      have hv2 : (2 : ℤ) ≠ p → v 2 = 0 := hv (2 : Fin 4)
      have hv3 : (3 : ℤ) ≠ p → v 3 = 0 := hv (3 : Fin 4)
      rw [symbol_mixedOrders hf'] at h0
      have e1 := congrFun h0 (1 : Fin 4)
      have e3 := congrFun h0 (3 : Fin 4)
      refine ⟨![v 1 / dOne f x, 0, v 3, 0], ?_⟩
      rw [symbol_mixedOrders hf']
      funext a
      fin_cases a
      · by_cases hp : p = 0
        · have h : v 0 = 0 := by simpa [hp, hd] using e1
          simp [h]
        · simp [hv0 (Ne.symm hp)]
      · by_cases hp : p = 1
        · simp [hp, mul_div_cancel₀ _ hd]
        · simp [hv1 (Ne.symm hp), sub_eq_zero, hp]
      · by_cases hp : p = 2
        · have h : v 2 = 0 := by simpa [hp] using e3
          simp [h]
        · simp [hv2 (Ne.symm hp)]
      · by_cases hp : p = 3
        · simp [hp]
        · simp [hv3 (Ne.symm hp), sub_eq_iff_eq_add, hp]

/-- Functions and one-forms on the line as a bundle of rank two in a trivial one of rank three. -/
def paddedForms : FieldBundle 1 Line where
  size := 3
  degree := ![0, 1, 0]
  proj _ := Matrix.diagonal ![1, 1, 0]
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    fin_cases a <;> simp
  proj_transpose _ := Matrix.diagonal_transpose _
  proj_eq_zero _ a b h := Matrix.diagonal_apply_ne _ fun hab => h (by rw [hab])

/-- The de Rham differential on them; it sees nothing of the third component. -/
def paddedDeRham : FieldOp paddedForms := fun u x =>
  ![0, dOne (fun y => ![u y (0 : Fin 3), u y (1 : Fin 3)]) x (0 : Fin 2), 0]

/-- The plane of the first two coordinates in space. -/
def padding : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

/-- Exactness is asked on the fibres alone: the de Rham complex stays elliptic in a larger trivial
bundle, where the symbols vanish on the complement of the fibres. -/
theorem isEllipticComplex_padded : IsEllipticComplex paddedDeRham := by
  have h1 : (Matrix.diagonal ![1, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) * padding = padding := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [padding]
  have h2 : paddingᵀ * padding = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [padding, Matrix.mul_apply, Fin.sum_univ_three]
  have h3 : padding * paddingᵀ = Matrix.diagonal ![1, 1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [padding, Matrix.mul_apply, Fin.sum_univ_two]
  have h : FurtherTheory.BV.IsBundleIso (E := formsBundle) (E' := paddedForms)
      (fun _ => padding) (fun _ => paddingᵀ) := by
    refine ⟨fun _ _ => contMDiff_const, fun _ _ => contMDiff_const, fun _ => h1,
      fun _ => Matrix.one_mul _, fun _ => h2, fun _ => h3, fun _ a b hab => ?_,
      fun _ a b hab => ?_⟩ <;> fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd rfl hab
  refine (congrArg IsEllipticComplex ?_).mp (h.isEllipticComplex isEllipticComplex_deRham)
  have hA : ∀ t : Fin 2 → ℝ, padding *ᵥ t = ![t 0, t 1, 0] := fun t => by
    ext a
    fin_cases a <;> simp [padding, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hB : ∀ t : Fin 3 → ℝ, paddingᵀ *ᵥ t = ![t 0, t 1] := fun t => by
    ext a
    fin_cases a <;> simp [padding, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  funext u x
  refine (hA (deRham (fun y => paddingᵀ *ᵥ u y) x)).trans ?_
  rw [funext fun y => hB (u y)]
  rfl

/-- Minus the second derivative of the component along the fibre of the turning bundle. -/
def turningLaplace : FieldOp turningBundle := fun u x =>
  -dOne (dOne fun y => Real.cos (y 0) * u y (0 : Fin 2) + Real.sin (y 0) * u y (1 : Fin 2)) x •
    ![Real.cos (x 0), Real.sin (x 0)]

/-- The unit vector along the fibre of the turning bundle is an isomorphism with the trivial
bundle. -/
theorem isBundleIso_turning : FurtherTheory.BV.IsBundleIso (E := trivialBundle ![0])
    (E' := turningBundle) (fun x => !![Real.cos (x 0); Real.sin (x 0)])
    (fun x => !![Real.cos (x 0), Real.sin (x 0)]) := by
  have hcos := contMDiff_iff_contDiff.mpr (Real.contDiff_cos.comp contDiff_coord)
  have hsin := contMDiff_iff_contDiff.mpr (Real.contDiff_sin.comp contDiff_coord)
  have h1 : ∀ c s : ℝ, s ^ 2 + c ^ 2 = 1 →
      (!![c * c, c * s; s * c, s * s] : Matrix (Fin 2) (Fin 2) ℝ) * !![c; s] = !![c; s] := by
    intro c s h
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination c * h
    · linear_combination s * h
  have h2 : ∀ c s : ℝ, s ^ 2 + c ^ 2 = 1 →
      (!![c, s] : Matrix (Fin 1) (Fin 2) ℝ) * !![c; s] = 1 := by
    intro c s h
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination h
  have h3 : ∀ c s : ℝ, (!![c; s] : Matrix (Fin 2) (Fin 1) ℝ) * !![c, s] =
      !![c * c, c * s; s * c, s * s] := by
    intro c s
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
  refine ⟨fun a b => ?_, fun a b => ?_, fun x => h1 _ _ (Real.sin_sq_add_cos_sq _),
    fun x => Matrix.one_mul _, fun x => h2 _ _ (Real.sin_sq_add_cos_sq _), fun x => h3 _ _,
    fun x a b hab => absurd (by fin_cases b; rfl) hab,
    fun x a b hab => absurd (by fin_cases a; rfl) hab⟩
  · fin_cases a <;> fin_cases b <;> simp <;> first | exact hcos | exact hsin
  · fin_cases a; fin_cases b <;> simp <;> first | exact hcos | exact hsin

/-- It is a generalised Laplacian on the turning bundle, though it is zero on the maps that are
orthogonal to the fibres. -/
theorem isGeneralisedLaplacian_turning : IsGeneralisedLaplacian turningLaplace := by
  have hcos : ContDiff ℝ ∞ fun x : Line => Real.cos (x 0) := Real.contDiff_cos.comp contDiff_coord
  have hsin : ContDiff ℝ ∞ fun x : Line => Real.sin (x 0) := Real.contDiff_sin.comp contDiff_coord
  have hd : ∀ {w : Line → Fin 1 → ℝ}, ContDiff ℝ ∞ w →
      (fun y => dOne w y 0) = dOne fun y => w y 0 := fun {w} hw => funext fun y => by
    have := ((hw.differentiable (by simp)) y)
    simp [dOne, fderiv_apply this]
  refine FurtherTheory.BVExamples.isGeneralisedLaplacian_congr
    (isBundleIso_turning.isGeneralisedLaplacian isGeneralisedLaplacian_laplace)
    (fun u hu => ?_) fun u _ => ?_
  · have hu' := contDiff_pi.mp (contMDiff_iff_contDiff.mp hu)
    let w : Line → Fin 1 → ℝ := fun y => !![Real.cos (y 0), Real.sin (y 0)] *ᵥ u y
    have hw0 : (fun y => w y 0) = fun y : Line =>
        Real.cos (y 0) * u y (0 : Fin 2) + Real.sin (y 0) * u y (1 : Fin 2) := by
      funext y
      change ∑ b : Fin 2, ![Real.cos (y 0), Real.sin (y 0)] b * u y b = _
      rw [Fin.sum_univ_two]
      rfl
    have hw : ContDiff ℝ ∞ w := contDiff_pi.mpr fun a => by
      fin_cases a
      exact hw0 ▸ (hcos.mul (hu' (0 : Fin 2))).add (hsin.mul (hu' (1 : Fin 2)))
    have hA : ∀ (c s : ℝ) (t : Fin 1 → ℝ), !![c; s] *ᵥ t = t 0 • ![c, s] := fun c s t => by
      ext a
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, mul_comm]
    funext x
    refine (hA _ _ (laplace w x)).trans ?_
    rw [turningLaplace, ← hw0, ← hd hw, ← hd (contDiff_dOne hw)]
    rfl
  · have e : ∀ y : Line, Real.cos (y 0) * turningBundle.projectField u y (0 : Fin 2) +
        Real.sin (y 0) * turningBundle.projectField u y (1 : Fin 2) =
          Real.cos (y 0) * u y (0 : Fin 2) + Real.sin (y 0) * u y (1 : Fin 2) := fun y => by
      have h := Real.sin_sq_add_cos_sq (y 0)
      change Real.cos (y 0) * ∑ b : Fin 2, turningBundle.proj y (0 : Fin 2) b * u y b +
        Real.sin (y 0) * ∑ b : Fin 2, turningBundle.proj y (1 : Fin 2) b * u y b = _
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [turningBundle, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (Real.cos (y 0) * u y (0 : Fin 2) + Real.sin (y 0) * u y (1 : Fin 2)) * h
    funext x
    rw [turningLaplace, turningLaplace, funext e]

/-- The order follows from the symbol: an operator of degree zero on the fields, of any finite
order, whose double commutators with functions on constant vectors are those of a generalised
Laplacian is one. -/
theorem isGeneralisedLaplacian_of_symbol {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {D : FieldOp E}
    (hD : IsFieldOperator 0 D)
    (hs : ∀ x : M, ∃ g : QuadraticForm ℝ (TangentSpace (𝓡 n) x →L[ℝ] ℝ), g.PosDef ∧
      ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ v : Fin E.size → ℝ,
        D.symbol 2 f x v = (-2 * g (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x)) • E.proj x *ᵥ v) :
    IsGeneralisedLaplacian D := by
  obtain ⟨r, hr⟩ := hD.isDiffOp
  refine ⟨hD, ⟨hr.contMDiff_apply, hr.map_add, hr.map_smul, fun fs hl hfs u hu => ?_⟩, hs⟩
  obtain ⟨f₁, f₂, f₃, rfl⟩ := List.length_eq_three.mp hl
  have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₁ := hfs f₁ (by simp)
  have h2 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₂ := hfs f₂ (by simp)
  have h3 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₃ := hfs f₃ (by simp)
  funext x
  obtain ⟨g, -, hg⟩ := hs x
  obtain ⟨B, hB⟩ : ∃ B : (M → ℝ) → (M → ℝ) → ℝ, ∀ f h, B f h = QuadraticMap.polar g
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) h x) := ⟨_, fun _ _ => rfl⟩
  -- the value of `D` on a product of functions times a constant vector
  have key : ∀ (v : Fin E.size → ℝ) (f h : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h → D (f • h • fun _ => v) x =
        f x • D (h • fun _ => v) x + h x • D (f • fun _ => v) x - (f x * h x) • D (fun _ => v) x -
          B f h • E.proj x *ᵥ v := by
    intro v f h hf hh
    have exp : ∀ q : M → ℝ, D.symbol 2 q x v = D (q • q • fun _ => v) x -
        q x • D (q • fun _ => v) x - q x • (D (q • fun _ => v) x - q x • D (fun _ => v) x) :=
      fun _ => rfl
    have hc : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun _ : M => v := contMDiff_const
    have e1 : D ((f + h) • fun _ => v) = D (f • fun _ => v) + D (h • fun _ => v) := by
      rw [add_smul, hr.map_add _ _ (hf.smul hc) (hh.smul hc)]
    have e2 : D ((f + h) • (f + h) • fun _ => v) = D (f • f • fun _ => v) +
        D (f • h • fun _ => v) + (D (f • h • fun _ => v) + D (h • h • fun _ => v)) := by
      rw [add_smul f h fun _ => v, smul_add, add_smul, add_smul, smul_comm h f,
        hr.map_add _ _ ((hf.smul (hf.smul hc)).add (hf.smul (hh.smul hc)))
          ((hf.smul (hh.smul hc)).add (hh.smul (hh.smul hc))),
        hr.map_add _ _ (hf.smul (hf.smul hc)) (hf.smul (hh.smul hc)),
        hr.map_add _ _ (hf.smul (hh.smul hc)) (hh.smul (hh.smul hc))]
    have ef := hg f hf v
    have eh := hg h hh v
    have efh := hg (f + h) (hf.add hh) v
    have hm : g (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f + h) x) =
        B f h + g (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x) + g (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) h x) := by
      have hp : ∀ d d' : TangentSpace (𝓡 n) x →L[ℝ] ℝ,
          g (d + d') = QuadraticMap.polar g d d' + g d + g d' := fun d d' => by
        simp only [QuadraticMap.polar]
        ring
      rw [hB]
      exact (congrArg g (mfderiv_add (hf.mdifferentiableAt (by simp))
        (hh.mdifferentiableAt (by simp)))).trans (hp _ _)
    rw [hm, exp, e1, e2] at efh
    rw [exp] at ef eh
    funext a
    have af := congrFun ef a
    have ah := congrFun eh a
    have afh := congrFun efh a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      at af ah afh ⊢
    linear_combination (afh - af - ah) / 2
  -- the derivative of a product
  have hmul : ∀ d f h : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h →
      B d (f * h) = f x * B d h + h x * B d f := by
    intro d f h hf hh
    rw [hB, hB, hB, ((hf.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.mul
      (hh.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt).mfderiv]
    exact (QuadraticMap.polar_add_right _ _ _ _).trans
      (congrArg₂ _ (QuadraticMap.polar_smul_right _ _ _ _) (QuadraticMap.polar_smul_right _ _ _ _))
  have hT := (((hr.mono (by omega : r ≤ r + 1 + 1 + 1)).commutator_right h3).commutator_right
    h2).commutator_right h1
  have hk : ∀ (k : M → ℝ) (v : Fin E.size → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k →
      commutator f₁ (commutator f₂ (commutator f₃ D)) (k • fun _ => v) x = 0 := by
    intro k v hk
    have h1k := h1.mul hk
    have h2k := h2.mul hk
    have e1 := key v f₁ k h1 hk
    have e2 := key v f₂ k h2 hk
    have e3 := key v f₃ k h3 hk
    have e21 := key v f₂ (f₁ * k) h2 h1k
    have e31 := key v f₃ (f₁ * k) h3 h1k
    have e32 := key v f₃ (f₂ * k) h3 h2k
    have e321 := key v f₃ (f₂ * (f₁ * k)) h3 (h2.mul h1k)
    rw [hmul _ f₁ k h1 hk] at e21 e31
    rw [hmul _ f₂ k h2 hk] at e32
    rw [hmul _ f₂ (f₁ * k) h2 h1k, hmul _ f₁ k h1 hk] at e321
    simp only [mul_smul] at e1 e2 e3 e21 e31 e32 e321
    simp only [commutator, Pi.sub_apply, Pi.smul_apply']
    rw [e321, e31, e32, e21, e1, e2, e3]
    funext a
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have e : u = ∑ a, (fun y => u y a) • fun _ : M => (Pi.single a (1 : ℝ) : Fin E.size → ℝ) := by
    funext y b
    simp [Finset.sum_apply, Pi.single_apply]
  have hc : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => u y a := contMDiff_pi_space.1 hu
  change commutator f₁ (commutator f₂ (commutator f₃ D)) u x = 0
  rw [e, hT.map_sum _ fun a _ => (hc a).smul contMDiff_const, Finset.sum_apply]
  exact Finset.sum_eq_zero fun a _ => hk _ _ (hc a)

end

end BVTheory.FieldsTests
