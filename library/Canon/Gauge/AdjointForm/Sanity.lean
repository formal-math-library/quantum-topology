import Canon.Gauge.AdjointForm
import Canon.Lemmas.SharedLemmasB.InvariantForms
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Laplacian
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Closed
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.LocalKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Uniqueness
import Canon.Lemmas.Gauge.HalfTwistTorus.Forms
import Canon.Lemmas.Gauge.ProductFlatConnection
import Canon.Lemmas.Gauge.ProductUnitsFlat
import Canon.Lemmas.Gauge.SquaringCover.Forms
import Canon.Lemmas.Gauge.SquaringCover.PointRemoved
import Canon.Lemmas.Gauge.TrivialUnitsBundle
import Canon.Lemmas.Jacobi.IntegralOverConfigurations
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FlatQuotient
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.QuaternionConstants
import Canon.Lemmas.StatementNotions.AxelrodSinger.PolarDirections
import Canon.Manifold.HodgeStar.Sanity
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for forms with values in an adjoint bundle

Most examples live on the trivial bundle of a group of units over `ℝ³`, with the product
connection.  For the connection `i dx₀` of the units of the quaternions the constant `j` has the
Laplacian `4 j`, and the acyclic connections with a Lie algebra that is not zero come from double
covers of complements of axes and, with compact base and group, from the double cover of the
torus by itself, where the Laplacian is invertible and a propagator exists that is not zero.  One
also exists with the unit quaternions as structure group, over a quotient of the three-sphere.  On
the flat torus `sin (2π x₀) dx₀` is an eigenform of the Laplacian that no constant kernel inverts;
a propagator makes `d* Δ⁻¹` a well-defined operator, and where `Δ` has an inverse the propagators
are its kernels.
-/

noncomputable section

namespace Gauge.AdjointFormSanity

open MulOpposite Set PrincipalBundle LieGroup
open scoped Manifold ContDiff Quaternion Topology

/-- Euclidean three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The trivial bundle of the units of `R` over `ℝ³`. -/
abbrev unitsBundle (R : Type) [NormedRing R] [CompleteSpace R] : PrincipalBundle.{0} Rˣ R3 :=
  PrincipalBundle.trivial R3 Rˣ

/-- The product connection, a flat connection of the trivial bundle. -/
abbrev productForm (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    (unitsBundle R).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, R3).prod 𝓘(ℝ, R))
      (isSmooth_productBundle (B := R3) (R := R)) :=
  ⟨unitsForm (0 : R3 → R3 →L[ℝ] R), productConnection_mem_flatConnections⟩

/-! ### Invariant forms -/

/-- The real part of `x star y` on the quaternions. -/
def quaternionInner : LinearMap.BilinForm ℝ ℍ := innerₗ ℍ

theorem adjoint_real_apply (g : ℝˣ) (z : ℝ) : @id ℝ (adjoint 𝓘(ℝ, ℝ) ℝˣ g z) = z :=
  (adjoint_units_apply g z).trans (by rw [mul_comm (g : ℝ) z, mul_assoc, Units.mul_inv, mul_one])

theorem isAdInvariant_units_real (B : LinearMap.BilinForm ℝ ℝ) :
    IsInvariantUnderAdjointAction 𝓘(ℝ, ℝ) ℝˣ B := fun g x y => by
  show B (@id ℝ (adjoint 𝓘(ℝ, ℝ) ℝˣ g x)) (@id ℝ (adjoint 𝓘(ℝ, ℝ) ℝˣ g y)) = _
  exact congrArg₂ (fun a b => B a b) (adjoint_real_apply g x) (adjoint_real_apply g y)

theorem norm_conj_quaternion (g : ℍˣ) (x : ℍ) :
    ‖(g : ℍ) * x * ((g⁻¹ : ℍˣ) : ℍ)‖ = ‖x‖ := by
  rw [norm_mul, norm_mul, mul_comm ‖(g : ℍ)‖, mul_assoc, ← norm_mul, Units.mul_inv, norm_one,
    mul_one]

theorem inner_conj_quaternion (g : ℍˣ) (a b : ℍ) :
    inner ℝ ((g : ℍ) * a * ((g⁻¹ : ℍˣ) : ℍ)) ((g : ℍ) * b * ((g⁻¹ : ℍˣ) : ℍ)) = inner ℝ a b := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← add_mul, ← mul_add, norm_conj_quaternion, norm_conj_quaternion, norm_conj_quaternion]

theorem isAdInvariant_quaternionInner : IsInvariantUnderAdjointAction 𝓘(ℝ, ℍ) ℍˣ quaternionInner := fun g x y =>
  (congrArg₂ (fun a b : ℍ => inner ℝ a b) (adjoint_units_apply g x)
    (adjoint_units_apply g y)).trans (inner_conj_quaternion g x y)

/-- **The symmetric invariant forms are the invariant quadratic forms** of the group, given by
their bilinear forms. -/
theorem exists_invariantQuadraticForm_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) :
    (∃ P : InvariantQuadraticForm I G, ∀ x y, P.tr x y = B x y) ↔
      (∀ x y, B x y = B y x) ∧ IsInvariantUnderAdjointAction I G B :=
  SharedLemmasB.InvariantForms.exists_tr_eq_iff B

/-- The quaternion `i`. -/
def quatI : ℍ := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def quatJ : ℍ := ⟨0, 0, 1, 0⟩

theorem quatI_parts : quatI.re = 0 ∧ quatI.imI = 1 ∧ quatI.imJ = 0 ∧ quatI.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem quatJ_parts : quatJ.re = 0 ∧ quatJ.imI = 0 ∧ quatJ.imJ = 1 ∧ quatJ.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The quaternion `i + j`, a unit. -/
def ijUnit : ℍˣ :=
  Units.mk0 (quatI + quatJ) fun h => by
    have := congrArg (fun q : ℍ => q.imI) h
    simp [quatI_parts, quatJ_parts] at this

theorem ijUnit_mul_quatI : (ijUnit : ℍ) * quatI = quatJ * (ijUnit : ℍ) := by
  show (quatI + quatJ) * quatI = quatJ * (quatI + quatJ)
  ext <;> simp [quatI_parts, quatJ_parts]

/-- The form that only sees the coefficient of `i`. -/
def iForm : LinearMap.BilinForm ℝ ℍ :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (QuaternionAlgebra.imIₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ))
    (QuaternionAlgebra.imIₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ))

theorem iForm_apply (a b : ℍ) : iForm a b = a.imI * b.imI := rfl

theorem not_isAdInvariant_iForm : ¬ IsInvariantUnderAdjointAction 𝓘(ℝ, ℍ) ℍˣ iForm := by
  intro h
  have hl : (ijUnit : ℍ) * quatI * ((ijUnit⁻¹ : ℍˣ) : ℍ) = quatJ := by
    rw [ijUnit_mul_quatI, mul_assoc, Units.mul_inv, mul_one]
  have h' : iForm quatJ quatJ = iForm quatI quatI :=
    (congrArg₂ (fun a b : ℍ => iForm a b) ((adjoint_units_apply ijUnit quatI).trans hl)
      ((adjoint_units_apply ijUnit quatI).trans hl)).symm.trans (h ijUnit quatI quatI)
  rw [iForm_apply, iForm_apply] at h'
  simp [quatI_parts, quatJ_parts] at h'

/-- Invariance under the group of units gives the infinitesimal law of an invariant form. -/
theorem bracket_law_of_isInvariant {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] [CompleteSpace R] {B : LinearMap.BilinForm ℝ R}
    (hB : IsInvariantUnderAdjointAction 𝓘(ℝ, R) Rˣ B)
    (z x y : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    B (@id R (⁅z, x⁆ : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) (@id R y) +
      B (@id R x) (@id R (⁅z, y⁆ : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) = 0 := by
  let B' : R →L[ℝ] R →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)
  let a : R := @id R z
  let u : R := @id R x
  let w : R := @id R y
  let g : ℝ → R := fun t => 1 + t • a
  have hg : HasDerivAt g a 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add 1).congr_deriv (one_smul ℝ a)
  have hgi : HasDerivAt (fun t => Ring.inverse (g t)) (-a) 0 := by
    have h1 : g 0 = ((1 : Rˣ) : R) := by simp [g]
    have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ)
    rw [← h1] at h2
    exact (h2.comp_hasDerivAt (0 : ℝ) hg).congr_deriv (by simp)
  have hc : ∀ v : R, HasDerivAt (fun t => g t * v * Ring.inverse (g t)) (a * v - v * a) 0 :=
    fun v => ((hg.mul_const v).mul hgi).congr_deriv (by simp [g, sub_eq_add_neg])
  have hd := B'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc u) |>.clm_apply (hc w)
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (g t) :=
    hg.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by simp [g]))
  have he : (fun t => B' (g t * u * Ring.inverse (g t)) (g t * w * Ring.inverse (g t))) =ᶠ[𝓝 0]
      fun _ => B' u w := by
    filter_upwards [hu] with t ht
    obtain ⟨c, hc'⟩ := ht
    rw [← hc', Ring.inverse_unit]
    refine Eq.trans ?_ (hB c x y)
    exact (congrArg₂ (fun p q : R => B p q) (adjoint_units_apply c x) (adjoint_units_apply c y)).symm
  have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (B' u w)).congr_of_eventuallyEq he)
  simp [g] at h0
  refine Eq.trans ?_ h0
  exact congrArg₂ (fun p q : R => B p w + B u q) (Units.lie_eq_mul_sub_mul z x)
    (Units.lie_eq_mul_sub_mul z y) |>.trans (by simp [B', sub_eq_add_neg]; abel)

/-! ### Adjoint forms -/

/-- The family over the points of the trivial bundle of a form on the base. -/
def baseForm {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {k : ℕ}
    (α : R3 → R3 [⋀^Fin k]→L[ℝ] R) (p : (unitsBundle R).E) : R3 [⋀^Fin k]→L[ℝ] R :=
  α (p : R3 × Rˣ).1

theorem sectionForm_baseForm {k : ℕ} (α : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ) {U : Set R3}
    {s : R3 → (unitsBundle ℝ).E} (hs : IsParallelSection (productForm ℝ) U s) {x : R3}
    (hx : x ∈ U) : sectionForm (M := R3) (baseForm α) s x = α x := by
  show α ((s x : R3 × ℝˣ)).1 = α x
  rw [show ((s x : R3 × ℝˣ)).1 = x from (hs.2.2 x hx).1]

theorem formInChartB_R3 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (η : (x : R3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] V) (x₀ z : R3) :
    Manifold.formInChartB (𝓡 3) x₀ η z = η z := by
  rw [Manifold.formInChart_modelSpace]
  rfl

theorem isAdjointForm_baseForm {k : ℕ} {α : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContDiff ℝ ∞ α) : IsAdjointForm (productForm ℝ) (baseForm α) := by
  refine ⟨fun a p v => (adjoint_real_apply a⁻¹ _).symm, fun U s hs x₀ => ?_⟩
  refine hα.contDiffOn.congr fun z hz => ?_
  rw [formInChartB_R3]
  exact sectionForm_baseForm α hs (by simpa [chartAt_self_eq] using hz.2)

theorem not_isAdjointForm_scaled :
    ¬ IsAdjointForm (M := R3) (productForm ℝ) (k := 0) fun p =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) (((p : R3 × ℝˣ).2 : ℝˣ) : ℝ) := by
  intro h
  have h2 := h.1 (Units.mk0 2 two_ne_zero) ((0, 1) : R3 × ℝˣ) ![]
  have h3 : ((1 : ℝˣ) * Units.mk0 (2 : ℝ) two_ne_zero : ℝˣ) = ((1 : ℝˣ) : ℝ) :=
    h2.trans (adjoint_real_apply _ _)
  simp at h3

theorem isParallelSection_const {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (a : Rˣ) :
    IsParallelSection (M := R3) (productForm R) univ (fun x : R3 => ((x, a) : R3 × Rˣ)) := by
  refine ⟨isOpen_univ, (contMDiff_id.prodMk contMDiff_const).contMDiffOn,
    fun x _ => ⟨rfl, fun v => ?_⟩⟩
  have h := ((hasMFDerivAt_id (I := 𝓘(ℝ, R3)) x).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, R3)) (I' := 𝓘(ℝ, R)) a x)).mfderiv
  have e : (mfderiv (𝓡 3) (𝓘(ℝ, R3).prod 𝓘(ℝ, R)) (fun x : R3 => ((x, a) : R3 × Rˣ)) x v :
      R3 × R) = (@id R3 v, 0) := by
    erw [h]
    rfl
  exact (congrArg (unitsFormAt (0 : R3 → R3 →L[ℝ] R) (x, a)) e).trans (by
    rw [unitsFormAt_apply]; simp; rfl)

/-- The indicator of the origin, as a form of degree zero. -/
def originIndicator (x : R3) : R3 [⋀^Fin 0]→L[ℝ] ℝ :=
  open scoped Classical in
  ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) (if x = 0 then (1 : ℝ) else 0)

theorem not_continuous_origin :
    ¬ Continuous fun x : R3 => originIndicator x ![] := by
  intro h
  have hv : ∀ x : R3, originIndicator x ![] = if x = 0 then (1 : ℝ) else 0 := fun x => by
    simp [originIndicator]
  have ho : IsOpen ({0} : Set R3) := by
    convert (isOpen_Ioi (a := (1 / 2 : ℝ))).preimage h using 1
    ext x
    simp only [mem_singleton_iff, mem_preimage, mem_Ioi, hv]
    by_cases hx : x = 0 <;> simp [hx]
    norm_num
  exact not_isOpen_singleton (0 : R3) ho

theorem not_isAdjointForm_discontinuous :
    ¬ IsAdjointForm (M := R3) (productForm ℝ) (baseForm originIndicator) := by
  intro h
  have h2 := (h.2 univ _ (isParallelSection_const (1 : ℝˣ)) (0 : R3)).continuousOn
  refine not_continuous_origin ((ContinuousEvalConst.continuous_eval_const ![]).comp
    (continuousOn_univ.1 (h2.congr_mono ?_ ?_)))
  · intro z _
    rw [formInChartB_R3]
    rfl
  · intro z _
    simp [chartAt_self_eq]

theorem not_contDiff_abs_cube : ¬ ContDiff ℝ ∞ fun t : ℝ => |t| ^ 3 := by
  intro h
  have hc : Continuous (iteratedDeriv 3 fun t : ℝ => |t| ^ 3) :=
    (contDiff_infty.1 h 3).continuous_iteratedDeriv 3 le_rfl
  have hp : ∀ t : ℝ, iteratedDeriv 3 (fun t : ℝ => t ^ 3) t = 6 := fun t => by simp
  have h1 : Ioi (0 : ℝ) ⊆ {t | iteratedDeriv 3 (fun t : ℝ => |t| ^ 3) t = 6} := fun t ht => by
    have e : (fun t : ℝ => |t| ^ 3) =ᶠ[𝓝 t] fun t => t ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    exact (e.iteratedDeriv_eq 3).trans (hp t)
  have h2 : Iio (0 : ℝ) ⊆ {t | iteratedDeriv 3 (fun t : ℝ => |t| ^ 3) t = -6} := fun t ht => by
    have e : (fun t : ℝ => |t| ^ 3) =ᶠ[𝓝 t] -fun t => t ^ 3 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
      simp [pow_succ]
    refine (e.iteratedDeriv_eq 3).trans ?_
    rw [iteratedDeriv_neg, hp]
  have h3 := closure_minimal h1 (isClosed_eq hc continuous_const) (show 0 ∈ _ by simp)
  have h4 := closure_minimal h2 (isClosed_eq hc continuous_const) (show 0 ∈ _ by simp)
  exact absurd (h3.symm.trans h4) (by norm_num)

/-- The function `|x₀|³` on `ℝ³` is twice continuously differentiable, but it is no form of degree
zero, as it is not smooth. -/
theorem not_isAdjointForm_abs_cube :
    ¬ IsAdjointForm (M := R3) (productForm ℝ) (baseForm fun x : R3 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) (|x 0| ^ 3)) := by
  intro h
  have h2 := h.2 univ _ (isParallelSection_const (1 : ℝˣ)) (0 : R3)
  have h3 : ContDiff ℝ ∞ fun x : R3 => |x 0| ^ 3 := by
    refine contDiffOn_univ.1 ?_
    have h4 := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ R3 ℝ (Fin 0)).symm
      |>.toContinuousLinearEquiv.contDiff (n := ∞)).comp_contDiffOn h2
    refine (h4.mono fun z _ => by simp [chartAt_self_eq]).congr fun z _ => ?_
    rw [Function.comp_apply, formInChartB_R3]
    rfl
  have h5 : ContDiff ℝ ∞ fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
    contDiff_id.smul contDiff_const
  exact not_contDiff_abs_cube (by simpa [Function.comp_def] using h3.comp h5)

/-- The quaternion `k`. -/
def quatK : ℍ := ⟨0, 0, 0, 1⟩

theorem quatK_parts : quatK.re = 0 ∧ quatK.imI = 0 ∧ quatK.imJ = 0 ∧ quatK.imK = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The quaternion `1 + k`, a unit. -/
def oneKUnit : ℍˣ :=
  Units.mk0 (1 + quatK) fun h => by
    have := congrArg (fun q : ℍ => q.re) h
    simp [quatK_parts] at this

theorem oneKUnit_conj :
    (oneKUnit : ℍ) * quatI * ((oneKUnit⁻¹ : ℍˣ) : ℍ) = quatJ ∧
      ((oneKUnit⁻¹ : ℍˣ) : ℍ) * quatI * (oneKUnit : ℍ) = -quatJ := by
  constructor
  · rw [Units.mul_inv_eq_iff_eq_mul]
    show (1 + quatK) * quatI = quatJ * (1 + quatK)
    ext <;> simp [quatI_parts, quatJ_parts, quatK_parts]
  · rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul]
    show quatI * (1 + quatK) = (1 + quatK) * -quatJ
    ext <;> simp [quatI_parts, quatJ_parts, quatK_parts]

theorem contMDiff_conj :
    ContMDiff 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) ∞ fun c : ℍˣ => ((c⁻¹ : ℍˣ) : ℍ) * quatI * (c : ℍ) := by
  have hv : ContMDiff 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) ∞ (Units.val : ℍˣ → ℍ) := Units.contMDiff_val
  have hi : ContMDiff 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) ∞ (fun c : ℍˣ => c⁻¹) := contMDiff_id.inv
  have h1 : ContMDiff 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ × ℍ) ∞ (fun c : ℍˣ => (((c⁻¹ : ℍˣ) : ℍ), (c : ℍ))) :=
    (hv.comp hi).prodMk_space hv
  have h3 : ContDiff ℝ ∞ (fun y : ℍ × ℍ => y.1 * quatI * y.2) :=
    (contDiff_fst.mul contDiff_const).mul contDiff_snd
  have h4 := (contMDiff_iff_contDiff.2 h3).comp h1
  exact h4

theorem contMDiffOn_conj_section {U : Set R3} {c : R3 → ℍˣ}
    (hc : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ) ∞ c U) :
    ContDiffOn ℝ ∞ (fun x => ((((c x)⁻¹ : ℍˣ) : ℍ) * quatI * ((c x : ℍˣ) : ℍ))) U :=
  contMDiffOn_iff_contDiffOn.1 (contMDiff_conj.comp_contMDiffOn hc)

/-- The constant `i` of the adjoint bundle, in the trivialisation by the unit section. -/
def conjForm (p : (unitsBundle ℍ).E) : R3 [⋀^Fin 0]→L[ℝ] ℍ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0)
    ((((p : R3 × ℍˣ).2⁻¹ : ℍˣ) : ℍ) * quatI * (((p : R3 × ℍˣ).2 : ℍˣ) : ℍ))

/-- The same with the inverse on the wrong side. -/
def conjFormWrong (p : (unitsBundle ℍ).E) : R3 [⋀^Fin 0]→L[ℝ] ℍ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0)
    ((((p : R3 × ℍˣ).2 : ℍˣ) : ℍ) * quatI * (((p : R3 × ℍˣ).2⁻¹ : ℍˣ) : ℍ))

theorem isAdjointForm_conjForm : IsAdjointForm (productForm ℍ) conjForm := by
  refine ⟨fun a p v => ?_, fun U s hs x₀ => ?_⟩
  · obtain ⟨x, c⟩ := (p : R3 × ℍˣ)
    refine Eq.trans ?_ (adjoint_units_apply a⁻¹
      (((c⁻¹ : ℍˣ) : ℍ) * quatI * (c : ℍ))).symm
    show (((c * a)⁻¹ : ℍˣ) : ℍ) * quatI * ((c * a : ℍˣ) : ℍ) = _
    simp [mul_assoc]
  · have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ) ∞ (fun x : R3 => (s x : R3 × ℍˣ).2) U :=
      contMDiff_snd.comp_contMDiffOn hs.2.1
    have := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ R3 ℍ (Fin 0)).toContinuousLinearEquiv
      |>.contDiff (n := ∞)).comp_contDiffOn (contMDiffOn_conj_section h2)
    refine (this.mono ?_).congr fun z _ => ?_
    · intro z hz
      simpa [chartAt_self_eq] using hz.2
    · rw [formInChartB_R3]
      rfl

theorem not_isAdjointForm_conjFormWrong : ¬ IsAdjointForm (productForm ℍ) conjFormWrong := by
  intro h
  have h' := (h.1 oneKUnit ((0, 1) : R3 × ℍˣ) ![]).trans (adjoint_units_apply oneKUnit⁻¹ _)
  have e : ((1 * oneKUnit : ℍˣ) : ℍ) * quatI * (((1 * oneKUnit)⁻¹ : ℍˣ) : ℍ) =
      ((oneKUnit⁻¹ : ℍˣ) : ℍ) * (((1 : ℍˣ) : ℍ) * quatI * ((1⁻¹ : ℍˣ) : ℍ)) *
        (((oneKUnit⁻¹)⁻¹ : ℍˣ) : ℍ) := h'
  simp only [one_mul, inv_one, Units.val_one, mul_one, inv_inv, oneKUnit_conj.1,
    oneKUnit_conj.2] at e
  have := congrArg (fun q : ℍ => q.imJ) e
  simp [quatJ_parts] at this
  norm_num at this

/-! ### Derivative and acyclicity -/

theorem extDeriv_sectionForm_baseForm {k : ℕ} (α : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ) {U : Set R3}
    {s : R3 → (unitsBundle ℝ).E} (hs : IsParallelSection (productForm ℝ) U s) {x : R3}
    (hx : x ∈ U) :
    Manifold.extDeriv (𝓡 3) (sectionForm (M := R3) (baseForm α) s) x = extDeriv α x := by
  refine (congrFun (Manifold.extDeriv_self (fun y : R3 => sectionForm (M := R3) (baseForm α) s y))
    x).trans (Filter.EventuallyEq.extDeriv_eq ?_)
  filter_upwards [hs.1.mem_nhds hx] with y hy
  exact sectionForm_baseForm α hs hy

theorem isTwistedDeriv_baseForm {k : ℕ} (α : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ) :
    IsTwistedDeriv (productForm ℝ) (baseForm α) (baseForm (extDeriv α)) := by
  intro U s hs x hx
  rw [extDeriv_sectionForm_baseForm α hs hx]
  exact sectionForm_baseForm (extDeriv α) hs hx

theorem eq_baseForm_of_isTwistedDeriv {k : ℕ} (α : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ)
    {ζ : (unitsBundle ℝ).E → R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (h : IsTwistedDeriv (productForm ℝ) (baseForm α) ζ) : ζ = baseForm (extDeriv α) := by
  funext p
  exact (h univ _ (isParallelSection_const (p : R3 × ℝˣ).2) (p : R3 × ℝˣ).1 trivial).trans
    (extDeriv_sectionForm_baseForm α (isParallelSection_const _) trivial)

theorem not_isAcyclic_product : ¬ IsAcyclic (M := R3) (productForm ℝ) := by
  intro h
  let one : R3 → R3 [⋀^Fin 0]→L[ℝ] ℝ := fun _ =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) 1
  have hd : IsTwistedDeriv (productForm ℝ) (baseForm one) 0 := by
    intro U s hs x hx
    rw [extDeriv_sectionForm_baseForm one hs hx]
    show 0 = _
    rw [extDeriv_constOfIsEmpty (fun _ : R3 => (1 : ℝ)) x]
    ext v
    simp
  have h0 := congrArg (fun η : (unitsBundle ℝ).E → R3 [⋀^Fin 0]→L[ℝ] ℝ =>
    η ((0, 1) : R3 × ℝˣ) ![]) (h.1 _ (isAdjointForm_baseForm contDiff_const) hd)
  simp [baseForm] at h0
  exact one_ne_zero h0

theorem isAcyclic_of_zero_lieAlgebra :
    IsAcyclic (M := R3) (productForm (Fin 0 → ℝ)) := by
  refine ⟨fun η _ _ => funext fun p => ?_, fun k η hη _ => ⟨0, ⟨fun a p v => ?_, ?_⟩, ?_⟩⟩
  · ext v i
    exact i.elim0
  · exact funext fun i => i.elim0
  · intro U s hs x₀
    refine (contDiff_const (c := (0 : R3 [⋀^Fin k]→L[ℝ] (Fin 0 → ℝ)))).contDiffOn.congr
      fun z _ => ?_
    ext v i
    exact i.elim0
  · intro U s hs x hx
    ext v i
    exact i.elim0

open SquaringCover in
/-- The double cover of the complement of an axis, with the group of the isometries of the line,
has an acyclic flat connection with a Lie algebra that is not zero: around the axis it acts by
`-1`. -/
theorem isAcyclic_squaringCover :
    IsAcyclic (connection punctured punctured_subset) ∧ Nontrivial (ℝ × Goldman.FlipGroup.E₀) :=
  ⟨isAcyclic_punctured, inferInstance⟩

open SquaringCover in
/-- The same cover of the complement of two axes has no closed form of degree zero except zero,
but it is not acyclic: it has a closed form of degree one that is not exact. -/
theorem not_isAcyclic_squaringCover :
    (∀ η : (bundle twicePunctured twicePunctured_subset).E →
        R3 [⋀^Fin 0]→L[ℝ] (ℝ × Goldman.FlipGroup.E₀),
      IsAdjointForm (connection twicePunctured twicePunctured_subset) η →
        IsTwistedDeriv (connection twicePunctured twicePunctured_subset) η 0 → η = 0) ∧
      (∃ η : (bundle twicePunctured twicePunctured_subset).E →
          R3 [⋀^Fin 1]→L[ℝ] (ℝ × Goldman.FlipGroup.E₀),
        IsAdjointForm (connection twicePunctured twicePunctured_subset) η ∧
        IsTwistedDeriv (connection twicePunctured twicePunctured_subset) η 0 ∧
        ∀ ζ, IsAdjointForm (connection twicePunctured twicePunctured_subset) ζ →
          ¬ IsTwistedDeriv (connection twicePunctured twicePunctured_subset) ζ η) ∧
      ¬ IsAcyclic (connection twicePunctured twicePunctured_subset) :=
  ⟨fun _ h h' => zero_of_closed_twicePunctured h h', exists_closed_not_exact_twicePunctured,
    not_isAcyclic_twicePunctured⟩

open SquaringCover in
/-- Degree two counts as well.  Over some open set, the complement of an axis and of a point off it,
the same cover has no cohomology in the degrees zero and one, but it is not acyclic: it has a closed
form of degree two that is not exact. -/
theorem exists_not_isAcyclic_of_degree_two :
    ∃ (U : TopologicalSpace.Opens R3) (hU : (U : Set R3) ⊆ squareMap '' offAxis),
      (∀ η : (bundle U hU).E → R3 [⋀^Fin 0]→L[ℝ] (ℝ × Goldman.FlipGroup.E₀),
        IsAdjointForm (connection U hU) η → IsTwistedDeriv (connection U hU) η 0 → η = 0) ∧
      (∀ η : (bundle U hU).E → R3 [⋀^Fin 1]→L[ℝ] (ℝ × Goldman.FlipGroup.E₀),
        IsAdjointForm (connection U hU) η → IsTwistedDeriv (connection U hU) η 0 →
          ∃ ζ, IsAdjointForm (connection U hU) ζ ∧ IsTwistedDeriv (connection U hU) ζ η) ∧
      ¬ IsAcyclic (connection U hU) := by
  obtain ⟨h₀, h₁, η, hη, hc, h⟩ := cohomology_pointRemoved
  refine ⟨pointRemoved, pointRemoved_subset, h₀, h₁, fun ha => ?_⟩
  obtain ⟨ζ, hζ, hd⟩ := ha.2 1 η hη hc
  exact h ζ hζ hd

/-! ### The Laplacian -/

/-- The first coordinate squared, as a form of degree zero. -/
def squareFun (x : R3) : R3 [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) (x 0 ^ 2)

/-- The two-form `dx₁ ∧ dx₂`. -/
def areaTwelve : R3 [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.hodgeStar (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) 2
    (Manifold.coordinateForm 0) (0 : R3)

theorem extDeriv_squareFun (x : R3) :
    extDeriv squareFun x = (2 * x 0) • (Manifold.coordinateForm 0 (0 : R3)) := by
  have hf : HasFDerivAt (fun y : R3 => y 0 ^ 2) ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ)) x := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
    exact h.congr_fderiv (by ext v; simp)
  refine (extDeriv_constOfIsEmpty (fun y : R3 => y 0 ^ 2) x).trans ?_
  rw [hf.fderiv]
  ext v
  rfl

theorem starAdjoint_baseForm {k l : ℕ} (α : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ) :
    starAdjoint (P := unitsBundle ℝ) (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) l
        (baseForm α) =
      baseForm fun x => Manifold.hodgeStar (Manifold.flatMetric R3)
        (Manifold.Orientation.euclidean 3) l α x :=
  rfl

theorem star_extDeriv_squareFun (x : R3) :
    (Manifold.hodgeStar (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) 2
      (extDeriv squareFun) x : R3 [⋀^Fin 2]→L[ℝ] ℝ) = (2 * x 0) • areaTwelve := by
  have e : (extDeriv squareFun : (x : R3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) =
      fun y => (2 * y 0) • Manifold.coordinateForm 0 y := funext extDeriv_squareFun
  rw [e, Manifold.hodgeStar_smul_fun]
  rfl

theorem laplacian_squareFun_value (x : R3) :
    Manifold.hodgeStar (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) 0
      (extDeriv fun y : R3 => (2 * y 0) • areaTwelve) x ![] = 2 := by
  refine (Manifold.hodgeStar_three_form_euclidean _ x).trans ?_
  have hd : HasFDerivAt (fun y : R3 => (2 * y 0) • areaTwelve)
      (((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ)).smulRight areaTwelve) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.const_mul (2 : ℝ)).smul_const
      areaTwelve
  have key : ∀ (w : Fin 2 → R3) (v : R3),
      fderiv ℝ (fun y : R3 => ((2 * y 0) • areaTwelve) w) x v = 2 * v 0 * areaTwelve w := by
    intro w v
    have h' : HasFDerivAt (fun y : R3 => 2 * y 0 * areaTwelve w)
        (areaTwelve w • ((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ))) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.const_mul
        (2 : ℝ)).mul_const (areaTwelve w)
    rw [show (fun y : R3 => ((2 * y 0) • areaTwelve) w) = fun y : R3 => 2 * y 0 * areaTwelve w
      from rfl, h'.fderiv]
    simp
    ring
  refine (extDeriv_apply hd.differentiableAt _).trans ?_
  refine (Finset.sum_congr rfl fun i _ => congrArg _ (key _ _)).trans ?_
  rw [Fin.sum_univ_three]
  have h12 : areaTwelve ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = 1 :=
    Manifold.hodgeStar_coordinateForm_zero
  simp
  exact h12

theorem starForm_squareFun :
    (baseForm (R := ℝ) fun x : R3 => Manifold.hodgeStar (Manifold.flatMetric R3)
      (Manifold.Orientation.euclidean 3) 2 (extDeriv squareFun) x) =
      baseForm fun y : R3 => (2 * y 0) • areaTwelve :=
  congrArg baseForm (funext star_extDeriv_squareFun)

theorem isTwistedLaplacian_squareFun :
    IsTwistedLaplacian (productForm ℝ) (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3)
      (baseForm squareFun) (baseForm fun _ : R3 =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) (-2)) := by
  refine ⟨baseForm (extDeriv squareFun), isTwistedDeriv_baseForm _,
    baseForm (extDeriv fun y : R3 => (2 * y 0) • areaTwelve), ?_, fun p => ?_⟩
  · rw [starAdjoint_baseForm]
    show IsTwistedDeriv (productForm ℝ) (baseForm fun x : R3 => Manifold.hodgeStar
      (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) 2 (extDeriv squareFun) x) _
    rw [starForm_squareFun]
    exact isTwistedDeriv_baseForm _
  · ext v
    rw [Subsingleton.elim v ![]]
    show (-2 : ℝ) = ((-1 : ℝ) ^ (0 + 1)) * Manifold.hodgeStar (Manifold.flatMetric R3)
      (Manifold.Orientation.euclidean 3) 0 (extDeriv fun y : R3 => (2 * y 0) • areaTwelve)
      (p : R3 × ℝˣ).1 ![]
    rw [laplacian_squareFun_value]
    norm_num

theorem isTwistedLaplacian_squareFun_unique
    {ψ : (unitsBundle ℝ).E → R3 [⋀^Fin 0]→L[ℝ] ℝ}
    (h : IsTwistedLaplacian (productForm ℝ) (Manifold.flatMetric R3)
      (Manifold.Orientation.euclidean 3) (baseForm squareFun) ψ) (p : (unitsBundle ℝ).E) :
    ψ p ![] = -2 := by
  obtain ⟨b, hb, ζ, hζ, hψ⟩ := h
  rw [eq_baseForm_of_isTwistedDeriv _ hb, starAdjoint_baseForm] at hζ
  have hζ' : IsTwistedDeriv (productForm ℝ) (baseForm fun y : R3 => (2 * y 0) • areaTwelve) ζ :=
    starForm_squareFun ▸ hζ
  rw [hψ p, eq_baseForm_of_isTwistedDeriv _ hζ']
  show ((-1 : ℝ) ^ (0 + 1)) * Manifold.hodgeStar (Manifold.flatMetric R3)
      (Manifold.Orientation.euclidean 3) 0 (extDeriv fun y : R3 => (2 * y 0) • areaTwelve)
      (p : R3 × ℝˣ).1 ![] = -2
  rw [laplacian_squareFun_value]
  norm_num

/-- The constants are harmonic, for every metric and orientation. -/
theorem laplacian_const :
    ∀ (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : R3 => TangentSpace (𝓡 3) x))
      (o : Manifold.Orientation (𝓡 3) R3) (ψ : (unitsBundle ℝ).E → R3 [⋀^Fin 0]→L[ℝ] ℝ),
      IsTwistedLaplacian (productForm ℝ) g o
        (baseForm fun _ : R3 => ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) (1 : ℝ)) ψ →
      ψ = 0 := by
  rintro g o ψ ⟨b, hb, ζ, hζ, hψ⟩
  have hd : ∀ {k : ℕ} (c : R3 [⋀^Fin k]→L[ℝ] ℝ), extDeriv (fun _ : R3 => c) = 0 := fun c => by
    funext x
    ext v
    simp [extDeriv_apply]
  have hb0 : b = 0 := by
    rw [eq_baseForm_of_isTwistedDeriv _ hb, hd]
    rfl
  have hz : ∀ (k l : ℕ), starAdjoint (P := unitsBundle ℝ) g o l
      (0 : (unitsBundle ℝ).E → R3 [⋀^Fin k]→L[ℝ] ℝ) = baseForm fun _ => 0 := fun k l => by
    funext p
    exact congrFun (map_zero (Manifold.hodgeStar g o l)) _
  rw [hb0, hz] at hζ
  have hζ0 : ζ = 0 := by
    rw [eq_baseForm_of_isTwistedDeriv _ hζ, hd]
    rfl
  funext p
  rw [hψ p, hζ0, hz]
  exact smul_zero _

/-! ### The Laplacian of forms of degree one -/

/-- The star of a constant form on Euclidean space. -/
def constStar {k : ℕ} (l : ℕ) (w : R3 [⋀^Fin k]→L[ℝ] ℝ) : R3 [⋀^Fin l]→L[ℝ] ℝ :=
  Manifold.hodgeStar (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) l
    (fun _ : R3 => w) (0 : R3)

/-- The derivative of `xⱼ • w` for a constant form `w`: it is `dxⱼ ∧ w`. -/
def dCoord {k : ℕ} (j : Fin 3) (w : R3 [⋀^Fin k]→L[ℝ] ℝ) : R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  extDeriv (fun y : R3 => y j • w) 0

theorem hodgeStar_smul_const {k : ℕ} (l : ℕ) (f : R3 → ℝ) (w : R3 [⋀^Fin k]→L[ℝ] ℝ) :
    (fun x : R3 => (Manifold.hodgeStar (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) l
      (fun y : R3 => f y • w) x : R3 [⋀^Fin l]→L[ℝ] ℝ)) = fun x => f x • constStar l w :=
  Manifold.hodgeStar_smul_fun (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) f
    (fun _ : R3 => w)

theorem extDeriv_smul_const_apply {k : ℕ} {f : R3 → ℝ} {f' : R3 →L[ℝ] ℝ} {x : R3}
    (hf : HasFDerivAt f f' x) (w : R3 [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k + 1) → R3) :
    extDeriv (fun y => f y • w) x v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (f' (v i) * w (Fin.removeNth i v)) := by
  rw [extDeriv_apply (hf.smul_const w).differentiableAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => (f y • w) (Fin.removeNth i v)) = fun y => f y * w (Fin.removeNth i v) from rfl,
    (hf.mul_const (w (Fin.removeNth i v))).fderiv, zsmul_eq_mul]
  simp [mul_comm (f' (v i))]

theorem dCoord_apply {k : ℕ} (j : Fin 3) (w : R3 [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k + 1) → R3) :
    dCoord j w v = ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (v i j * w (Fin.removeNth i v)) :=
  extDeriv_smul_const_apply (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).hasFDerivAt w v

theorem extDeriv_smul_const {k : ℕ} {f : R3 → ℝ} {f' : R3 → ℝ} (j : Fin 3)
    (hf : ∀ x, HasFDerivAt f (f' x • (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ)) x)
    (w : R3 [⋀^Fin k]→L[ℝ] ℝ) :
    extDeriv (fun y => f y • w) = fun x => f' x • dCoord j w := by
  funext x
  ext v
  rw [extDeriv_smul_const_apply (hf x), ContinuousAlternatingMap.smul_apply, dCoord_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- The constant form `dx₀`. -/
def dxZero : R3 [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.coordinateForm 0 (0 : R3)

/-- The one-form `xⱼ² dx₀`. -/
def squareOneForm (j : Fin 3) (x : R3) : R3 [⋀^Fin 1]→L[ℝ] ℝ :=
  x j ^ 2 • dxZero

theorem hasFDerivAt_square (j : Fin 3) (x : R3) :
    HasFDerivAt (fun y : R3 => y j ^ 2)
      ((2 * x j) • (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ)) x :=
  (((EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2).congr_fderiv
    (by ext v; simp)

theorem hasFDerivAt_linear (c : ℝ) (j : Fin 3) (x : R3) :
    HasFDerivAt (fun y : R3 => c * y j)
      (c • (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).hasFDerivAt.const_mul c

theorem laplacianValue_eq (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    (-2 : ℝ) • dCoord j (constStar 0 (dCoord j (constStar 2 dxZero))) +
        (2 : ℝ) • constStar 1 (dCoord j (constStar 1 (dCoord j dxZero))) = (-2 : ℝ) • dxZero := by
  refine ContinuousAlternatingMap.ext_one_form (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    fun i => ?_
  rw [Manifold.euclidean_three_basis]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, dCoord_apply,
    smul_eq_mul]
  have s2 : ∀ (u v : R3), constStar 2 dxZero ![u, v] = u 1 * v 2 - u 2 * v 1 := fun u v =>
    (Manifold.hodgeStar_one_form_euclidean (fun _ : R3 => dxZero) 0 u v).trans (by
      show EuclideanSpace.proj (0 : Fin 3) _ = _
      simp [cross_apply])
  have s0 : ∀ (w : R3 [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin 0 → R3), constStar 0 w v =
      w ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] :=
    fun w v => by
      rw [Subsingleton.elim v ![]]
      exact Manifold.hodgeStar_three_form_euclidean (fun _ : R3 => w) 0
  have s1 : ∀ (w : R3 [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin 3), constStar 1 w ![EuclideanSpace.single i 1] =
      w ![EuclideanSpace.single (i + 1) 1, EuclideanSpace.single (i + 2) 1] := fun w i =>
    Manifold.hodgeStar_two_form_euclidean (fun _ : R3 => w) 0 i
  have hx : ∀ u : R3, dxZero ![u] = u 0 := fun u => rfl
  have r2 : ∀ (w : R3 [⋀^Fin 1]→L[ℝ] ℝ) (u v : R3),
      dCoord j w ![u, v] = u j * w ![v] - v j * w ![u] := fun w u v => by
    rw [dCoord_apply, Fin.sum_univ_two,
      show Fin.removeNth 0 ![u, v] = ![v] by funext n; fin_cases n; rfl,
      show Fin.removeNth 1 ![u, v] = ![u] by funext n; fin_cases n; rfl]
    simp
    ring
  have r3 : ∀ (w : R3 [⋀^Fin 2]→L[ℝ] ℝ) (a b c : R3),
      dCoord j w ![a, b, c] = a j * w ![b, c] - b j * w ![a, c] + c j * w ![a, b] := fun w a b c => by
    rw [dCoord_apply, Fin.sum_univ_three,
      show Fin.removeNth 0 ![a, b, c] = ![b, c] by funext n; fin_cases n <;> rfl,
      show Fin.removeNth 1 ![a, b, c] = ![a, c] by funext n; fin_cases n <;> rfl,
      show Fin.removeNth 2 ![a, b, c] = ![a, b] by funext n; fin_cases n <;> rfl]
    simp
    ring
  simp only [s0, r3, s2, s1, r2, hx, Matrix.cons_val_fin_one]
  rcases hj with rfl | rfl <;> fin_cases i <;> simp

theorem isTwistedLaplacian_squareOneForm_iff (j : Fin 3) (hj : j = 0 ∨ j = 1)
    (ψ : (unitsBundle ℝ).E → R3 [⋀^Fin 1]→L[ℝ] ℝ) :
    IsTwistedLaplacian (productForm ℝ) (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3)
        (baseForm (squareOneForm j)) ψ ↔
      ψ = baseForm fun _ : R3 => (-2 : ℝ) • dxZero := by
  let A := constStar 0 (dCoord j (constStar 2 dxZero))
  let D := constStar 1 (dCoord j (constStar 1 (dCoord j dxZero)))
  have hstar : starAdjoint (P := unitsBundle ℝ) (Manifold.flatMetric R3)
      (Manifold.Orientation.euclidean 3) 2 (baseForm (squareOneForm j)) =
      baseForm fun x : R3 => x j ^ 2 • constStar 2 dxZero := by
    rw [starAdjoint_baseForm]
    exact congrArg baseForm (hodgeStar_smul_const 2 (fun x : R3 => x j ^ 2) dxZero)
  have hzeta : ∀ p : (unitsBundle ℝ).E,
      (-1 : ℝ) ^ (0 + 1) • starAdjoint (P := unitsBundle ℝ) (Manifold.flatMetric R3)
        (Manifold.Orientation.euclidean 3) 0
        (baseForm (extDeriv fun x : R3 => x j ^ 2 • constStar 2 dxZero)) p =
      baseForm (fun x : R3 => (-2 * x j) • A) p := fun p => by
    rw [extDeriv_smul_const j (hasFDerivAt_square j), starAdjoint_baseForm, hodgeStar_smul_const]
    show (-1 : ℝ) ^ (0 + 1) • ((2 * (p : R3 × ℝˣ).1 j) • A) = (-2 * (p : R3 × ℝˣ).1 j) • A
    rw [smul_smul]
    congr 1
    ring
  have hb : extDeriv (squareOneForm j) = fun x => (2 * x j) • dCoord j dxZero :=
    extDeriv_smul_const j (hasFDerivAt_square j) dxZero
  have hstar' : starAdjoint (P := unitsBundle ℝ) (Manifold.flatMetric R3)
      (Manifold.Orientation.euclidean 3) 1 (baseForm (extDeriv (squareOneForm j))) =
      baseForm fun x : R3 => (2 * x j) • constStar 1 (dCoord j dxZero) := by
    rw [hb, starAdjoint_baseForm]
    exact congrArg baseForm (hodgeStar_smul_const 1 (fun x : R3 => 2 * x j) _)
  have hd : ∀ p : (unitsBundle ℝ).E,
      (-1 : ℝ) ^ (1 + 1) • starAdjoint (P := unitsBundle ℝ) (Manifold.flatMetric R3)
        (Manifold.Orientation.euclidean 3) 1
        (baseForm (extDeriv fun x : R3 => (2 * x j) • constStar 1 (dCoord j dxZero))) p =
      baseForm (fun _ : R3 => (2 : ℝ) • D) p := fun p => by
    rw [extDeriv_smul_const (f' := fun _ => 2) j (hasFDerivAt_linear 2 j), starAdjoint_baseForm,
      hodgeStar_smul_const, neg_one_sq, one_smul]
  have hc : extDeriv (fun x : R3 => (-2 * x j) • A) = fun _ => (-2 : ℝ) • dCoord j A :=
    extDeriv_smul_const j (hasFDerivAt_linear (-2) j) A
  constructor
  · rintro ⟨a, b, c, d, ⟨ζ, hζ, ha⟩, hdb, hdc, ⟨η, hη, hdd⟩, rfl⟩
    rw [hstar] at hζ
    rw [eq_baseForm_of_isTwistedDeriv _ hζ] at ha
    have ha' : a = baseForm fun x : R3 => (-2 * x j) • A := funext fun p => (ha p).trans (hzeta p)
    rw [ha'] at hdc
    rw [eq_baseForm_of_isTwistedDeriv _ hdb, hstar'] at hη
    rw [eq_baseForm_of_isTwistedDeriv _ hη] at hdd
    rw [eq_baseForm_of_isTwistedDeriv _ hdc, hc,
      show d = baseForm fun _ : R3 => (2 : ℝ) • D from funext fun p => (hdd p).trans (hd p)]
    funext p
    exact laplacianValue_eq j hj
  · rintro rfl
    refine ⟨baseForm fun x : R3 => (-2 * x j) • A, baseForm (extDeriv (squareOneForm j)),
      baseForm fun _ : R3 => (-2 : ℝ) • dCoord j A, baseForm fun _ : R3 => (2 : ℝ) • D,
      ⟨baseForm (extDeriv fun x : R3 => x j ^ 2 • constStar 2 dxZero), ?_, fun p => (hzeta p).symm⟩,
      isTwistedDeriv_baseForm _, ?_,
      ⟨baseForm (extDeriv fun x : R3 => (2 * x j) • constStar 1 (dCoord j dxZero)), ?_,
        fun p => (hd p).symm⟩, ?_⟩
    · rw [hstar]; exact isTwistedDeriv_baseForm _
    · rw [← hc]; exact isTwistedDeriv_baseForm _
    · rw [hstar']; exact isTwistedDeriv_baseForm _
    · funext p
      exact (laplacianValue_eq j hj).symm

/-- On flat space `x₀² dx₀` and `x₁² dx₀` have the Laplacian `-2 dx₀`: the first by `d d*`, the
second by `d* d`. -/
theorem isTwistedLaplacian_squareOneForm :
    IsTwistedLaplacian (productForm ℝ) (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3)
        (baseForm (squareOneForm 0)) (baseForm fun _ : R3 => (-2 : ℝ) • dxZero) ∧
      IsTwistedLaplacian (productForm ℝ) (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3)
        (baseForm (squareOneForm 1)) (baseForm fun _ : R3 => (-2 : ℝ) • dxZero) :=
  ⟨(isTwistedLaplacian_squareOneForm_iff 0 (Or.inl rfl) _).2 rfl,
    (isTwistedLaplacian_squareOneForm_iff 1 (Or.inr rfl) _).2 rfl⟩

/-- `d d* + d* d` on `xⱼ² w` for a constant form `w` of positive degree. -/
def squareLaplacianValue {k : ℕ} (j : Fin 3) (w : R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  (2 * (-1 : ℝ) ^ (k + 1)) • dCoord j (constStar k (dCoord j (constStar (2 - k) w))) +
    (2 * (-1 : ℝ) ^ (k + 1 + 1)) • constStar (k + 1) (dCoord j (constStar (2 - (k + 1)) (dCoord j w)))

theorem isTwistedLaplacian_square_smul {k : ℕ} (j : Fin 3) (w : R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (ψ : (unitsBundle ℝ).E → R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    IsTwistedLaplacian (productForm ℝ) (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3)
        (baseForm fun x : R3 => x j ^ 2 • w) ψ ↔
      ψ = baseForm fun _ : R3 => squareLaplacianValue j w := by
  have hstar : ∀ {m : ℕ} (l : ℕ) (f : R3 → ℝ) (u : R3 [⋀^Fin m]→L[ℝ] ℝ),
      starAdjoint (P := unitsBundle ℝ) (Manifold.flatMetric R3)
        (Manifold.Orientation.euclidean 3) l (baseForm fun x : R3 => f x • u) =
      baseForm fun x : R3 => f x • constStar l u := fun l f u => by
    rw [starAdjoint_baseForm]
    exact congrArg baseForm (hodgeStar_smul_const l f u)
  have hsq : ∀ {m : ℕ} (u : R3 [⋀^Fin m]→L[ℝ] ℝ),
      extDeriv (fun x : R3 => x j ^ 2 • u) = fun x => (2 * x j) • dCoord j u :=
    fun u => extDeriv_smul_const j (hasFDerivAt_square j) u
  have hlin : ∀ {m : ℕ} (c : ℝ) (u : R3 [⋀^Fin m]→L[ℝ] ℝ),
      extDeriv (fun x : R3 => (c * x j) • u) = fun _ => c • dCoord j u :=
    fun c u => extDeriv_smul_const (f' := fun _ => c) j (hasFDerivAt_linear c j) u
  let A := constStar k (dCoord j (constStar (2 - k) w))
  have ha : ∀ p : (unitsBundle ℝ).E, (-1 : ℝ) ^ (k + 1) •
      starAdjoint (P := unitsBundle ℝ) (Manifold.flatMetric R3)
        (Manifold.Orientation.euclidean 3) k
        (baseForm fun x : R3 => (2 * x j) • dCoord j (constStar (2 - k) w)) p =
      baseForm (fun x : R3 => (2 * (-1 : ℝ) ^ (k + 1) * x j) • A) p := fun p => by
    rw [hstar]
    exact (smul_smul _ _ _).trans (by congr 1; ring)
  have hd : ∀ p : (unitsBundle ℝ).E, (-1 : ℝ) ^ (k + 1 + 1) •
      starAdjoint (P := unitsBundle ℝ) (Manifold.flatMetric R3)
        (Manifold.Orientation.euclidean 3) (k + 1)
        (baseForm fun _ : R3 => (2 : ℝ) • dCoord j (constStar (2 - (k + 1)) (dCoord j w))) p =
      baseForm (fun _ : R3 => (2 * (-1 : ℝ) ^ (k + 1 + 1)) •
        constStar (k + 1) (dCoord j (constStar (2 - (k + 1)) (dCoord j w)))) p := fun p => by
    rw [hstar (k + 1) (fun _ => 2)]
    exact (smul_smul _ _ _).trans (by congr 1; ring)
  constructor
  · rintro ⟨a, b, c, d, ⟨ζ, hζ, ha'⟩, hb, hc, ⟨η, hη, hd'⟩, rfl⟩
    rw [hstar] at hζ
    rw [eq_baseForm_of_isTwistedDeriv _ hζ, hsq] at ha'
    have ea : a = baseForm fun x : R3 => (2 * (-1 : ℝ) ^ (k + 1) * x j) • A :=
      funext fun p => (ha' p).trans (ha p)
    rw [ea] at hc
    rw [eq_baseForm_of_isTwistedDeriv _ hb, hsq, hstar] at hη
    rw [eq_baseForm_of_isTwistedDeriv _ hη, hlin] at hd'
    rw [eq_baseForm_of_isTwistedDeriv _ hc, hlin,
      show d = _ from funext fun p => (hd' p).trans (hd p)]
    rfl
  · rintro rfl
    refine ⟨baseForm fun x : R3 => (2 * (-1 : ℝ) ^ (k + 1) * x j) • A,
      baseForm fun x : R3 => (2 * x j) • dCoord j w,
      baseForm fun _ : R3 => (2 * (-1 : ℝ) ^ (k + 1)) • dCoord j A,
      baseForm fun _ : R3 => (2 * (-1 : ℝ) ^ (k + 1 + 1)) •
        constStar (k + 1) (dCoord j (constStar (2 - (k + 1)) (dCoord j w))),
      ⟨baseForm fun x : R3 => (2 * x j) • dCoord j (constStar (2 - k) w), ?_,
        fun p => (ha p).symm⟩, ?_, ?_,
      ⟨baseForm fun _ : R3 => (2 : ℝ) • dCoord j (constStar (2 - (k + 1)) (dCoord j w)), ?_,
        fun p => (hd p).symm⟩, rfl⟩
    · rw [hstar, ← hsq]
      exact isTwistedDeriv_baseForm _
    · rw [← hsq]
      exact isTwistedDeriv_baseForm _
    · rw [← hlin]
      exact isTwistedDeriv_baseForm _
    · rw [hstar, ← hlin]
      exact isTwistedDeriv_baseForm _

/-- The volume form of flat space. -/
def volThree : R3 [⋀^Fin 3]→L[ℝ] ℝ :=
  constStar 3 (ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) (1 : ℝ))

theorem constStar_values :
    (∀ (w : R3 [⋀^Fin 3]→L[ℝ] ℝ), constStar 0 w ![] =
      w ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) ∧
    (∀ (w : R3 [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin 3), constStar 1 w ![EuclideanSpace.single i 1] =
      w ![EuclideanSpace.single (i + 1) 1, EuclideanSpace.single (i + 2) 1]) ∧
    (∀ (w : R3 [⋀^Fin 1]→L[ℝ] ℝ) (i : Fin 3),
      constStar 2 w ![EuclideanSpace.single (i + 1) 1, EuclideanSpace.single (i + 2) 1] =
        w ![EuclideanSpace.single i 1]) ∧
    ∀ (w : R3 [⋀^Fin 0]→L[ℝ] ℝ), constStar 3 w
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = w ![] :=
  ⟨fun w => Manifold.hodgeStar_three_form_euclidean (fun _ : R3 => w) 0,
    fun w i => Manifold.hodgeStar_two_form_euclidean (fun _ : R3 => w) 0 i,
    fun w i => Manifold.hodgeStar_one_form_euclidean_basis (fun _ : R3 => w) 0 i,
    fun w => Manifold.hodgeStar_zero_form_euclidean (fun _ : R3 => w) 0⟩

theorem constStar_four_forms (l : ℕ) (w : R3 [⋀^Fin 4]→L[ℝ] ℝ) :
    constStar l w = 0 :=
  congrFun (Manifold.hodgeStar_of_ne (I := 𝓡 3) (M := R3) (g := Manifold.flatMetric R3)
    (o := Manifold.Orientation.euclidean 3) (by simp) (fun _ : R3 => w)) 0

theorem squareLaplacianValue_vol :
    squareLaplacianValue 0 volThree = (-2 : ℝ) • volThree := by
  refine ContinuousAlternatingMap.ext_three_form (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ?_
  obtain ⟨s0, s1, s2, s3⟩ := constStar_values
  rw [Manifold.euclidean_three_basis, Manifold.euclidean_three_basis,
    Manifold.euclidean_three_basis]
  simp only [squareLaplacianValue, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, volThree, s3]
  rw [constStar_four_forms 0 _]
  have hz : dCoord (0 : Fin 3) (0 : R3 [⋀^Fin 0]→L[ℝ] ℝ) = 0 := by
    ext v
    simp [dCoord_apply]
  rw [hz, dCoord_apply, Fin.sum_univ_three]
  have e : Fin.removeNth 0 ![(EuclideanSpace.single 0 1 : R3), EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1] = ![(EuclideanSpace.single (0 + 1) 1 : R3),
        EuclideanSpace.single (0 + 2) 1] := by
    funext n
    fin_cases n <;> rfl
  rw [e, s2, dCoord_apply, Fin.sum_univ_one]
  have hz' : constStar 3 (0 : R3 [⋀^Fin 1]→L[ℝ] ℝ) = 0 :=
    congrFun (map_zero (Manifold.hodgeStar (Manifold.flatMetric R3)
      (Manifold.Orientation.euclidean 3) 3)) 0
  rw [hz']
  simp [Subsingleton.elim _ ![]]
  erw [s0, s3]
  simp
  norm_num

theorem squareLaplacianValue_area (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    squareLaplacianValue j areaTwelve = (-2 : ℝ) • areaTwelve := by
  refine ContinuousAlternatingMap.ext_two_form (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    fun i => ?_
  rw [Manifold.euclidean_three_basis, Manifold.euclidean_three_basis]
  obtain ⟨s0, s1, s2, s3⟩ := constStar_values
  have r1 : ∀ (w : R3 [⋀^Fin 0]→L[ℝ] ℝ) (u : R3), dCoord j w ![u] = u j * w ![] := fun w u => by
    rw [dCoord_apply, Fin.sum_univ_one, Subsingleton.elim (Fin.removeNth 0 ![u]) ![]]
    simp
  have r2 : ∀ (w : R3 [⋀^Fin 1]→L[ℝ] ℝ) (u v : R3),
      dCoord j w ![u, v] = u j * w ![v] - v j * w ![u] := fun w u v => by
    rw [dCoord_apply, Fin.sum_univ_two,
      show Fin.removeNth 0 ![u, v] = ![v] by funext n; fin_cases n; rfl,
      show Fin.removeNth 1 ![u, v] = ![u] by funext n; fin_cases n; rfl]
    simp
    ring
  have r3 : ∀ (w : R3 [⋀^Fin 2]→L[ℝ] ℝ) (a b c : R3),
      dCoord j w ![a, b, c] = a j * w ![b, c] - b j * w ![a, c] + c j * w ![a, b] := fun w a b c => by
    rw [dCoord_apply, Fin.sum_univ_three,
      show Fin.removeNth 0 ![a, b, c] = ![b, c] by funext n; fin_cases n <;> rfl,
      show Fin.removeNth 1 ![a, b, c] = ![a, c] by funext n; fin_cases n <;> rfl,
      show Fin.removeNth 2 ![a, b, c] = ![a, b] by funext n; fin_cases n <;> rfl]
    simp
    ring
  have ha : ∀ u v : R3, areaTwelve ![u, v] = u 1 * v 2 - u 2 * v 1 := fun u v =>
    (Manifold.hodgeStar_one_form_euclidean (Manifold.coordinateForm 0) 0 u v).trans (by
      show EuclideanSpace.proj (0 : Fin 3) _ = _
      simp [cross_apply])
  simp only [squareLaplacianValue, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Nat.add_one_sub_one, r2, s1, s2, r1, s0, r3, ha]
  rcases hj with rfl | rfl <;> fin_cases i <;> simp <;> norm_num

/-- On flat space `x₀² dx₁ ∧ dx₂`, `x₁² dx₁ ∧ dx₂` and `x₀² dx₀ ∧ dx₁ ∧ dx₂` have as Laplacian
`-2` times their constant form. -/
theorem isTwistedLaplacian_square_high_degree :
    (∀ j : Fin 3, j = 0 ∨ j = 1 → ∀ ψ : (unitsBundle ℝ).E → R3 [⋀^Fin 2]→L[ℝ] ℝ,
      IsTwistedLaplacian (productForm ℝ) (Manifold.flatMetric R3)
          (Manifold.Orientation.euclidean 3) (baseForm fun x : R3 => x j ^ 2 • areaTwelve) ψ ↔
        ψ = baseForm fun _ : R3 => (-2 : ℝ) • areaTwelve) ∧
    ∀ ψ : (unitsBundle ℝ).E → R3 [⋀^Fin 3]→L[ℝ] ℝ,
      IsTwistedLaplacian (productForm ℝ) (Manifold.flatMetric R3)
          (Manifold.Orientation.euclidean 3) (baseForm fun x : R3 => x 0 ^ 2 • volThree) ψ ↔
        ψ = baseForm fun _ : R3 => (-2 : ℝ) • volThree :=
  ⟨fun j hj ψ => by rw [isTwistedLaplacian_square_smul, squareLaplacianValue_area j hj],
    fun ψ => by rw [isTwistedLaplacian_square_smul, squareLaplacianValue_vol]⟩

/-! ### The Laplacian of a twisted connection -/

/-- The one-form `dx₀ ⊗ i` with values in the quaternions. -/
def rotA : R3 → R3 →L[ℝ] ℍ := fun _ => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight quatI

theorem rotA_apply (x v : R3) : rotA x v = v 0 • quatI := rfl

theorem unitsForm_rotA_mem :
    unitsForm rotA ∈ (unitsBundle ℍ).flatConnections 𝓘(ℝ, ℍ) (𝓘(ℝ, R3).prod 𝓘(ℝ, ℍ))
      (isSmooth_productBundle (B := R3) (R := ℍ)) := by
  refine ⟨⟨contMDiff_unitsForm contDiff_const, unitsForm_smul _, unitsForm_orbit _⟩,
    fun p v w => ?_⟩
  have h := extDerivWithin_formInChart_unitsForm_add_lie (A := rotA) (b := (p : R3 × ℍˣ).1)
    (hasFDerivAt_const (rotA 0) _) (p : R3 × ℍˣ).2 v w
  have hc : ∀ a b : ℝ, (a • quatI) * (b • quatI) - (b • quatI) * (a • quatI) = 0 := fun a b => by
    rw [smul_mul_smul, smul_mul_smul, mul_comm a b, sub_self]
  simp only [rotA_apply, hc, zero_apply, sub_self, add_zero, mul_zero, zero_mul] at h
  exact h

/-- The connection `i dx₀`, flat but not a product in the unit section. -/
def rotConnection : (unitsBundle ℍ).flatConnections 𝓘(ℝ, ℍ) (𝓘(ℝ, R3).prod 𝓘(ℝ, ℍ))
    (isSmooth_productBundle (B := R3) (R := ℍ)) :=
  ⟨unitsForm rotA, unitsForm_rotA_mem⟩

theorem mfderiv_units_val (u : ℍˣ) :
    HasMFDerivAt 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) (Units.val : ℍˣ → ℍ) u (ContinuousLinearMap.id ℝ ℍ) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) (Units.val : ℍˣ → ℍ) u :=
    (Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp)
  have h2 : mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) (extChartAt 𝓘(ℝ, ℍ) u) u = ContinuousLinearMap.id ℝ ℍ :=
    mfderiv_extChartAt_self
  have he : (extChartAt 𝓘(ℝ, ℍ) u : ℍˣ → ℍ) = Units.val := rfl
  rw [he] at h2
  exact h2 ▸ h1.hasMFDerivAt

/-- The unit component of a section, as a quaternion. -/
def sectionUnit (s : R3 → (unitsBundle ℍ).E) (y : R3) : ℍ := ((s y : R3 × ℍˣ).2 : ℍ)

theorem hasFDerivAt_components {t : R3 → R3 × ℍˣ} {x : R3}
    (ht : MDifferentiableAt (𝓡 3) (𝓘(ℝ, R3).prod 𝓘(ℝ, ℍ)) t x) :
    ∃ D : R3 →L[ℝ] R3 × ℍ, (∀ v : R3, mfderiv (𝓡 3) (𝓘(ℝ, R3).prod 𝓘(ℝ, ℍ)) t x v = D v) ∧
      HasFDerivAt (fun y => (t y).1) ((ContinuousLinearMap.fst ℝ R3 ℍ).comp D) x ∧
      HasFDerivAt (fun y => ((t y).2 : ℍ)) ((ContinuousLinearMap.snd ℝ R3 ℍ).comp D) x := by
  have h1 := (hasMFDerivAt_fst (I := 𝓘(ℝ, R3)) (I' := 𝓘(ℝ, ℍ)) (t x)).comp x ht.hasMFDerivAt
  have h2 := (hasMFDerivAt_snd (I := 𝓘(ℝ, R3)) (I' := 𝓘(ℝ, ℍ)) (t x)).comp x ht.hasMFDerivAt
  have h3 := (mfderiv_units_val (t x).2).comp x h2
  exact ⟨mfderiv (𝓡 3) (𝓘(ℝ, R3).prod 𝓘(ℝ, ℍ)) t x, fun v => rfl,
    hasMFDerivAt_iff_hasFDerivAt.1 h1, hasMFDerivAt_iff_hasFDerivAt.1 h3⟩

theorem hasFDerivAt_sectionUnit {U : Set R3} {s : R3 → (unitsBundle ℍ).E}
    (hs : IsParallelSection rotConnection U s) {x : R3} (hx : x ∈ U) :
    HasFDerivAt (sectionUnit s)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (-(quatI * sectionUnit s x))) x := by
  obtain ⟨D, hD, hfst, hsnd⟩ := hasFDerivAt_components (t := (s : R3 → R3 × ℍˣ))
    ((hs.2.1.contMDiffAt (hs.1.mem_nhds hx)).mdifferentiableAt (by simp))
  have hid : HasFDerivAt (fun y => (s y : R3 × ℍˣ).1) (ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.1.mem_nhds hx) fun y hy => (hs.2.2 y hy).1)
  refine hsnd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h1 : (D v).1 = v := congrArg (fun L : R3 →L[ℝ] R3 => L v) (hfst.unique hid)
  have h2 : unitsFormAt rotA (s x : R3 × ℍˣ) (D v) = 0 :=
    (congrArg (unitsFormAt rotA (s x : R3 × ℍˣ)) (hD v)).symm.trans ((hs.2.2 x hx).2 v)
  replace h2 := (unitsFormAt_apply rotA (s x : R3 × ℍˣ) (D v)).symm.trans h2
  rw [h1, rotA_apply] at h2
  have h3 := congrArg (fun q : ℍ => ((s x : R3 × ℍˣ).2 : ℍ) * q) h2
  simp only [mul_add, mul_zero, ← mul_assoc, Units.mul_inv, one_mul] at h3
  show (D v).2 = v 0 • -(quatI * ((s x : R3 × ℍˣ).2 : ℍ))
  rw [eq_neg_of_add_eq_zero_left h3, smul_neg, smul_mul_assoc]

/-- `z ↦ a⁻¹ z a`. -/
def conjBy (a : ℍˣ) : ℍ →L[ℝ] ℍ :=
  ContinuousLinearMap.mulLeftRight ℝ ℍ ((a⁻¹ : ℍˣ) : ℍ) (a : ℍ)

theorem conjBy_apply (a : ℍˣ) (z : ℍ) : conjBy a z = ((a⁻¹ : ℍˣ) : ℍ) * z * (a : ℍ) := rfl

/-- `z ↦ i z - z i`. -/
def commI : ℍ →L[ℝ] ℍ :=
  ContinuousLinearMap.mul ℝ ℍ quatI - (ContinuousLinearMap.mul ℝ ℍ).flip quatI

theorem commI_apply (z : ℍ) : commI z = quatI * z - z * quatI := rfl

/-- The constant form `γ` in the unit section, as a form with values in the adjoint bundle. -/
def unitFrameForm {k : ℕ} (γ : R3 [⋀^Fin k]→L[ℝ] ℍ) (p : (unitsBundle ℍ).E) :
    R3 [⋀^Fin k]→L[ℝ] ℍ :=
  (conjBy (p : R3 × ℍˣ).2).compContinuousAlternatingMap γ

/-- `[i dx₀ ∧ γ]`, the covariant derivative of a constant form `γ`. -/
def rotDeriv {k : ℕ} (γ : R3 [⋀^Fin k]→L[ℝ] ℍ) : R3 [⋀^Fin (k + 1)]→L[ℝ] ℍ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (commI.compContinuousAlternatingMap γ))

theorem rotDeriv_apply {k : ℕ} (γ : R3 [⋀^Fin k]→L[ℝ] ℍ) (v : Fin (k + 1) → R3) :
    rotDeriv γ v = ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) • v i 0 • commI (γ (i.removeNth v)) := by
  rw [rotDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem hasFDerivAt_conjBy_section {U : Set R3} {s : R3 → (unitsBundle ℍ).E}
    (hs : IsParallelSection rotConnection U s) {x : R3} (hx : x ∈ U) (z : ℍ) :
    HasFDerivAt (fun y => conjBy (s y : R3 × ℍˣ).2 z)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
        (conjBy (s x : R3 × ℍˣ).2 (commI z))) x := by
  have hc := hasFDerivAt_sectionUnit hs hx
  have hi := (hasFDerivAt_ringInverse (s x : R3 × ℍˣ).2).comp x hc
  have h := (hi.mul_const' z).mul' hc
  have he : (fun y => conjBy (s y : R3 × ℍˣ).2 z) =
      fun y => Ring.inverse (sectionUnit s y) * z * sectionUnit s y := funext fun y => by
    rw [conjBy_apply, sectionUnit, Ring.inverse_unit]
  rw [he]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [conjBy_apply, commI_apply, sectionUnit, Ring.inverse_unit, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    smul_eq_mul, mul_neg, neg_mul, smul_neg, neg_neg, mul_smul_comm, smul_mul_assoc, mul_sub,
    sub_mul, smul_sub, mul_assoc, Units.mul_inv_cancel_left, Function.comp_apply]
  simp only [← mul_assoc]
  abel

theorem extDeriv_unitFrameForm {k : ℕ} (γ : R3 [⋀^Fin k]→L[ℝ] ℍ) {U : Set R3}
    {s : R3 → (unitsBundle ℍ).E} (hs : IsParallelSection rotConnection U s) {x : R3}
    (hx : x ∈ U) :
    Manifold.extDeriv (𝓡 3) (sectionForm (M := R3) (unitFrameForm γ) s) x =
      unitFrameForm (rotDeriv γ) (s x) := by
  refine (congrFun (Manifold.extDeriv_self (fun y : R3 => unitFrameForm γ (s y))) x).trans ?_
  have h : DifferentiableAt ℝ (sectionUnit s) x :=
    (hasFDerivAt_sectionUnit hs hx).differentiableAt
  have hi : DifferentiableAt ℝ (fun y => Ring.inverse (sectionUnit s y)) x :=
    DifferentiableAt.comp (g := Ring.inverse) x
      (hasFDerivAt_ringInverse (s x : R3 × ℍˣ).2).differentiableAt h
  have hc : DifferentiableAt ℝ (fun y => conjBy (s y : R3 × ℍˣ).2) x := by
    have hm : DifferentiableAt ℝ (fun y => ContinuousLinearMap.mulLeftRight ℝ ℍ
        (Ring.inverse (sectionUnit s y)) (sectionUnit s y)) x :=
      ((ContinuousLinearMap.mulLeftRight ℝ ℍ).differentiableAt.comp x hi).clm_apply h
    refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [conjBy, sectionUnit, Ring.inverse_unit]
  have hd : DifferentiableAt ℝ (fun y => unitFrameForm γ (s y)) x := by
    let L : (ℍ →L[ℝ] ℍ) →L[ℝ] (R3 [⋀^Fin k]→L[ℝ] ℍ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun f => f.compContinuousAlternatingMap γ
          map_add' := fun f g => ContinuousAlternatingMap.ext fun _ => rfl
          map_smul' := fun c f => ContinuousAlternatingMap.ext fun _ => rfl }
    exact DifferentiableAt.comp (𝕜 := ℝ) (g := (L : (ℍ →L[ℝ] ℍ) → R3 [⋀^Fin k]→L[ℝ] ℍ))
      (f := fun y => conjBy (s y : R3 × ℍˣ).2) x L.differentiableAt hc
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [extDeriv_apply hd]
  show _ = conjBy (s x : R3 × ℍˣ).2 (rotDeriv γ v)
  rw [rotDeriv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_smul,
    show (fun y => unitFrameForm γ (s y) (i.removeNth v)) =
      fun y => conjBy (s y : R3 × ℍˣ).2 (γ (i.removeNth v)) from rfl,
    (hasFDerivAt_conjBy_section hs hx _).fderiv]
  rfl

theorem exists_unit_eq (t : ℝ) : ∃ u : ℍˣ, (u : ℍ) = Real.cos t • 1 - Real.sin t • quatI :=
  ⟨Units.mk0 _ fun h => by
    have h1 := congrArg (fun q : ℍ => q.re) h
    have h2 := congrArg (fun q : ℍ => q.imI) h
    simp [quatI_parts] at h1 h2
    simpa [h1, h2] using Real.cos_sq_add_sin_sq t, rfl⟩

/-- The parallel section through `(b, a)`. -/
def rotSection (b : R3) (a : ℍˣ) (y : R3) : R3 × ℍˣ :=
  (y, (exists_unit_eq (y 0 - b 0)).choose * a)

theorem rotSection_unit (b : R3) (a : ℍˣ) (y : R3) :
    ((rotSection b a y).2 : ℍ) =
      (Real.cos (y 0 - b 0) • 1 - Real.sin (y 0 - b 0) • quatI) * (a : ℍ) := by
  rw [rotSection, Units.val_mul, (exists_unit_eq _).choose_spec]

theorem isParallelSection_rotSection (b : R3) (a : ℍˣ) :
    IsParallelSection (M := R3) rotConnection univ (rotSection b a) := by
  have hcd : ContDiff ℝ ∞ fun y : R3 =>
      (Real.cos (y 0 - b 0) • (1 : ℍ) - Real.sin (y 0 - b 0) • quatI) * (a : ℍ) :=
    ((((Real.contDiff_cos (n := ∞)).comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const)).smul
      contDiff_const).sub (((Real.contDiff_sin (n := ∞)).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const)).smul contDiff_const)).mul
      contDiff_const
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ fun y : R3 => (rotSection b a y).2 := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact hcd.contMDiff.congr fun y => rotSection_unit b a y
  have hsm : ContMDiff (𝓡 3) (𝓘(ℝ, R3).prod 𝓘(ℝ, ℍ)) ∞ (rotSection b a) :=
    contMDiff_id.prodMk hu
  refine ⟨isOpen_univ, hsm.contMDiffOn, fun x _ => ⟨rfl, fun (v : R3) => ?_⟩⟩
  obtain ⟨D, hD, hfst, hsnd⟩ := hasFDerivAt_components
    ((hsm x).mdifferentiableAt (by simp))
  have hp : HasFDerivAt (fun y : R3 => y 0 - b 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).sub_const (b 0)
  have hk := ((hp.cos.smul_const (1 : ℍ)).sub (hp.sin.smul_const quatI)).mul_const' (a : ℍ)
  have h1 : (D v).1 = v :=
    congrArg (fun L : R3 →L[ℝ] R3 => L v) (hfst.unique (hasFDerivAt_id x))
  have h2 := congrArg (fun L : R3 →L[ℝ] ℍ => L v)
    (hsnd.unique (hk.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
      rotSection_unit b a y)))
  have h2' : (D v).2 = -(v 0 • quatI) * ((rotSection b a x).2 : ℍ) := by
    refine h2.trans ?_
    rw [rotSection_unit]
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    rw [← mul_assoc]
    congr 1
    ext <;> simp [quatI_parts] <;> ring
  refine (congrArg (unitsFormAt rotA (rotSection b a x)) (hD v)).trans ?_
  rw [unitsFormAt_apply, h1, h2', rotA_apply, neg_mul, mul_neg]
  simp
  rfl

theorem eq_unitFrameForm_of_isTwistedDeriv {k : ℕ} (γ : R3 [⋀^Fin k]→L[ℝ] ℍ)
    {ζ : (unitsBundle ℍ).E → R3 [⋀^Fin (k + 1)]→L[ℝ] ℍ} :
    IsTwistedDeriv rotConnection (unitFrameForm γ) ζ ↔ ζ = unitFrameForm (rotDeriv γ) := by
  refine ⟨fun h => funext fun p => ?_, fun h U s hs x hx => ?_⟩
  · have hs := isParallelSection_rotSection (p : R3 × ℍˣ).1 (p : R3 × ℍˣ).2
    have e : rotSection (p : R3 × ℍˣ).1 (p : R3 × ℍˣ).2 (p : R3 × ℍˣ).1 = (p : R3 × ℍˣ) :=
      Prod.ext rfl (Units.ext (by rw [rotSection_unit]; simp))
    have := (h univ _ hs (p : R3 × ℍˣ).1 trivial).trans (extDeriv_unitFrameForm γ hs trivial)
    rwa [e] at this
  · rw [h, extDeriv_unitFrameForm γ hs hx]

theorem orientation_hodgeStar_comp {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {n : ℕ} [Fact (Module.finrank ℝ W = n)]
    (o : Orientation ℝ W (Fin n)) {k l : ℕ} (L : ℍ →L[ℝ] ℍ) (γ : W [⋀^Fin k]→L[ℝ] ℍ) :
    o.hodgeStar l (L.compContinuousAlternatingMap γ) =
      L.compContinuousAlternatingMap (o.hodgeStar l γ) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [Orientation.hodgeStar, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
  split_ifs with h
  · simp [map_sum]
  · simp

open scoped Bundle in
set_option backward.isDefEq.respectTransparency false in
theorem hodgeStar_comp {k l : ℕ} (L : ℍ →L[ℝ] ℍ) (γ : R3 [⋀^Fin k]→L[ℝ] ℍ) (x : R3) :
    (Manifold.hodgeStar (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) l
        (fun _ : R3 => L.compContinuousAlternatingMap γ) x : R3 [⋀^Fin l]→L[ℝ] ℍ) =
      L.compContinuousAlternatingMap (Manifold.hodgeStar (Manifold.flatMetric R3)
        (Manifold.Orientation.euclidean 3) l (fun _ : R3 => γ) (0 : R3)) := by
  let _ : Bundle.RiemannianBundle (fun x : R3 => TangentSpace (𝓡 3) x) :=
    ⟨(Manifold.flatMetric R3).toRiemannianMetric⟩
  have h : (Manifold.hodgeStar (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3)
      l (fun _ : R3 => γ) x : R3 [⋀^Fin l]→L[ℝ] ℍ) = Manifold.hodgeStar (Manifold.flatMetric R3)
      (Manifold.Orientation.euclidean 3) l (fun _ : R3 => γ) 0 := rfl
  rw [← h]
  have : ∀ y : R3, Fact (Module.finrank ℝ (TangentSpace 𝓘(ℝ, R3) y) = Module.finrank ℝ R3) :=
    fun y => ⟨rfl⟩
  have : ∀ y : R3, FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, R3) y) :=
    fun y => inferInstanceAs (FiniteDimensional ℝ R3)
  simp only [Manifold.hodgeStar, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  exact orientation_hodgeStar_comp _ L _

theorem starAdjoint_unitFrameForm {k : ℕ} (l : ℕ) (γ : R3 [⋀^Fin k]→L[ℝ] ℍ) :
    starAdjoint (P := unitsBundle ℍ) (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) l
        (unitFrameForm γ) =
      unitFrameForm (Manifold.hodgeStar (Manifold.flatMetric R3)
        (Manifold.Orientation.euclidean 3) l (fun _ : R3 => γ) (0 : R3)) := by
  funext p
  exact hodgeStar_comp (conjBy (p : R3 × ℍˣ).2) γ (p : R3 × ℍˣ).1

theorem rotDeriv_const_j (u : R3) :
    rotDeriv (ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) quatJ) ![u] =
      u 0 • ((2 : ℝ) • quatK) := by
  rw [rotDeriv_apply, Fin.sum_univ_one]
  simp [commI_apply]
  ext <;> simp [quatI_parts, quatJ_parts, quatK_parts]
  left; norm_num

theorem rotDeriv_two_form_apply (γ : R3 [⋀^Fin 2]→L[ℝ] ℍ) :
    rotDeriv γ
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      commI (γ ![EuclideanSpace.single (0 + 1) 1, EuclideanSpace.single (0 + 2) 1]) := by
  rw [rotDeriv_apply, Fin.sum_univ_three]
  have e : Fin.removeNth 0 ![(EuclideanSpace.single 0 1 : R3), EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1] = ![(EuclideanSpace.single (0 + 1) 1 : R3),
        EuclideanSpace.single (0 + 2) 1] := by
    funext n
    fin_cases n <;> rfl
  rw [e]
  simp

/-- The constant `j` in the unit section of the twisted bundle has the Laplacian `4 j`. -/
theorem isTwistedLaplacian_rot_const_j (ψ : (unitsBundle ℍ).E → R3 [⋀^Fin 0]→L[ℝ] ℍ) :
    IsTwistedLaplacian rotConnection (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3)
        (unitFrameForm (ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) quatJ)) ψ ↔
      ψ = unitFrameForm (ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) ((4 : ℝ) • quatJ)) := by
  set β := rotDeriv (ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) quatJ)
  set δ := rotDeriv (Manifold.hodgeStar (Manifold.flatMetric R3)
        (Manifold.Orientation.euclidean 3) 2 (fun _ : R3 => β) (0 : R3)) with hδ
  have hv : ∀ p : (unitsBundle ℍ).E, (-1 : ℝ) ^ (0 + 1) • starAdjoint (P := unitsBundle ℍ)
      (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) 0 (unitFrameForm δ) p =
      unitFrameForm (ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) ((4 : ℝ) • quatJ)) p := by
    intro p
    rw [starAdjoint_unitFrameForm]
    ext1 v
    rw [Subsingleton.elim v ![]]
    show (-1 : ℝ) ^ (0 + 1) • conjBy _ (_ : ℍ) = conjBy _ ((4 : ℝ) • quatJ)
    erw [Manifold.hodgeStar_three_form_euclidean (fun _ : R3 => δ) 0]
    rw [hδ]
    erw [rotDeriv_two_form_apply, Manifold.hodgeStar_one_form_euclidean_basis (fun _ : R3 => β) 0 0,
      rotDeriv_const_j]
    rw [← map_smul]
    congr 1
    simp [commI_apply]
    ext <;> simp [quatI_parts, quatJ_parts, quatK_parts] <;> norm_num
  constructor
  · rintro ⟨b, hb, ζ, hζ, hψ⟩
    rw [(eq_unitFrameForm_of_isTwistedDeriv _).1 hb, starAdjoint_unitFrameForm] at hζ
    funext p
    rw [hψ p, (eq_unitFrameForm_of_isTwistedDeriv _).1 hζ]
    exact hv p
  · rintro rfl
    refine ⟨unitFrameForm β, (eq_unitFrameForm_of_isTwistedDeriv _).2 rfl, unitFrameForm δ, ?_,
      fun p => (hv p).symm⟩
    rw [starAdjoint_unitFrameForm]
    exact (eq_unitFrameForm_of_isTwistedDeriv _).2 rfl

/-! ### The pairing with a kernel -/

/-- A constant kernel of scalar coefficients. -/
def scalarKernel (φ : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ) (_ _ : (unitsBundle ℝ).E) :
    (R3 × R3) [⋀^Fin 2]→L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (ContinuousLinearMap.mul ℝ ℝ)).compContinuousAlternatingMap φ

theorem scalarKernel_apply (φ : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ) (p q : (unitsBundle ℝ).E)
    (v : Fin 2 → R3 × R3) (a b : ℝ) : scalarKernel φ p q v a b = φ v * (a * b) :=
  rfl

/-- The coordinate `xᵢ` of the second point. -/
def secondCoordinate (i : Fin 3) : (R3 × R3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ R3 R3)

/-- The two-form `dy₁ ∧ dy₂` of the second point. -/
def kernelSecond : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousAlternatingMap.ofSubsingleton ℝ (R3 × R3) ℝ (0 : Fin 1) (secondCoordinate 1))
    (ContinuousAlternatingMap.ofSubsingleton ℝ (R3 × R3) ℝ (0 : Fin 1) (secondCoordinate 2))

theorem kernelSecond_apply (a b : R3) :
    kernelSecond ![((0 : R3), a), (0, b)] = a 1 * b 2 - b 1 * a 2 := by
  simp [kernelSecond, secondCoordinate, Manifold.wedgeOneAt_apply, Fin.sum_univ_two, Fin.removeNth_apply,
    sub_eq_add_neg]

theorem kernelPairing_second_point (p q : (unitsBundle ℝ).E) :
    kernelPairing (k := 0) (scalarKernel kernelSecond)
      (baseForm fun _ : R3 => ContinuousAlternatingMap.ofSubsingleton ℝ R3 ℝ (0 : Fin 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) p q 1 ![]
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = 1 := by
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  unfold kernelPairing
  simp only [scalarKernel_apply]
  rw [hperm, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [kernelSecond_apply, baseForm, Fin.append, Fin.addCases, Equiv.swap_apply_def]
  norm_num

/-- The two-form `a ∧ b` of two covectors. -/
def wedgeTwo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V →L[ℝ] ℝ) :
    V [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) a)
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) b)

theorem wedgeTwo_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V →L[ℝ] ℝ)
    (v : Fin 2 → V) : wedgeTwo a b v = a (v 0) * b (v 1) - a (v 1) * b (v 0) := by
  simp [wedgeTwo, Manifold.wedgeOneAt_apply, Fin.sum_univ_two, Fin.removeNth_apply,
    sub_eq_add_neg]

/-- The two-form `dx₀ ∧ dy₀` of the two points. -/
def kernelMixed : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeTwo ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ R3 R3)) (secondCoordinate 0)

/-- The vectors `e₀, e₁, e₂` at the second point and `e₀` at the first. -/
def mixedFrame : Fin 4 → R3 × R3 :=
  ![(0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1), (0, EuclideanSpace.single 2 1),
    (EuclideanSpace.single 0 1, 0)]

/-- The point `y` is integrated first: `dx₀ ∧ dy₀ ∧ dy₁ ∧ dy₂` is `-1` on the standard frame at
`y` followed by `e₀` at `x`. -/
theorem kernelPairing_mixed (p q : (unitsBundle ℝ).E) :
    kernelPairing (k := 1) (scalarKernel kernelMixed)
      (baseForm fun _ : R3 => wedgeTwo (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) p q 1 ![EuclideanSpace.single 0 1]
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = -1 := by
  let a : Fin 4 → Fin 4 → ℤ := fun i j =>
    (if i = 3 ∧ j = 0 then 1 else 0) - if j = 3 ∧ i = 0 then 1 else 0
  let b : Fin 4 → Fin 4 → ℤ := fun i j =>
    (if i = 1 ∧ j = 2 then 1 else 0) - if j = 1 ∧ i = 2 then 1 else 0
  have h : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) * (a (σ 0) (σ 1) * b (σ 2) (σ 3)) =
      -4 := by decide
  have ha : ∀ i j, kernelMixed ![mixedFrame i, mixedFrame j] = ((a i j : ℤ) : ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [kernelMixed, wedgeTwo_apply, mixedFrame, secondCoordinate, a]
  have hb : ∀ i j, wedgeTwo (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ![(mixedFrame i).2, (mixedFrame j).2] =
        ((b i j : ℤ) : ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [wedgeTwo_apply, mixedFrame, b]
  have key := congrArg (fun z : ℤ => (4 : ℝ)⁻¹ * z) h
  simp only [Int.cast_sum, Int.cast_mul, ← ha, ← hb] at key
  refine Eq.trans ?_ (key.trans (by norm_num))
  have hu : ∀ i : Fin 4, Fin.append (fun j : Fin 3 => ((0 : R3),
      (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] :
        Fin 3 → R3) j)) (fun j : Fin 1 => ((![EuclideanSpace.single 0 1] : Fin 1 → R3) j, (0 : R3)))
        i = mixedFrame i := fun i => by
    fin_cases i <;> rfl
  unfold kernelPairing
  refine congrArg₂ (fun r s : ℝ => r * s) (by norm_num [Nat.factorial])
    (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  refine congrArg₂ (fun r s : ℝ => r * s) (congrArg kernelMixed ?_)
    ((one_mul _).trans (congrArg _ ?_))
  · exact congrArg₂ (fun r s => ![r, s]) (hu (σ 0)) (hu (σ 1))
  · funext j
    fin_cases j
    · exact congrArg Prod.snd (hu (σ 2))
    · exact congrArg Prod.snd (hu (σ 3))

/-! ### The propagator kernel -/

/-- The three-sphere. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The trivial bundle of the units of `R` over the three-sphere. -/
abbrev sphereBundle (R : Type) [NormedRing R] [CompleteSpace R] : PrincipalBundle.{0} Rˣ S3 :=
  PrincipalBundle.trivial S3 Rˣ

/-- The charts of the product. -/
local instance sphereBundleChartedSpace (R : Type) [NormedRing R] [CompleteSpace R] :
    ChartedSpace (ModelProd R3 R) (sphereBundle R).E :=
  inferInstanceAs (ChartedSpace (ModelProd R3 R) (S3 × Rˣ))

local instance sphereBundleIsManifold (R : Type) [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] : IsManifold ((𝓡 3).prod 𝓘(ℝ, R)) ∞ (sphereBundle R).E :=
  inferInstanceAs (IsManifold ((𝓡 3).prod 𝓘(ℝ, R)) ∞ (S3 × Rˣ))

theorem isPropagatorKernel_zero_lieAlgebra
    {hP : (sphereBundle (Fin 0 → ℝ)).IsSmooth (𝓡 3) 𝓘(ℝ, Fin 0 → ℝ)
      ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ))}
    (Θ : (sphereBundle (Fin 0 → ℝ)).flatConnections 𝓘(ℝ, Fin 0 → ℝ)
      ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) hP)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : S3 => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) S3) (B : LinearMap.BilinForm ℝ (Fin 0 → ℝ)) :
    IsPropagatorKernel Θ g o B (fun _ _ => 0) := by
  refine ⟨⟨⟨fun x y => by simp [Subsingleton.elim x y]⟩,
    fun x hx => absurd (Subsingleton.elim x 0) hx,
    fun a x y => congrArg₂ (fun u v => B u v) (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩,
    fun _ _ _ _ _ _ _ => rfl, fun U W s t _ _ p₀ => ?_, ?_⟩
  · refine (contDiffOn_const (c := 0)).congr fun z _ => ?_
    ext v a b
    rfl
  · intro k φ ψ η _ _ _ _ p ξ v q _
    have hv : η p v = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    rw [hv, map_zero, LinearMap.zero_apply]
    exact Jacobi.Diagram.isIntegralOverConfigurations_zero fun y u => by simp [kernelPairing]

theorem not_isPropagatorKernel_of_fibre_dependent
    {hP : (sphereBundle ℝ).IsSmooth (𝓡 3) 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ))}
    (Θ : (sphereBundle ℝ).flatConnections 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) hP)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : S3 => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) S3) (x : S3) :
    ¬ IsPropagatorKernel Θ g o (LinearMap.mul ℝ ℝ) (fun p _ =>
      (((p : S3 × ℝˣ).2 : ℝˣ) : ℝ) • ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (ContinuousLinearMap.mul ℝ ℝ)).compContinuousAlternatingMap kernelSecond) := by
  intro h
  have h1 := h.2.1 (Units.mk0 2 two_ne_zero) 1 ((x, 1) : S3 × ℝˣ) ((x, 1) : S3 × ℝˣ)
    ![(0, EuclideanSpace.single 1 1), (0, EuclideanSpace.single 2 1)] 1 1
  have e : kernelSecond ![((0 : R3), EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
      ((0 : R3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ))] = 1 := by
    rw [kernelSecond_apply]
    simp
  have hm : ∀ a : ℝˣ, @id ℝ (adjoint 𝓘(ℝ, ℝ) ℝˣ a (1 : ℝ)) = 1 := fun a => adjoint_real_apply a 1
  have h2 : (((1 : ℝˣ) * Units.mk0 2 two_ne_zero : ℝˣ) : ℝ) *
      (kernelSecond ![((0 : R3), EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
        ((0 : R3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ))] * (1 * 1)) =
      ((1 : ℝˣ) : ℝ) *
      (kernelSecond ![((0 : R3), EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
        ((0 : R3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ))] * (1 * 1)) := by
    refine h1.trans ?_
    show ((1 : ℝˣ) : ℝ) * (_ * ((@id ℝ (adjoint 𝓘(ℝ, ℝ) ℝˣ (Units.mk0 2 two_ne_zero) (1 : ℝ))) *
      (@id ℝ (adjoint 𝓘(ℝ, ℝ) ℝˣ 1 (1 : ℝ))))) = _
    rw [hm, hm]
    rfl
  rw [e] at h2
  norm_num at h2

/-! ### The pairing is an inner product -/

/-- The trivial bundle of the units of `ℝ` over the manifold without points. -/
abbrev emptyBundle : PrincipalBundle.{0} ℝˣ Empty :=
  PrincipalBundle.trivial Empty ℝˣ

/-- The atlas without charts. -/
local instance emptyChartedSpace : ChartedSpace R3 Empty := ChartedSpace.empty R3 Empty

/-- The charts of the product. -/
local instance emptyBundleChartedSpace : ChartedSpace (ModelProd R3 ℝ) emptyBundle.E :=
  inferInstanceAs (ChartedSpace (ModelProd R3 ℝ) (Empty × ℝˣ))

local instance emptyBundleIsManifold : IsManifold ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ emptyBundle.E :=
  inferInstanceAs (IsManifold ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (Empty × ℝˣ))

theorem isSmooth_emptyBundle :
    emptyBundle.IsSmooth (𝓡 3) 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) :=
  ⟨fun p => (p : Empty × ℝˣ).1.elim, fun b => b.elim, fun p => (p.1 : Empty × ℝˣ).1.elim⟩

/-- The only connection over the manifold without points. -/
def emptyConnection :
    emptyBundle.flatConnections 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) isSmooth_emptyBundle :=
  ⟨0, ⟨fun v => (v.1 : Empty × ℝˣ).1.elim, fun _ p => (p : Empty × ℝˣ).1.elim,
    fun p => (p : Empty × ℝˣ).1.elim⟩, fun p => (p : Empty × ℝˣ).1.elim⟩

theorem isPropagatorKernel_emptyConnection
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : Empty => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) Empty) :
    IsPropagatorKernel emptyConnection g o (LinearMap.mul ℝ ℝ) (fun _ _ => 0) :=
  ⟨⟨⟨fun x y => mul_comm x y⟩, fun x hx => mul_self_pos.2 hx,
      isAdInvariant_units_real (LinearMap.mul ℝ ℝ)⟩,
    fun _ _ p => (p : Empty × ℝˣ).1.elim, fun _ _ _ _ _ _ p₀ => p₀.1.elim,
    fun _ _ _ _ _ _ _ _ p => (p : Empty × ℝˣ).1.elim⟩

theorem not_isPropagatorKernel_zero_pairing
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : Empty => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) Empty) :
    ¬ IsPropagatorKernel emptyConnection g o 0 (fun _ _ => 0) := fun h =>
  lt_irrefl (0 : ℝ) (h.1.2.1 1 one_ne_zero)

/-! ### The product connection on the flat torus -/

/-- The flat three-torus. -/
abbrev T3 : Type := Manifold.FlatTorus 3

/-- The product bundle of the units of `ℝ` over the torus. -/
abbrev torusBundle : PrincipalBundle.{0} ℝˣ T3 := PrincipalBundle.productUnits T3 ℝ

/-- The model of the total space. -/
abbrev torusModel : ModelWithCorners ℝ (R3 × ℝ) (ModelProd R3 ℝ) := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- The product connection of the torus, a flat connection. -/
def torusConnection :
    torusBundle.flatConnections 𝓘(ℝ, ℝ) torusModel (isSmooth_productUnits T3 ℝ (𝓡 3)) :=
  ⟨productUnitsForm T3 ℝ (𝓡 3), productUnitsForm_real_mem_flatConnections (𝓡 3)⟩

/-- A form on the torus, as a family over the points of the product bundle. -/
def torusForm {k : ℕ} (α : T3 → R3 [⋀^Fin k]→L[ℝ] ℝ) (p : torusBundle.E) : R3 [⋀^Fin k]→L[ℝ] ℝ :=
  α (p : T3 × ℝˣ).1

theorem sectionForm_torusForm {k : ℕ} (α : T3 → R3 [⋀^Fin k]→L[ℝ] ℝ) {U : Set T3}
    {s : T3 → torusBundle.E} (hs : IsParallelSection torusConnection U s) {x : T3}
    (hx : x ∈ U) : sectionForm (torusForm α) s x = α x := by
  show α ((s x : T3 × ℝˣ)).1 = α x
  rw [show ((s x : T3 × ℝˣ)).1 = x from (hs.2.2 x hx).1]

theorem formInChartB_torusForm {k : ℕ} (α : T3 → R3 [⋀^Fin k]→L[ℝ] ℝ) {U : Set T3}
    {s : T3 → torusBundle.E} (hs : IsParallelSection torusConnection U s) (x₀ : T3) {z : R3}
    (hz : (extChartAt (𝓡 3) x₀).symm z ∈ U) :
    Manifold.formInChartB (𝓡 3) x₀ (sectionForm (torusForm α) s) z =
      Manifold.formInChartB (𝓡 3) x₀ α z :=
  congrArg (fun A : R3 [⋀^Fin k]→L[ℝ] ℝ => A.compContinuousLinearMap _)
    (sectionForm_torusForm α hs hz)

theorem isAdjointForm_torusForm {k : ℕ} {α : T3 → R3 [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContDiff ℝ ∞ (Manifold.FlatTorus.pullback α)) :
    IsAdjointForm torusConnection (torusForm α) := by
  refine ⟨fun a p v => (adjoint_real_apply a⁻¹ _).symm, fun U s hs x₀ => ?_⟩
  refine ((((Manifold.FlatTorus.isSmoothForm_iff α).2 hα) x₀).mono inter_subset_left).congr
    fun z hz => ?_
  exact formInChartB_torusForm α hs x₀ hz.2

theorem extDeriv_sectionForm_torusForm {k : ℕ} (α : T3 → R3 [⋀^Fin k]→L[ℝ] ℝ) {U : Set T3}
    {s : T3 → torusBundle.E} (hs : IsParallelSection torusConnection U s) {x : T3} (hx : x ∈ U) :
    Manifold.extDeriv (𝓡 3) (sectionForm (torusForm α) s) x = Manifold.extDeriv (𝓡 3) α x := by
  refine Filter.EventuallyEq.extDerivWithin_eq ?_ (formInChartB_torusForm α hs x ?_)
  · have h1 : (extChartAt (𝓡 3) x).symm ⁻¹' U ∈ 𝓝 (extChartAt (𝓡 3) x x) :=
      (continuousAt_extChartAt_symm x).preimage_mem_nhds (by
        rw [extChartAt_to_inv]
        exact hs.1.mem_nhds hx)
    exact Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds h1) fun z hz =>
      formInChartB_torusForm α hs x hz
  · rwa [extChartAt_to_inv]

theorem isParallelSection_torus_const (a : ℝˣ) :
    IsParallelSection torusConnection univ (fun x : T3 => ((x, a) : T3 × ℝˣ)) := by
  refine ⟨isOpen_univ, (contMDiff_id.prodMk contMDiff_const).contMDiffOn,
    fun x _ => ⟨rfl, fun v => ?_⟩⟩
  have h := ((hasMFDerivAt_id (I := 𝓡 3) x).prodMk
    (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) a x)).mfderiv
  have e : (mfderiv (𝓡 3) torusModel (fun y : T3 => ((y, a) : T3 × ℝˣ)) x v : R3 × ℝ) =
      (@id R3 v, 0) := by
    erw [h]
    rfl
  refine (congrArg (fun u : R3 × ℝ =>
    @id ℝ (productUnitsForm T3 ℝ (𝓡 3) ((x, a) : T3 × ℝˣ) u)) e).trans ?_
  exact mul_zero _

theorem isTwistedDeriv_torusForm_iff {k : ℕ} (α : T3 → R3 [⋀^Fin k]→L[ℝ] ℝ)
    (ζ : torusBundle.E → R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    IsTwistedDeriv torusConnection (torusForm α) ζ ↔
      ζ = torusForm (Manifold.extDeriv (𝓡 3) α) := by
  refine ⟨fun h => funext fun p => ?_, ?_⟩
  · exact (h univ _ (isParallelSection_torus_const (p : T3 × ℝˣ).2) (p : T3 × ℝˣ).1 trivial).trans
      (extDeriv_sectionForm_torusForm α (isParallelSection_torus_const _) trivial)
  · rintro rfl U s hs x hx
    rw [extDeriv_sectionForm_torusForm α hs hx]
    exact sectionForm_torusForm (Manifold.extDeriv (𝓡 3) α) hs hx

/-- The function `f` of the first coordinate, a periodic one, on the torus. -/
def firstFun (f : ℝ → ℝ) (hf : Function.Periodic f 1) (q : T3) : ℝ := hf.lift (q 0)

theorem firstFun_proj (f : ℝ → ℝ) (hf : Function.Periodic f 1) (z : R3) :
    firstFun f hf (Manifold.FlatTorus.proj z) = f (z 0) :=
  hf.lift_coe _

/-- The form `f (x₀) w` on the torus for a periodic `f` and a constant form `w`. -/
def firstForm {k : ℕ} (f : ℝ → ℝ) (hf : Function.Periodic f 1) (w : R3 [⋀^Fin k]→L[ℝ] ℝ)
    (q : T3) : R3 [⋀^Fin k]→L[ℝ] ℝ :=
  firstFun f hf q • w

theorem pullback_firstForm {k : ℕ} (f : ℝ → ℝ) (hf : Function.Periodic f 1)
    (w : R3 [⋀^Fin k]→L[ℝ] ℝ) :
    Manifold.FlatTorus.pullback (firstForm f hf w) = fun z : R3 => f (z 0) • w :=
  funext fun z => congrArg (· • w) (firstFun_proj f hf z)

theorem extDeriv_firstForm {k : ℕ} {f f' : ℝ → ℝ} (hf : Function.Periodic f 1)
    (hf' : Function.Periodic f' 1) (h : ∀ t, HasDerivAt f (f' t) t) (w : R3 [⋀^Fin k]→L[ℝ] ℝ) :
    Manifold.extDeriv (𝓡 3) (firstForm f hf w) = firstForm f' hf' (dCoord 0 w) := by
  refine Manifold.FlatTorus.pullback_injective ?_
  refine (Manifold.FlatTorus.pullback_extDeriv (d := 3) (firstForm f hf w)).trans ?_
  refine ((congrArg _root_.extDeriv (pullback_firstForm f hf w)).trans ?_).trans
    (pullback_firstForm f' hf' (dCoord 0 w)).symm
  exact extDeriv_smul_const 0 (fun x => (h (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt) w

theorem starAdjoint_torusForm {k l : ℕ} (α : T3 → R3 [⋀^Fin k]→L[ℝ] ℝ) :
    starAdjoint (P := torusBundle) (Manifold.FlatTorus.metric 3)
        (Manifold.FlatTorus.orientation 3) l (torusForm α) =
      torusForm fun q => Manifold.hodgeStar (Manifold.FlatTorus.metric 3)
        (Manifold.FlatTorus.orientation 3) l α q :=
  rfl

theorem starAdjoint_firstForm {k : ℕ} (l : ℕ) (f : ℝ → ℝ) (hf : Function.Periodic f 1)
    (w : R3 [⋀^Fin k]→L[ℝ] ℝ) :
    starAdjoint (P := torusBundle) (Manifold.FlatTorus.metric 3)
        (Manifold.FlatTorus.orientation 3) l (torusForm (firstForm f hf w)) =
      torusForm (firstForm f hf (constStar l w)) := by
  rw [starAdjoint_torusForm]
  refine congrArg torusForm (Manifold.FlatTorus.pullback_injective ?_)
  show Manifold.FlatTorus.pullback (Manifold.hodgeStar (Manifold.FlatTorus.metric 3)
    (Manifold.FlatTorus.orientation 3) l (firstForm f hf w)) = _
  refine (Manifold.FlatTorus.pullback_hodgeStar (d := 3) (firstForm f hf w)).trans ?_
  refine ((congrArg (fun A : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ => Manifold.hodgeStar
    (Manifold.flatMetric R3) (Manifold.Orientation.euclidean 3) l A)
    (pullback_firstForm f hf w)).trans ?_).trans (pullback_firstForm f hf (constStar l w)).symm
  exact hodgeStar_smul_const l (fun x : R3 => f (x 0)) w

/-- `sin (2π t)`. -/
def wave (t : ℝ) : ℝ := Real.sin (2 * Real.pi * t)

/-- `cos (2π t)`. -/
def cowave (t : ℝ) : ℝ := Real.cos (2 * Real.pi * t)

theorem periodic_wave : Function.Periodic wave 1 := fun t => by
  rw [wave, wave, mul_add, mul_one, Real.sin_add_two_pi]

theorem periodic_cowave : Function.Periodic cowave 1 := fun t => by
  rw [cowave, cowave, mul_add, mul_one, Real.cos_add_two_pi]

theorem hasDerivAt_wave (t : ℝ) : HasDerivAt wave (2 * Real.pi * cowave t) t :=
  (((hasDerivAt_id t).const_mul (2 * Real.pi)).sin).congr_deriv (by simp [cowave, mul_comm])

theorem hasDerivAt_cowave (t : ℝ) :
    HasDerivAt (fun u => 2 * Real.pi * cowave u) (-(4 * Real.pi ^ 2) * wave t) t :=
  ((((hasDerivAt_id t).const_mul (2 * Real.pi)).cos).const_mul (2 * Real.pi)).congr_deriv
    (by simp [wave]; ring)

/-- The one-form `sin (2π x₀) dx₀` on the torus. -/
def waveForm : torusBundle.E → R3 [⋀^Fin 1]→L[ℝ] ℝ :=
  torusForm (firstForm wave periodic_wave dxZero)

theorem dCoord_zero_dxZero : dCoord 0 dxZero = 0 := by
  ext v
  rw [dCoord_apply, Fin.sum_univ_two]
  show (-1 : ℝ) ^ 0 * (v 0 0 * v 1 0) + (-1 : ℝ) ^ 1 * (v 1 0 * v 0 0) = 0
  ring

theorem torusForm_firstForm_zero {k : ℕ} (f : ℝ → ℝ) (hf : Function.Periodic f 1) :
    torusForm (firstForm f hf (0 : R3 [⋀^Fin k]→L[ℝ] ℝ)) = 0 :=
  funext fun _ => smul_zero _

/-- The constant function one, as a form of degree zero. -/
def oneZero : R3 [⋀^Fin 0]→L[ℝ] ℝ := ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) 1

theorem star_dCoord_star_dxZero : constStar 0 (dCoord 0 (constStar 2 dxZero)) = oneZero := by
  obtain ⟨s0, -, -, -⟩ := constStar_values
  ext v
  rw [Subsingleton.elim v ![], s0, dCoord_apply, Fin.sum_univ_three]
  have e : Fin.removeNth 0 ![(EuclideanSpace.single 0 1 : R3), EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1] = ![(EuclideanSpace.single (0 + 1) 1 : R3),
        EuclideanSpace.single (0 + 2) 1] := by
    funext n
    fin_cases n <;> rfl
  rw [e, constStar_values.2.2.1]
  simp [oneZero, dxZero]
  exact (PiLp.single_apply 2 ℝ (0 : Fin 3) (1 : ℝ) 0).trans (if_pos rfl)

theorem dCoord_oneZero : dCoord 0 oneZero = dxZero := by
  ext v
  rw [dCoord_apply, Fin.sum_univ_one]
  show (-1 : ℝ) ^ 0 * (v 0 0 * 1) = v 0 0
  ring

theorem periodic_waveDeriv : Function.Periodic (fun t => 2 * Real.pi * cowave t) 1 := fun t =>
  congrArg (2 * Real.pi * ·) (periodic_cowave t)

/-- On the flat torus the codifferential of `sin (2π x₀) dx₀` is `-2π cos (2π x₀)`. -/
theorem isTwistedCodiff_waveForm (η : torusBundle.E → R3 [⋀^Fin 0]→L[ℝ] ℝ) :
    IsTwistedCodiff torusConnection (Manifold.FlatTorus.metric 3)
        (Manifold.FlatTorus.orientation 3) waveForm η ↔
      η = fun p => ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0)
        (-(2 * Real.pi * firstFun cowave periodic_cowave (p : T3 × ℝˣ).1)) := by
  have hv : ∀ p : torusBundle.E, (-1 : ℝ) ^ (0 + 1) • starAdjoint (P := torusBundle)
      (Manifold.FlatTorus.metric 3) (Manifold.FlatTorus.orientation 3) 0
      (torusForm (firstForm _ periodic_waveDeriv (dCoord 0 (constStar 2 dxZero)))) p =
      ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0)
        (-(2 * Real.pi * firstFun cowave periodic_cowave (p : T3 × ℝˣ).1)) := fun p => by
    obtain ⟨z, hz⟩ := Manifold.FlatTorus.proj_surjective (p : T3 × ℝˣ).1
    rw [starAdjoint_firstForm, star_dCoord_star_dxZero]
    ext v
    show (-1 : ℝ) ^ (0 + 1) * (firstFun _ periodic_waveDeriv (p : T3 × ℝˣ).1 * 1) = -(_)
    rw [← hz, firstFun_proj, firstFun_proj]
    ring
  have hs : starAdjoint (P := torusBundle) (Manifold.FlatTorus.metric 3)
      (Manifold.FlatTorus.orientation 3) 2 waveForm =
      torusForm (firstForm wave periodic_wave (constStar 2 dxZero)) :=
    starAdjoint_firstForm _ _ _ _
  constructor
  · rintro ⟨ζ, hζ, hη⟩
    rw [hs, isTwistedDeriv_torusForm_iff, extDeriv_firstForm _ periodic_waveDeriv hasDerivAt_wave]
      at hζ
    subst hζ
    exact funext fun p => (hη p).trans (hv p)
  · rintro rfl
    refine ⟨torusForm (firstForm _ periodic_waveDeriv (dCoord 0 (constStar 2 dxZero))), ?_,
      fun p => (hv p).symm⟩
    rw [hs, isTwistedDeriv_torusForm_iff, extDeriv_firstForm _ periodic_waveDeriv hasDerivAt_wave]

theorem isTwistedCodiff_zero (k : ℕ) :
    IsTwistedCodiff torusConnection (Manifold.FlatTorus.metric 3)
      (Manifold.FlatTorus.orientation 3)
      (0 : torusBundle.E → R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ) 0 := by
  have hs : ∀ {m : ℕ} (l : ℕ), starAdjoint (P := torusBundle) (Manifold.FlatTorus.metric 3)
      (Manifold.FlatTorus.orientation 3) l (0 : torusBundle.E → R3 [⋀^Fin m]→L[ℝ] ℝ) = 0 :=
    fun l => funext fun p => congrFun (map_zero (Manifold.hodgeStar (Manifold.FlatTorus.metric 3)
      (Manifold.FlatTorus.orientation 3) l)) _
  refine ⟨0, ?_, fun p => ?_⟩
  · rw [hs, show (0 : torusBundle.E → R3 [⋀^Fin (2 - k)]→L[ℝ] ℝ) =
      torusForm (firstForm wave periodic_wave 0) from (torusForm_firstForm_zero _ _).symm,
      isTwistedDeriv_torusForm_iff, extDeriv_firstForm _ periodic_waveDeriv hasDerivAt_wave]
    have h0 : dCoord 0 (0 : R3 [⋀^Fin (2 - k)]→L[ℝ] ℝ) = 0 := by
      ext v
      simp [dCoord_apply]
    rw [h0, torusForm_firstForm_zero]
  · rw [hs]
    exact (smul_zero _).symm

/-- On the flat torus `sin (2π x₀) dx₀` is an eigenform of the Laplacian, of eigenvalue `4π²`. -/
theorem isTwistedLaplacian_waveForm :
    IsTwistedLaplacian torusConnection (Manifold.FlatTorus.metric 3)
      (Manifold.FlatTorus.orientation 3) waveForm ((4 * Real.pi ^ 2) • waveForm) := by
  have hg : Function.Periodic (fun t => -(2 * Real.pi * cowave t)) 1 := fun t =>
    congrArg Neg.neg (periodic_waveDeriv t)
  have hg' : Function.Periodic (fun t => 4 * Real.pi ^ 2 * wave t) 1 := fun t =>
    congrArg (4 * Real.pi ^ 2 * ·) (periodic_wave t)
  have ha : (fun p : torusBundle.E => ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0)
        (-(2 * Real.pi * firstFun cowave periodic_cowave (p : T3 × ℝˣ).1))) =
      torusForm (firstForm _ hg oneZero) := funext fun p => by
    obtain ⟨z, hz⟩ := Manifold.FlatTorus.proj_surjective (p : T3 × ℝˣ).1
    ext v
    show -(_) = firstFun _ hg (p : T3 × ℝˣ).1 * 1
    rw [← hz, firstFun_proj, firstFun_proj, mul_one]
  refine ⟨_, 0, torusForm (firstForm _ hg' dxZero), 0, (isTwistedCodiff_waveForm _).2 ha.symm,
    ?_, ?_, isTwistedCodiff_zero 1, ?_⟩
  · rw [waveForm, isTwistedDeriv_torusForm_iff,
      extDeriv_firstForm _ periodic_waveDeriv hasDerivAt_wave, dCoord_zero_dxZero,
      torusForm_firstForm_zero]
  · rw [isTwistedDeriv_torusForm_iff, extDeriv_firstForm _ hg'
      (show ∀ t, HasDerivAt (fun u => -(2 * Real.pi * cowave u)) (4 * Real.pi ^ 2 * wave t) t from
        fun t => (hasDerivAt_cowave t).neg.congr_deriv (by ring)), dCoord_oneZero]
  · rw [add_zero]
    funext p
    obtain ⟨z, hz⟩ := Manifold.FlatTorus.proj_surjective (p : T3 × ℝˣ).1
    show (4 * Real.pi ^ 2) • (firstFun wave periodic_wave (p : T3 × ℝˣ).1 • dxZero) =
      firstFun _ hg' (p : T3 × ℝˣ).1 • dxZero
    rw [← hz, firstFun_proj, firstFun_proj, smul_smul]

/-- A constant kernel of scalar coefficients on the torus. -/
def torusKernel (φ : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ) (_ _ : torusBundle.E) :
    (R3 × R3) [⋀^Fin 2]→L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (ContinuousLinearMap.mul ℝ ℝ)).compContinuousAlternatingMap φ

/-- The frame of the coordinate vectors. -/
def coordFrame (i : Fin 3) : R3 := EuclideanSpace.single i 1

theorem kernelPairing_torusKernel (φ : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ) (f : ℝ → ℝ)
    (hf : Function.Periodic f 1) (p q : torusBundle.E) :
    kernelPairing (k := 0) (torusKernel φ) (torusForm (firstForm f hf dxZero)) p q 1 ![] coordFrame =
      firstFun f hf (q : T3 × ℝˣ).1 *
        kernelPairing (k := 0) (torusKernel φ) (torusForm fun _ => dxZero) p q 1 ![] coordFrame := by
  simp only [kernelPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [torusKernel, torusForm, firstForm]
  ring

theorem kernelPairing_torusKernel_const (φ : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ) (p q p' q' : torusBundle.E) :
    kernelPairing (k := 0) (torusKernel φ) (torusForm fun _ => dxZero) p q 1 ![] coordFrame =
      kernelPairing (k := 0) (torusKernel φ) (torusForm fun _ => dxZero) p' q' 1 ![] coordFrame :=
  rfl

theorem integral_torus_density {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hc : Continuous f)
    {F : (Fin 1 → T3) → (Fin 1 × Fin 3 → R3) → ℝ}
    (hF : ∀ x, F x (fun a => EuclideanSpace.single a.2 1) = firstFun f hf (x 0)) (r : ℝ) :
    Jacobi.Diagram.IsIntegralOverConfigurations (Manifold.FlatTorus.orientation 3) F r ↔
      r = ∫ z in {z : R3 | ∀ i, z i ∈ Ico (0 : ℝ) 1}, f (z 0) := by
  have hvol : volThree (fun i => EuclideanSpace.single i (1 : ℝ)) = 1 := by
    rw [show (fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : R3)) =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] by
      funext i; fin_cases i <;> rfl, volThree, constStar_values.2.2.2]
    rfl
  have hp : Manifold.FlatTorus.pullback (firstForm f hf volThree) = fun z : R3 => f (z 0) • volThree :=
    pullback_firstForm f hf volThree
  rw [Jacobi.Diagram.isIntegralOverConfigurations_flatTorus_iff (α := firstForm f hf volThree)
    (by
      rw [hp]
      exact (hc.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).smul
        continuous_const) (fun x => ?_) r]
  · refine Eq.congr_right (MeasureTheory.setIntegral_congr_fun
      (Manifold.measurableSet_unitCube 3) fun z _ => ?_)
    refine (congrArg (fun A : R3 → R3 [⋀^Fin 3]→L[ℝ] ℝ => A z fun i => EuclideanSpace.single i 1)
      hp).trans ?_
    show f (z 0) * volThree _ = f (z 0)
    rw [hvol, mul_one]
  · rw [hF]
    show _ = firstFun f hf (x 0) * volThree _
    rw [hvol, mul_one]

/-- On the torus with its standard orientation the pairing of the constant kernel `dy₁ ∧ dy₂`
with the form `dx₀` has integral one. -/
theorem isIntegralOverConfigurations_kernelPairing (p : torusBundle.E) (q : T3 → torusBundle.E)
    (r : ℝ) :
    Jacobi.Diagram.IsIntegralOverConfigurations (Manifold.FlatTorus.orientation 3)
        (fun (y : Fin 1 → T3) (u : Fin 1 × Fin 3 → R3) =>
          kernelPairing (k := 0) (torusKernel kernelSecond) (torusForm fun _ => dxZero) p (q (y 0))
            1 ![] fun i => u (0, i)) r ↔ r = 1 := by
  have h1 : Function.Periodic (fun _ : ℝ => (1 : ℝ)) 1 := fun _ => rfl
  rw [integral_torus_density h1 continuous_const (fun x => ?_) r]
  · rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def,
      Manifold.volume_unitCube, ENNReal.toReal_one, one_smul]
  · obtain ⟨z, hz⟩ := Manifold.FlatTorus.proj_surjective (x 0)
    rw [← hz, firstFun_proj]
    show kernelPairing (k := 0) (torusKernel kernelSecond) (torusForm fun _ => dxZero) p _ 1
      ![] coordFrame = (1 : ℝ)
    rw [show coordFrame = ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1] by funext i; fin_cases i <;> rfl]
    exact kernelPairing_second_point ((0, 1) : R3 × ℝˣ) ((0, 1) : R3 × ℝˣ)

/-- No constant kernel is a propagator of the product connection on the flat torus: paired with
the eigenform `sin (2π x₀) dx₀` it has integral zero, but the codifferential is not zero. -/
theorem not_isPropagatorKernel_torusKernel (φ : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ) :
    ¬ IsPropagatorKernel torusConnection (Manifold.FlatTorus.metric 3)
      (Manifold.FlatTorus.orientation 3) (LinearMap.mul ℝ ℝ) (torusKernel φ) := by
  intro h
  have hsm : ContDiff ℝ ∞ (Manifold.FlatTorus.pullback (firstForm wave periodic_wave dxZero)) := by
    rw [pullback_firstForm]
    exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul contDiff_const
  have hg : Function.Periodic (fun t => 4 * Real.pi ^ 2 * wave t) 1 := fun t =>
    congrArg (4 * Real.pi ^ 2 * ·) (periodic_wave t)
  have hψ : (4 * Real.pi ^ 2) • waveForm = torusForm (firstForm _ hg dxZero) := funext fun p => by
    obtain ⟨z, hz⟩ := Manifold.FlatTorus.proj_surjective (p : T3 × ℝˣ).1
    show (4 * Real.pi ^ 2) • (firstFun wave periodic_wave (p : T3 × ℝˣ).1 • dxZero) =
      firstFun _ hg (p : T3 × ℝˣ).1 • dxZero
    rw [← hz, firstFun_proj, firstFun_proj, smul_smul]
  have hψs : IsAdjointForm torusConnection ((4 * Real.pi ^ 2) • waveForm) := by
    rw [hψ]
    refine isAdjointForm_torusForm ?_
    rw [pullback_firstForm]
    exact ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul contDiff_const
  let q : T3 → torusBundle.E := fun y => ((y, 1) : T3 × ℝˣ)
  have hI := h.2.2.2 0 waveForm _ _ (isAdjointForm_torusForm hsm) hψs isTwistedLaplacian_waveForm
    ((isTwistedCodiff_waveForm _).2 rfl) ((Manifold.FlatTorus.proj 0, 1) : T3 × ℝˣ) 1 ![] q
    fun _ => rfl
  have hc : Function.Periodic (fun t => 4 * Real.pi ^ 2 * wave t *
      kernelPairing (k := 0) (torusKernel φ) (torusForm fun _ => dxZero)
        (q (Manifold.FlatTorus.proj 0)) (q (Manifold.FlatTorus.proj 0)) 1 ![] coordFrame) 1 :=
    fun t => congrArg (· * _) (hg t)
  rw [integral_torus_density hc (by unfold wave; fun_prop) (fun x => ?_)] at hI
  · have hhalf : ∫ z in {z : R3 | ∀ i, z i ∈ Ico (0 : ℝ) 1}, wave (z 0) = 0 := by
      have h2 := Manifold.setIntegral_unitCube_comp_add (fun z : R3 => wave (z 0))
        (fun z j => by
          fin_cases j <;> simp
          exact periodic_wave (z 0)) (EuclideanSpace.single 0 (1 / 2))
      have h3 : (fun z : R3 => wave ((z + EuclideanSpace.single 0 (1 / 2) : R3) 0)) =
          fun z => -wave (z 0) := by
        funext z
        simp [wave, mul_add]
        rw [show 2 * Real.pi * 2⁻¹ = Real.pi by ring, Real.sin_add_pi]
      simp only [h3, MeasureTheory.integral_neg] at h2
      linarith
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, hhalf] at hI
    simp only [mul_zero, zero_mul] at hI
    have h4 : (-(2 * Real.pi * firstFun cowave periodic_cowave (Manifold.FlatTorus.proj 0)) : ℝ) *
        1 = 0 := hI
    rw [firstFun_proj] at h4
    simp [cowave, Real.pi_ne_zero] at h4
  · show kernelPairing (torusKernel φ) ((4 * Real.pi ^ 2) • waveForm) _ (q (x 0)) 1 ![] coordFrame = _
    rw [hψ, kernelPairing_torusKernel]
    obtain ⟨z, hz⟩ := Manifold.FlatTorus.proj_surjective (x 0)
    show firstFun _ hg (x 0) * _ = _
    rw [← hz, firstFun_proj, firstFun_proj]
    rfl

/-! ### A propagator as the kernel of `d* Δ⁻¹` -/

section Kernel

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : PrincipalBundle.{0} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

omit [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem exists_fibre_choice : ∃ q : M → P.E, ∀ y, P.proj (q y) = y := by
  choose e he _ using P.exists_trivialization
  exact ⟨fun x => (e x).toOpenPartialHomeomorph.symm (x, 1), fun x =>
    (e x).proj_symm_apply' (he x)⟩

/-- A propagator makes `d* Δ⁻¹` a well-defined operator: two solutions of `Δ φ = ψ` have the
same codifferential. -/
theorem isPropagatorKernel_codiff_eq (h : IsPropagatorKernel Θ g o B L) {k : ℕ}
    {φ φ' ψ : P.E → R3 [⋀^Fin (k + 1)]→L[ℝ] E} {η η' : P.E → R3 [⋀^Fin k]→L[ℝ] E}
    (hφ : IsAdjointForm Θ φ) (hφ' : IsAdjointForm Θ φ') (hψ : IsAdjointForm Θ ψ)
    (hd : IsTwistedLaplacian Θ g o φ ψ) (hd' : IsTwistedLaplacian Θ g o φ' ψ)
    (hc : IsTwistedCodiff Θ g o φ η) (hc' : IsTwistedCodiff Θ g o φ' η') : η = η' := by
  funext p
  refine ContinuousAlternatingMap.ext fun v => sub_eq_zero.1 ?_
  obtain ⟨q, hq⟩ := exists_fibre_choice (P := P)
  by_contra hne
  have h1 := h.2.2.2 k φ ψ η hφ hψ hd hc p (η p v - η' p v) v q hq
  have h2 := h.2.2.2 k φ' ψ η' hφ' hψ hd' hc' p (η p v - η' p v) v q hq
  have h3 := h1.unique h2
  exact (h.1.2.1 _ hne).ne' (by rw [LinearMap.BilinForm.sub_left, h3, sub_self])

/-- When `Δ` is invertible on smooth forms of positive degree, with inverse `S`, a propagator is
a kernel of the operator `ψ ↦ d* (S ψ)`, and conversely. -/
theorem isPropagatorKernel_iff_of_inverse
    (S : {k : ℕ} → (P.E → R3 [⋀^Fin (k + 1)]→L[ℝ] E) → (P.E → R3 [⋀^Fin (k + 1)]→L[ℝ] E))
    (hS : ∀ (k : ℕ) (ψ : P.E → R3 [⋀^Fin (k + 1)]→L[ℝ] E), IsAdjointForm Θ ψ →
      IsAdjointForm Θ (S ψ) ∧ IsTwistedLaplacian Θ g o (S ψ) ψ)
    (hS' : ∀ (k : ℕ) (φ ψ : P.E → R3 [⋀^Fin (k + 1)]→L[ℝ] E), IsAdjointForm Θ φ →
      IsTwistedLaplacian Θ g o φ ψ → S ψ = φ) :
    IsPropagatorKernel Θ g o B L ↔
      (LinearMap.IsSymm B ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B) ∧
      (∀ (a b : G) (p q : P.E) (v : Fin 2 → R3 × R3) (ξ ζ : E), L (op a • p) (op b • q) v ξ ζ =
        L p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ)) ∧
      (∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
        ∀ p₀ : M × M, ContDiffOn ℝ ∞
          (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
            (kernelSectionForm L s t))
          ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
            (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
              {z | z.1 ∈ U ∧ z.2 ∈ W ∧ z.1 ≠ z.2})) ∧
      ∀ (k : ℕ) (ψ : P.E → R3 [⋀^Fin (k + 1)]→L[ℝ] E) (η : P.E → R3 [⋀^Fin k]→L[ℝ] E),
        IsAdjointForm Θ ψ → IsTwistedCodiff Θ g o (S ψ) η →
          ∀ (p : P.E) (ξ : E) (v : Fin k → R3) (q : M → P.E), (∀ y, P.proj (q y) = y) →
            Jacobi.Diagram.IsIntegralOverConfigurations o
              (fun (y : Fin 1 → M) (u : Fin 1 × Fin 3 → R3) =>
                kernelPairing L ψ p (q (y 0)) ξ v fun i => u (0, i))
              (B (η p v) ξ) := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, fun k ψ η hψ hη => ?_⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, fun k φ ψ η hφ hψ hd hη => ?_⟩⟩
  · exact h.2.2.2 k (S ψ) ψ η (hS k ψ hψ).1 hψ (hS k ψ hψ).2 hη
  · exact h.2.2.2 k ψ η hψ ((hS' k φ ψ hφ hd).symm ▸ hη)

/-- For a compact group, the integral identity determines a propagator at every pair of distinct
points as soon as every form of positive degree is a Laplacian: two propagators agree there. -/
theorem isPropagatorKernel_unique [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
    {L' : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hex : ∀ (k : ℕ) (ψ : P.E → R3 [⋀^Fin (k + 1)]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    (h : IsPropagatorKernel Θ g o B L) (h' : IsPropagatorKernel Θ g o B L') {p q : P.E}
    (hpq : P.proj p ≠ P.proj q) : L' p q = L p q :=
  AxelrodSinger.eq_of_isPropagatorKernel hex h h' hpq

/-- Non-example: so, where the Laplacian is surjective, no second family that differs from a
propagator off the diagonal is one. -/
theorem not_isPropagatorKernel_of_ne [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
    {L' : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hex : ∀ (k : ℕ) (ψ : P.E → R3 [⋀^Fin (k + 1)]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    (h : IsPropagatorKernel Θ g o B L) {p q : P.E} (hpq : P.proj p ≠ P.proj q)
    (hne : L' p q ≠ L p q) : ¬ IsPropagatorKernel Θ g o B L' := fun h' =>
  hne (isPropagatorKernel_unique hex h h' hpq)

open AxelrodSinger in
/-- Non-example: around an acyclic connection of a compact group with a section of `ad P` that is
not zero the zero family is no propagator: `d* Δ⁻¹` is not the zero operator. -/
theorem not_isPropagatorKernel_zero [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hΘ : IsAcyclic Θ) {η : P.E → R3 [⋀^Fin 0]→L[ℝ] E} (hη : IsAdjointForm Θ η) (hne : η ≠ 0) :
    ¬ IsPropagatorKernel Θ g o B 0 := fun h => by
  obtain ⟨u, ⟨hu, hb⟩, -⟩ := existsUnique_isTwistedLaplacian (g := g) (o := o) hB hΘ hη
  obtain ⟨b, hdb, hc⟩ := hb
  have hba : IsAdjointForm Θ b := isAdjointForm_of_isTwistedDeriv hu hdb
  obtain ⟨ψ, hψ⟩ := exists_isTwistedLaplacian g o hba
  obtain ⟨q, hq⟩ := exists_fibre_choice (P := P)
  refine hne (funext fun p => ContinuousAlternatingMap.ext fun v => ?_)
  by_contra hv
  have h1 := h.2.2.2 0 b ψ η hba (isAdjointForm_of_isTwistedLaplacian hba hψ) hψ hc p
    (η p v) v q hq
  have h2 : B (η p v) (η p v) = 0 := h1.unique
    (Jacobi.Diagram.isIntegralOverConfigurations_zero fun _ _ => by simp [kernelPairing])
  exact (hB.2.1 _ hv).ne' h2

open AxelrodSinger in
/-- Around an acyclic connection of a compact group a propagator is closed off the diagonal, when
read in parallel sections. -/
theorem isPropagatorKernel_extDeriv_eq_zero [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
    (hΘ : IsAcyclic Θ) (h : IsPropagatorKernel Θ g o B L) {U W : Set M} {s t : M → P.E}
    (hs : IsParallelSection Θ U s) (ht : IsParallelSection Θ W t) {z : M × M} (hx : z.1 ∈ U)
    (hy : z.2 ∈ W) (hne : z.1 ≠ z.2) :
    Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
      (kernelSectionForm L s t) z = 0 :=
  extDeriv_kernelSectionForm_eq_zero h
    (fun _ hψ => (existsUnique_isTwistedLaplacian ⟨⟨h.1.1.eq⟩, h.1.2⟩ hΘ hψ).exists)
    hs ht hx hy hne

end Kernel

/-! ### A compact acyclic example -/

section HalfTwist

open Gauge.AxelrodSinger

theorem isOrthonormalFraming_torus :
    IsOrthonormalFraming (Manifold.FlatTorus.metric 3) (Manifold.FlatTorus.orientation 3)
      (fun _ : Manifold.FlatTorus 3 => LinearEquiv.refl ℝ R3) where
  smooth := Manifold.FlatTorus.isLocalFrameOn_torusFrame
  inner _ _ _ := rfl
  positive _ := DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := R3)
    (Fin (Module.finrank ℝ R3))) _

/-- Example: a compact manifold and a compact group with a Lie algebra that is not zero and an
acyclic connection, with sections of `ad P` that are not zero: on the three-torus the holonomy
around the first circle acts on the Lie algebra by `-1`. -/
theorem isAcyclic_halfTwistTorus :
    IsAcyclic HalfTwistTorus.connection ∧ Nontrivial (HalfTwistTorus.R1 × HalfTwistTorus.E₀) ∧
      ∃ η : HalfTwistTorus.bundle.E → R3 [⋀^Fin 0]→L[ℝ] (HalfTwistTorus.R1 × HalfTwistTorus.E₀),
        IsAdjointForm HalfTwistTorus.connection η ∧ η ≠ 0 :=
  ⟨HalfTwistTorus.isAcyclic_connection, inferInstance, HalfTwistTorus.exists_nonzero_section⟩

/-- Example: there the Laplacian is invertible on the forms of every degree and `d* Δ⁻¹` has a
kernel, which is not the zero family. -/
theorem exists_isPropagatorKernel_halfTwistTorus :
    (∀ (k : ℕ) (ψ : HalfTwistTorus.bundle.E →
        R3 [⋀^Fin k]→L[ℝ] (HalfTwistTorus.R1 × HalfTwistTorus.E₀)),
      IsAdjointForm HalfTwistTorus.connection ψ →
        ∃! φ, IsAdjointForm HalfTwistTorus.connection φ ∧
          IsTwistedLaplacian HalfTwistTorus.connection (Manifold.FlatTorus.metric 3)
            (Manifold.FlatTorus.orientation 3) φ ψ) ∧
      ∃ L, IsPropagatorKernel HalfTwistTorus.connection (Manifold.FlatTorus.metric 3)
          (Manifold.FlatTorus.orientation 3) HalfTwistTorus.adInnerForm L ∧ L ≠ 0 := by
  have hB := HalfTwistTorus.adInnerForm_innerProduct
  have hΘ := HalfTwistTorus.isAcyclic_connection
  refine ⟨fun k ψ hψ => existsUnique_isTwistedLaplacian hB hΘ hψ, ?_⟩
  obtain ⟨L, ρ, hL, -⟩ :=
    exists_isPropagatorKernel_isPolarKernel hB hΘ isOrthonormalFraming_torus
  refine ⟨L, hL, fun h0 => ?_⟩
  obtain ⟨η, hη, hne⟩ := HalfTwistTorus.exists_nonzero_section
  exact not_isPropagatorKernel_zero hB hΘ hη hne (h0 ▸ hL)

end HalfTwist

/-! ### A compact example with a structure group that is not abelian -/

section UnitQuaternions

open StatementNotions.Berger StatementNotions.AxelrodSinger AxelrodSinger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

set_option maxSynthPendingDepth 3 in
/-- Example: over a quotient of the three-sphere there is an acyclic flat connection with the unit
quaternions as structure group, and `d* Δ⁻¹` has a kernel, which is not the zero family. -/
theorem exists_isPropagatorKernel_unitQuaternions :
    ∃ (X : FramedFlatBundle (𝓡 3) (Metric.sphere (0 : ℍ) 1))
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (B : LinearMap.BilinForm ℝ R3)
      (L : X.bundle.E → X.bundle.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (R3 →L[ℝ] R3 →L[ℝ] ℝ)),
      IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ ∧
      IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation B L ∧ L ≠ 0 := by
  have : Finite (dihedral 1) := finite_dihedral one_ne_zero
  have hu : IsHolonomyMap (dihedral 1) id := ⟨contMDiff_id, fun _ _ _ => rfl⟩
  have hΘ := isAcyclic_flatBundle (dihedral 1) hu fun a ha => by
    have h1 : !₂[-a 0, a 1, -a 2] = a := (turn_unitJ a).symm.trans (ha _ (unitJ_mem_dihedral 1))
    have h2 : turn (circle (Real.pi / 2)) a = a :=
      ha _ (circle_mem_dihedral_iff.2 ⟨1, by push_cast; ring⟩)
    have h3 : a 0 = 0 := by simpa [neg_eq_self] using congrArg (fun a : R3 => a 0) h1
    have h4 : a 2 = 0 := by simpa [neg_eq_self] using congrArg (fun a : R3 => a 2) h1
    have h5 : a = a 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [h3, h4]
    rw [h5, map_smul, turn_circle_one] at h2
    have h6 : a 1 = 0 := by
      simpa [mul_div_cancel₀, neg_eq_self] using congrArg (fun a : R3 => a 1) h2
    rw [h5, h6, zero_smul]
  obtain ⟨g, τ, hτ, -⟩ := exists_quotientMetric (dihedral 1) (preservesFibre_dihedral 1) one_pos
  obtain ⟨L, ρ, hL, hp⟩ := exists_isPropagatorKernel_isPolarKernel bilin_props hΘ hτ
  refine ⟨flatBundle (dihedral 1) hu, g, bilin, L, hΘ, hL, fun h0 => ?_⟩
  let X := flatBundle (dihedral 1) hu
  obtain ⟨U, s, -, hU, hs, -⟩ := exists_isParallelSection (hP := X.isSmooth)
    ⟨X.form, X.mem_connections, X.isFlat⟩ (parallelLift (dihedral 1) hu 1) isOpen_univ
    (Set.mem_univ _)
  obtain ⟨u, v, w, -, h⟩ := exists_polarExtension_ne_zero hτ hp (L := 0)
    (fun p q _ => by rw [h0]) hs hU
  exact h 0 continuousOn_const (fun q _ _ => rfl) (EuclideanSpace.single 0 1)
    (bilin_props.2.1 _ (by simp)).ne' rfl

end UnitQuaternions

end Gauge.AdjointFormSanity

end
