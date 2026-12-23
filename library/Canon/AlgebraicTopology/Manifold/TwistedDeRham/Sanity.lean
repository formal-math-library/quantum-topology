import Canon.AlgebraicTopology.Manifold.TwistedDeRham
import Canon.Lemmas.Manifold.OrientationTwistedDeRham.Cohomology
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.RelativeCohomology.MoebiusBundle
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Tests for the twisted de Rham complex

* The twist: reversing the fibre coordinates of a linear chart of a bundle of rank `n` multiplies
  the real form of a twisted form by `(-1) ^ n`, so for a bundle of odd rank a form whose real
  form is blind to the reversal vanishes there.
* The complex: the differential is the exterior derivative in every linear chart and squares to
  zero; the terms vanish above the dimension; with a global frame the complex is the de Rham
  complex.
* An example, the tangent bundle of the real line: the twisted function with real form `f` is in
  the complex exactly when `f` is smooth, so `|x|` gives none; the differential of `x ^ 2` at `3`
  is `6`; the differential is not zero in degree zero and is zero in degree one.
* Integration: a top form twisted by `o(TM)` is a density, changing by the absolute value of
  the determinant; on the line its integral survives linear changes of coordinate, the reversal
  included, and vanishes on differentials of compactly supported functions.
* The Möbius bundle over the circle: no twisted function other than zero is closed.
* In degree one on the plane, the differential of `x dy` takes the value `1` on the unit square.
-/

namespace TwistedDeRham.Tests

noncomputable section

open Bundle Module Set Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] {k n : ℕ}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] in
/-- Reversing the fibre coordinates of a linear chart of rank `n` gives a linear chart. -/
theorem isLinearChart_neg {e : Trivialization (Fin n → ℝ) (π F V)} (he : IsLinearChart F V e) :
    IsLinearChart F V (e.transFiberHomeomorph (Homeomorph.neg (Fin n → ℝ))) :=
  fun x hx => ⟨fun v w => by
    show -(e ⟨x, v + w⟩).2 = -(e ⟨x, v⟩).2 + -(e ⟨x, w⟩).2
    rw [(he x hx).map_add, neg_add], fun c v => by
    show -(e ⟨x, c • v⟩).2 = c • -(e ⟨x, v⟩).2
    rw [(he x hx).map_smul, smul_neg]⟩

/-- The twist by `o(V)`: in the chart with reversed fibre coordinates the real form is
`(-1) ^ n` times the real form in the chart. -/
theorem formInChart_neg {e : Trivialization (Fin n → ℝ) (π F V)} (he : IsLinearChart F V e)
    (σ : twistedForms I F V k) {x : M} (hx : x ∈ e.baseSet) :
    orientationFormInChart I (isLinearChart_neg F V he) σ.1 x =
      ((-1 : ℝ) ^ n) • orientationFormInChart I he σ.1 x := by
  have hx' : x ∈ (e.transFiberHomeomorph (Homeomorph.neg (Fin n → ℝ))).baseSet := hx
  have hM : IsLinearChart.changeMatrix e
      (e.transFiberHomeomorph (Homeomorph.neg (Fin n → ℝ))) x = -1 := by
    ext i j
    have h : (e.transFiberHomeomorph (Homeomorph.neg (Fin n → ℝ))).toOpenPartialHomeomorph.symm
        (x, Pi.single j 1) = e.toOpenPartialHomeomorph.symm (x, -Pi.single j 1) := rfl
    rw [IsLinearChart.changeMatrix, h, e.apply_symm_apply' hx, Matrix.neg_apply, Matrix.one_apply]
    show (-(Pi.single j 1 : Fin n → ℝ)) i = _
    rw [Pi.neg_apply, Pi.single_apply]
  rw [orientationFormInChart_eq_sign_smul I he (isLinearChart_neg F V he) hx hx' σ.1,
    IsLinearChart.det_frameAt, hM, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, Real.sign_one]
  · rw [h.neg_one_pow, Real.sign_neg, Real.sign_one]

/-- A near miss: for a bundle of odd rank, a twisted form whose real form does not change when
the fibre coordinates are reversed vanishes there. -/
theorem eq_zero_of_formInChart_neg_eq {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e) (hn : Odd n) (σ : twistedForms I F V k) {x : M}
    (hx : x ∈ e.baseSet)
    (h : orientationFormInChart I (isLinearChart_neg F V he) σ.1 x =
      orientationFormInChart I he σ.1 x) :
    orientationFormInChart I he σ.1 x = 0 := by
  rw [formInChart_neg I F V he σ hx, hn.neg_one_pow, neg_one_smul] at h
  ext v
  have hv : -(orientationFormInChart I he σ.1 x v) = orientationFormInChart I he σ.1 x v :=
    congrArg (fun a => a v) h
  show orientationFormInChart I he σ.1 x v = 0
  linarith

/-- In every linear chart the differential is the exterior derivative of the real form. -/
theorem formInChart_twistedExtDeriv {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e) (σ : twistedForms I F V k) {x : M} (hx : x ∈ e.baseSet) :
    orientationFormInChart I he (twistedExtDeriv I F V k σ).1 x =
      Manifold.extDeriv I (orientationFormInChart I he σ.1) x :=
  orientationFormInChart_orientationExtDeriv I F V he σ.1 hx

/-- The differential squares to zero. -/
theorem twistedExtDeriv_twistedExtDeriv (σ : twistedForms I F V k) :
    twistedExtDeriv I F V (k + 1) (twistedExtDeriv I F V k σ) = 0 :=
  Subtype.ext (orientationExtDeriv_orientationExtDeriv I σ.2)

/-- The complex stops at the dimension of the manifold. -/
theorem twistedForms_eq_zero_of_finrank_lt [FiniteDimensional ℝ E] (hk : finrank ℝ E < k)
    (σ : twistedForms I F V k) : σ = 0 := by
  refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hdep : ¬ LinearIndependent ℝ v := fun h => by
    have h' : Fintype.card (Fin k) ≤ finrank ℝ (TangentSpace I x) := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at h'
    exact absurd (show k ≤ finrank ℝ E from h') (not_le.2 hk)
  exact (σ.1 x).toAlternatingMap.map_linearDependent v hdep

/-- With a global frame the complex is the de Rham complex: taking real forms in the frame is a
linear isomorphism in each degree, and it carries the differential to the exterior derivative. -/
theorem exists_linearEquiv_smoothForms {e : Trivialization (Fin n → ℝ) (π F V)}
    (he : IsLinearChart F V e) (hbase : e.baseSet = univ) :
    ∃ φ : ∀ k, twistedForms I F V k ≃ₗ[ℝ] smoothForms I M k,
      (∀ k σ, (φ k σ).1 = orientationFormInChart I he σ.1) ∧
        ∀ k σ, (φ (k + 1) (twistedExtDeriv I F V k σ)).1 = Manifold.extDeriv I (φ k σ).1 := by
  let f : ∀ k, twistedForms I F V k →ₗ[ℝ] smoothForms I M k := fun k =>
    { toFun := fun σ => ⟨orientationFormInChart I he σ.1,
        (isSmoothOrientationForm_iff_isSmoothForm I he hbase).1 σ.2⟩
      map_add' := fun σ τ => Subtype.ext (orientationFormInChart_add I he σ.1 τ.1)
      map_smul' := fun c σ => Subtype.ext (orientationFormInChart_smul I he c σ.1) }
  have hf : ∀ k, Function.Bijective (f k) := fun k =>
    ⟨fun σ τ h => Subtype.ext (orientationFormInChart_injective I he hbase
      (congrArg Subtype.val h)), fun η => by
      obtain ⟨σ, hσ⟩ := exists_orientationFormInChart_eq I he hbase η.1
      exact ⟨⟨σ, (isSmoothOrientationForm_iff_isSmoothForm I he hbase).2 (hσ ▸ η.2)⟩,
        Subtype.ext hσ⟩⟩
  refine ⟨fun k => LinearEquiv.ofBijective (f k) (hf k), fun k σ => rfl, fun k σ => ?_⟩
  exact orientationFormInChart_orientationExtDeriv_of_baseSet_eq_univ I F V he hbase σ.1

end General

section Line

/-- The linear chart of the tangent bundle of the real line given by its trivialisation. -/
def lineChart :
    Trivialization (Fin (finrank ℝ ℝ) → ℝ) (π ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)) :=
  (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 0).transFiberHomeomorph
    (Module.finBasis ℝ ℝ).equivFun.toContinuousLinearEquiv.toHomeomorph

/-- The chart of the tangent bundle of the real line is linear. -/
theorem isLinearChart_lineChart :
    IsLinearChart ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) lineChart :=
  isLinearChart_transFiberHomeomorph _

/-- The chart of the tangent bundle of the real line is global. -/
theorem lineChart_baseSet : lineChart.baseSet = univ := by
  show (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 0).baseSet = univ
  rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
  rfl

/-- A point of the real line lies in the base of its chart. -/
theorem mem_lineChart (x : ℝ) : x ∈ lineChart.baseSet := lineChart_baseSet ▸ mem_univ x

/-- The twisted function on the real line, for its tangent bundle, with real form `f` in the
standard chart. -/
def lineFunction (f : ℝ → ℝ) : (x : ℝ) →
    TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 0]→L[ℝ] orientationLine (TangentSpace 𝓘(ℝ, ℝ) x) :=
  fun x => ((orientationLine.evalCLE (isLinearChart_lineChart.frameAt (mem_lineChart x))).symm :
      ℝ →L[ℝ] orientationLine (TangentSpace 𝓘(ℝ, ℝ) x)).compContinuousAlternatingMap
    (ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f x))

/-- The real form of the twisted function in the standard chart. -/
theorem formInChart_lineFunction (f : ℝ → ℝ) :
    orientationFormInChart 𝓘(ℝ, ℝ) isLinearChart_lineChart (lineFunction f) =
      fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f x) := by
  funext x
  rw [orientationFormInChart_of_mem _ _ _ (mem_lineChart x)]
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact (orientationLine.evalCLE _).apply_symm_apply _

/-- The twisted function with real form `f` is a term of the complex exactly when `f` is
smooth. -/
theorem lineFunction_mem_twistedForms_iff (f : ℝ → ℝ) :
    lineFunction f ∈ twistedForms 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 0 ↔
      ContDiff ℝ ∞ f := by
  show IsSmoothOrientationForm 𝓘(ℝ, ℝ) ℝ (lineFunction f) ↔ _
  rw [isSmoothOrientationForm_iff_isSmoothForm _ isLinearChart_lineChart lineChart_baseSet,
    formInChart_lineFunction, isSmoothForm_constOfIsEmpty_iff]
  exact contMDiff_iff_contDiff

/-- A near miss: `|x|` gives no twisted form. -/
theorem lineFunction_abs_notMem :
    lineFunction (fun x => |x|) ∉
      twistedForms 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 0 := fun h =>
  not_differentiableAt_abs_zero
    ((((lineFunction_mem_twistedForms_iff _).1 h).differentiable (by simp)) 0)

/-- The differential of a twisted function has the derivative as its real form. -/
theorem formInChart_twistedExtDeriv_lineFunction {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    orientationFormInChart 𝓘(ℝ, ℝ) isLinearChart_lineChart
      (twistedExtDeriv 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 0
        ⟨lineFunction f, (lineFunction_mem_twistedForms_iff f).2 hf⟩).1 x ![(1 : ℝ)] =
      deriv f x := by
  rw [formInChart_twistedExtDeriv _ _ _ _ _ (mem_lineChart x), formInChart_lineFunction,
    extDeriv_constOfIsEmpty_apply f x (hf.contMDiff.mdifferentiableAt (by simp)) (1 : ℝ),
    mfderiv_eq_fderiv]
  rfl

/-- A value: the differential of `x ^ 2` at `3` is `6` on the unit vector. -/
theorem formInChart_twistedExtDeriv_sq :
    orientationFormInChart 𝓘(ℝ, ℝ) isLinearChart_lineChart
      (twistedExtDeriv 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 0
        ⟨lineFunction fun x => x ^ 2,
          (lineFunction_mem_twistedForms_iff _).2 (contDiff_id.pow 2)⟩).1 3 ![(1 : ℝ)] = 6 := by
  refine (formInChart_twistedExtDeriv_lineFunction (f := fun x => x ^ 2)
    (contDiff_id.pow 2) 3).trans ?_
  rw [deriv_pow_field]
  norm_num

/-- The differential is not zero in degree zero. -/
theorem twistedExtDeriv_ne_zero :
    twistedExtDeriv 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 0 ≠ 0 := by
  intro h
  have h6 := formInChart_twistedExtDeriv_sq
  rw [h, LinearMap.zero_apply, ZeroMemClass.coe_zero, orientationFormInChart_zero] at h6
  have h0 : (0 : ℝ) = 6 := h6
  norm_num at h0

/-- The differential from one-forms on the real line is zero. -/
theorem twistedExtDeriv_one_eq_zero :
    twistedExtDeriv 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 1 = 0 :=
  LinearMap.ext fun _ => twistedForms_eq_zero_of_finrank_lt 𝓘(ℝ, ℝ) ℝ
    (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) (by simp) _

/-- The twisted functions of the real line are not all zero: the one with real form `1` is
among them. -/
theorem exists_twistedForms_ne_zero :
    ∃ σ : twistedForms 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 0, σ ≠ 0 := by
  refine ⟨⟨lineFunction fun _ => 1,
    (lineFunction_mem_twistedForms_iff _).2 contDiff_const⟩, fun h => ?_⟩
  have h1 := congrFun (formInChart_lineFunction fun _ => (1 : ℝ)) 0
  rw [show lineFunction (fun _ => (1 : ℝ)) = 0 from congrArg Subtype.val h,
    orientationFormInChart_zero] at h1
  have h2 : (0 : ℝ) = 1 := congrArg (fun a => a ![]) h1
  exact zero_ne_one h2

end Line

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A real number times its sign is its absolute value. -/
theorem sign_mul_self_eq_abs (d : ℝ) : Real.sign d * d = |d| := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [Real.sign_of_neg hd, abs_of_neg hd, neg_one_mul]
  · rw [hd, Real.sign_zero, abs_zero, zero_mul]
  · rw [Real.sign_of_pos hd, abs_of_pos hd, one_mul]

/-- A top form twisted by `o(TM)` is a density: under a change of basis of a tangent space its
value, read at that same basis, is multiplied by the absolute value of the determinant. -/
theorem twistedForms_top_apply_eq
    (σ : twistedForms I E (TangentSpace I : M → Type _) (finrank ℝ E)) (x : M)
    (b b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    (σ.1 x b').1 b' = |b.det b'| * (σ.1 x b).1 b := by
  have h := AlternatingMap.eq_smul_basis_det b
    (((LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) b').comp
      (Submodule.subtype (orientationLine (TangentSpace I x)))).compAlternatingMap
        (σ.1 x).toAlternatingMap)
  have h1 : (σ.1 x b').1 b' = (σ.1 x b).1 b' * b.det b' := congrArg (fun a => a ⇑b') h
  rw [h1, Module.orientationLine.apply_eq (σ.1 x b) b b', mul_right_comm]
  congr 1
  exact sign_mul_self_eq_abs _

/-- On the line, scaling the basis by `c` multiplies the density by `|c|`; so reversing the
line does not change it. -/
theorem lineDensity_scale :
    ∀ (σ : twistedForms 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) (finrank ℝ ℝ)) (x : ℝ)
      (b : Basis (Fin (finrank ℝ ℝ)) ℝ (TangentSpace 𝓘(ℝ, ℝ) x)) (c : ℝˣ),
    (σ.1 x (b.unitsSMul fun _ => c)).1 (b.unitsSMul fun _ => c) =
      |(c : ℝ)| * (σ.1 x b).1 b := by
  intro σ x b c
  rw [twistedForms_top_apply_eq 𝓘(ℝ, ℝ) σ x b, b.det_unitsSMul_self]
  simp

/-- The top term on the line carries integration: the integral of a twisted top form does not
depend on the linear coordinate `t` with `x = c * t`, whether `c` is positive or negative. -/
theorem integral_lineDensity_comp_mul
    (σ : twistedForms 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) (finrank ℝ ℝ))
    (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ) (c : ℝˣ) :
    (∫ t : ℝ, (σ.1 ((c : ℝ) * t) (b.unitsSMul fun _ => c)).1 (b.unitsSMul fun _ => c)) =
      ∫ x : ℝ, (σ.1 x b).1 b := by
  have h : ∀ t : ℝ,
      (σ.1 ((c : ℝ) * t) (b.unitsSMul fun _ => c)).1 (b.unitsSMul fun _ => c) =
        |(c : ℝ)| * (σ.1 ((c : ℝ) * t) b).1 b := fun t => lineDensity_scale σ _ b c
  simp only [h]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (fun x => (σ.1 x b).1 b) (c : ℝ), smul_eq_mul,
    ← mul_assoc, abs_inv, mul_inv_cancel₀ (abs_ne_zero.2 c.ne_zero), one_mul]

/-- The integral of the differential of a compactly supported twisted function on the line,
read in the standard chart, is zero. -/
theorem integral_twistedExtDeriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) :
    (∫ x : ℝ, orientationFormInChart 𝓘(ℝ, ℝ) isLinearChart_lineChart
      (twistedExtDeriv 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) 0
        ⟨lineFunction f, (lineFunction_mem_twistedForms_iff f).2 hf⟩).1 x ![(1 : ℝ)]) = 0 := by
  simp only [formInChart_twistedExtDeriv_lineFunction hf]
  exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hf.differentiable (by simp) x).hasDerivAt)
    ((hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport hs.deriv)
    (hf.continuous.integrable_of_hasCompactSupport hs)

end Density

section Moebius

/-- One of the two linear charts of the Möbius bundle. -/
def bandChart (i : Bool) :
    Trivialization (Fin (finrank ℝ ℝ) → ℝ) (π ℝ moebiusCore.Fiber) :=
  (moebiusCore.localTriv i).transFiberHomeomorph
    (Module.finBasis ℝ ℝ).equivFun.toContinuousLinearEquiv.toHomeomorph

/-- The charts of the Möbius bundle are linear. -/
theorem isLinearChart_bandChart (i : Bool) :
    IsLinearChart ℝ moebiusCore.Fiber (bandChart i) :=
  haveI : MemTrivializationAtlas (moebiusCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  isLinearChart_transFiberHomeomorph (moebiusCore.localTriv i)

/-- The chart `false` contains the points other than `-1`. -/
theorem mem_bandChart_false {z : Circle} (h : (z : ℂ) ≠ -1) : z ∈ (bandChart false).baseSet := h

/-- The chart `true` contains the points other than `1`. -/
theorem mem_bandChart_true {z : Circle} (h : (z : ℂ) ≠ 1) : z ∈ (bandChart true).baseSet := h

/-- Where both charts are defined, they differ by the sign of the imaginary part. -/
theorem det_changeMatrix_bandChart {z : Circle} (hf : (z : ℂ) ≠ -1) (ht : (z : ℂ) ≠ 1) :
    (IsLinearChart.changeMatrix (bandChart true) (bandChart false) z).det =
      realSign (z : ℂ).im := by
  have key : ∀ w : Fin (finrank ℝ ℝ) → ℝ,
      (bandChart true ((bandChart false).toOpenPartialHomeomorph.symm (z, w))).2 =
        realSign (z : ℂ).im • w := fun w => by
    show (Module.finBasis ℝ ℝ).equivFun
      (moebiusCore.coordChange (moebiusCore.indexAt z) true z
        (moebiusCore.coordChange false (moebiusCore.indexAt z) z
          ((Module.finBasis ℝ ℝ).equivFun.symm w))) = _
    rw [moebiusCore.coordChange_comp false (moebiusCore.indexAt z) true z
      ⟨⟨hf, moebiusCore.mem_baseSet_at z⟩, ht⟩]
    show (Module.finBasis ℝ ℝ).equivFun
      (realSign (z : ℂ).im • (Module.finBasis ℝ ℝ).equivFun.symm w) = _
    rw [map_smul, LinearEquiv.apply_symm_apply]
  have hM : IsLinearChart.changeMatrix (bandChart true) (bandChart false) z =
      realSign (z : ℂ).im • 1 := by
    ext i j
    rw [IsLinearChart.changeMatrix, key, Pi.smul_apply, Pi.single_apply, Matrix.smul_apply,
      Matrix.one_apply]
  rw [hM, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, Module.finrank_self, pow_one,
    mul_one]

/-- Along an arc inside one chart, the real form of a closed twisted function is constant. -/
theorem eq_along_arc (σ : twistedForms (𝓡 1) ℝ moebiusCore.Fiber 0)
    (hσ : twistedExtDeriv (𝓡 1) ℝ moebiusCore.Fiber 0 σ = 0) (i : Bool) {a b : ℝ}
    (hab : ∀ θ ∈ Ioo a b, Circle.exp θ ∈ (bandChart i).baseSet) {s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) :
    orientationFormInChart (𝓡 1) (isLinearChart_bandChart i) σ.1 (Circle.exp s) ![] =
      orientationFormInChart (𝓡 1) (isLinearChart_bandChart i) σ.1 (Circle.exp t) ![] := by
  set η := orientationFormInChart (𝓡 1) (isLinearChart_bandChart i) σ.1 with hη
  set f : Circle → ℝ := fun z => η z ![] with hf
  have hd : ∀ z ∈ (bandChart i).baseSet,
      MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) f z ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f z = 0 := by
    intro z hz
    have h1 := (σ.2 _ _ (isLinearChart_bandChart i) z hz).differentiableWithinAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    rw [← hη, eq_constOfIsEmpty η, formInChart_constOfIsEmpty] at h1
    have h2 : DifferentiableWithinAt ℝ (fun w => f ((extChartAt (𝓡 1) z).symm w))
        (range (𝓡 1)) (extChartAt (𝓡 1) z z) := by
      have h2' := DifferentiableAt.comp_differentiableWithinAt (extChartAt (𝓡 1) z z)
        (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
          (![] : Fin 0 → EuclideanSpace ℝ (Fin 1))).differentiableAt h1
      exact h2'
    have h3 : ContinuousAt f z := by
      have hc : ContinuousWithinAt
          ((fun w => f ((extChartAt (𝓡 1) z).symm w)) ∘ extChartAt (𝓡 1) z) univ z :=
        h2.continuousWithinAt.comp (continuousAt_extChartAt z).continuousWithinAt
          fun w _ => mem_range_self _
      rw [continuousWithinAt_univ] at hc
      refine hc.congr ?_
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 1) z] with w hw
      exact congrArg f ((extChartAt (𝓡 1) z).left_inv hw)
    have h4 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) f z := by
      rw [mdifferentiableAt_iff]
      exact ⟨h3, by simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h2⟩
    refine ⟨h4, ?_⟩
    have h5 := formInChart_twistedExtDeriv (𝓡 1) ℝ moebiusCore.Fiber
      (isLinearChart_bandChart i) σ hz
    rw [hσ, ZeroMemClass.coe_zero, orientationFormInChart_zero, ← hη, eq_constOfIsEmpty η] at h5
    ext v
    have h6 := congrArg (fun a => a ![v]) h5
    exact ((extDeriv_constOfIsEmpty_apply f z h4 v).symm.trans h6.symm)
  refine IsOpen.is_const_of_deriv_eq_zero (f := fun θ : ℝ => f (Circle.exp θ)) isOpen_Ioo
    isPreconnected_Ioo ?_ ?_ hs ht
  · intro θ hθ
    exact (((hd _ (hab θ hθ)).1.comp θ
      ((contMDiff_circleExp.mdifferentiableAt
        (show (1 : WithTop ℕ∞) ≠ 0 by simp)))).differentiableAt).differentiableWithinAt
  · intro θ hθ
    have hc := mfderiv_comp θ (hd _ (hab θ hθ)).1
      (contMDiff_circleExp.mdifferentiableAt (show (1 : WithTop ℕ∞) ≠ 0 by simp))
    rw [(hd _ (hab θ hθ)).2, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at hc
    show deriv (fun s => f (Circle.exp s)) θ = 0
    exact (fderiv_apply_one_eq_deriv).symm.trans (congrArg (fun L => L (1 : ℝ)) hc)

/-- A non-orientable case: the Möbius bundle over the circle has no closed twisted function
other than zero, whereas the trivial twist keeps the constants. -/
theorem eq_zero_of_twistedExtDeriv_eq_zero (σ : twistedForms (𝓡 1) ℝ moebiusCore.Fiber 0)
    (hσ : twistedExtDeriv (𝓡 1) ℝ moebiusCore.Fiber 0 σ = 0) : σ = 0 := by
  have hπ := Real.pi_pos
  have hfalse : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      Circle.exp θ ∈ (bandChart false).baseSet := by
    intro θ hθ
    refine mem_bandChart_false fun h => ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (show Circle.exp θ = Circle.exp Real.pi from Subtype.ext (by
        rw [h, Circle.coe_exp, Complex.exp_pi_mul_I]))
    have h1 : m < 0 := by
      have : (m : ℝ) < 0 := by nlinarith [hθ.2]
      exact_mod_cast this
    have h2 : -1 < m := by
      have : (-1 : ℝ) < m := by nlinarith [hθ.1]
      exact_mod_cast this
    omega
  have htrue : ∀ θ ∈ Ioo 0 (2 * Real.pi), Circle.exp θ ∈ (bandChart true).baseSet := by
    intro θ hθ
    refine mem_bandChart_true fun h => ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (show Circle.exp θ = Circle.exp 0 from Subtype.ext (by
        rw [h, Circle.exp_zero, Circle.coe_one]))
    have h1 : 0 < m := by
      have : (0 : ℝ) < m := by nlinarith [hθ.1]
      exact_mod_cast this
    have h2 : m < 1 := by
      have : (m : ℝ) < 1 := by nlinarith [hθ.2]
      exact_mod_cast this
    omega
  set c := fun (i : Bool) (θ : ℝ) =>
    orientationFormInChart (𝓡 1) (isLinearChart_bandChart i) σ.1 (Circle.exp θ) ![] with hc
  have rel : ∀ θ : ℝ, Circle.exp θ ∈ (bandChart true).baseSet →
      Circle.exp θ ∈ (bandChart false).baseSet → Real.sin θ ≠ 0 →
      c false θ = Real.sign (Real.sin θ) * c true θ := by
    intro θ ht hf hs
    have h := orientationFormInChart_eq_sign_smul (𝓡 1) (isLinearChart_bandChart true)
      (isLinearChart_bandChart false) ht hf σ.1
    rw [IsLinearChart.det_frameAt, det_changeMatrix_bandChart hf ht,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
    have hsg : Real.sign (realSign (Real.sin θ)) = Real.sign (Real.sin θ) := by
      rcases hs.lt_or_gt with h' | h'
      · rw [realSign, abs_of_neg h', div_neg, div_self h'.ne, Real.sign_neg, Real.sign_one,
          Real.sign_of_neg h']
      · rw [realSign, abs_of_pos h', div_self h'.ne', Real.sign_one, Real.sign_of_pos h']
    rw [hsg] at h
    exact congrArg (fun a => a ![]) h
  have hzf : c false 0 = 0 := by
    have hp : (Real.pi / 2) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    have hn : (-(Real.pi / 2)) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    have h0 : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith, hπ⟩
    have hp' : (Real.pi / 2) ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    have hn' : (3 * (Real.pi / 2)) ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    have hper : Circle.exp (3 * (Real.pi / 2)) = Circle.exp (-(Real.pi / 2)) := by
      rw [show (3 * (Real.pi / 2)) = -(Real.pi / 2) + 2 * Real.pi by ring, Circle.exp_add,
        Circle.exp_two_pi, mul_one]
    have r1 := rel _ (htrue _ hp') (hfalse _ hp) (by rw [Real.sin_pi_div_two]; norm_num)
    have r2 := rel _ (hper ▸ htrue _ hn') (hfalse _ hn)
      (by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num)
    rw [Real.sin_pi_div_two, Real.sign_one, one_mul] at r1
    rw [Real.sin_neg, Real.sin_pi_div_two, Real.sign_neg, Real.sign_one, neg_one_mul] at r2
    have f1 : c false 0 = c false (Real.pi / 2) := eq_along_arc σ hσ false hfalse h0 hp
    have f2 : c false 0 = c false (-(Real.pi / 2)) := eq_along_arc σ hσ false hfalse h0 hn
    have t1 : c true (Real.pi / 2) = c true (3 * (Real.pi / 2)) :=
      eq_along_arc σ hσ true htrue hp' hn'
    have t2 : c true (3 * (Real.pi / 2)) = c true (-(Real.pi / 2)) := by
      exact congrArg (fun z => orientationFormInChart (𝓡 1) (isLinearChart_bandChart true)
        σ.1 z ![]) hper
    linarith
  refine Subtype.ext (funext fun z => ?_)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have key : ∀ (i : Bool), Circle.exp θ ∈ (bandChart i).baseSet → c i θ = 0 →
      σ.1 (Circle.exp θ) = 0 := by
    intro i hi h
    refine eq_of_orientationFormInChart_eq (𝓡 1) (isLinearChart_bandChart i) hi (τ := 0) ?_
    rw [orientationFormInChart_zero]
    exact ContinuousAlternatingMap.ext fun v => by
      rw [Subsingleton.elim v ![]]
      exact h
  obtain ⟨t, ht, hθ⟩ : ∃ t ∈ Ioc (-Real.pi) Real.pi, Circle.exp t = Circle.exp θ :=
    ⟨Complex.arg (Circle.exp θ : ℂ), Complex.arg_mem_Ioc _, Circle.exp_arg (Circle.exp θ)⟩
  rcases ht.2.lt_or_eq with hlt | heq
  · refine key false (hθ ▸ hfalse t ⟨ht.1, hlt⟩) ?_
    have := eq_along_arc σ hσ false hfalse (s := t) (t := 0) ⟨ht.1, hlt⟩ ⟨by linarith, hπ⟩
    simp only [hc] at hzf ⊢
    rw [← hθ]
    exact this.trans hzf
  · subst heq
    refine key true (hθ ▸ htrue Real.pi ⟨hπ, by linarith⟩) ?_
    have hp : (Real.pi / 2) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    have hp' : (Real.pi / 2) ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    have r1 := rel _ (htrue _ hp') (hfalse _ hp) (by rw [Real.sin_pi_div_two]; norm_num)
    rw [Real.sin_pi_div_two, Real.sign_one, one_mul] at r1
    have f1 : c false 0 = c false (Real.pi / 2) :=
      eq_along_arc σ hσ false hfalse ⟨by linarith, hπ⟩ hp
    have t1 : c true (Real.pi / 2) = c true Real.pi :=
      eq_along_arc σ hσ true htrue hp' ⟨hπ, by linarith⟩
    simp only [hc] at hzf r1 f1 t1 ⊢
    rw [← hθ]
    linarith

end Moebius

section Plane

/-- In degree one the differential is antisymmetrised without factor: the differential of the
twisted form with real form `x dy` on the plane is `1` on the unit square. -/
theorem twistedExtDeriv_xdy :
    ∀ σ : twistedForms 𝓘(ℝ, ℝ × ℝ) ℝ (Bundle.Trivial (ℝ × ℝ) ℝ) 1,
    orientationFormInChart 𝓘(ℝ, ℝ × ℝ) (isLinearChart_transFiberHomeomorph
        (trivializationAt ℝ (Bundle.Trivial (ℝ × ℝ) ℝ) 0)) σ.1 =
      (fun p => p.1 • ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) →
    orientationFormInChart 𝓘(ℝ, ℝ × ℝ) (isLinearChart_transFiberHomeomorph
        (trivializationAt ℝ (Bundle.Trivial (ℝ × ℝ) ℝ) 0))
      (twistedExtDeriv 𝓘(ℝ, ℝ × ℝ) ℝ (Bundle.Trivial (ℝ × ℝ) ℝ) 1 σ).1 0
        ![((1 : ℝ), (0 : ℝ)), (0, 1)] = 1 := by
  intro σ h
  rw [formInChart_twistedExtDeriv 𝓘(ℝ, ℝ × ℝ) ℝ (Bundle.Trivial (ℝ × ℝ) ℝ) _ σ
    (x := 0) (Set.mem_univ _), h]
  refine (congrArg (fun η : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => η ![((1 : ℝ), (0 : ℝ)), (0, 1)])
    (congrFun (extDeriv_self (E := ℝ × ℝ) (V := ℝ) (k := 1) _) 0)).trans ?_
  refine (ContinuousAlternatingMap.extDeriv_fst_smul_ofSubsingleton_snd 0 (1, 0) (0, 1)).trans ?_
  norm_num

end Plane

end

end TwistedDeRham.Tests
