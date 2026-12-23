/-
Harmonic one-forms with skew-Hermitian values and holomorphic matrix functions.
-/
import Canon.QuantumRep.SUn.Teichmuller
import Mathlib.Analysis.Complex.Conformal

/-!
# Harmonic one-forms with values in the skew-Hermitian matrices

A one-form on the upper half-plane is harmonic if it and its composite with the rotation by `i`,
its Hodge star up to sign, are closed; this does not change with the metric in its conformal class.
The one-forms with skew-Hermitian trace-free values that are equivariant under a marking `h` and a
representation `ρ` are the one-forms on the marked surface with values in the adjoint bundle.  The
harmonic ones among them are the `f dz - (f dz)*` with `f` holomorphic, and `f` is unique.

## Main results

* `Checks.HarmonicMatrixForms.isHarmonicForm_iff_exists_isAdjointDifferential`: the harmonic forms
  with values in the adjoint bundle.
* `Checks.HarmonicMatrixForms.eq_of_harmonicForm_eq`: the holomorphic function is unique.
-/

open QuantumRep.SUn FlatConnection UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace Checks.HarmonicMatrixForms

variable {g n : ℕ} {d : ZMod n}

/-- The one-form `α` on the upper half-plane with values in matrices is closed. -/
def IsClosedForm (α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, (∀ v, DifferentiableOn ℝ (fun z => α z v i j) {z | 0 < z.im}) ∧
    ∀ z : ℂ, 0 < z.im → ∀ v w,
      fderiv ℝ (fun y => α y w i j) z v = fderiv ℝ (fun y => α y v i j) z w

/-- The one-form `α` moved by the rotation by `i` of the tangent vectors: up to sign its Hodge star
for every conformal metric. -/
def rotated (α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  fun z => α z ∘ₗ LinearMap.mulLeft ℝ Complex.I

/-- The one-form `α` with values in matrices is harmonic: it and its Hodge star are closed. -/
def IsHarmonicForm (α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsClosedForm α ∧ IsClosedForm (rotated α)

/-- The one-form `α` on the upper half-plane is a one-form on the surface marked by `h` with values
in the adjoint bundle of `ρ`: its values are skew-Hermitian and of trace zero, and the holonomy
conjugates them as the marking moves the tangent vectors. -/
structure IsAdjointForm (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : IrreducibleRep g n d)
    (α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) : Prop where
  /-- The values are skew-Hermitian. -/
  star_apply (z : ℍ) (v : ℂ) : star (α z v) = -α z v
  /-- The values have trace zero. -/
  trace_apply (z : ℍ) (v : ℂ) : Matrix.trace (α z v) = 0
  /-- The form is equivariant. -/
  apply_smul (x : Fin g × Fin 2) (z : ℍ) (v : ℂ) :
    α ((markedGenerator h x • z : ℍ) : ℂ) ((automorphyFactor (markedGenerator h x) z ^ 2)⁻¹ * v) =
      ρ.holonomy (FreeGroup.of x) * α z v * star (ρ.holonomy (FreeGroup.of x))

/-- The matrix function whose multiple by `dz` is the `(1, 0)` part of a one-form. -/
def holomorphicPart (α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (2⁻¹ : ℂ) • (α z 1 - Complex.I • α z Complex.I)

/-- The value of a form with skew-Hermitian values at a vector, from its `(1, 0)` part. -/
theorem apply_eq_harmonicForm {α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hα : ∀ v, star (α z v) = -α z v) (v : ℂ) :
    α z v = harmonicForm (holomorphicPart α) z v := by
  have e : α z v = (v.re : ℂ) • α z 1 + (v.im : ℂ) • α z Complex.I := by
    conv_lhs => rw [← Complex.re_add_im v]
    rw [show (v.re : ℂ) + v.im * Complex.I = v.re • (1 : ℂ) + v.im • Complex.I by simp,
      map_add, map_smul, map_smul]
    rfl
  rw [harmonicForm, holomorphicPart, star_smul, star_smul, star_sub, star_smul, hα, hα, e]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
    Complex.star_def, Complex.conj_I, map_inv₀, map_ofNat]
  have h1 : (v.re : ℂ) = (v + conj v) / 2 := by
    rw [Complex.add_conj]; push_cast; ring
  have h2 : (v.im : ℂ) = (v - conj v) / (2 * Complex.I) := by
    rw [Complex.sub_conj]; field_simp; push_cast; ring
  rw [h1, h2]
  field_simp
  linear_combination (v - conj v) * α z Complex.I i j * Complex.I_sq

/-- The `(1, 0)` part of the form `f dz - (f dz)*` is `f dz`. -/
theorem eq_of_harmonicForm_eq {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (h : ∀ v, harmonicForm f z v = harmonicForm f' z v) : f z = f' z := by
  have h1 := h 1
  have h2 := h Complex.I
  simp only [harmonicForm, one_smul, star_smul, Complex.star_def, Complex.conj_I] at h1 h2
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2
  have e3 : Complex.I * (f z i j + star (f z) i j - (f' z i j + star (f' z) i j)) = 0 := by
    linear_combination e2
  have e4 := (mul_eq_zero.1 e3).resolve_left Complex.I_ne_zero
  linear_combination (e1 + e4) / 2

/-- The form `f dz - (f dz)*` as a family of real linear maps. -/
def formOf (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := harmonicForm f z
  map_add' v w := by simp only [harmonicForm, add_smul, star_add]; abel
  map_smul' a v := by
    simp only [harmonicForm, RingHom.id_apply, smul_sub, smul_assoc, star_smul, star_trivial]

/-- The real derivative of an entry of the `(1, 0)` part. -/
theorem hasFDerivAt_holomorphicPart {α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    {i j : Fin n} (h : ∀ v, DifferentiableAt ℝ (fun y => α y v i j) z) :
    HasFDerivAt (fun y => holomorphicPart α y i j)
      ((2⁻¹ : ℂ) • (fderiv ℝ (fun y => α y 1 i j) z -
        Complex.I • fderiv ℝ (fun y => α y Complex.I i j) z)) z :=
  (((h 1).hasFDerivAt.sub ((h Complex.I).hasFDerivAt.const_smul Complex.I)).const_smul (2⁻¹ : ℂ))

/-- **The `(1, 0)` part of a harmonic form is holomorphic.** -/
theorem differentiableOn_holomorphicPart {α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hα : IsHarmonicForm α) (i j : Fin n) :
    DifferentiableOn ℂ (fun z => holomorphicPart α z i j) {z | 0 < z.im} := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro z hz
  have hd := hasFDerivAt_holomorphicPart (α := α) (z := z) (i := i) (j := j) fun v =>
    ((hα.1 i j).1 v).differentiableAt (ho.mem_nhds hz)
  refine (differentiableAt_complex_iff_differentiableAt_real.2
    ⟨hd.differentiableAt, ?_⟩).differentiableWithinAt
  have h1 := (hα.1 i j).2 z hz 1 Complex.I
  have h2 := (hα.2 i j).2 z hz 1 Complex.I
  have h3 : -fderiv ℝ (fun y => α y 1 i j) z 1 =
      fderiv ℝ (fun y => α y Complex.I i j) z Complex.I := by
    have e : (fun y => rotated α y Complex.I i j) = -fun y => α y 1 i j := funext fun y => by
      simp [rotated]
    have e' : (fun y => rotated α y 1 i j) = fun y => α y Complex.I i j := funext fun y => by
      simp [rotated]
    rwa [e, e', fderiv_neg, neg_apply] at h2
  rw [hd.fderiv]
  simp only [smul_apply, sub_apply, smul_eq_mul, ← h1, ← h3]
  linear_combination (2⁻¹ : ℂ) * fderiv ℝ (fun y => α y Complex.I i j) z 1 * Complex.I_sq

/-- Harmonicity only depends on the values over the upper half-plane. -/
theorem IsClosedForm.congr {α α' : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ} (hα : IsClosedForm α)
    (h : ∀ z : ℂ, 0 < z.im → α' z = α z) : IsClosedForm α' := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine fun i j => ⟨fun v => ((hα i j).1 v).congr fun z hz => by rw [h z hz], fun z hz v w => ?_⟩
  have e : ∀ v, (fun y => α' y v i j) =ᶠ[nhds z] fun y => α y v i j := fun v =>
    Filter.eventually_of_mem (ho.mem_nhds hz) fun y hy => by simp only [h y hy]
  rw [(e w).fderiv_eq, (e v).fderiv_eq, (hα i j).2 z hz v w]

/-- The multiples of a holomorphic matrix function by the vectors form a closed form, with its
adjoint. -/
theorem isClosedForm_formOf {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, DifferentiableOn ℂ (fun z => f z i j) {z | 0 < z.im}) :
    IsClosedForm (formOf f) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have key : ∀ i j, ∀ z : ℂ, 0 < z.im → ∀ v, HasFDerivAt (fun y => formOf f y v i j)
      (v • ((ContinuousLinearMap.toSpanSingleton ℂ
          (deriv (fun y => f y i j) z)).restrictScalars ℝ) -
        Complex.conjCLE.toContinuousLinearMap.comp (v • ((ContinuousLinearMap.toSpanSingleton ℂ
          (deriv (fun y => f y j i) z)).restrictScalars ℝ))) z := by
    intro i j z hz v
    have h1 := ((((hf i j).differentiableAt (ho.mem_nhds hz)).hasDerivAt.hasFDerivAt
      ).restrictScalars ℝ).const_smul v
    have h2 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      (((((hf j i).differentiableAt (ho.mem_nhds hz)).hasDerivAt.hasFDerivAt
        ).restrictScalars ℝ).const_smul v)
    exact h1.sub h2
  refine fun i j => ⟨fun v z hz => (key i j z hz v).differentiableAt.differentiableWithinAt,
    fun z hz v w => ?_⟩
  rw [(key i j z hz v).fderiv, (key i j z hz w).fderiv]
  simp
  ring

/-- The rotated form of a holomorphic function is the form of its product with `i`. -/
theorem rotated_formOf (f : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    rotated (formOf f) = formOf fun z => Complex.I • f z := by
  ext z v i j
  simp [rotated, formOf, harmonicForm, mul_comm Complex.I, mul_assoc]

/-- **The form `f dz - (f dz)*` of a holomorphic matrix function is harmonic.** -/
theorem isHarmonicForm_formOf {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, DifferentiableOn ℂ (fun z => f z i j) {z | 0 < z.im}) :
    IsHarmonicForm (formOf f) := by
  refine ⟨isClosedForm_formOf hf, ?_⟩
  rw [rotated_formOf]
  exact isClosedForm_formOf fun i j => (hf i j).const_smul Complex.I

/-- The `(1, 0)` part of a form with skew-Hermitian values at a vector. -/
theorem smul_holomorphicPart {α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hα : ∀ v, star (α z v) = -α z v) (v : ℂ) :
    v • holomorphicPart α z = (2⁻¹ : ℂ) • (α z v - Complex.I • α z (Complex.I * v)) := by
  rw [apply_eq_harmonicForm hα v, apply_eq_harmonicForm hα (Complex.I * v)]
  ext i j
  simp only [harmonicForm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_smul, star_mul,
    Complex.star_def, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}

/-- The form of a holomorphic one-form with values in the complexified adjoint bundle is a one-form
with values in the adjoint bundle. -/
theorem isAdjointForm_formOf {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) : IsAdjointForm h ρ (formOf f) where
  star_apply z v := by simp [formOf, harmonicForm]
  trace_apply z v := by
    simp [formOf, harmonicForm, Matrix.trace_sub, Matrix.trace_smul, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, hf.2.1 z]
  apply_smul x z v := by
    have e : ((automorphyFactor (markedGenerator h x) z ^ 2)⁻¹ * v) •
        f ((markedGenerator h x • z : ℍ) : ℂ) =
          ρ.holonomy (FreeGroup.of x) * (v • f z) * star (ρ.holonomy (FreeGroup.of x)) := by
      rw [mul_comm, mul_smul, hf.2.2 x z, Matrix.mul_smul, Matrix.smul_mul]
    change harmonicForm f _ _ = _ * harmonicForm f _ _ * _
    simp only [harmonicForm, e, mul_sub, sub_mul, star_mul, star_star, mul_assoc]

/-- **The harmonic one-forms with values in the adjoint bundle** are the `f dz - (f dz)*` with `f`
a holomorphic one-form with values in the complexified adjoint bundle. -/
theorem isHarmonicForm_iff_exists_isAdjointDifferential
    {α : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ} (hα : IsAdjointForm h ρ α) :
    IsHarmonicForm α ↔
      ∃ f, IsAdjointDifferential h ρ f ∧ ∀ (z : ℍ) (v : ℂ), α z v = harmonicForm f z v := by
  constructor
  · intro hh
    refine ⟨holomorphicPart α, ⟨differentiableOn_holomorphicPart hh, fun z => ?_, fun x z => ?_⟩,
      fun z => apply_eq_harmonicForm (hα.star_apply z)⟩
    · simp [holomorphicPart, Matrix.trace_smul, Matrix.trace_sub, hα.trace_apply]
    · rw [smul_holomorphicPart (hα.star_apply _), holomorphicPart, mul_comm Complex.I,
        hα.apply_smul x z Complex.I]
      have e := hα.apply_smul x z 1
      rw [mul_one] at e
      rw [e]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
  · rintro ⟨f, hf, e⟩
    have e' : ∀ z : ℂ, 0 < z.im → α z = formOf f z := fun z hz =>
      LinearMap.ext fun v => e ⟨z, hz⟩ v
    exact ⟨(isHarmonicForm_formOf hf.1).1.congr e', (isHarmonicForm_formOf hf.1).2.congr
      fun z hz => by simp only [rotated, e' z hz]⟩

end Checks.HarmonicMatrixForms

end
