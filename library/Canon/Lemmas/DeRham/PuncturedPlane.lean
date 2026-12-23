/-
The angle form on the punctured plane: a closed form that is not exact.
-/
import Canon.Geometry.Manifold.FlatConnection.Torsion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The angle form on the punctured plane

An open subset `U` of a normed space is a manifold whose chart at every point is the inclusion.
On such a manifold the chart expression `LieGroup.formInChartFin` of a form is the form itself,
and the chartwise exterior derivative `LieGroup.extDerivForm` of the restriction of a family of
alternating maps is Mathlib's `extDeriv` of the family.

On the punctured plane `ℂ ∖ {0}` the angle form `dθ` sends a tangent vector `v` at `z` to the
imaginary part of `v / z`. It is smooth and its exterior derivative vanishes, but it is not the
differential of a smooth function `f`: along the unit circle `t ↦ f(e^{it}) - t` would have
derivative `0`, and its values at `0` and `2π` differ by `2π`.
-/

open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap

noncomputable section

namespace DeRham

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : TopologicalSpace.Opens E)

/-- The chart of an open subset of a normed space at any of its points is the inclusion. -/
theorem extChartAt_opens_coe (x : U) : ⇑(extChartAt 𝓘(ℝ, E) x) = Subtype.val := by
  funext z
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

/-- The chart of an open subset `U` of a normed space has target `U`. -/
theorem extChartAt_opens_target (x : U) : (extChartAt 𝓘(ℝ, E) x).target = (U : Set E) := by
  ext y
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def,
    chartAt_self_eq]

/-- The inverse of the chart of an open subset `U` of a normed space sends a point of `U` to
itself. -/
theorem coe_extChartAt_opens_symm (x : U) {y : E} (hy : y ∈ U) :
    ((extChartAt 𝓘(ℝ, E) x).symm y : E) = y := by
  have h1 : y ∈ (extChartAt 𝓘(ℝ, E) x).target := by rw [extChartAt_opens_target]; exact hy
  have h2 := (extChartAt 𝓘(ℝ, E) x).right_inv h1
  rwa [extChartAt_opens_coe] at h2

/-- The derivative of the inverse of the chart of an open subset of a normed space is the
identity at every point of the subset. -/
theorem mfderivWithin_extChartAt_opens_symm (x : U) {y : E} (hy : y ∈ U) :
    (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) y :
      E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  have h1 : y ∈ (extChartAt 𝓘(ℝ, E) x).target := by rw [extChartAt_opens_target]; exact hy
  rw [(mdifferentiableWithinAt_extChartAt_symm h1).mfderivWithin]
  have h2 : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) y (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 y] id := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, Function.comp_apply, extChartAt_opens_coe, id_eq]
    exact coe_extChartAt_opens_symm U x hz
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    modelWithCornersSelf_coe, Set.range_id, Set.preimage_univ, Set.inter_univ, id_eq,
    fderivWithin_univ]
  rw [h2.fderiv_eq]
  exact fderiv_id

/-- On an open subset `U` of a normed space, a manifold with the inclusion as its chart, the
chart expression of a form is the form itself at every point of `U`. -/
theorem formInChartFin_opens {k : ℕ} (σ : U → E [⋀^Fin k]→L[ℝ] ℝ) (x : U) {y : E}
    (hy : y ∈ U) : LieGroup.formInChartFin 𝓘(ℝ, E) σ x y = σ ⟨y, hy⟩ := by
  have h1 : (extChartAt 𝓘(ℝ, E) x).symm y = ⟨y, hy⟩ :=
    Subtype.ext (coe_extChartAt_opens_symm U x hy)
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  show σ ((extChartAt 𝓘(ℝ, E) x).symm y) _ = σ ⟨y, hy⟩ v
  rw [h1, mfderivWithin_extChartAt_opens_symm U x hy]
  rfl

/-- A form on an open subset `U` of a normed space that is the restriction of a family of
alternating maps which is `C^∞` on `U` is a smooth form on the manifold `U`. -/
theorem isSmoothForm_opens {k : ℕ} {σ : U → E [⋀^Fin k]→L[ℝ] ℝ}
    {τ : E → E [⋀^Fin k]→L[ℝ] ℝ} (hτ : ContDiffOn ℝ ∞ τ U) (h : ∀ x : U, σ x = τ x) :
    LieGroup.IsSmoothForm 𝓘(ℝ, E) σ := by
  intro x
  rw [extChartAt_opens_target]
  exact hτ.congr fun y hy ↦ (formInChartFin_opens U σ x hy).trans (h ⟨y, hy⟩)

/-- On an open subset `U` of a normed space, the chartwise exterior derivative of the restriction
of a family `τ` of alternating maps is the exterior derivative of `τ`. -/
theorem extDerivForm_opens {k : ℕ} {σ : U → E [⋀^Fin k]→L[ℝ] ℝ}
    {τ : E → E [⋀^Fin k]→L[ℝ] ℝ} (h : ∀ x : U, σ x = τ x) (x : U) :
    LieGroup.extDerivForm 𝓘(ℝ, E) σ x = extDeriv τ x := by
  rw [LieGroup.extDerivForm, modelWithCornersSelf_coe, Set.range_id, extChartAt_opens_coe,
    ← extDerivWithin_univ]
  refine Filter.EventuallyEq.extDerivWithin_eq ?_
    ((formInChartFin_opens U σ x x.2).trans (h x))
  rw [nhdsWithin_univ]
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (formInChartFin_opens U σ x hy).trans (h ⟨y, hy⟩)

end Opens

/-- The punctured plane `ℂ ∖ {0}`, an open subset of `ℂ`. -/
def puncturedPlane : TopologicalSpace.Opens ℂ := ⟨{z | z ≠ 0}, isOpen_ne⟩

/-- The family of alternating maps `v ↦ Im(v / z)` on `ℂ`, indexed by `z` and written as
`Re(z⁻¹) dy + Im(z⁻¹) dx`; away from `z = 0` it is the angle form `dθ`. -/
def angleFamily (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  (z⁻¹).re • ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM +
    (z⁻¹).im • ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM

/-- `angleFamily z` sends `v` to the imaginary part of `z⁻¹ v`. -/
theorem angleFamily_apply (z : ℂ) (v : Fin 1 → ℂ) : angleFamily z v = (z⁻¹ * v 0).im := by
  simp [angleFamily, Complex.mul_im]

/-- The family `angleFamily` is `C^∞` away from `0`. -/
theorem contDiffOn_angleFamily : ContDiffOn ℝ ∞ angleFamily {z | z ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℂ ↦ z⁻¹) {z | z ≠ 0} :=
    (contDiffOn_inv ℂ).restrict_scalars ℝ
  exact ((Complex.reCLM.contDiff.comp_contDiffOn h1).smul contDiffOn_const).add
    ((Complex.imCLM.contDiff.comp_contDiffOn h1).smul contDiffOn_const)

/-- The derivative of `z ↦ Im(z⁻¹ t)` at `z ≠ 0` in the direction `a` is `Im(-(z²)⁻¹ a t)`. -/
theorem fderiv_angleFamily_apply {z : ℂ} (hz : z ≠ 0) (t : Fin 1 → ℂ) (a : ℂ) :
    fderiv ℝ (fun y ↦ angleFamily y t) z a = (a * (-(z ^ 2)⁻¹ * t 0)).im := by
  have h1 : HasDerivAt (fun y : ℂ ↦ y⁻¹ * t 0) (-(z ^ 2)⁻¹ * t 0) z :=
    (hasDerivAt_inv hz).mul_const (t 0)
  have h2 : HasFDerivAt (fun y : ℂ ↦ (y⁻¹ * t 0).im)
      (Complex.imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (-(z ^ 2)⁻¹ * t 0)).restrictScalars ℝ)) z :=
    Complex.imCLM.hasFDerivAt.comp z (h1.hasFDerivAt.restrictScalars ℝ)
  have h3 : (fun y ↦ angleFamily y t) = fun y : ℂ ↦ (y⁻¹ * t 0).im :=
    funext fun y ↦ angleFamily_apply y t
  rw [h3, h2.fderiv]
  simp

/-- The exterior derivative of `angleFamily` vanishes away from `0`: the angle form is closed. -/
theorem extDeriv_angleFamily {z : ℂ} (hz : z ≠ 0) : extDeriv angleFamily z = 0 := by
  have hd : DifferentiableAt ℝ angleFamily z :=
    (contDiffOn_angleFamily.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [extDeriv_apply hd, Fin.sum_univ_two, fderiv_angleFamily_apply hz,
    fderiv_angleFamily_apply hz]
  simp [Fin.removeNth]
  ring_nf

/-- A family of `0`-forms on `ℂ` that is `C^∞` away from `0` does not have the angle form as
its exterior derivative at every point other than `0`: along the unit circle, the function
`t ↦ τ(e^{it}) - t` would have derivative `0` and take different values at `0` and `2π`. -/
theorem exists_extDeriv_ne_angleFamily {τ : ℂ → ℂ [⋀^Fin 0]→L[ℝ] ℝ}
    (hτ : ContDiffOn ℝ ∞ τ {z | z ≠ 0}) : ∃ z : ℂ, z ≠ 0 ∧ extDeriv τ z ≠ angleFamily z := by
  by_contra hex
  have hcon : ∀ z : ℂ, z ≠ 0 → extDeriv τ z = angleFamily z := fun z hz ↦
    by_contra fun h ↦ hex ⟨z, hz, h⟩
  have hd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ τ z := fun z hz ↦
    (hτ.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  have hg : ∀ z : ℂ, z ≠ 0 → ∀ a : ℂ,
      HasFDerivAt (fun y ↦ τ y 0) (fderiv ℝ (fun y ↦ τ y 0) z) z ∧
        fderiv ℝ (fun y ↦ τ y 0) z a = (z⁻¹ * a).im := by
    intro z hz a
    refine ⟨((hd z hz).continuousAlternatingMap_apply_const 0).hasFDerivAt, ?_⟩
    have h1 := congrArg (fun (η : ℂ [⋀^Fin 1]→L[ℝ] ℝ) ↦ η ![a]) (hcon z hz)
    have h2 : ∀ x : ℂ, τ x ((0 : Fin 1).removeNth ![a]) = τ x 0 := fun x ↦
      congrArg (τ x) (Subsingleton.elim _ _)
    simp only [angleFamily_apply, Matrix.cons_val_zero] at h1
    rw [extDeriv_apply (hd z hz), Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h1
    simpa [h2] using h1
  have hcirc : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ τ (Complex.exp (s * Complex.I)) 0 - s) 0 t := by
    intro t
    have hz : Complex.exp (t * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
      simpa using h2.cexp
    have h3 := ((hg _ hz 0).1).comp_hasDerivAt t h1
    rw [(hg _ hz (Complex.exp (t * Complex.I) * Complex.I)).2, ← mul_assoc,
      inv_mul_cancel₀ hz, one_mul, Complex.I_im] at h3
    have h5 : HasDerivAt (fun s : ℝ ↦ τ (Complex.exp (s * Complex.I)) 0 - s) (1 - 1) t :=
      h3.sub (hasDerivAt_id' t)
    simpa using h5
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hcirc t).differentiableAt)
    (fun t ↦ (hcirc t).deriv) 0 (2 * Real.pi)
  have h4 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((0 : ℝ) * Complex.I) := by
    push_cast
    rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
  simp only [h4] at hconst
  have := Real.pi_pos
  linarith

/-- The angle form `dθ` on the punctured plane: at `z` it sends the tangent vector `v` to the
imaginary part of `v / z`. -/
def angleForm : puncturedPlane → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦ angleFamily z

/-- The angle form at `z` sends `v` to the imaginary part of `z⁻¹ v`. -/
theorem angleForm_apply (z : puncturedPlane) (v : Fin 1 → ℂ) :
    angleForm z v = ((z : ℂ)⁻¹ * v 0).im :=
  angleFamily_apply z v

/-- The angle form is a smooth form on the punctured plane. -/
theorem isSmoothForm_angleForm : LieGroup.IsSmoothForm 𝓘(ℝ, ℂ) angleForm :=
  isSmoothForm_opens puncturedPlane contDiffOn_angleFamily fun _ ↦ rfl

/-- The chartwise exterior derivative of the angle form vanishes. -/
theorem extDerivForm_angleForm (x : puncturedPlane) :
    LieGroup.extDerivForm 𝓘(ℝ, ℂ) angleForm x = 0 :=
  (extDerivForm_opens puncturedPlane (σ := angleForm) (fun _ ↦ rfl) x).trans
    (extDeriv_angleFamily x.2)

/-- The angle form is not the chartwise exterior derivative of a smooth function on the
punctured plane. -/
theorem extDerivForm_ne_angleForm {f : puncturedPlane → ℂ [⋀^Fin 0]→L[ℝ] ℝ}
    (hf : LieGroup.IsSmoothForm 𝓘(ℝ, ℂ) f) : LieGroup.extDerivForm 𝓘(ℝ, ℂ) f ≠ angleForm := by
  intro heq
  have hτ : ContDiffOn ℝ ∞ (LieGroup.formInChartFin 𝓘(ℝ, ℂ) f ⟨1, one_ne_zero⟩)
      {z : ℂ | z ≠ 0} := by
    have h1 := hf ⟨1, one_ne_zero⟩
    rwa [extChartAt_opens_target] at h1
  obtain ⟨z, hz, hne⟩ := exists_extDeriv_ne_angleFamily hτ
  exact hne ((extDerivForm_opens puncturedPlane (σ := f)
    (fun x ↦ (formInChartFin_opens puncturedPlane f ⟨1, one_ne_zero⟩ x.2).symm) ⟨z, hz⟩).symm.trans
      (congrFun heq ⟨z, hz⟩))

end DeRham
