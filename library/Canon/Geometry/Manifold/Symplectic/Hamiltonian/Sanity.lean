import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Geometry.Manifold.Symplectic.Hamiltonian.Widening.FurtherChecks
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open Set
open scoped Manifold ContDiff

local notation "E2" => Fin 2 → ℝ

/-- The area form `dx ∧ dy` on `ℝ²`. -/
def areaForm : E2 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.proj 0).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ E2 ℝ (0 : Fin 1) (ContinuousLinearMap.proj 1)))

theorem areaForm_apply (v w : E2) : areaForm ![v, w] = v 0 * w 1 - w 0 * v 1 := by
  simp [areaForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

theorem areaForm_nondegenerate (v : E2) (hv : ∀ w, areaForm ![v, w] = 0) : v = 0 := by
  have h0 := hv ![0, 1]
  have h1 := hv ![1, 0]
  simp [areaForm_apply] at h0 h1
  funext i; fin_cases i <;> simp [h0, h1]

/-- Helper (agreement): on a model space with its identity chart the chart expression of a field
of 2-forms is the field itself. -/
theorem localTwoForm_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (x : E) :
    Manifold.localTwoForm 𝓘(ℝ, E) E σ x = fun y => σ y := by
  funext y
  ext v
  simp [Manifold.localTwoForm, chartAt_self_eq]
  rfl

section Forms

/-- Agreement with Mathlib's differential forms on a normed space: for the identity chart, the
symplectic structures are the smooth fields of 2-forms that are closed for the exterior
derivative `extDeriv` and nondegenerate at every point. -/
theorem exists_symplecticForm_model_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E → E [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ σ : SymplecticForm 𝓘(ℝ, E) E, ∀ x, σ.toFun x = α x) ↔
      ContDiff ℝ ∞ α ∧ (∀ x, extDeriv α x = 0) ∧ ∀ x v, (∀ w, α x ![v, w] = 0) → v = 0 := by
  have hx : ∀ x : E, extChartAt 𝓘(ℝ, E) x x = x := fun x => by simp [chartAt_self_eq]
  have hr : range 𝓘(ℝ, E) = univ := by simp
  have hc : ∀ (β : E → E [⋀^Fin 2]→L[ℝ] ℝ) (x : E),
      ContDiffWithinAt ℝ ∞ (Manifold.localTwoForm 𝓘(ℝ, E) E β x) (range 𝓘(ℝ, E))
        (extChartAt 𝓘(ℝ, E) x x) ↔ ContDiffAt ℝ ∞ β x := fun β x => by
    rw [localTwoForm_self β x, hx, hr, contDiffWithinAt_univ]
  have hd : ∀ (β : E → E [⋀^Fin 2]→L[ℝ] ℝ) (x : E),
      extDerivWithin (Manifold.localTwoForm 𝓘(ℝ, E) E β x) (range 𝓘(ℝ, E))
        (extChartAt 𝓘(ℝ, E) x x) = extDeriv β x := fun β x => by
    rw [localTwoForm_self β x, hx, hr, extDerivWithin_univ]
  constructor
  · rintro ⟨σ, hσ⟩
    have hσ' : (fun y => σ.toFun y) = α := funext hσ
    refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun x => ?_, fun x v hv => ?_⟩
    · exact hσ' ▸ (hc σ.toFun x).mp (σ.contDiffWithinAt x)
    · exact hσ' ▸ (hd σ.toFun x).symm.trans (σ.closed x)
    · exact σ.nondegenerate x v fun w => by rw [hσ]; exact hv w
  · rintro ⟨h1, h2, h3⟩
    exact ⟨{ toFun := α, contDiffWithinAt := fun x => (hc α x).mpr h1.contDiffAt,
             closed := fun x => (hd α x).trans (h2 x), nondegenerate := h3 }, fun _ => rfl⟩

/-- A 3-form on the plane vanishes. -/
theorem alternating_three_eq_zero (f : E2 [⋀^Fin 3]→L[ℝ] ℝ) : f = 0 := by
  ext v
  refine f.toAlternatingMap.map_linearDependent v fun h => ?_
  have := h.fintype_card_le_finrank
  simp at this

/-- Characterisation on the plane: `f dx ∧ dy` is a symplectic structure exactly when `f` is
smooth and vanishes nowhere (every 2-form on the plane is closed). -/
theorem exists_symplecticForm_smul_areaForm_iff (f : E2 → ℝ) :
    (∃ σ : SymplecticForm 𝓘(ℝ, E2) E2, ∀ x, σ.toFun x = f x • areaForm) ↔
      ContDiff ℝ ∞ f ∧ ∀ x, f x ≠ 0 := by
  rw [exists_symplecticForm_model_iff]
  have h01 : areaForm ![![1, 0], ![0, 1]] = 1 := by simp [areaForm_apply]
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨?_, fun x hx => ?_⟩
    · have hf : f = fun x =>
          ContinuousAlternatingMap.apply ℝ E2 ℝ ![![1, 0], ![0, 1]] (f x • areaForm) := by
        funext x
        simp [h01]
      rw [hf]
      exact (ContinuousLinearMap.contDiff _).comp h1
    · have h := h3 x ![1, 0] fun w => by simp [hx]
      simpa using congrFun h 0
  · rintro ⟨h1, h2⟩
    refine ⟨h1.smul contDiff_const, fun x => alternating_three_eq_zero _, fun x v hv => ?_⟩
    refine areaForm_nondegenerate v fun w => ?_
    have h := hv w
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (h2 x)

/-- A symplectic structure on the plane with a non-constant coefficient: `(1 + x²) dx ∧ dy`. -/
theorem exists_symplecticForm_one_add_sq :
    ∃ σ : SymplecticForm 𝓘(ℝ, E2) E2, ∀ x, σ.toFun x = (1 + x 0 ^ 2) • areaForm :=
  (exists_symplecticForm_smul_areaForm_iff _).mpr
    ⟨contDiff_const.add ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2), fun x => by positivity⟩

/-- Non-instance: `x dx ∧ dy` is closed and smooth, but degenerate along the line `x = 0`. -/
theorem not_exists_symplecticForm_coord :
    ¬ ∃ σ : SymplecticForm 𝓘(ℝ, E2) E2, ∀ x, σ.toFun x = x 0 • areaForm := fun h =>
  ((exists_symplecticForm_smul_areaForm_iff _).mp h).2 0 rfl

/-- Non-instance: `(1 + |x|) dx ∧ dy` is closed where it is differentiable and nondegenerate
everywhere, but it is not smooth. -/
theorem not_exists_symplecticForm_abs :
    ¬ ∃ σ : SymplecticForm 𝓘(ℝ, E2) E2, ∀ x, σ.toFun x = (1 + |x 0|) • areaForm := fun h => by
  have h1 : ContDiff ℝ ∞ fun x : E2 => 1 + |x 0| :=
    ((exists_symplecticForm_smul_areaForm_iff _).mp h).1
  have h2 : DifferentiableAt ℝ (fun x : E2 => 1 + |x 0|) (fun _ => 0) :=
    (h1.differentiable (by simp)).differentiableAt
  have h3 : DifferentiableAt ℝ (fun t : ℝ => (fun _ => t : E2)) 0 :=
    differentiableAt_pi.mpr fun _ => differentiableAt_id
  have h4 : DifferentiableAt ℝ ((fun x : E2 => 1 + |x 0|) ∘ fun t : ℝ => (fun _ => t : E2)) 0 :=
    h2.comp 0 h3
  refine not_differentiableAt_abs_zero ((h4.sub_const 1).congr_of_eventuallyEq ?_)
  exact Filter.Eventually.of_forall fun t => by simp

/-- The coordinate 2-form `dxᵢ ∧ dxⱼ` on `ℝⁿ`. -/
def coordTwoForm {n : ℕ} (i j : Fin n) : (Fin n → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.proj i).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj j)))

theorem coordTwoForm_apply {n : ℕ} (i j : Fin n) (v w : Fin n → ℝ) :
    coordTwoForm i j ![v, w] = v i * w j - w i * v j := by
  simp [coordTwoForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- The 2-form `g dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `ℝ⁴`. -/
def weightedForm (g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  g x • coordTwoForm 0 1 + coordTwoForm 2 3

theorem weightedForm_apply (g : (Fin 4 → ℝ) → ℝ) (x v w : Fin 4 → ℝ) :
    weightedForm g x ![v, w] = g x * (v 0 * w 1 - w 0 * v 1) + (v 2 * w 3 - w 2 * v 3) := by
  simp [weightedForm, coordTwoForm_apply]

/-- The exterior derivative of `g dx₀ ∧ dx₁ + dx₂ ∧ dx₃` is `dg ∧ dx₀ ∧ dx₁`. -/
theorem extDeriv_weightedForm (g : (Fin 4 → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (x : Fin 4 → ℝ)
    (v : Fin 3 → Fin 4 → ℝ) :
    extDeriv (weightedForm g) x v =
      fderiv ℝ g x (v 0) * (v 1 0 * v 2 1 - v 2 0 * v 1 1) -
        fderiv ℝ g x (v 1) * (v 0 0 * v 2 1 - v 2 0 * v 0 1) +
          fderiv ℝ g x (v 2) * (v 0 0 * v 1 1 - v 1 0 * v 0 1) := by
  have hgd : DifferentiableAt ℝ g x := (hg.differentiable (by simp)).differentiableAt
  have hd : DifferentiableAt ℝ (weightedForm g) x :=
    (hgd.smul_const _).add_const _
  have key : ∀ a b : Fin 4 → ℝ, fderiv ℝ (fun y => weightedForm g y ![a, b]) x =
      (a 0 * b 1 - b 0 * a 1) • fderiv ℝ g x := fun a b => by
    have : (fun y => weightedForm g y ![a, b]) =
        fun y => g y * (a 0 * b 1 - b 0 * a 1) + (a 2 * b 3 - b 2 * a 3) :=
      funext fun y => weightedForm_apply g y a b
    rw [this, fderiv_add_const, fderiv_mul_const hgd]
  rw [extDeriv_apply hd, Fin.sum_univ_three]
  have e0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by
    funext i; fin_cases i <;> rfl
  have e1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by
    funext i; fin_cases i <;> rfl
  have e2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by
    funext i; fin_cases i <;> rfl
  rw [e0, e1, e2, key, key, key]
  simp
  ring

theorem weightedForm_contDiff (g : (Fin 4 → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (weightedForm g) := by
  change ContDiff ℝ ∞ fun x => g x • coordTwoForm 0 1 + coordTwoForm 2 3
  exact (hg.smul contDiff_const).add contDiff_const

theorem weightedForm_nondegenerate (g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (hx : g x ≠ 0)
    (v : Fin 4 → ℝ) (hv : ∀ w, weightedForm g x ![v, w] = 0) : v = 0 := by
  have h0 := hv ![0, 1, 0, 0]
  have h1 := hv ![1, 0, 0, 0]
  have h2 := hv ![0, 0, 0, 1]
  have h3 := hv ![0, 0, 1, 0]
  simp [weightedForm_apply, hx] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

theorem contDiff_one_add_sq (k : Fin 4) : ContDiff ℝ ∞ fun y : Fin 4 → ℝ => 1 + y k ^ 2 :=
  contDiff_const.add ((contDiff_apply ℝ ℝ k).pow 2)

theorem fderiv_one_add_sq (k : Fin 4) (x u : Fin 4 → ℝ) :
    fderiv ℝ (fun y : Fin 4 → ℝ => 1 + y k ^ 2) x u = 2 * x k * u k := by
  rw [(((hasFDerivAt_apply (𝕜 := ℝ) k x).pow 2).const_add 1).fderiv]
  simp

/-- Instance in dimension four: the standard form `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `ℝ⁴`. -/
theorem exists_symplecticForm_four :
    ∃ σ : SymplecticForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ),
      ∀ x, σ.toFun x = weightedForm (fun _ => 1) x := by
  refine (exists_symplecticForm_model_iff (weightedForm fun _ => 1)).mpr
    ⟨weightedForm_contDiff _ contDiff_const, fun x => ?_, fun x v hv => ?_⟩
  · ext v
    rw [extDeriv_weightedForm _ contDiff_const]
    simp
  · exact weightedForm_nondegenerate _ x one_ne_zero v hv

/-- Instance with a closed non-constant form: `(1 + x₀²) dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `ℝ⁴`. -/
theorem exists_symplecticForm_four_closed :
    ∃ σ : SymplecticForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ),
      ∀ x, σ.toFun x = weightedForm (fun y => 1 + y 0 ^ 2) x := by
  refine (exists_symplecticForm_model_iff (weightedForm fun y => 1 + y 0 ^ 2)).mpr
    ⟨weightedForm_contDiff _ (contDiff_one_add_sq 0), fun x => ?_, fun x v hv => ?_⟩
  · ext v
    rw [extDeriv_weightedForm _ (contDiff_one_add_sq 0), fderiv_one_add_sq, fderiv_one_add_sq,
      fderiv_one_add_sq]
    simp
    ring
  · exact weightedForm_nondegenerate _ x (by positivity) v hv

/-- Non-instance: `(1 + x₂²) dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `ℝ⁴` is smooth and nondegenerate at
every point, but not closed: its exterior derivative is `2 x₂ dx₂ ∧ dx₀ ∧ dx₁`. -/
theorem not_exists_symplecticForm_four_nonclosed :
    ¬ ∃ σ : SymplecticForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ),
      ∀ x, σ.toFun x = weightedForm (fun y => 1 + y 2 ^ 2) x := fun h => by
  have h2 := ((exists_symplecticForm_model_iff (weightedForm fun y => 1 + y 2 ^ 2)).mp h).2.1
    ![0, 0, 1, 0]
  have h3 := congrArg (fun f : (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ =>
    f ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]]) h2
  simp only [extDeriv_weightedForm _ (contDiff_one_add_sq 2), fderiv_one_add_sq] at h3
  simp at h3

end Forms

theorem localTwoForm_areaForm (x : E2) :
    Manifold.localTwoForm 𝓘(ℝ, E2) E2 (fun _ => areaForm) x = fun _ => areaForm :=
  localTwoForm_self (fun _ => areaForm) x

theorem extDerivWithin_const_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E [⋀^Fin 2]→L[ℝ] ℝ) (s : Set E) (y : E) :
    extDerivWithin (fun _ : E => c) s y = 0 := by
  simp only [extDerivWithin, fderivWithin_const_apply]
  rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

/-- `(ℝ², dx ∧ dy)` as a symplectic manifold. -/
def stdSymplectic : SymplecticForm 𝓘(ℝ, E2) E2 where
  toFun _ := areaForm
  contDiffWithinAt x := (congrArg (fun f => ContDiffWithinAt ℝ ∞ f (range 𝓘(ℝ, E2))
    (extChartAt 𝓘(ℝ, E2) x x)) (localTwoForm_areaForm x)).mpr contDiffWithinAt_const
  closed x := (congrArg (fun f => extDerivWithin f (range 𝓘(ℝ, E2)) (extChartAt 𝓘(ℝ, E2) x x) = 0)
    (localTwoForm_areaForm x)).mpr (extDerivWithin_const_eq_zero _ _ _)
  nondegenerate _ v hv := areaForm_nondegenerate v hv

@[simp] theorem stdSymplectic_toFun (x : E2) : stdSymplectic.toFun x = areaForm := rfl

/-- The standard form `dx ∧ dy` on `ℝ²` is closed and nondegenerate. -/
theorem exists_symplecticForm_areaForm :
    ∃ σ : SymplecticForm 𝓘(ℝ, E2) E2, ∀ x, σ.toFun x = areaForm :=
  ⟨stdSymplectic, fun _ => rfl⟩

/-- Non-instance: the zero 2-form on `ℝ²` is not symplectic. -/
theorem not_exists_symplecticForm_zero :
    ¬ ∃ σ : SymplecticForm 𝓘(ℝ, E2) E2, ∀ x, σ.toFun x = 0 := by
  rintro ⟨σ, hσ⟩
  have h := σ.nondegenerate 0 ![1, 0] (fun w => by rw [hσ]; rfl)
  have h' := congrFun (h : (![1, 0] : E2) = 0) 0
  simp at h'
  exact one_ne_zero h'

section TwoCharts

/-- The chart of the plane that multiplies by `c`. -/
def scaleChart (c : ℝ) (hc : c ≠ 0) : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ) :=
  (Homeomorph.smulOfNeZero c hc).toOpenPartialHomeomorph

/-- The factor of the chart used at a point: `2` at the origin and `1` elsewhere. -/
def chartScale (p : Fin 2 → ℝ) : ℝ := if p = 0 then 2 else 1

theorem chartScale_ne_zero (p : Fin 2 → ℝ) : chartScale p ≠ 0 := by
  unfold chartScale
  split_ifs <;> norm_num

/-- The plane with the atlas of all scalings, where the chart at the origin is the doubling
map and the chart at any other point is the identity. In the chart at a point `p`, a tangent
vector with coordinates `v` stands for the vector `v / chartScale p` of the plane. -/
def TwoChartPlane : Type := Fin 2 → ℝ

/-- The point of the plane under a point of the two-chart plane. -/
def TwoChartPlane.val (p : TwoChartPlane) : Fin 2 → ℝ := p

/-- The point of the two-chart plane over a point of the plane. -/
def TwoChartPlane.of (p : Fin 2 → ℝ) : TwoChartPlane := p

theorem TwoChartPlane.val_of (p : Fin 2 → ℝ) : (TwoChartPlane.of p).val = p :=
  rfl

instance : TopologicalSpace TwoChartPlane := inferInstanceAs (TopologicalSpace (Fin 2 → ℝ))

instance : ChartedSpace (Fin 2 → ℝ) TwoChartPlane where
  atlas := {e | ∃ (c : ℝ) (hc : c ≠ 0), e = scaleChart c hc}
  chartAt p := scaleChart (chartScale p.val) (chartScale_ne_zero p.val)
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := ⟨_, _, rfl⟩

instance : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ TwoChartPlane :=
  isManifold_of_contDiffOn 𝓘(ℝ, Fin 2 → ℝ) ∞ TwoChartPlane (by
    rintro e e' ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    have h : ContDiff ℝ ∞ fun z : Fin 2 → ℝ => c' • c⁻¹ • z :=
      (contDiff_id.const_smul c⁻¹).const_smul c'
    exact h.contDiffOn)

theorem extChartAt_twoChartPlane (x z : TwoChartPlane) :
    extChartAt 𝓘(ℝ, Fin 2 → ℝ) x z = chartScale x.val • z.val := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe]
  rfl

theorem extChartAt_twoChartPlane_symm (x : TwoChartPlane) (z : Fin 2 → ℝ) :
    (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x).symm z = TwoChartPlane.of ((chartScale x.val)⁻¹ • z) := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl]
  rfl

/-- The derivative of the inverse of the chart at `x`, read in the chart at the image
point, is the ratio of the two chart factors. -/
theorem mfderivWithin_twoChartPlane (x : TwoChartPlane) (y : Fin 2 → ℝ) :
    mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x).symm
        (range 𝓘(ℝ, Fin 2 → ℝ)) y =
      (chartScale ((chartScale x.val)⁻¹ • y) * (chartScale x.val)⁻¹) •
        ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  have hr : range 𝓘(ℝ, Fin 2 → ℝ) = univ := by simp
  rw [hr, mfderivWithin_univ]
  apply HasMFDerivAt.mfderiv
  have hf : ⇑(extChartAt 𝓘(ℝ, Fin 2 → ℝ) x).symm =
      fun z => TwoChartPlane.of ((chartScale x.val)⁻¹ • z) :=
    funext (extChartAt_twoChartPlane_symm x)
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact (continuous_const_smul (chartScale x.val)⁻¹).continuousAt
  · have hw : writtenInExtChartAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) y
        (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x).symm =
        fun z => chartScale ((chartScale x.val)⁻¹ • y) • (chartScale x.val)⁻¹ • z := by
      funext z
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_twoChartPlane_symm,
        extChartAt_twoChartPlane, TwoChartPlane.val_of]
      simp [chartAt_self_eq]
    rw [hw, ← smul_smul]
    exact (((hasFDerivAt_id _).const_smul (chartScale x.val)⁻¹).const_smul
      (chartScale ((chartScale x.val)⁻¹ • y))).hasFDerivWithinAt

theorem smul_areaForm_comp_smul (a k : ℝ) (v : Fin 2 → Fin 2 → ℝ) :
    ((a • areaForm).compContinuousLinearMap (k • ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) v =
      ((a * k ^ 2) • areaForm) v := by
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  have hc : (⇑(k • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) ∘ ![v 0, v 1]) =
      ![k • v 0, k • v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply, hc,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, areaForm_apply,
    areaForm_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The chart expression of a multiple `s dx ∧ dy` of the area form on the two-chart
plane. -/
theorem localTwoForm_twoChartPlane (s : TwoChartPlane → ℝ) (x : TwoChartPlane) :
    Manifold.localTwoForm 𝓘(ℝ, Fin 2 → ℝ) TwoChartPlane (fun q => s q • areaForm) x =
      fun y => (s (TwoChartPlane.of ((chartScale x.val)⁻¹ • y)) *
        (chartScale ((chartScale x.val)⁻¹ • y) * (chartScale x.val)⁻¹) ^ 2) • areaForm := by
  funext y
  ext v
  simp only [Manifold.localTwoForm, mfderivWithin_twoChartPlane, extChartAt_twoChartPlane_symm]
  exact smul_areaForm_comp_smul _ _ v

/-- Instance on a manifold whose charts differ from point to point: the area form of the plane,
written in the frames of the two-chart plane, is `(chartScale p)⁻² dx ∧ dy` at `p`. This family
is not constant, but its chart expressions are, since the frame at the origin is doubled. -/
theorem exists_symplecticForm_twoChartPlane :
    ∃ σ : SymplecticForm 𝓘(ℝ, E2) TwoChartPlane,
      ∀ p, σ.toFun p = ((chartScale p.val)⁻¹ ^ 2) • areaForm := by
  have key : ∀ x : TwoChartPlane, Manifold.localTwoForm 𝓘(ℝ, E2) TwoChartPlane
      (fun q => ((chartScale q.val)⁻¹ ^ 2) • areaForm) x =
        fun _ => ((chartScale x.val)⁻¹ ^ 2) • areaForm := fun x => by
    rw [localTwoForm_twoChartPlane]
    funext y
    congr 1
    have h1 := chartScale_ne_zero ((chartScale x.val)⁻¹ • y)
    have hx := chartScale_ne_zero x.val
    simp only [TwoChartPlane.val_of]
    generalize chartScale ((chartScale x.val)⁻¹ • y) = k at h1
    field_simp
  refine ⟨{ toFun := fun q => ((chartScale q.val)⁻¹ ^ 2) • areaForm
            contDiffWithinAt := fun x => ?_
            closed := fun x => ?_
            nondegenerate := fun x v hv => ?_ }, fun _ => rfl⟩
  · exact (congrArg (fun f => ContDiffWithinAt ℝ ∞ f (range 𝓘(ℝ, E2))
      (extChartAt 𝓘(ℝ, E2) x x)) (key x)).mpr contDiffWithinAt_const
  · exact (congrArg (fun f => extDerivWithin f (range 𝓘(ℝ, E2)) (extChartAt 𝓘(ℝ, E2) x x) = 0)
      (key x)).mpr (extDerivWithin_const_eq_zero _ _ _)
  · refine areaForm_nondegenerate v fun w => ?_
    have h : (chartScale x.val)⁻¹ ^ 2 * areaForm ![v, w] = 0 := hv w
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (inv_ne_zero (chartScale_ne_zero _)))

/-- Non-instance: on the two-chart plane the constant family `dx ∧ dy` is not a smooth form.
In the chart at the origin it reads `dx ∧ dy` at the origin and `(1/4) dx ∧ dy` elsewhere,
as the derivative of the change of charts enters the chart expression. -/
theorem not_exists_symplecticForm_twoChartPlane_const :
    ¬ ∃ σ : SymplecticForm 𝓘(ℝ, E2) TwoChartPlane, ∀ p, σ.toFun p = areaForm := by
  rintro ⟨σ, hσ⟩
  have hσ' : σ.toFun = fun _ => (1 : ℝ) • areaForm := funext fun q => by rw [hσ, one_smul]
  have h := σ.contDiffWithinAt (TwoChartPlane.of 0)
  have h0 : extChartAt 𝓘(ℝ, E2) (TwoChartPlane.of 0) (TwoChartPlane.of 0) = 0 := by
    rw [extChartAt_twoChartPlane]
    simp [TwoChartPlane.val_of]
  have hr : range 𝓘(ℝ, E2) = univ := by simp
  have hs : chartScale (0 : E2) = 2 := if_pos rfl
  rw [hσ', localTwoForm_twoChartPlane, h0, hr, TwoChartPlane.val_of, hs] at h
  have hc := (ContinuousAlternatingMap.apply ℝ E2 ℝ ![![1, 0], ![0, 1]]).continuous.continuousAt.comp
    ((continuousWithinAt_univ _ _).mp h.continuousWithinAt)
  have hk : ∀ y : E2, (ContinuousAlternatingMap.apply ℝ E2 ℝ ![![1, 0], ![0, 1]] ∘
      fun y : E2 => (1 * (chartScale ((2 : ℝ)⁻¹ • y) * (2 : ℝ)⁻¹) ^ 2) • areaForm) y =
        (chartScale ((2 : ℝ)⁻¹ • y) * (2 : ℝ)⁻¹) ^ 2 := fun y => by
    simp [areaForm_apply]
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : E2)}ᶜ))
  have h2 : Filter.Tendsto (ContinuousAlternatingMap.apply ℝ E2 ℝ ![![1, 0], ![0, 1]] ∘
      fun y : E2 => (1 * (chartScale ((2 : ℝ)⁻¹ • y) * (2 : ℝ)⁻¹) ^ 2) • areaForm)
      (nhdsWithin 0 {(0 : E2)}ᶜ) (nhds (1 / 4)) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
    have hy' : (2 : ℝ)⁻¹ • y ≠ 0 := smul_ne_zero (by norm_num) hy
    rw [hk, chartScale, if_neg hy']
    norm_num
  have h3 := tendsto_nhds_unique h1 h2
  rw [hk, smul_zero, hs] at h3
  norm_num at h3

end TwoCharts

section VaryingFrames

/-- The factor `1 + x₂²` of the frame at a point of `ℝ⁴`. -/
def frameFactor (p : Fin 4 → ℝ) : ℝ := 1 + p 2 ^ 2

theorem frameFactor_ne_zero (p : Fin 4 → ℝ) : frameFactor p ≠ 0 := by
  unfold frameFactor
  positivity

/-- The space `ℝ⁴` with varying frames: in the chart at `p` a tangent vector with coordinates `v`
stands for the vector `frameFactor p • v`. -/
def FrameSpace : Type := Fin 4 → ℝ

/-- The point of `ℝ⁴` under a point of this space. -/
def FrameSpace.val (p : FrameSpace) : Fin 4 → ℝ := p

instance : TopologicalSpace FrameSpace := inferInstanceAs (TopologicalSpace (Fin 4 → ℝ))

/-- The chart that divides by `c`. -/
def divideChart (c : ℝ) (hc : c ≠ 0) : OpenPartialHomeomorph FrameSpace (Fin 4 → ℝ) :=
  (Homeomorph.smulOfNeZero (α := Fin 4 → ℝ) c hc).symm.toOpenPartialHomeomorph

instance : ChartedSpace (Fin 4 → ℝ) FrameSpace where
  atlas := {e | ∃ (c : ℝ) (hc : c ≠ 0), e = divideChart c hc}
  chartAt p := divideChart (frameFactor p.val) (frameFactor_ne_zero p.val)
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := ⟨_, _, rfl⟩

instance : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ FrameSpace :=
  isManifold_of_contDiffOn 𝓘(ℝ, Fin 4 → ℝ) ∞ FrameSpace (by
    rintro e e' ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    have h : ContDiff ℝ ∞ fun z : Fin 4 → ℝ => c'⁻¹ • c • z :=
      (contDiff_id.const_smul c).const_smul c'⁻¹
    exact h.contDiffOn)

/-- The derivative of the inverse of the chart at `x` is the ratio of the two factors. -/
theorem mfderivWithin_frameSpace (x : FrameSpace) (y : Fin 4 → ℝ) :
    mfderivWithin 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm
        (range 𝓘(ℝ, Fin 4 → ℝ)) y =
      ((frameFactor (frameFactor x.val • y))⁻¹ * frameFactor x.val) •
        ContinuousLinearMap.id ℝ (Fin 4 → ℝ) := by
  have h1 : Continuous fun z : Fin 4 → ℝ => frameFactor x.val • z := continuous_const_smul _
  rw [show range 𝓘(ℝ, Fin 4 → ℝ) = univ by simp, mfderivWithin_univ, ← smul_smul]
  refine HasMFDerivAt.mfderiv ⟨h1.continuousAt, ?_⟩
  exact (((hasFDerivAt_id y).const_smul (frameFactor x.val)).const_smul
    (frameFactor (frameFactor x.val • y))⁻¹).hasFDerivWithinAt

/-- Instance in dimension four on a manifold whose charts vary with the point: the standard form
of `ℝ⁴` has the coefficient `(1 + x₂²)²` in these frames. -/
theorem exists_symplecticForm_frameSpace :
    ∃ σ : SymplecticForm 𝓘(ℝ, Fin 4 → ℝ) FrameSpace,
      ∀ p, σ.toFun p = frameFactor p.val ^ 2 • (coordTwoForm 0 1 + coordTwoForm 2 3) := by
  have key (x : FrameSpace) : Manifold.localTwoForm 𝓘(ℝ, Fin 4 → ℝ) FrameSpace
      (fun p => frameFactor p.val ^ 2 • (coordTwoForm 0 1 + coordTwoForm 2 3)) x =
        fun _ => frameFactor x.val ^ 2 • (coordTwoForm 0 1 + coordTwoForm 2 3) := by
    funext y
    ext v
    have h := frameFactor_ne_zero (frameFactor x.val • y)
    have h1 := (coordTwoForm (n := 4) 0 1 + coordTwoForm 2 3).toMultilinearMap.map_smul_univ
      (fun _ => (frameFactor (frameFactor x.val • y))⁻¹ * frameFactor x.val) v
    simp only [Manifold.localTwoForm, mfderivWithin_frameSpace]
    refine (congrArg (frameFactor (frameFactor x.val • y) ^ 2 * ·) h1).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    refine congrArg (· * _) ?_
    field_simp
  refine ⟨{ toFun := fun p => frameFactor p.val ^ 2 • (coordTwoForm 0 1 + coordTwoForm 2 3)
            contDiffWithinAt := fun x => ?_
            closed := fun x => ?_
            nondegenerate := fun x v hv => ?_ }, fun _ => rfl⟩
  · rw [key]
    exact contDiffWithinAt_const
  · rw [key]
    exact extDerivWithin_const_eq_zero _ _ _
  · refine weightedForm_nondegenerate (fun _ => 1) x.val one_ne_zero v fun w => ?_
    rw [weightedForm, one_smul]
    exact (smul_eq_zero.mp (hv w)).resolve_left (pow_ne_zero 2 (frameFactor_ne_zero _))

end VaryingFrames

section Corners

/-- The coordinate form `dx ∧ dy` of the Euclidean plane, from the two projections. -/
def planeArea : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((EuclideanSpace.proj (0 : Fin 2)).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (0 : Fin 1)
        (EuclideanSpace.proj (1 : Fin 2))))

/-- The value of `dx ∧ dy` on a pair of vectors. -/
theorem planeArea_apply (v w : EuclideanSpace ℝ (Fin 2)) :
    planeArea ![v, w] = v 0 * w 1 - w 0 * v 1 := by
  simp [planeArea, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth_apply, sub_eq_add_neg]

/-- In a model with corners the chart expression of a field of forms is the field read through
the inverse of the model on its range, whether at an inner point, an edge or a corner. -/
theorem eqOn_localTwoForm_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (σ : (x : H) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : H) :
    EqOn (Manifold.localTwoForm I H σ x) (fun y => σ (I.symm y)) (range I) := by
  intro y hy
  have hd := (I.hasMFDerivWithinAt_symm hy).mfderivWithin (I.uniqueMDiffOn y hy)
  ext v
  simp [Manifold.localTwoForm, chartAt_self_eq, hd]
  rfl

/-- Instance with edges and a corner: `(1 + x) dx ∧ dy` on the closed quadrant. It is
nondegenerate there, although its coefficient vanishes at `x = -1`, off the quadrant. -/
theorem exists_symplecticForm_quadrant :
    ∃ σ : SymplecticForm (modelWithCornersEuclideanQuadrant 2) (EuclideanQuadrant 2),
      ∀ p, σ.toFun p = (1 + p.val 0) • planeArea := by
  set J := modelWithCornersEuclideanQuadrant 2 with hJ
  let σ₀ : (p : EuclideanQuadrant 2) → TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun p => (1 + p.val 0) • planeArea
  have hval : ∀ x, EqOn (Manifold.localTwoForm J (EuclideanQuadrant 2) σ₀ x)
      (fun y => (1 + y 0) • planeArea) (range J) := fun x y hy => by
    rw [eqOn_localTwoForm_model J σ₀ x hy]
    obtain ⟨p, rfl⟩ := hy
    show (1 + (J.symm (J p)).val 0) • planeArea = (1 + (J p) 0) • planeArea
    rw [show J.symm (J p) = p from J.left_inv p]
    rfl
  have hmem : ∀ x : EuclideanQuadrant 2, extChartAt J x x ∈ range J := fun x => by simp
  refine ⟨{ toFun := σ₀
            contDiffWithinAt := fun x => ?_
            closed := fun x => ?_
            nondegenerate := fun x v hv => ?_ }, fun _ => rfl⟩
  · have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => (1 + y 0) • planeArea :=
      ((contDiff_const (c := (1 : ℝ))).add
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).smul contDiff_const
    exact h.contDiffWithinAt.congr (hval x) (hval x (hmem x))
  · ext v
    refine (extDerivWithin _ _ _).toAlternatingMap.map_linearDependent v fun h => ?_
    have hcard := h.fintype_card_le_finrank
    simp at hcard
  · have hx : (1 + x.val 0) ≠ 0 := by have := x.2 0; positivity
    have key : ∀ w : EuclideanSpace ℝ (Fin 2), planeArea ![v, w] = 0 := fun w => by
      have h : (1 + x.val 0) * planeArea ![v, w] = 0 := hv w
      exact (mul_eq_zero.mp h).resolve_left hx
    have h0 := key (EuclideanSpace.single 1 1)
    have h1 := key (EuclideanSpace.single 0 1)
    erw [planeArea_apply] at h0 h1
    simp at h0 h1
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact h0
    · exact h1

end Corners

section Hamiltonian

theorem eq_of_areaForm (u v : E2) (h : ∀ w, areaForm ![u, w] = areaForm ![v, w]) : u = v := by
  have h0 := h ![1, 0]
  have h1 := h ![0, 1]
  simp [areaForm_apply] at h0 h1
  funext i; fin_cases i <;> simp [h0, h1]

theorem hamiltonianVectorField_spec (ψ : E2 → ℝ) (x v : E2)
    (hv : ∀ w : E2, areaForm ![v, w] = fderiv ℝ ψ x w) :
    stdSymplectic.hamiltonianVectorField ψ x = v := by
  have hex : ∃ u : TangentSpace 𝓘(ℝ, E2) x, ∀ w, stdSymplectic.toFun x ![u, w] =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ψ x w := ⟨v, fun w => by rw [mfderiv_eq_fderiv]; exact hv w⟩
  rw [SymplecticForm.hamiltonianVectorField, dif_pos hex]
  have hm : ∀ w : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ψ x w = fderiv ℝ ψ x w := fun w => by
    rw [mfderiv_eq_fderiv]; rfl
  have hu : ∀ w : E2, areaForm ![(hex.choose : E2), w] = fderiv ℝ ψ x w := fun w =>
    (hex.choose_spec w).trans (hm w)
  exact eq_of_areaForm _ _ fun w => (hu w).trans (hv w).symm

/-- Value on the plane: the Hamiltonian vector field of `ψ` for `dx ∧ dy` is
`(∂ψ/∂y, -∂ψ/∂x)`. -/
theorem hamiltonianVectorField_std (ψ : E2 → ℝ) (x : E2) :
    stdSymplectic.hamiltonianVectorField ψ x =
      ![fderiv ℝ ψ x ![0, 1], -(fderiv ℝ ψ x ![1, 0])] := by
  apply hamiltonianVectorField_spec
  intro w
  have hw : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by
    funext i; fin_cases i <;> simp
  conv_rhs => rw [hw, map_add, map_smul, map_smul]
  simp only [areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

theorem fderiv_coord (i : Fin 2) (x : E2) :
    fderiv ℝ (fun p : E2 => p i) x = ContinuousLinearMap.proj i :=
  (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv

/-- Characterisation (sign convention): on `(ℝ², dx ∧ dy)` the Hamiltonian vector field of the
coordinate `x` is `-∂/∂y`, as `(dx ∧ dy)(-∂/∂y, ·) = dx`. -/
theorem hamiltonianVectorField_coord_zero (x : E2) :
    stdSymplectic.hamiltonianVectorField (fun p => p 0) x = ![0, -1] := by
  rw [hamiltonianVectorField_std, fderiv_coord]
  simp
  rfl

/-- Characterisation (sign convention): on `(ℝ², dx ∧ dy)` the Hamiltonian vector field of the
coordinate `y` is `∂/∂x`, as `(dx ∧ dy)(∂/∂x, ·) = dy`. -/
theorem hamiltonianVectorField_coord_one (x : E2) :
    stdSymplectic.hamiltonianVectorField (fun p => p 1) x = ![1, 0] := by
  rw [hamiltonianVectorField_std, fderiv_coord]
  simp
  rfl

/-- Degenerate case: the Hamiltonian vector field of a constant function vanishes. -/
theorem hamiltonianVectorField_const (c : ℝ) (x : E2) :
    stdSymplectic.hamiltonianVectorField (fun _ => c) x = ![0, 0] := by
  rw [hamiltonianVectorField_std]
  simp
  rfl

/-- Value on the plane: the Poisson bracket for `dx ∧ dy` is
`{ψ, χ} = ∂ψ/∂x ∂χ/∂y - ∂ψ/∂y ∂χ/∂x`. -/
theorem poissonBracket_plane (ψ χ : E2 → ℝ) (x : E2) :
    stdSymplectic.poissonBracket ψ χ x =
      fderiv ℝ ψ x ![1, 0] * fderiv ℝ χ x ![0, 1] -
        fderiv ℝ ψ x ![0, 1] * fderiv ℝ χ x ![1, 0] := by
  simp only [SymplecticForm.poissonBracket]
  rw [hamiltonianVectorField_std, hamiltonianVectorField_std]
  change areaForm ![_, _] = _
  simp only [areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Computation: `{x, y} = 1` on `(ℝ², dx ∧ dy)`. -/
theorem poissonBracket_coord (x : E2) :
    stdSymplectic.poissonBracket (fun p => p 0) (fun p => p 1) x = 1 := by
  rw [poissonBracket_plane, fderiv_coord, fderiv_coord]
  simp

end Hamiltonian

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A symplectic form is antisymmetric at every point: `ω(w, v) = -ω(v, w)`. -/
theorem symplecticForm_swap (σ : SymplecticForm I M) (x : M) (v w : TangentSpace I x) :
    σ.toFun x ![w, v] = -σ.toFun x ![v, w] :=
  σ.toFun_swap_two x v w

/-- In finite dimension nondegeneracy makes `v ↦ ω(v, ·)` a bijection from the tangent vectors
at a point to the covectors: every covector `α` is `ω(v, ·)` for exactly one `v`. -/
theorem existsUnique_symplecticForm_eq [FiniteDimensional ℝ E] (σ : SymplecticForm I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : ∃! v : TangentSpace I x, ∀ w, σ.toFun x ![v, w] = α w := by
  obtain ⟨v, hv⟩ := (σ.flat_bijective x).2 α.toLinearMap
  refine ⟨v, fun w => LinearMap.congr_fun hv w, fun u hu => ?_⟩
  exact σ.flat_injective x (LinearMap.ext fun w => (hu w).trans (LinearMap.congr_fun hv w).symm)

/-- The defining property, in finite dimension: `ω(H_ψ, w) = dψ(w)` for every tangent
vector `w`. -/
theorem hamiltonianVectorField_pairing [FiniteDimensional ℝ E] (σ : SymplecticForm I M)
    (ψ : M → ℝ) (x : M) (w : TangentSpace I x) :
    σ.toFun x ![σ.hamiltonianVectorField ψ x, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w :=
  σ.toFun_hamiltonianVectorField ψ x w

/-- Uniqueness: a tangent vector `v` with `ω(v, w) = dψ(w)` for every `w` is the value of the
Hamiltonian vector field of `ψ`. -/
theorem hamiltonianVectorField_unique (σ : SymplecticForm I M) (ψ : M → ℝ) (x : M)
    (v : TangentSpace I x) (hv : ∀ w, σ.toFun x ![v, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w) :
    σ.hamiltonianVectorField ψ x = v :=
  (σ.eq_hamiltonianVectorField_of_toFun_eq ψ x v hv).symm

/-- A function is constant to first order along its own Hamiltonian vector field:
`dψ(H_ψ) = ω(H_ψ, H_ψ) = 0`. -/
theorem mfderiv_hamiltonianVectorField_self [FiniteDimensional ℝ E] (σ : SymplecticForm I M)
    (ψ : M → ℝ) (x : M) : mfderiv I 𝓘(ℝ, ℝ) ψ x (σ.hamiltonianVectorField ψ x) = 0 := by
  rw [← hamiltonianVectorField_pairing]
  exact (σ.toFun x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

/-- Characterisation: the Poisson bracket is alternating, `{ψ, ψ} = 0`. -/
theorem poissonBracket_self (σ : SymplecticForm I M) (ψ : M → ℝ) : σ.poissonBracket ψ ψ = 0 := by
  funext x
  show σ.toFun x ![_, _] = 0
  exact (σ.toFun x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

/-- The Poisson bracket is antisymmetric: `{χ, ψ} = -{ψ, χ}`. -/
theorem poissonBracket_swap (σ : SymplecticForm I M) (ψ χ : M → ℝ) (x : M) :
    σ.poissonBracket χ ψ x = -σ.poissonBracket ψ χ x :=
  σ.toFun_swap_two x _ _

/-- In finite dimension the bracket is a derivative along a Hamiltonian vector field:
`{ψ, χ} = dψ(H_χ)`. -/
theorem poissonBracket_eq_mfderiv [FiniteDimensional ℝ E] (σ : SymplecticForm I M)
    (ψ χ : M → ℝ) (x : M) :
    σ.poissonBracket ψ χ x = mfderiv I 𝓘(ℝ, ℝ) ψ x (σ.hamiltonianVectorField χ x) :=
  hamiltonianVectorField_pairing σ ψ x _

/-- In finite dimension `{ψ, χ} = -dχ(H_ψ)`. -/
theorem poissonBracket_eq_neg_mfderiv [FiniteDimensional ℝ E] (σ : SymplecticForm I M)
    (ψ χ : M → ℝ) (x : M) :
    σ.poissonBracket ψ χ x = -mfderiv I 𝓘(ℝ, ℝ) χ x (σ.hamiltonianVectorField ψ x) := by
  rw [poissonBracket_swap σ χ ψ x, poissonBracket_eq_mfderiv σ χ ψ x]
  rfl

end General

/-- The rotation Hamiltonian `(x² + y²) / 2`. -/
def rotHam (p : E2) : ℝ := (p 0 ^ 2 + p 1 ^ 2) / 2

theorem rotHam_contDiff : ContDiff ℝ ∞ rotHam :=
  (((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)).div_const 2

section Rotation

theorem hasFDerivAt_rotHam (p : E2) :
    HasFDerivAt rotHam (p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
      p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p := by
  have e : rotHam = fun q : E2 => (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) := by
    funext q
    simp only [rotHam]
    ring
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p).pow 2)).const_mul (1 / 2 : ℝ)
  rw [e]
  refine h.congr_fderiv ?_
  ext w
  simp
  ring

/-- Value: the Hamiltonian vector field of `(x² + y²) / 2` on `(ℝ², dx ∧ dy)` is the rotation
field `(y, -x)`. -/
theorem hamiltonianVectorField_rotHam (p : E2) :
    stdSymplectic.hamiltonianVectorField rotHam p = ![p 1, -p 0] := by
  apply hamiltonianVectorField_spec
  intro w
  rw [(hasFDerivAt_rotHam p).fderiv]
  simp [areaForm_apply]
  ring

end Rotation

/-- Value: multiples of the rotation Hamiltonian commute for the bracket. -/
theorem poissonBracket_rot (s t : ℝ) (x : E2) :
    stdSymplectic.poissonBracket (fun p => s * rotHam p) (fun p => t * rotHam p) x = 0 := by
  have hd : ∀ c : ℝ, fderiv ℝ (fun p => c * rotHam p) x = c • fderiv ℝ rotHam x := fun c =>
    fderiv_const_mul (rotHam_contDiff.differentiable (by simp) x) c
  simp only [SymplecticForm.poissonBracket]
  rw [hamiltonianVectorField_std, hamiltonianVectorField_std, hd s, hd t]
  show areaForm ![_, _] = _
  simp only [areaForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_apply, smul_eq_mul]
  ring

end
