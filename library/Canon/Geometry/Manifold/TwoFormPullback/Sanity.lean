import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Teichmuller.TwoFormPullback
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Checks of the pullback of two-forms

The pullback of a smooth two-form along a smooth map is a smooth two-form.  It is linear in the
form and commutes with products of one-forms and with the exterior derivative.  Identities,
composites, maps of the plane and their Jacobian determinants, polar coordinates, and the
comparison with the pullback of forms of every degree.
-/

noncomputable section

open scoped Manifold

namespace Manifold.TwoFormPullbackSanity

section Smooth

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {f : M → N}

/-- The pullback of a smooth two-form along a smooth map is a smooth two-form. -/
theorem isSmoothForm_pullbackTwoForm (hf : ContMDiff I J ∞ f)
    {α : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ} (hα : IsSmoothForm J α) :
    IsSmoothForm I (pullbackTwoForm I J f α) :=
  hα.pullback hf

/-- The pullback commutes with the exterior derivative of one-forms: `f^* (dβ) = d (f^* β)`. -/
theorem pullbackTwoForm_extDeriv (hf : ContMDiff I J ∞ f)
    {β : (y : N) → TangentSpace J y [⋀^Fin 1]→L[ℝ] ℝ} (hβ : IsSmoothForm J β) :
    pullbackTwoForm I J f (extDeriv J β) = extDeriv I (Manifold.pullback I J f β) :=
  (extDeriv_pullback hβ hf).symm

/-- The pullback of a closed two-form along a smooth map is closed. -/
theorem extDeriv_pullbackTwoForm_eq_zero (hf : ContMDiff I J ∞ f)
    {α : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ} (hα : IsSmoothForm J α)
    (hd : extDeriv J α = 0) : extDeriv I (pullbackTwoForm I J f α) = 0 :=
  (extDeriv_pullback hα hf).trans ((congrArg (Manifold.pullback I J f) hd).trans (pullback_zero f))

end Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  (K : ModelWithCorners ℝ E'' H'') {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- The pullback of a sum of forms is the sum of their pullbacks. -/
theorem pullbackTwoForm_add (f : M → N) (α β : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ) :
    pullbackTwoForm I J f (α + β) = pullbackTwoForm I J f α + pullbackTwoForm I J f β :=
  pullback_add f α β

/-- The pullback of the product of a function `h` and a form is the product of `h ∘ f` and the
pullback of the form; for a constant function this is linearity. -/
theorem pullbackTwoForm_smul (f : M → N) (h : N → ℝ)
    (α : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ) :
    pullbackTwoForm I J f (fun y => h y • α y) = fun x => h (f x) • pullbackTwoForm I J f α x :=
  rfl

/-- The pullback of the wedge product of two one-forms is the wedge product of their
pullbacks. -/
theorem pullbackTwoForm_wedgeOne (f : M → N)
    (α β : (y : N) → TangentSpace J y [⋀^Fin 1]→L[ℝ] ℝ) :
    pullbackTwoForm I J f (wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) α β) =
      wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (Manifold.pullback I J f α)
        (Manifold.pullback I J f β) :=
  pullback_wedgeOne f _ α β

/-- The identity pulls every form back to itself. -/
theorem pullbackTwoForm_id (α : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    pullbackTwoForm I I id α = α := by
  funext x
  simp only [pullbackTwoForm, mfderiv_id]
  exact ContinuousAlternatingMap.ext fun v => rfl

/-- Pulling back along a composite is pulling back twice, in the reverse order. -/
theorem pullbackTwoForm_comp {f : M → N} {g : N → P} (hf : ∀ x, MDiffAt f x)
    (hg : ∀ y, MDiffAt g y) (α : (z : P) → TangentSpace K z [⋀^Fin 2]→L[ℝ] ℝ) :
    pullbackTwoForm I K (g ∘ f) α = pullbackTwoForm I J f (pullbackTwoForm J K g α) := by
  funext x
  simp only [pullbackTwoForm, mfderiv_comp x (hg (f x)) (hf x)]
  exact ContinuousAlternatingMap.ext fun v => rfl

/-- A constant map pulls every form back to zero. -/
theorem pullbackTwoForm_const (c : N) (α : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ) :
    pullbackTwoForm I J (fun _ : M => c) α = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [pullbackTwoForm, mfderiv_const]
  exact (α c).map_coord_zero 0 rfl

/-- At a point where the map has no differential the pullback is zero. -/
theorem pullbackTwoForm_of_not_mdifferentiableAt {f : M → N} {x : M}
    (hf : ¬ MDifferentiableAt I J f x) (α : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ) :
    pullbackTwoForm I J f α x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [pullbackTwoForm, mfderiv_zero_of_not_mdifferentiableAt hf]
  exact (α (f x)).map_coord_zero 0 rfl

/-- A form is determined by its pullback along a surjective map with surjective differentials, such
as the projection onto a quotient. -/
theorem eq_of_pullbackTwoForm_eq {f : M → N} (hf : Function.Surjective f)
    (hd : ∀ x, Function.Surjective (mfderiv I J f x))
    {α β : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ}
    (h : pullbackTwoForm I J f α = pullbackTwoForm I J f β) : α = β :=
  sub_eq_zero.1 (eq_zero_of_pullback_eq_zero hf hd (funext fun x =>
    ContinuousAlternatingMap.ext fun v => sub_eq_zero.2 (congrArg (fun a => a x v) h)))

/-- A dilation of a vector space by `c` multiplies a constant form by `c²`. -/
theorem pullbackTwoForm_smul_id (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (x : E) (v w : E) :
    pullbackTwoForm 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => c • y) (fun _ => ω) x ![v, w] =
      c ^ 2 * ω ![v, w] := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => c • y) x = c • ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id x).const_smul c).fderiv
  have hv : (fun i => c • ![v, w] i) = fun i => (fun _ : Fin 2 => c) i • ![v, w] i := rfl
  simp only [pullbackTwoForm, h]
  show ω (fun i => c • ![v, w] i) = _
  rw [hv]
  exact (ω.toContinuousMultilinearMap.map_smul_univ (fun _ => c) ![v, w]).trans (by simp [sq])

/-- On a space of dimension two a map multiplies a constant form by its Jacobian determinant. -/
theorem pullbackTwoForm_eq_det_mul (hE : Module.finrank ℝ E = 2) (f : E → E)
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (x v w : E) :
    pullbackTwoForm 𝓘(ℝ, E) 𝓘(ℝ, E) f (fun _ => ω) x ![v, w] =
      (fderiv ℝ f x).det * ω ![v, w] := by
  have hf : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hE
  let e : Module.Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hE
  have h (u : Fin 2 → E) : ω u = ω e * e.det u :=
    congrArg (fun a => a u) (AlternatingMap.eq_smul_basis_det e ω.toAlternatingMap)
  simp only [pullbackTwoForm, mfderiv_eq_fderiv]
  refine (h (⇑(fderiv ℝ f x : E →ₗ[ℝ] E) ∘ ![v, w])).trans ?_
  rw [h ![v, w], e.det_comp]
  exact mul_left_comm _ _ _

/-- The map `(r, θ) ↦ (r cos θ, r sin θ)` pulls the area form `dx ∧ dy` back to `r dr ∧ dθ`: it
multiplies every constant form by `r`. -/
theorem pullbackTwoForm_polar (ω : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) (p v w : ℝ × ℝ) :
    pullbackTwoForm 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) (fun _ => ω) p ![v, w] =
        p.1 * ω ![v, w] := by
  rw [pullbackTwoForm_eq_det_mul (by simp), show (fun q : ℝ × ℝ =>
    (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) = polarCoord.symm from rfl,
    (hasFDerivAt_polarCoord_symm p).fderiv, det_fderivPolarCoordSymm]

/-- The pullback of two-forms is the case of degree two of the pullback of forms. -/
theorem pullbackTwoForm_eq_pullback (f : M → N)
    (α : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ) :
    pullbackTwoForm I J f α = Manifold.pullback I J f α :=
  rfl

/-- On normed spaces, for any map, it gives on pairs of vectors the pullback of two-forms read as
functions of two vectors. -/
theorem pullbackTwoForm_eq_teichmuller (Φ : E → E') (α : E' → E' [⋀^Fin 2]→L[ℝ] ℝ) (y v w : E) :
    pullbackTwoForm 𝓘(ℝ, E) 𝓘(ℝ, E') Φ α y ![v, w] =
      Teichmuller.pullbackTwoForm Φ (fun z a b => α z ![a, b]) y v w := by
  simp only [pullbackTwoForm, Teichmuller.pullbackTwoForm, mfderiv_eq_fderiv]
  show α (Φ y) (fun i => fderiv ℝ Φ y (![v, w] i)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- On the plane the dilation by `2` pulls the area form, with value `1` on the standard basis,
back to the form with value `4` there. -/
theorem exists_area_pullbackTwoForm :
    ∃ ω : (Fin 2 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ, ω ![![1, 0], ![0, 1]] = 1 ∧
      pullbackTwoForm 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun y => (2 : ℝ) • y) (fun _ => ω)
        (0 : Fin 2 → ℝ) ![![1, 0], ![0, 1]] = 4 := by
  let f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => (Fin 2 → ℝ)) ℝ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      fun i => ContinuousLinearMap.proj i
  have hω : f.alternatization ![![1, 0], ![0, 1]] = 1 := by
    rw [ContinuousMultilinearMap.alternatization_apply_apply]
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [hu, Finset.sum_pair (by decide)]
    simp [f, Fin.prod_univ_two]
  exact ⟨f.alternatization, hω, by rw [pullbackTwoForm_smul_id, hω]; norm_num⟩

end Manifold.TwoFormPullbackSanity

end
