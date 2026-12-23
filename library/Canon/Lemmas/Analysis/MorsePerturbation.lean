/-
Generic linear perturbations of a smooth function are Morse functions, and having a degenerate
critical point in a compact set is a closed condition on the parameters of a family.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear perturbations and nondegenerate critical points

A critical point `x` of a function `f` on an inner product space is *nondegenerate* when the
second derivative `fderiv ℝ (fderiv ℝ f) x`, a bilinear form, has trivial kernel: for every
`u ≠ 0` there is `v` with `fderiv ℝ (fderiv ℝ f) x u v ≠ 0`.

## Main results

* `MorsePerturbation.ae_forall_nondegenerate_of_isAddHaarMeasure`: for a smooth function `g` on
  an open subset `U` of a finite-dimensional real inner product space, and almost every `a`, all
  critical points in `U` of `y ↦ g y + ⟪a, y⟫` are nondegenerate.  The parameters `a` that fail
  are the critical values of the map `x ↦ -∇g(x)`, a null set by Sard's lemma in equal
  dimensions (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`).
* `MorsePerturbation.ae_forall_nondegenerate`: the same in the plane `EuclideanSpace ℝ (Fin 2)`
  for the Lebesgue measure.
* `MorsePerturbation.isClosed_setOf_exists_ne_zero_apply_eq_zero`: on a finite-dimensional space
  the continuous linear maps that are not injective form a closed set.
* `MorsePerturbation.isClosed_setOf_exists_degenerate`: for a family of functions on the plane
  with jointly continuous first and second derivatives, the parameters for which some critical
  point in a given compact set is degenerate form a closed set.
-/

open scoped RealInnerProductSpace ContDiff
open MeasureTheory

namespace MorsePerturbation

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of a function perturbed by the linear form `y ↦ ⟪a, y⟫`. -/
theorem fderiv_add_inner {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (a : E) :
    fderiv ℝ (fun y => g y + ⟪a, y⟫) x = fderiv ℝ g x + innerSL ℝ a :=
  (hg.hasFDerivAt.add (innerSL ℝ a).hasFDerivAt).fderiv

/-- The second derivative of a function is not changed by the linear perturbation
`y ↦ ⟪a, y⟫`, on an open set where the function is differentiable. -/
theorem fderiv_fderiv_add_inner {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : DifferentiableOn ℝ g U) {x : E} (hx : x ∈ U) (a : E) :
    fderiv ℝ (fderiv ℝ (fun y => g y + ⟪a, y⟫)) x = fderiv ℝ (fderiv ℝ g) x := by
  have h : fderiv ℝ (fun y => g y + ⟪a, y⟫) =ᶠ[nhds x] fun y => fderiv ℝ g y + innerSL ℝ a := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_add_inner ((hg y hy).differentiableAt (hU.mem_nhds hy)) a
  rw [h.fderiv_eq, fderiv_add_const]

end General

section Sard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a smooth function `g` on an open subset `U` of a finite-dimensional real inner product
space and almost every `a`, all critical points in `U` of `y ↦ g y + ⟪a, y⟫` are nondegenerate.
This is Sard's lemma for the gradient of `g`. -/
theorem ae_forall_nondegenerate_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ᵐ a ∂μ, ∀ x ∈ U, fderiv ℝ (fun y => g y + ⟪a, y⟫) x = 0 →
      ∀ u : E, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ (fun y => g y + ⟪a, y⟫)) x u v ≠ 0 := by
  -- a continuous linear left inverse `Φ` of `a ↦ ⟪a, ·⟫`
  have hinj : LinearMap.ker (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have h := congrArg (fun φ : E →L[ℝ] ℝ => φ a) ha
    simpa using h
  obtain ⟨Φl, hΦl⟩ :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap.exists_leftInverse_of_injective hinj
  let Φ : (E →L[ℝ] ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap Φl
  have hΦ : ∀ a : E, Φ (innerSL ℝ a) = a := fun a => by
    have h := congrArg (fun f : E →ₗ[ℝ] E => f a) hΦl
    simpa [Φ] using h
  -- the bad parameters are critical values of `F = -Φ ∘ Dg`
  let F : E → E := fun x => -Φ (fderiv ℝ g x)
  let F' : E → E →L[ℝ] E := fun x => -(Φ ∘L fderiv ℝ (fderiv ℝ g) x)
  have hF : ∀ x ∈ U, HasFDerivAt F (F' x) x := by
    intro x hx
    have hgx : ContDiffAt ℝ ∞ g x := hg.contDiffAt (hU.mem_nhds hx)
    have key : ∀ n : ℕ, ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := fun n => mod_cast le_top
    have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hgx.fderiv_right (m := 1) (by exact_mod_cast key 2)).differentiableAt one_ne_zero
    exact (Φ.hasFDerivAt.comp x hd.hasFDerivAt).neg
  have hnull : μ (F '' {x ∈ U | (F' x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x hx => (hF x hx.1).hasFDerivWithinAt) (fun x hx => hx.2)
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro a ha
  simp only [Set.mem_ofPred_eq] at ha
  push Not at ha
  obtain ⟨x, hxU, hcrit, u, hu, hdeg⟩ := ha
  have hgd : DifferentiableOn ℝ g U := hg.differentiableOn (by simp)
  have hgx : DifferentiableAt ℝ g x := (hgd x hxU).differentiableAt (hU.mem_nhds hxU)
  rw [fderiv_add_inner hgx] at hcrit
  rw [fderiv_fderiv_add_inner hU hgd hxU] at hdeg
  refine ⟨x, ⟨hxU, ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hker
    apply hu
    have hmem : u ∈ LinearMap.ker (F' x : E →ₗ[ℝ] E) := by
      rw [LinearMap.mem_ker]
      have h0 : fderiv ℝ (fderiv ℝ g) x u = 0 := ContinuousLinearMap.ext hdeg
      simp [F', h0]
    rw [hker] at hmem
    simpa using hmem
  · have h : fderiv ℝ g x = -innerSL ℝ a := eq_neg_of_add_eq_zero_left hcrit
    simp [F, h, hΦ]

end Sard

/-- For a smooth function `g` on an open subset `U` of the plane and almost every `a`, all
critical points in `U` of the linear perturbation `y ↦ g y + ⟪a, y⟫` are nondegenerate: the
perturbed function is a Morse function on `U`. -/
theorem ae_forall_nondegenerate {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ᵐ a : EuclideanSpace ℝ (Fin 2), ∀ x ∈ U,
      fderiv ℝ (fun y => g y + ⟪a, y⟫) x = 0 →
        ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
          ∃ v, fderiv ℝ (fderiv ℝ (fun y => g y + ⟪a, y⟫)) x u v ≠ 0 :=
  ae_forall_nondegenerate_of_isAddHaarMeasure volume hU hg

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a finite-dimensional space, the continuous linear maps that are not injective form a
closed set: a limit of maps that each kill a unit vector kills a unit vector, by compactness of
the unit sphere. -/
theorem isClosed_setOf_exists_ne_zero_apply_eq_zero :
    IsClosed {A : E →L[ℝ] F | ∃ u : E, u ≠ 0 ∧ A u = 0} := by
  have hset : {A : E →L[ℝ] F | ∃ u : E, u ≠ 0 ∧ A u = 0} =
      Prod.fst '' {q : (E →L[ℝ] F) × Metric.sphere (0 : E) 1 | q.1 (q.2 : E) = 0} := by
    ext A
    constructor
    · rintro ⟨u, hu, hAu⟩
      refine ⟨(A, ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu]⟩), ?_, rfl⟩
      simp [hAu]
    · rintro ⟨⟨A', u⟩, hq, rfl⟩
      exact ⟨u, ne_zero_of_mem_unit_sphere u, hq⟩
  rw [hset]
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  refine isClosedMap_fst_of_compactSpace _ ?_
  exact isClosed_eq (by fun_prop) continuous_const

end Closed

set_option linter.unusedVariables false in
/-- Degenerate critical points are a closed condition on the parameter: for a family `G a` of
functions on the plane whose first and second derivatives are jointly continuous on an open set
`U`, and a compact subset `K` of `U`, the set of parameters `a` for which `G a` has a degenerate
critical point in `K` is closed.  Hence the set of parameters for which `G a` is a Morse function
near `K` is open. -/
theorem isClosed_setOf_exists_degenerate {P : Type*} [TopologicalSpace P]
    {U K : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {G : P → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h1 : ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (G q.1) q.2)
      (Set.univ ×ˢ U))
    (h2 : ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin 2) => fderiv ℝ (fderiv ℝ (G q.1)) q.2)
      (Set.univ ×ˢ U)) :
    IsClosed {a : P | ∃ x ∈ K, fderiv ℝ (G a) x = 0 ∧
      ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ ∀ v, fderiv ℝ (fderiv ℝ (G a)) x u v = 0} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hmaps : ∀ q : P × K, ((q.1, (q.2 : EuclideanSpace ℝ (Fin 2))) :
      P × EuclideanSpace ℝ (Fin 2)) ∈ (Set.univ : Set P) ×ˢ U :=
    fun q => ⟨Set.mem_univ _, hKU q.2.2⟩
  have hincl : Continuous (fun q : P × K => ((q.1, (q.2 : EuclideanSpace ℝ (Fin 2))) :
      P × EuclideanSpace ℝ (Fin 2))) := by fun_prop
  have c1 : Continuous (fun q : P × K => fderiv ℝ (G q.1) (q.2 : EuclideanSpace ℝ (Fin 2))) :=
    h1.comp_continuous hincl hmaps
  have c2 : Continuous
      (fun q : P × K => fderiv ℝ (fderiv ℝ (G q.1)) (q.2 : EuclideanSpace ℝ (Fin 2))) :=
    h2.comp_continuous hincl hmaps
  have hT : IsClosed ({q : P × K | fderiv ℝ (G q.1) (q.2 : EuclideanSpace ℝ (Fin 2)) = 0} ∩
      (fun q : P × K => fderiv ℝ (fderiv ℝ (G q.1)) (q.2 : EuclideanSpace ℝ (Fin 2))) ⁻¹'
        {A | ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ A u = 0}) :=
    (isClosed_eq c1 continuous_const).inter
      (isClosed_setOf_exists_ne_zero_apply_eq_zero.preimage c2)
  convert isClosedMap_fst_of_compactSpace _ hT using 1
  ext a
  constructor
  · rintro ⟨x, hxK, hcrit, u, hu, hdeg⟩
    exact ⟨(a, ⟨x, hxK⟩), ⟨hcrit, u, hu, ContinuousLinearMap.ext hdeg⟩, rfl⟩
  · rintro ⟨⟨a', x⟩, ⟨hcrit, u, hu, hdeg⟩, rfl⟩
    exact ⟨x, x.2, hcrit, u, hu, fun v => by
      rw [show fderiv ℝ (fderiv ℝ (G a')) (x : EuclideanSpace ℝ (Fin 2)) u = 0 from hdeg]
      rfl⟩

end MorsePerturbation
