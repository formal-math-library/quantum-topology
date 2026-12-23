import Canon.Geometry.Manifold.AlmostComplex
import Canon.Geometry.Manifold.VectorBundle.TangentStructure
import Canon.Lemmas.Manifold.AlmostComplexShear
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom

namespace AlmostComplexSanity

open scoped Manifold ContDiff Topology
open Bundle

/-- Multiplication by a constant `c : ℂ` on every tangent space of `E`, as a real endomorphism. -/
noncomputable def mulJ (c : ℂ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun _ ↦ (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

/-- `mulJ c` is multiplication by `c`. -/
theorem mulJ_apply (c : ℂ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x v : E) :
    @Eq E (mulJ c E x v) (c • v) := rfl

/-- Complex conjugation as a (global) chart of `ℂ`. -/
noncomputable def conjChart : OpenPartialHomeomorph ℂ ℂ :=
  Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph

/-- Complex conjugation is a real-smooth chart of `ℂ`: it lies in the smooth maximal atlas. -/
theorem conjChart_mem_maximalAtlas : conjChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ :=
  StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _
    ⟨Complex.conjCLE.contDiff.contDiffOn, Complex.conjCLE.symm.contDiff.contDiffOn⟩

/-- The derivative of the conjugation chart is conjugation. -/
theorem mfderiv_conjChart (y : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjChart y = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  rw [mfderiv_eq_fderiv]
  exact Complex.conjCLE.fderiv

/-- The quarter turn `(a, b) ↦ (-b, a)` of the real plane. -/
noncomputable def quarterTurn : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The field `J_y (v₁, v₂) = (i v₁, i v₂ + conj y₂ * conj v₁)` on `ℂ × ℂ`, a field of
endomorphisms that varies with the point. -/
noncomputable def shearField :
    ∀ x : ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ) x :=
  fun x ↦ Complex.shearJ x

/-- The field `J_y (v₁, v₂) = (i v₁, i v₂ + ‖y‖ * conj v₁)` on `ℂ × ℂ`, with a kink at
the origin. -/
noncomputable def kinkField :
    ∀ x : ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ) x :=
  fun x ↦ Complex.shearOp (‖x‖ : ℂ)

/-- The zero field is a smooth section of the endomorphism bundle of any manifold (it is the zero
section). -/
theorem contMDiff_endSection_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x =>
      TotalSpace.mk' (E := fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (E →L[ℝ] E) x 0 :=
  contMDiff_zeroSection ℝ _

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Characterisation: multiplication by a square root `c` of `-1` is an almost-complex structure
on `E`. Catches `J² = +1` in place of `J² = -1`, and a smoothness clause no constant field meets.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isAlmostComplexStructure_mulJ {c : ℂ} (hc : c * c = -1) :
    IsAlmostComplexStructure (M := E) (mulJ c E) where
  comp_self x := by
    ext v
    have h : c • c • (show E from v) = -(show E from v) := by rw [smul_smul, hc, neg_one_smul]
    exact h
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2 contDiffAt_const

/-- Test (the source's standard coordinate form `∂/∂xʳ ↦ ∂/∂yʳ`, `∂/∂yʳ ↦ -∂/∂xʳ`):
multiplication by `i` on `E` (e.g. `ℂⁿ`) is integrable, the model chart putting it in standard
form. Catches `J² = +1`, and a chart condition that drops the factor `i` (asks `J` to be the
identity in charts). Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isIntegrable_mulJ_I : IsIntegrableAlmostComplexStructure (mulJ Complex.I E) where
  toIsAlmostComplexStructure := isAlmostComplexStructure_mulJ Complex.I_mul_I
  exists_chart x := by
    refine ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x, ?_⟩
    intro y _ v
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y = ContinuousLinearMap.id ℝ E := by
      simp only [chartAt_self_eq]
      exact mfderiv_id
    simp only [hd]
    rfl

end General

/-- Characterisation (agreement with the library's carrier of `ht-def-almost-complex-manifold`):
on every manifold `M` modelled on a complex normed space `E`, `IsAlmostComplexStructure J` holds
iff `J` is the field of a smooth almost complex structure `Manifold.AlmostComplexStructure
𝓘(ℝ, E) M ∞`. No Hausdorff or finite-dimensionality hypothesis. Catches any smoothness or law
clause other than the carrier's.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isAlmostComplexStructure_iff_exists_almostComplexStructure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    IsAlmostComplexStructure J ↔
      ∃ J' : Manifold.AlmostComplexStructure 𝓘(ℝ, E) M ∞, J'.J = J := by
  constructor
  · intro h
    exact ⟨⟨J, fun x v ↦ congrArg (fun L ↦ L v) (h.comp_self x), h.contMDiff⟩, rfl⟩
  · rintro ⟨J', rfl⟩
    exact ⟨fun x ↦ ContinuousLinearMap.ext (J'.J_J x), J'.contMDiff⟩

/-- Degenerate case: on a manifold modelled on a zero space `E` (`Subsingleton E`), the zero
field is an almost-complex structure (there `0 = -1`). Catches a definition demanding a nonzero
`J` or a nonzero tangent space.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isAlmostComplexStructure_zero_of_subsingleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Subsingleton E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    IsAlmostComplexStructure (fun x : M ↦ (0 : TangentSpace 𝓘(ℝ, E) x →L[ℝ] _)) where
  comp_self _ := ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim (α := E) _ _
  contMDiff := contMDiff_endSection_zero

/-- Inhabitant (`ℂ`, `J = i`): the standard almost-complex structure of the complex line. Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isAlmostComplexStructure_complex :
    IsAlmostComplexStructure (M := ℂ) (mulJ Complex.I ℂ) :=
  isAlmostComplexStructure_mulJ Complex.I_mul_I

/-- Non-instance: the zero field on `ℂ` is not an almost-complex structure (it is smooth, but
`0 ∘ 0 ≠ -1`). Catches a definition that drops the law `J² = -1`.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem not_isAlmostComplexStructure_zero :
    ¬ IsAlmostComplexStructure (E := ℂ) (M := ℂ) (fun _ ↦ 0) := by
  intro h
  have h0 := congrArg (fun L ↦ L (1 : ℂ)) (h.comp_self 0)
  change @Eq ℂ 0 (-1) at h0
  norm_num at h0

/-- Non-instance: the field on `ℂ` that is `i` off the origin and `-i` at it satisfies `J² = -1`
at every point but is not smooth (it is not even continuous at the origin). Catches a
definition that drops the smoothness of `J`.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem not_isAlmostComplexStructure_jump :
    ¬ IsAlmostComplexStructure (M := ℂ)
      (fun x ↦ mulJ (if x = 0 then -Complex.I else Complex.I) ℂ x) := by
  intro h
  have h1 := (contMDiffAt_endSection_model_iff _ (0 : ℂ)).1 (h.contMDiff 0)
  have hc : ContinuousAt (fun x : ℂ ↦ if x = 0 then -Complex.I else Complex.I) 0 :=
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt.comp h1.continuousAt).congr
      (Filter.Eventually.of_forall fun x ↦ mul_one (if x = 0 then -Complex.I else Complex.I))
  have hl : Filter.Tendsto (fun x : ℂ ↦ if x = 0 then -Complex.I else Complex.I) (𝓝[≠] 0)
      (𝓝 Complex.I) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (if_neg hx).symm)
  have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hl
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    simp only [if_true] at this
    linear_combination -this
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero, or_self] at h2

/-- Inhabitant over a real model (the real plane, in the source's coordinate form
`∂/∂x ↦ ∂/∂y`, `∂/∂y ↦ -∂/∂x`): the constant field of quarter turns is an almost-complex
structure of `ℝ × ℝ`, a model space with no complex structure in scope. Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isAlmostComplexStructure_quarterTurn :
    IsAlmostComplexStructure (M := ℝ × ℝ) (fun _ ↦ quarterTurn) ∧
      quarterTurn (1, 0) = (0, 1) ∧ quarterTurn (0, 1) = (-1, 0) := by
  have happ (v : ℝ × ℝ) : quarterTurn v = (-v.2, v.1) := rfl
  refine ⟨⟨fun _ ↦ ContinuousLinearMap.ext fun v ↦ ?_,
    fun x₀ ↦ (contMDiffAt_endSection_model_iff _ x₀).2 contDiffAt_const⟩, ?_, ?_⟩
  · change quarterTurn (quarterTurn (show ℝ × ℝ from v)) = -(show ℝ × ℝ from v)
    rw [happ, happ]
    rfl
  · rw [happ, neg_zero]
  · rw [happ]

/-- Characterisation (the source's standing assumption, dimension `2n`): a nonempty manifold
modelled on a finite-dimensional real space and carrying an almost-complex structure has even
dimension, because `det J_x ^ 2 = (-1) ^ dim`. On finite-dimensional models the predicate is thus
the source's notion on manifolds of dimension `2n`.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem even_finrank_of_isAlmostComplexStructure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [Nonempty M]
    {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : IsAlmostComplexStructure J) : Even (Module.finrank ℝ E) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine LinearMap.even_finrank_of_comp_self_eq_neg_id (V := E)
    (show E →L[ℝ] E from J x).toLinearMap (LinearMap.ext fun v ↦ ?_)
  exact congrArg (fun L : E →L[ℝ] E ↦ L v) (h.comp_self x)

/-- Non-instance (odd dimension): the real line carries no almost-complex structure at all.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem not_isAlmostComplexStructure_real
    (J : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x) :
    ¬ IsAlmostComplexStructure J := by
  intro h
  have h1 := even_finrank_of_isAlmostComplexStructure h
  rw [Module.finrank_self] at h1
  exact Nat.not_even_one h1

/-- Inhabitant (a field that varies with the point): on `ℂ × ℂ` the field
`J_y (v₁, v₂) = (i v₁, i v₂ + conj y₂ * conj v₁)` squares to `-1` at every point and is smooth, so
it is an almost-complex structure. Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isAlmostComplexStructure_shearField :
    IsAlmostComplexStructure (M := ℂ × ℂ) shearField where
  comp_self x := Complex.shearJ_comp_self x
  contMDiff x₀ :=
    (contMDiffAt_endSection_model_iff _ x₀).2 Complex.contDiff_shearJ.contDiffAt

/-- Non-instance (continuous but not smooth): the field
`J_y (v₁, v₂) = (i v₁, i v₂ + ‖y‖ * conj v₁)` on `ℂ × ℂ` satisfies `J² = -1` at every point and is
continuous, but it is not differentiable at the origin, so it is no almost-complex structure.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem not_isAlmostComplexStructure_kinkField :
    ¬ IsAlmostComplexStructure (M := ℂ × ℂ) kinkField := by
  intro h
  have h1 := (contMDiffAt_endSection_model_iff _ (0 : ℂ × ℂ)).1 (h.contMDiff 0)
  exact Complex.not_differentiableAt_shearOp_norm (h1.differentiableAt (by simp))

/-- Inhabitant (`ℂ`, `J = i`): the standard complex structure of the complex line is integrable. Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isIntegrable_complex : IsIntegrableAlmostComplexStructure (M := ℂ) (mulJ Complex.I ℂ) :=
  isIntegrable_mulJ_I

/-- Characterisation (the charts are those of the smooth maximal atlas): the conjugate structure
`J = -i` on `ℂ` is integrable, through the conjugation chart `z ↦ z̄`, which is not a chart of
`ℂ`'s given atlas. Catches charts taken from the given atlas `atlas ℂ ℂ` only (then integrability
would depend on the atlas, and `-i` would fail), and a chart condition with the wrong sign of `i`.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isIntegrable_mulJ_neg_I :
    IsIntegrableAlmostComplexStructure (M := ℂ) (mulJ (-Complex.I) ℂ) where
  toIsAlmostComplexStructure := isAlmostComplexStructure_mulJ (by rw [neg_mul_neg, Complex.I_mul_I])
  exists_chart _ := by
    refine ⟨conjChart, conjChart_mem_maximalAtlas, Set.mem_univ _, fun y _ v ↦ ?_⟩
    rw [mfderiv_conjChart]
    have key (w : ℂ) : (starRingEnd ℂ) (-Complex.I * w) = Complex.I * (starRingEnd ℂ) w := by
      simp only [neg_mul, map_neg, map_mul, Complex.conj_I, neg_neg]
    exact key v

/-- Non-instance (an almost-complex structure that is not integrable): the field
`J_y (v₁, v₂) = (i v₁, i v₂ + conj y₂ * conj v₁)` on `ℂ × ℂ` is an almost-complex structure
(`isAlmostComplexStructure_shearField`), and at each single point `y` a linear chart brings `J_y`
to multiplication by `i` (`Complex.exists_chart_mfderiv_shearJ_eq_smul`); but no chart of the
smooth structure does so on an open set. Indeed the components `f` of such a chart would satisfy
`∂f/∂z̄₂ = 0` and `∂f/∂z̄₁ = -(i/2) z̄₂ ∂f/∂z₂`, and applying `∂/∂z̄₂` to the second equation gives
`∂f/∂z₂ = 0`: the chart would have no derivative along the second factor.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem not_isIntegrable_shearField :
    ¬ IsIntegrableAlmostComplexStructure (M := ℂ × ℂ) shearField := by
  intro h
  obtain ⟨e, he, hx, hJ⟩ := h.exists_chart 0
  exact Complex.not_mfderiv_shearJ_eq_smul he hx hJ

/-- Degenerate case: on a manifold modelled on a zero space `E` (`Subsingleton E`), the zero
field is integrable, every chart putting it in standard form (`0 = i • 0`). Catches a definition
demanding a nonzero `J` or a nonzero tangent space.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isIntegrable_zero_of_subsingleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Subsingleton E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    IsIntegrableAlmostComplexStructure (fun x : M ↦ (0 : TangentSpace 𝓘(ℝ, E) x →L[ℝ] _)) where
  toIsAlmostComplexStructure := isAlmostComplexStructure_zero_of_subsingleton
  exists_chart x := ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x,
    fun _ _ _ ↦ Subsingleton.elim (α := E) _ _⟩

/-- The predicate `IsAlmostComplexStructure` is stated over a real normed model space `E`, with no
complex structure on `E` in scope, and its law `J ∘ J = -1` is read off at every point. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (h : IsAlmostComplexStructure J) (x : M) :
    (J x).comp (J x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  h.comp_self x

end AlmostComplexSanity
