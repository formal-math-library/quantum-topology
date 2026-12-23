import Canon.Geometry.Manifold.SurfaceComplexStructure
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Lemmas.Manifold.AlmostComplexShear
import Canon.Lemmas.Manifold.TiltComplexStructure
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests for `Surface.ComplexStructure`

The standard structure `J = i` of the plane `ℂ`, a structure that varies from point to point,
fields that fail each clause of the definition, the algebra of `J` on a tangent plane, and the
agreement with the library's almost complex structures.
-/

namespace SurfaceComplexStructureSanity

open Bundle
open scoped Manifold ContDiff Topology

attribute [local instance] Complex.finrank_real_complex_fact

/-- The field `x ↦ Complex.tiltOp (f x)` of endomorphisms of the tangent spaces of the plane `ℂ`: in the basis `1, i` its matrix at `x` is `!![a, -(1 + a ^ 2); 1, -a]` with `a = f x`,
which squares to `-1`. -/
noncomputable def tiltField (f : ℂ → ℝ) :
    ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  fun x ↦ Complex.tiltOp (f x)

/-- The field `tiltField f` is a `C^n` section of the endomorphism bundle when `f` is `C^n`. -/
theorem contMDiff_tiltField {n : ℕ∞ω} {f : ℂ → ℝ} (hf : ContDiff ℝ n f) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) n fun x =>
      TotalSpace.mk' (E := fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)
        (ℂ →L[ℝ] ℂ) x (tiltField f x) :=
  fun x₀ ↦ (contMDiffAt_endSection_model_iff _ x₀).2 (Complex.contDiff_tiltOp_comp hf).contDiffAt

/-- The field `tiltField f` squares to `-1` at every point. -/
theorem tiltField_comp_self (f : ℂ → ℝ) (x : ℂ) :
    (tiltField f x).comp (tiltField f x) =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x) :=
  ContinuousLinearMap.ext fun v ↦ Complex.tiltOp_tiltOp (f x) v

/-! ### Examples -/

/-- Inhabitant (the source's example): the plane `ℂ` carries the standard complex structure
`J = i`, multiplication by `i` on every tangent space. -/
theorem exists_complexStructure_mul_I :
    ∃ S : Surface.ComplexStructure ℂ ℂ, ∀ p v : ℂ, @Eq ℂ (S.J p v) (Complex.I * v) :=
  ⟨⟨tiltField fun _ ↦ 0, contMDiff_tiltField contDiff_const, tiltField_comp_self _⟩,
    fun _ v ↦ Complex.tiltOp_zero_apply v⟩

/-- The standard structure `J = i` of the plane is integrable: the identity chart brings it to
multiplication by `i` (the source remarks that in dimension two this holds for every `J`). -/
theorem isIntegrable_of_mul_I (S : Surface.ComplexStructure ℂ ℂ)
    (hS : ∀ p v : ℂ, @Eq ℂ (S.J p v) (Complex.I * v)) :
    IsIntegrableAlmostComplexStructure (E := ℂ) S.J where
  comp_self := S.J_comp_J
  contMDiff := S.contMDiff_J
  exists_chart x := by
    refine ⟨chartAt ℂ x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source ℂ x, ?_⟩
    intro y _ v
    have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) y = ContinuousLinearMap.id ℝ ℂ := by
      simp only [chartAt_self_eq]
      exact mfderiv_id
    simp only [hd]
    exact hS y v

/-- Inhabitant (a structure that varies with the point): on the plane `ℂ` there is a complex
structure whose matrix at `p`, in the basis `1, i`, is `!![a, -(1 + a ^ 2); 1, -a]` with
`a = re p`. On the imaginary axis it is the standard structure, elsewhere it is not. -/
theorem exists_complexStructure_tilt :
    ∃ S : Surface.ComplexStructure ℂ ℂ, ∀ p v : ℂ,
      @Eq ℂ (S.J p v) ⟨p.re * v.re - (1 + p.re ^ 2) * v.im, v.re - p.re * v.im⟩ :=
  ⟨⟨tiltField Complex.re, contMDiff_tiltField Complex.reCLM.contDiff, tiltField_comp_self _⟩,
    fun p v ↦ Complex.tiltOp_apply p.re v⟩

/-- Value: the structure of `exists_complexStructure_tilt` sends the tangent vector `1` at the
point `p` to `re p + i`; at `p = 2` this is `2 + i`, not `i`. -/
theorem complexStructure_tilt_one (S : Surface.ComplexStructure ℂ ℂ)
    (hS : ∀ p v : ℂ, @Eq ℂ (S.J p v) ⟨p.re * v.re - (1 + p.re ^ 2) * v.im, v.re - p.re * v.im⟩)
    (p : ℂ) : @Eq ℂ (S.J p (1 : ℂ)) (p.re + Complex.I) ∧
      @Eq ℂ (S.J 2 (1 : ℂ)) (2 + Complex.I) := by
  refine ⟨?_, ?_⟩
  · rw [hS]; apply Complex.ext <;> simp
  · rw [hS]; apply Complex.ext <;> simp

/-- A complex structure is determined by its field `J`: the structure carries no other datum. -/
theorem complexStructure_eq_of_J_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (S S' : Surface.ComplexStructure E M) (h : S.J = S'.J) : S = S' :=
  Surface.ComplexStructure.ext h

/-! ### Fields that are not complex structures -/

/-- Non-instance: the identity field is not a complex structure (`id ∘ id = id ≠ -id`). Catches
the law `J ∘ J = id`. -/
theorem not_exists_complexStructure_id :
    ¬ ∃ S : Surface.ComplexStructure ℂ ℂ, ∀ p v : ℂ, @Eq ℂ (S.J p v) v := by
  rintro ⟨S, hS⟩
  have h := congrArg (fun L ↦ L (1 : ℂ)) (S.J_comp_J 0)
  change @Eq ℂ (S.J 0 (S.J 0 (1 : ℂ))) (-1) at h
  rw [hS, hS] at h
  norm_num at h

/-- Non-instance: the field `J_p = (1 + re p) • i` is smooth and squares to `-1` at the points of
the imaginary axis, but not at `p = 1`, where its square is `-4`. Catches a law asked at some
point only. -/
theorem not_exists_complexStructure_scaled :
    ¬ ∃ S : Surface.ComplexStructure ℂ ℂ,
      ∀ p v : ℂ, @Eq ℂ (S.J p v) ((1 + p.re) • (Complex.I * v)) := by
  rintro ⟨S, hS⟩
  have h := congrArg (fun L ↦ L (1 : ℂ)) (S.J_comp_J 1)
  change @Eq ℂ (S.J 1 (S.J 1 (1 : ℂ))) (-1) at h
  rw [hS, hS] at h
  have h2 := congrArg Complex.re h
  norm_num at h2

/-- Non-instance (continuous, not smooth): the field with matrix `!![a, -(1 + a ^ 2); 1, -a]`,
`a = |re p|`, squares to `-1` at every point and is continuous, but it is not differentiable at
the origin. Catches a definition asking only continuity of `J`. -/
theorem not_exists_complexStructure_kink :
    ¬ ∃ S : Surface.ComplexStructure ℂ ℂ, S.J = tiltField fun x ↦ |x.re| := by
  rintro ⟨S, hS⟩
  have h0 := S.contMDiff_J 0
  rw [hS] at h0
  have h1 := (contMDiffAt_endSection_model_iff _ (0 : ℂ)).1 h0
  exact Complex.not_differentiableAt_abs_re
    (Complex.differentiableAt_of_tiltOp_comp (h1.differentiableAt (by simp)))

/-- Non-instance (not continuous): the field with matrix `!![a, -(1 + a ^ 2); 1, -a]`, where
`a = 0` on the left half plane and `a = 1` elsewhere, squares to `-1` at every point but jumps
across the imaginary axis. Catches a definition with no regularity of `J`. -/
theorem not_exists_complexStructure_step :
    ¬ ∃ S : Surface.ComplexStructure ℂ ℂ,
      S.J = tiltField fun x ↦ if x.re < 0 then 0 else 1 := by
  rintro ⟨S, hS⟩
  have h0 := S.contMDiff_J 0
  rw [hS] at h0
  have h1 := (contMDiffAt_endSection_model_iff _ (0 : ℂ)).1 h0
  exact Complex.not_continuousAt_ite_re (Complex.continuousAt_of_tiltOp_comp h1.continuousAt)

/-! ### The algebra of `J` on a tangent plane -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Applying `J` twice is `-1`. -/
theorem J_apply_J (S : Surface.ComplexStructure E M) (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    S.J p (S.J p v) = -v :=
  congrArg (fun L ↦ L v) (S.J_comp_J p)

/-- `J p` is a linear automorphism of the tangent plane, with inverse `-J p`. -/
theorem bijective_J (S : Surface.ComplexStructure E M) (p : M) : Function.Bijective (S.J p) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun v ↦ -S.J p v, fun v ↦ ?_, fun v ↦ ?_⟩
  · change -S.J p (S.J p v) = v
    rw [J_apply_J, neg_neg]
  · change S.J p (-S.J p v) = v
    rw [map_neg, J_apply_J, neg_neg]

/-- `J p` has no real eigenvector: a nonzero tangent vector is never sent to a real multiple of
itself, since `c ^ 2 = -1` has no real solution. Catches the law `J ∘ J = id`. -/
theorem J_ne_smul (S : Surface.ComplexStructure E M) (p : M) {v : TangentSpace 𝓘(ℝ, E) p}
    (hv : v ≠ 0) (c : ℝ) : S.J p v ≠ c • v := by
  intro h
  have h2 : -v = (c * c) • v := by
    rw [← J_apply_J S p v, h, map_smul, h, smul_smul]
  have h3 : (c * c + 1) • v = 0 := by
    rw [add_smul, one_smul, ← h2, neg_add_cancel]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · nlinarith [mul_self_nonneg c]
  · exact hv h4

/-- The tangent plane is a complex line: for a nonzero tangent vector `v`, the vectors `v` and
`J p v` span the tangent space at `p`. This is where the dimension two enters. -/
theorem span_pair_J (S : Surface.ComplexStructure E M) (p : M) {v : TangentSpace 𝓘(ℝ, E) p}
    (hv : v ≠ 0) : Submodule.span ℝ {v, S.J p v} = ⊤ :=
  LinearMap.span_pair_eq_top_of_apply_apply_eq_neg (V := TangentSpace 𝓘(ℝ, E) p)
    (Fact.out (p := Module.finrank ℝ E = 2)) (S.J p).toLinearMap (fun w ↦ J_apply_J S p w) hv

/-- The conjugate structure: if `J` is a complex structure on `M`, so is `-J`. -/
theorem exists_complexStructure_neg (S : Surface.ComplexStructure E M) :
    ∃ S' : Surface.ComplexStructure E M, ∀ p, S'.J p = -S.J p :=
  ⟨⟨fun p ↦ -S.J p, S.contMDiff_J.neg_section, fun p ↦ by
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg, S.J_comp_J]⟩,
    fun _ ↦ rfl⟩

/-- Link with the library's almost complex structures: on a surface, the fields `J` of complex
structures are exactly the almost complex structures `IsAlmostComplexStructure`. -/
theorem exists_complexStructure_iff_isAlmostComplexStructure
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    (∃ S : Surface.ComplexStructure E M, S.J = J) ↔ IsAlmostComplexStructure J := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.J_comp_J, S.contMDiff_J⟩
  · intro h
    exact ⟨⟨J, h.contMDiff, h.comp_self⟩, rfl⟩

end General

/-- Link with the library's integrable almost complex structures (surfaces modelled on `ℂ`, with
the chart condition of integrability added): the field `J` of an integrable almost complex
structure is the field of a complex structure. -/
theorem exists_complexStructure_of_isIntegrable {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    {J : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x}
    (hJ : IsIntegrableAlmostComplexStructure (E := ℂ) J) :
    ∃ S : Surface.ComplexStructure ℂ M, S.J = J :=
  ⟨⟨J, hJ.contMDiff, hJ.comp_self⟩, rfl⟩

end SurfaceComplexStructureSanity
