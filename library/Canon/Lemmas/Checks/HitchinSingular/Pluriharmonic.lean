/-
Pluriharmonic functions where closed one-forms are exact and holomorphic functions constant.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AntiInvariant
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Jets
import Canon.Lemmas.FurtherNotions.HitchinOperator.DensityUnique

/-!
# Pluriharmonic functions

A real function on a complex manifold without Levi form is the real part of a holomorphic function,
if the closed one-forms on the manifold are exact.  So it is constant if the holomorphic functions
are.  The manifold need not be compact.

## Main definition

* `HitchinSingular.conjugateForm`: the differential of the conjugate function, in coordinates.

## Main results

* `HitchinSingular.exists_isHolomorphicFunctionAt_re`: real parts of holomorphic functions.
* `HitchinSingular.exists_forall_eq_of_levi_eq_zero`: functions without Levi form.
-/

open FurtherTheory.Faithful Filter Manifold FurtherNotions.HitchinOperator Disproofs Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace HitchinSingular

section Coordinates

variable {r : ℕ} {L : (Fin r → ℂ) → ℝ} {z : Fin r → ℂ}

/-- The second derivatives of a function without Levi form. -/
theorem fderiv_fderiv_smul_I (hL : ContDiffAt ℝ ∞ L z) (h : levi L z = 0) (u v : Fin r → ℂ) :
    fderiv ℝ (fderiv ℝ L) z u (Complex.I • v) = fderiv ℝ (fderiv ℝ L) z v (Complex.I • u) := by
  have h1 : ∀ u v, fderiv ℝ (fderiv ℝ L) z u v = fderiv ℝ (fderiv ℝ L) z v u := fun u v =>
    (hL.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt
      (by simp) _ _
  have h2 := add_eq_zero_of_levi_eq_zero hL h
  have h3 := h2 (u + Complex.I • v)
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul] at h3
  simp only [map_add, map_neg, add_apply, neg_apply] at h3
  linarith [h2 u, h2 v, h1 u (Complex.I • v), h1 (Complex.I • u) v]

/-- The one-form `-dL ∘ √-1`, the differential of a function that is conjugate to `L`. -/
def conjugateForm (L : (Fin r → ℂ) → ℝ) (z : Fin r → ℂ) : (Fin r → ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin r → ℂ) (F := ℝ) (0 : Fin 1)
    (-(fderiv ℝ L z).comp
      ((Complex.I • ContinuousLinearMap.id ℂ (Fin r → ℂ)).restrictScalars ℝ))

theorem conjugateForm_apply (v : Fin r → ℂ) :
    conjugateForm L z ![v] = -fderiv ℝ L z (Complex.I • v) :=
  rfl

theorem contDiffAt_conjugateForm (hL : ContDiffAt ℝ ∞ L z) : ContDiffAt ℝ ∞ (conjugateForm L) z :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin r → ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.contDiffAt.comp z
      ((hL.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const).neg

/-- The one-form is closed where the function has no Levi form. -/
theorem extDeriv_conjugateForm (hL : ContDiffAt ℝ ∞ L z) (h : levi L z = 0) :
    Manifold.extDeriv 𝓘(ℝ, Fin r → ℂ) (M := Fin r → ℂ) (conjugateForm L) z = 0 := by
  have h1 : ∀ u v, fderiv ℝ (fun y => conjugateForm L y ![v]) z u =
      -fderiv ℝ (fderiv ℝ L) z u (Complex.I • v) := fun u v => by
    have h2 := (((hL.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
      |>.clm_apply (hasFDerivAt_const (Complex.I • v) z)).neg
    refine (congrArg (fun A : (Fin r → ℂ) →L[ℝ] ℝ => A u) h2.fderiv).trans ?_
    simp
  refine ContinuousAlternatingMap.ext_fin_two (E := Fin r → ℂ) fun u v => (extDeriv_oneForm_apply
    ((contDiffAt_conjugateForm hL).differentiableAt (by simp)) u v).trans ?_
  rw [h1, h1, fderiv_fderiv_smul_I hL h u v, sub_self]
  rfl

/-- The one-form is smooth where the function is. -/
theorem contDiffWithinAt_conjugateForm (hL : ContDiffAt ℝ ∞ L z) :
    ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, Fin r → ℂ) z (conjugateForm L))
      (range 𝓘(ℝ, Fin r → ℂ)) (extChartAt 𝓘(ℝ, Fin r → ℂ) z z) := by
  let η : (x : Fin r → ℂ) → TangentSpace 𝓘(ℝ, Fin r → ℂ) x [⋀^Fin 1]→L[ℝ] ℝ := conjugateForm L
  change ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, Fin r → ℂ) z η) _ _
  rw [formInChart_modelSpace, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    Set.range_id, contDiffWithinAt_univ]
  exact contDiffAt_conjugateForm hL

end Coordinates

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {J : M → E →L[ℝ] E} {F : M → ℝ}

omit [IsManifold I ∞ M] in
/-- The one-form `-dF ∘ J` in a holomorphic chart. -/
theorem eq_pullback_conjugateForm (hF : ContMDiff I 𝓘(ℝ) ∞ F) {r : ℕ}
    {c : OpenPartialHomeomorph M (Fin r → ℂ)} (hc : IsHolomorphicChart I (fun x => J x) c) {x : M}
    (hx : x ∈ c.source) {γ : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hγ : ∀ v : E, γ ![v] = -rawDeriv I 𝓘(ℝ) F x (J x v)) :
    γ = pullback I 𝓘(ℝ, Fin r → ℂ) c (conjugateForm fun z => F (c.symm z)) x := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, Fin r → ℂ) c x :=
    (contMDiffAt_pi_space.2 fun a => (hc.holomorphic x hx a).1).mdifferentiableAt (by simp)
  have h2 : ∀ v, vectorIn I c x v = rawDeriv I 𝓘(ℝ, Fin r → ℂ) c x v := fun v =>
    funext fun a => congrArg (fun L : E →L[ℝ] ℂ => L v)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) a).hasMFDerivAt).comp x
        h1.hasMFDerivAt).mfderiv
  have h3 : HasMFDerivAt 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ) (fun z => F (c.symm z)) (c x)
      (fderiv ℝ (fun z => F (c.symm z)) (c x)) :=
    (((hF _).comp (c x) (hc.contMDiffAt_symm hx)).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt
  have h4 : F =ᶠ[𝓝 x] (fun z => F (c.symm z)) ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    rw [Function.comp_apply, c.left_inv hy]
  have h5 : ∀ v : E, rawDeriv I 𝓘(ℝ) F x v =
      fderiv ℝ (fun z => F (c.symm z)) (c x) (rawDeriv I 𝓘(ℝ, Fin r → ℂ) c x v) := fun v =>
    congrArg (fun L : E →L[ℝ] ℝ => L v) (h4.mfderiv_eq.trans (h3.comp x h1.hasMFDerivAt).mfderiv)
  refine ContinuousAlternatingMap.ext_fin_one (E := E) fun v => (hγ v).trans ?_
  rw [h5, ← h2, hc.vectorIn_apply hx, h2]
  have h6 : (fun i => rawDeriv I 𝓘(ℝ, Fin r → ℂ) c x ((![v] : Fin 1 → E) i)) =
      ![rawDeriv I 𝓘(ℝ, Fin r → ℂ) c x v] := funext fun i => by
    fin_cases i
    rfl
  exact (conjugateForm_apply _).symm.trans
    (congrArg (conjugateForm (fun z => F (c.symm z)) (c x)) h6.symm)

/-- **A function without Levi form is the real part of a holomorphic function**, where closed
one-forms are exact. -/
theorem exists_isHolomorphicFunctionAt_re
    (hexact : ∀ γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I γ →
      Manifold.extDeriv I γ = 0 → ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ x w, mfderiv I 𝓘(ℝ) f x w = γ x ![w])
    (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (h : ∀ x, ∃ (r : ℕ) (c : OpenPartialHomeomorph M (Fin r → ℂ)), x ∈ c.source ∧
      IsHolomorphicChart I (fun x => J x) c ∧ levi (fun y => F (c.symm y)) (c x) = 0) :
    ∃ a : M → ℂ, (∀ x, IsHolomorphicFunctionAt I (fun x => J x) a x) ∧ ∀ x, (a x).re = F x := by
  let γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
      (-(rawDeriv I 𝓘(ℝ) F x).comp (J x))
  have hγ : ∀ x, ∃ (r : ℕ) (c : OpenPartialHomeomorph M (Fin r → ℂ)),
      (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin r → ℂ) ∞ c y) ∧
      ContDiffAt ℝ ∞ (fun z => F (c.symm z)) (c x) ∧ levi (fun y => F (c.symm y)) (c x) = 0 ∧
        ∀ᶠ y in 𝓝 x, γ y =
          pullback I 𝓘(ℝ, Fin r → ℂ) c (conjugateForm fun z => F (c.symm z)) y := fun x => by
    obtain ⟨r, c, hx, hc, h0⟩ := h x
    have h1 := c.open_source.mem_nhds hx
    refine ⟨r, c, ?_, ((hF _).comp (c x) (hc.contMDiffAt_symm hx)).contDiffAt, h0, ?_⟩
    · filter_upwards [h1] with y hy
      exact contMDiffAt_pi_space.2 fun a => (hc.holomorphic y hy a).1
    · filter_upwards [h1] with y hy
      exact eq_pullback_conjugateForm hF hc hy fun v => rfl
  obtain ⟨G, hG, hGγ⟩ := hexact γ (isSmoothForm_of_forall_contDiffWithinAt fun x => by
    obtain ⟨r, c, h1, h2, -, h3⟩ := hγ x
    have h4 : formInChartB I x γ =ᶠ[𝓝[range I] (extChartAt I x x)]
        formInChartB I x (pullback I 𝓘(ℝ, Fin r → ℂ) c (conjugateForm fun z => F (c.symm z))) := by
      rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x] at h3
      filter_upwards [eventually_map.1 h3] with z hz
      simp only [formInChartB, hz]
    exact (contDiffWithinAt_formInChart_pullback h1
      (contDiffWithinAt_conjugateForm h2)).congr_of_eventuallyEq h4
        (h4.self_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x)))) <| by
    funext x
    obtain ⟨r, c, h1, h2, h0, h3⟩ := hγ x
    rw [extDeriv_congr_of_eventuallyEq h3, extDeriv_pullback_apply h1
      ((contDiffWithinAt_conjugateForm h2).differentiableWithinAt (by simp))]
    ext v
    rw [pullback_apply, extDeriv_conjugateForm h2 h0]
    rfl
  have h1 : ∀ x v, dComplex I (fun x => (F x : ℂ) + Complex.I * G x) x v =
      rawDeriv I 𝓘(ℝ) F x v + Complex.I * rawDeriv I 𝓘(ℝ) G x v := fun x v => by
    have h2 := (Complex.ofRealCLM.hasMFDerivAt.comp x
      ((hF x).mdifferentiableAt (by simp)).hasMFDerivAt).add
        ((Complex.I • Complex.ofRealCLM).hasMFDerivAt.comp x
          ((hG x).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact congrArg (fun L : E →L[ℝ] ℂ => L v) h2.mfderiv
  have h2 : ∀ x (v : E), rawDeriv I 𝓘(ℝ) G x v = -rawDeriv I 𝓘(ℝ) F x (J x v) := hGγ
  refine ⟨fun x => F x + Complex.I * G x, fun x => ⟨?_, fun v => ?_⟩, fun x => by simp⟩
  · exact (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x (hF x)).add
      ((Complex.I • Complex.ofRealCLM).contDiff.contMDiff.contMDiffAt.comp x (hG x))
  · have h3 : J x (J x v) = -v := by
      obtain ⟨r, c, hx, hc, -⟩ := h x
      refine hc.vectorIn_injective hx ?_
      rw [hc.vectorIn_apply hx, hc.vectorIn_apply hx, smul_smul, Complex.I_mul_I,
        ← neg_one_smul ℝ v, vectorIn_smul, neg_one_smul, neg_one_smul]
    rw [h1, h1, h2, h2, h3, map_neg]
    push_cast
    linear_combination (rawDeriv I 𝓘(ℝ) F x (J x v) : ℂ) * Complex.I_mul_I

/-- **Functions without Levi form are constant** where closed one-forms are exact and holomorphic
functions constant. -/
theorem exists_forall_eq_of_levi_eq_zero
    (hexact : ∀ γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I γ →
      Manifold.extDeriv I γ = 0 → ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ x w, mfderiv I 𝓘(ℝ) f x w = γ x ![w])
    (hconst : ∀ a : M → ℂ, (∀ x, IsHolomorphicFunctionAt I (fun x => J x) a x) →
      ∃ b, ∀ x, a x = b)
    (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (h : ∀ x, ∃ (r : ℕ) (c : OpenPartialHomeomorph M (Fin r → ℂ)), x ∈ c.source ∧
      IsHolomorphicChart I (fun x => J x) c ∧ levi (fun y => F (c.symm y)) (c x) = 0) :
    ∃ b, ∀ x, F x = b := by
  obtain ⟨a, ha, haF⟩ := exists_isHolomorphicFunctionAt_re hexact hF h
  obtain ⟨b, hb⟩ := hconst a ha
  exact ⟨b.re, fun x => by rw [← haF, hb]⟩

end HitchinSingular

end
