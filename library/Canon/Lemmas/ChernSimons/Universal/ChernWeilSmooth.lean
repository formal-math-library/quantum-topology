/-
Smoothness of the Chern–Weil four-form of a smooth one-form.
-/
import Canon.Lemmas.Gauge.ChernWeilClosed
import Canon.Lemmas.Gauge.FamilyCurvature
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth

/-!
# Smoothness of the Chern–Weil four-form

The curvature of a smooth one-form with values in a Lie algebra is a smooth two-form, and the
pairing of two two-forms by a bilinear form is a bounded bilinear map to four-forms. Hence the
Chern–Weil form of degree four is smooth, on manifolds of any dimension.

## Main results

* `LieGroup.isSmoothForm_oneForm`: a one-form that is smooth on the tangent bundle is smooth.
* `LieGroup.exists_curvatureTwoForm`: the curvature as a smooth two-form.
* `LieGroup.isSmoothForm_chernWeilForm_four`: the Chern–Weil four-form is smooth.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold J ∞ X]

/-- A one-form that is smooth as a function on the tangent bundle is smooth as a form. -/
theorem isSmoothForm_oneForm {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ContMDiff J.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle J X ↦ @id E (Θ v.1 v.2)) :
    Manifold.IsSmoothForm J (oneForm Θ) := by
  intro x
  have hsu : UniqueDiffOn ℝ (extChartAt J x).target := uniqueDiffOn_extChartAt_target x
  have htm : ContMDiffOn 𝓘(ℝ, F).tangent J.tangent ∞
      (tangentMapWithin 𝓘(ℝ, F) J (extChartAt J x).symm (extChartAt J x).target)
      (TotalSpace.proj ⁻¹' (extChartAt J x).target) :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      (uniqueMDiffOn_iff_uniqueDiffOn.2 hsu)
  have hmk : ContMDiff 𝓘(ℝ, F × F) 𝓘(ℝ, F).tangent ∞
      (fun z : F × F ↦ (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
    Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, F)) (M := F) (fun _ _ ↦ rfl)
      contDiff_fst.contMDiff contDiff_snd.contMDiff
  have hG : ContDiffOn ℝ ∞ (fun z : F × F ↦ @id E (Θ ((extChartAt J x).symm z.1)
      (mfderivWithin 𝓘(ℝ, F) J (extChartAt J x).symm (extChartAt J x).target z.1 z.2)))
      ((extChartAt J x).target ×ˢ univ) :=
    contMDiffOn_iff_contDiffOn.1
      (hΘ.comp_contMDiffOn (htm.comp hmk.contMDiffOn fun z hz ↦ hz.1))
  have h1 : ContDiffOn ℝ ∞ (fun y : F ↦ fderivWithin ℝ (fun v : F ↦
      @id E (Θ ((extChartAt J x).symm y)
        (mfderivWithin 𝓘(ℝ, F) J (extChartAt J x).symm (extChartAt J x).target y v)))
      univ ((fun _ : F ↦ (0 : F)) y)) (extChartAt J x).target := fun y hy =>
    ContDiffWithinAt.fderivWithin (n := ∞) (m := ∞)
      (f := fun (y : F) (v : F) ↦ @id E (Θ ((extChartAt J x).symm y)
        (mfderivWithin 𝓘(ℝ, F) J (extChartAt J x).symm (extChartAt J x).target y v)))
      (g := fun _ : F ↦ (0 : F)) (t := univ)
      (hG (y, 0) ⟨hy, mem_univ _⟩) contDiffWithinAt_const uniqueDiffOn_univ
      (by simp) hy fun _ _ ↦ mem_univ _
  refine ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := E)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp_contDiffOn h1).congr fun y hy => ?_
  have hp : (extChartAt J x).symm y ∈ (chartAt HX x).source := by
    rw [← extChartAt_source (I := J)]
    exact (extChartAt J x).map_target hy
  have e3 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := J) hp
  rw [(extChartAt J x).right_inv hy] at e3
  have e1 : mfderivWithin 𝓘(ℝ, F) J (extChartAt J x).symm (extChartAt J x).target y =
      mfderivWithin 𝓘(ℝ, F) J (extChartAt J x).symm (range J) y :=
    mfderivWithin_congr_set (extChartAt_target_eventuallyEq_of_mem hy)
  have e2 : fderivWithin ℝ (fun v : F ↦ @id E (Θ ((extChartAt J x).symm y)
      (mfderivWithin 𝓘(ℝ, F) J (extChartAt J x).symm (extChartAt J x).target y v)))
      univ 0 = (Θ ((extChartAt J x).symm y) : F →L[ℝ] E) ∘L
        (mfderivWithin 𝓘(ℝ, F) J (extChartAt J x).symm (range J) y : F →L[ℝ] F) := by
    rw [fderivWithin_univ, e1]
    exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := F) (F := E)
      ((Θ ((extChartAt J x).symm y) : F →L[ℝ] E) ∘L
        (mfderivWithin 𝓘(ℝ, F) J (extChartAt J x).symm (range J) y : F →L[ℝ] F))
  show Manifold.formInChartB J x (oneForm Θ) y =
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := E) (0 : Fin 1)) _
  refine Eq.trans ?_ (congrArg
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := E) (0 : Fin 1)) e2).symm
  ext v
  exact (congrArg (fun L : F →L[ℝ] F => (Θ ((extChartAt J x).symm y) : F →L[ℝ] E) (L (v 0)))
    e3).symm

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

omit [LieGroup I ∞ G] in
/-- The curvature of a smooth one-form is a smooth two-form. -/
theorem exists_curvatureTwoForm [LieGroup I (minSmoothness ℝ 3) G]
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Manifold.IsSmoothForm J (oneForm Θ)) :
    ∃ Φ : (x : X) → TangentSpace J x [⋀^Fin 2]→L[ℝ] E, Manifold.IsSmoothForm J Φ ∧
      ∀ x (a b : TangentSpace J x), Φ x ![a, b] = @id E (curvatureForm I J Θ x a b) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B₀ : E →ₗ[ℝ] E →ₗ[ℝ] E := show GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ]
      GroupLieAlgebra I G from LinearMap.mk₂ ℝ (fun a b => ⁅a, b⁆) add_lie smul_lie lie_add lie_smul
  let B : E →L[ℝ] E →L[ℝ] E := ((1 / 2 : ℝ) • B₀).toContinuousBilinearMap
  refine ⟨Manifold.extDeriv J (oneForm Θ) + Manifold.wedgeOne J B (oneForm Θ) (oneForm Θ),
    hΘ.extDeriv.add (hΘ.wedgeOne B hΘ), fun x a b => ?_⟩
  show Manifold.extDeriv J (oneForm Θ) x ![a, b] +
    Manifold.wedgeOne J B (oneForm Θ) (oneForm Θ) x ![a, b] = _
  rw [Manifold.wedgeOne_apply_one]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg (fun L : F [⋀^Fin 2]→L[ℝ] E => L ![a, b])
      ((formInChartB_oneForm_eventuallyEq Θ x).extDerivWithin_eq_of_mem (mem_range_self _))
  · let q : GroupLieAlgebra I G := ⁅Θ x a, Θ x b⁆
    let r : GroupLieAlgebra I G := ⁅Θ x b, Θ x a⁆
    have hr : r = -q := (lie_skew (Θ x b) (Θ x a)).symm
    show (1 / 2 : ℝ) • @id E q - (1 / 2 : ℝ) • @id E r = @id E q
    rw [show @id E r = -@id E q from hr]
    module

/-- **The Chern–Weil four-form of a smooth one-form is smooth.** -/
theorem isSmoothForm_chernWeilForm_four (pol : invariantForms I G 2)
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Manifold.IsSmoothForm J (oneForm Θ)) :
    Manifold.IsSmoothForm J (invariantForms.chernWeilForm I J pol Θ) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_curvatureTwoForm hΘ
  obtain ⟨Alt, hAlt⟩ := Manifold.exists_alternatizationCLM F ℝ 4
  have hup : ∀ (a b : E) (c : Fin 2) (d : E),
      Function.update (![a, b] : Fin 2 → E) c d = if c = 0 then ![d, b] else ![a, d] := by
    intro a b c d
    funext i
    fin_cases c <;> fin_cases i <;> simp
  let P₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun a b => (show MultilinearMap ℝ (fun _ : Fin 2 => E) ℝ from pol.1) ![a, b])
    (fun a a' b => by simpa [hup] using
      (show MultilinearMap ℝ (fun _ : Fin 2 => E) ℝ from pol.1).map_update_add ![a, b] 0 a a')
    (fun t a b => by simpa [hup] using
      (show MultilinearMap ℝ (fun _ : Fin 2 => E) ℝ from pol.1).map_update_smul ![a, b] 0 t a)
    (fun a b b' => by simpa [hup] using
      (show MultilinearMap ℝ (fun _ : Fin 2 => E) ℝ from pol.1).map_update_add ![a, b] 1 b b')
    (fun t a b => by simpa [hup] using
      (show MultilinearMap ℝ (fun _ : Fin 2 => E) ℝ from pol.1).map_update_smul ![a, b] 1 t b)
  let P : E →L[ℝ] E →L[ℝ] ℝ := P₀.toContinuousBilinearMap
  let M2 := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => F)
  -- for a two-form `ψ`, the map `a ↦ P a ∘ ψ`
  let L : M2 E →L[ℝ] E →L[ℝ] M2 ℝ :=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 2 => F) E ℝ).comp P).flip
  let pair : M2 E →L[ℝ] M2 E →L[ℝ] M2 (M2 ℝ) :=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 2 => F) E (M2 ℝ)).comp L).flip
  let u : M2 (M2 ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ :=
    ((ContinuousMultilinearMap.currySumEquiv ℝ (Fin 2) (Fin 2) F ℝ).symm.trans
      (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ F ℝ
        (finSumFinEquiv (m := 2) (n := 2)))).toContinuousLinearEquiv.toContinuousLinearMap
  let inc : (F [⋀^Fin 2]→L[ℝ] E) →L[ℝ] M2 E :=
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := F) (F := E)
      (ι := Fin 2)).toContinuousLinearMap
  have hu : ∀ (φ ψ : F [⋀^Fin 2]→L[ℝ] E) (w : Fin 4 → F), u (pair (inc φ) (inc ψ)) w =
      (show MultilinearMap ℝ (fun _ : Fin 2 => E) ℝ from pol.1)
        ![φ ![w 0, w 1], ψ ![w 2, w 3]] := by
    intro φ ψ w
    show P (φ _) (ψ _) = _
    refine congrArg₂ (fun a b : E =>
      (show MultilinearMap ℝ (fun _ : Fin 2 => E) ℝ from pol.1) ![a, b]) (congrArg φ ?_)
      (congrArg ψ ?_) <;> funext i <;> fin_cases i <;> rfl
  intro x₀
  have hsm : ContDiffOn ℝ ∞ (fun z => (2 ^ 2 : ℝ)⁻¹ •
      Alt (u (pair (inc (Manifold.formInChartB J x₀ Φ z)) (inc (Manifold.formInChartB J x₀ Φ z)))))
      (extChartAt J x₀).target :=
    ((Alt.comp u).contDiff.comp_contDiffOn
      (((pair.comp inc).contDiff.comp_contDiffOn (hΦ x₀)).clm_apply
        (inc.contDiff.comp_contDiffOn (hΦ x₀)))).const_smul _
  refine hsm.congr fun z _ => ?_
  set y := (extChartAt J x₀).symm z
  set D : F →L[ℝ] F := tangentCoordChange J x₀ y y
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (2 ^ 2 : ℝ)⁻¹ • MultilinearMap.alternatization (chernWeilProduct I J pol Θ y).1
      (fun i => D (v i)) = (2 ^ 2 : ℝ)⁻¹ • Alt _ v
  refine (congrArg ((2 ^ 2 : ℝ)⁻¹ • ·) (MultilinearMap.alternatization_apply
    (chernWeilProduct I J pol Θ y).1 _)).trans ?_
  rw [hAlt]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  rw [hu]
  show chernWeilProduct I J pol Θ y (fun i => D (v (σ i))) = _
  refine congrArg pol.1 (funext fun i => ?_)
  fin_cases i
  · show _ = Manifold.formInChartB J x₀ Φ z ![v (σ 0), v (σ 1)]
    refine Eq.trans ?_ (((congrArg (Φ y) (funext fun j => by fin_cases j <;> rfl)).trans
      (hΦc y (D (v (σ 0))) (D (v (σ 1))))).symm)
    exact congrArg₂ (fun a b : E => a + b)
      (congrArg (extDerivWithin (formInChart I J Θ y) (range J) (extChartAt J y y))
        (funext fun j => by fin_cases j <;> rfl)) rfl
  · show _ = Manifold.formInChartB J x₀ Φ z ![v (σ 2), v (σ 3)]
    refine Eq.trans ?_ (((congrArg (Φ y) (funext fun j => by fin_cases j <;> rfl)).trans
      (hΦc y (D (v (σ 2))) (D (v (σ 3))))).symm)
    exact congrArg₂ (fun a b : E => a + b)
      (congrArg (extDerivWithin (formInChart I J Θ y) (range J) (extChartAt J y y))
        (funext fun j => by fin_cases j <;> rfl)) rfl

end LieGroup
