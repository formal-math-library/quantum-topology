/-
The exterior derivative of the canonical one-form of the cotangent bundle.
-/
import Canon.Lemmas.Manifold.CanonicalForm
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.SubmersionDescent
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The canonical two-form of the cotangent bundle

In the coordinates `(x, ξ)` of the cotangent bundle the canonical one-form is `ξ dx`.  Its exterior
derivative is `dξ ∧ dx`, which is closed and nondegenerate.

## Main definition

* `ComplementaryLemmas.cotangentOneForm I`: the canonical one-form, as a differential form.

## Main results

* `ComplementaryLemmas.formInChartB_cotangentOneForm`: the one-form is `ξ dx` in coordinates.
* `ComplementaryLemmas.extDeriv_cotangentOneForm`: its exterior derivative is `dξ ∧ dx`.
* `ComplementaryLemmas.exists_symplecticForm_cotangentBundle`: this is a symplectic form.
-/

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- In the chart at `p₀` a covector has the coordinates of its base point and the covector read in
the chart there. -/
theorem extChartAt_cotangentBundle [IsManifold I 1 M] (p₀ p : CotangentBundle I M) :
    extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ p =
      (extChartAt I p₀.proj p.proj, covectorInChart I p₀.proj p) := rfl

/-- Over the domain of the chart at `x₀` the covector read in the chart is the covector composed
with the change of coordinates of tangent vectors. -/
theorem covectorInChart_eq_tangentCoordChange [IsManifold I 1 M] {x₀ : M} (p : CotangentBundle I M)
    (hp : p.proj ∈ (chartAt H x₀).source) (v : E) :
    covectorInChart I x₀ p v = p.2 (tangentCoordChange I x₀ p.proj p.proj v) := by
  rw [covectorInChart, FiberBundle.chartedSpace_chartAt]
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  change ((trivializationAt (E →L[ℝ] ℝ)
    (fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) x₀) p).2 v = _
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates]
  rw [TangentBundle.symmL_trivializationAt_eq_core hp]
  simp
  rfl

/-- The domain of a chart of the cotangent bundle consists of the covectors over the domain of the
chart of the manifold. -/
theorem mem_chartAt_cotangentBundle_source [IsManifold I 1 M] {p₀ p : CotangentBundle I M} :
    p ∈ (chartAt (ModelProd H (E →L[ℝ] ℝ)) p₀).source ↔ p.proj ∈ (chartAt H p₀.proj).source := by
  simp only [FiberBundle.chartedSpace_chartAt, mfld_simps]
  simp
  exact id

variable [IsManifold I ∞ M]

/-- The canonical one-form `θ = ξ dx` of the cotangent bundle, as a differential form. -/
def cotangentOneForm (p : CotangentBundle I M) :
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (canonicalForm I p)

/-- In charts the derivative of the projection of the cotangent bundle is the projection. -/
theorem mfderiv_proj_tangentCoordChange (p₀ p : CotangentBundle I M)
    (hp : p ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).source) (v : E × (E →L[ℝ] ℝ)) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (fun r : CotangentBundle I M => r.proj) p
      (tangentCoordChange (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ p p v) =
    tangentCoordChange I p₀.proj p.proj p.proj v.1 := by
  have hps : p.proj ∈ (extChartAt I p₀.proj).source := by
    rw [extChartAt_source] at hp ⊢
    exact (mem_chartAt_cotangentBundle_source I).1 hp
  set z := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ p with hz
  have hzt : z ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).target :=
    (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).map_source hp
  have hzp : (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm z = p :=
    (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).left_inv hp
  have hπ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (fun r : CotangentBundle I M => r.proj) p :=
    (Bundle.contMDiffAt_proj _ (n := ∞)).mdifferentiableAt (by simp)
  have h := fderivWithin_writtenInExtChartAt (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I' := I)
    (f := fun r : CotangentBundle I M => r.proj) (x₀ := p₀) hzt (by rw [hzp]; exact hps)
    (by rw [hzp]; exact hπ)
  have hr : UniqueDiffWithinAt ℝ (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) z :=
    (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).uniqueDiffOn z (extChartAt_target_subset_range p₀ hzt)
  have hfst : fderivWithin ℝ (writtenInExtChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I p₀
      (fun r : CotangentBundle I M => r.proj)) (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) z =
      ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ) := by
    have heq : writtenInExtChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I p₀
        (fun r : CotangentBundle I M => r.proj) =ᶠ[𝓝[range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))] z]
          Prod.fst := by
      have ht : (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).target ∈
          𝓝[range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))] z := by
        have := extChartAt_target_mem_nhdsWithin' (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) hp
        rwa [← hz] at this
      filter_upwards [ht] with y hy
      have h1 := (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).right_inv hy
      rw [extChartAt_cotangentBundle] at h1
      exact congrArg Prod.fst h1
    rw [heq.fderivWithin_eq_of_mem (extChartAt_target_subset_range p₀ hzt)]
    exact hasFDerivWithinAt_fst.fderivWithin hr
  rw [hfst, hzp] at h
  have h2 := congrArg (fun L : (E × (E →L[ℝ] ℝ)) →L[ℝ] E => L v) h
  have h3 := congrArg (tangentCoordChange I p₀.proj p.proj p.proj) h2
  exact ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source p.proj, hps⟩,
    mem_extChartAt_source p.proj⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source p.proj))).symm.trans h3.symm

/-- The one-form `ξ dx` on a product `E × E*`, as a continuous linear map of `(x, ξ)`. -/
def coordinateOneForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E × (E →L[ℝ] ℝ) →L[ℝ] (E × (E →L[ℝ] ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × (E →L[ℝ] ℝ)) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (ContinuousLinearMap.compL ℝ (E × (E →L[ℝ] ℝ)) E ℝ).flip
        (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)) ∘L ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)

/-- **In coordinates** the canonical one-form is `ξ dx`. -/
theorem formInChartB_cotangentOneForm (p₀ : CotangentBundle I M) {z : E × (E →L[ℝ] ℝ)}
    (hz : z ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).target) :
    formInChartB (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ (cotangentOneForm I) z = coordinateOneForm E z := by
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  set p := (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm z with hp
  have hps : p ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).source :=
    (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).map_target hz
  have hz2 : z.2 = covectorInChart I p₀.proj p :=
    (congrArg Prod.snd ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).right_inv hz)).symm
  change p.2 (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (fun r : CotangentBundle I M => r.proj) p
      (tangentCoordChange (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ p p v)) = z.2 v.1
  rw [mfderiv_proj_tangentCoordChange I p₀ p hps, hz2, covectorInChart_eq_tangentCoordChange I p]
  rw [extChartAt_source] at hps
  exact (mem_chartAt_cotangentBundle_source I).1 hps

/-- The canonical one-form is smooth. -/
theorem isSmoothForm_cotangentOneForm :
    IsSmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentOneForm I (M := M)) := fun p₀ =>
  (coordinateOneForm E).contDiff.contDiffOn.congr fun _ hz =>
    formInChartB_cotangentOneForm I p₀ hz

/-- **The exterior derivative** of the canonical one-form is `dξ ∧ dx`. -/
theorem extDeriv_cotangentOneForm (p : CotangentBundle I M) (u v : E × (E →L[ℝ] ℝ)) :
    Manifold.extDeriv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentOneForm I) p ![u, v] =
      u.2 v.1 - v.2 u.1 := by
  have hzr := extChartAt_target_subset_range p
    (mem_extChartAt_target (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p)
  have hr := (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).uniqueDiffOn _ hzr
  have heq : formInChartB (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p (cotangentOneForm I)
      =ᶠ[𝓝[range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))] (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p p)]
        coordinateOneForm E := by
    filter_upwards [extChartAt_target_mem_nhdsWithin p] with z hz
    exact formInChartB_cotangentOneForm I p hz
  change extDerivWithin (formInChartB (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p (cotangentOneForm I))
    (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p p) ![u, v] = _
  rw [heq.extDerivWithin_eq_of_mem hzr]
  have hf : fderivWithin ℝ (coordinateOneForm E) (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)))
      (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p p) = coordinateOneForm E :=
    (coordinateOneForm E).fderivWithin hr
  rw [extDerivWithin, hf, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [h0, h1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
  rfl

/-- The canonical two-form is nondegenerate. -/
theorem eq_zero_of_extDeriv_cotangentOneForm (p : CotangentBundle I M)
    (v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p)
    (hv : ∀ w, Manifold.extDeriv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentOneForm I) p ![v, w] = 0) :
    v = 0 := by
  have h1 : ∀ w : E × (E →L[ℝ] ℝ), (show E × (E →L[ℝ] ℝ) from v).2 w.1 -
      w.2 (show E × (E →L[ℝ] ℝ) from v).1 = 0 := fun w =>
    (extDeriv_cotangentOneForm I p v w).symm.trans (hv w)
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun w => ?_)
  · refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f => ?_
    simpa using h1 (0, f)
  · have h2 := h1 (w, 0)
    rw [zero_apply, sub_zero] at h2
    exact h2

/-- **The canonical two-form is a symplectic form.** -/
theorem exists_symplecticForm_cotangentBundle :
    ∃ τ : SymplecticForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M),
      τ.toFun = Manifold.extDeriv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentOneForm I) :=
  exists_symplecticForm (isSmoothForm_cotangentOneForm I).extDeriv
    (extDeriv_extDeriv (isSmoothForm_cotangentOneForm I))
    (eq_zero_of_extDeriv_cotangentOneForm I)

end ComplementaryLemmas
