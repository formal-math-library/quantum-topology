/-
The Poincaré lemma for the Hodge filtration on a complex manifold.
-/
import Canon.Lemmas.DeligneWeight.Dolbeault.Poincare
import Canon.Lemmas.DeligneWeight.Forms.Open
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Component
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Structure

/-!
# The Poincaré lemma for the Hodge filtration on a complex manifold

On a complex manifold a closed smooth form of degree greater than `a` with at least `a` holomorphic
factors is, near each point, the exterior derivative of a smooth form with at least `a` holomorphic
factors.  The form is read in complex coordinates, where this is the Poincaré lemma for the Hodge
filtration on `ℂ^d`.

## Main results

* `FurtherNotions.DeligneWeight.isSmoothFormAt_self_iff`: smooth forms on a normed space.
* `FurtherNotions.DeligneWeight.exists_extDeriv_eventuallyEq`: the Poincaré lemma.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FurtherNotions.WeightFiltration (realCoordinates complexStructure complexStructure_apply
  CommutesWithCharts)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] [IsManifold (𝓡 (2 * d)) ∞ M] {a : ℤ} {p : M}

/-- A form on a normed space is smooth at a point in the sense of manifolds if it is a smooth map
there. -/
theorem isSmoothFormAt_self_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → E [⋀^Fin k]→L[ℝ] ℂ} {z : E} :
    IsSmoothFormAt 𝓘(ℝ, E) (M := E) η z ↔ ContDiffAt ℝ ∞ η z := by
  have h := Manifold.formInChart_modelSpace 𝓘(ℝ, E) (V := ℂ) (k := k) z η
  unfold IsSmoothFormAt
  rw [h]
  simp only [modelWithCornersSelf_coe_symm, id_eq, modelWithCornersSelf_coe, range_id,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, contDiffWithinAt_univ]

/-- **The Poincaré lemma for the Hodge filtration on a complex manifold**: near a point a closed
smooth form of degree greater than `a` with at least `a` holomorphic factors is the exterior
derivative of such a form. -/
theorem exists_extDeriv_eventuallyEq (hM : CommutesWithCharts (complexStructure d) M)
    (ha : a ≤ k) {α : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hα : ∀ᶠ x in 𝓝 p, IsSmoothFormAt (𝓡 (2 * d)) α x ∧ Manifold.extDeriv (𝓡 (2 * d)) α x = 0 ∧
      α x ∈ holFiltration (complexStructure d) a (k + 1)) :
    ∃ θ : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ,
      ∀ᶠ x in 𝓝 p, IsSmoothFormAt (𝓡 (2 * d)) θ x ∧ θ x ∈ holFiltration (complexStructure d) a k ∧
        Manifold.extDeriv (𝓡 (2 * d)) θ x = α x := by
  have hJ : ∀ v, mulI d v = Complex.I • v := fun _ => rfl
  -- complex coordinates near `p` and their inverse
  obtain ⟨f, hf⟩ : ∃ f : M → Fin d → ℂ, f = (realCoordinates d).symm ∘ extChartAt (𝓡 (2 * d)) p :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin d → ℂ) → M, g = (extChartAt (𝓡 (2 * d)) p).symm ∘ realCoordinates d :=
    ⟨_, rfl⟩
  have htarget : ∀ᶠ z in 𝓝 (f p), realCoordinates d z ∈ (extChartAt (𝓡 (2 * d)) p).target := by
    refine (realCoordinates d).continuous.continuousAt.eventually_mem ?_
    rw [hf, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact extChartAt_target_mem_nhds p
  have hfs : ∀ᶠ x in 𝓝 p, ContMDiffAt (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ) ∞ f x ∧ ∀ v,
      mfderiv (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ) f x (complexStructure d v) =
        mulI d (mfderiv (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ) f x v) := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 (2 * d)) p] with x hx
    have h1 : ContMDiffAt (𝓡 (2 * d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d))) ∞
        (extChartAt (𝓡 (2 * d)) p) x :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source (𝓡 (2 * d))])
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d))) 𝓘(ℝ, Fin d → ℂ) ∞
        (realCoordinates d).symm (extChartAt (𝓡 (2 * d)) p x) :=
      (realCoordinates d).symm.contDiff.contMDiff.contMDiffAt
    rw [hf]
    refine ⟨h2.comp x h1, fun v => ?_⟩
    have h3 : mfderiv (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ)
        ((realCoordinates d).symm ∘ extChartAt (𝓡 (2 * d)) p) x =
          ((realCoordinates d).symm : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] Fin d → ℂ).comp
            (tangentCoordChange (𝓡 (2 * d)) x p x) := by
      rw [mfderiv_comp x (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)),
        ContinuousLinearEquiv.mfderiv_eq, Manifold.mfderiv_extChartAt_eq_tangentCoordChange
          (by rwa [← extChartAt_source (𝓡 (2 * d))])]
      rfl
    rw [h3]
    show (realCoordinates d).symm (tangentCoordChange (𝓡 (2 * d)) x p x (complexStructure d v)) =
      mulI d ((realCoordinates d).symm (tangentCoordChange (𝓡 (2 * d)) x p x v))
    rw [hM x p x (mem_extChartAt_source x) hx, complexStructure_apply,
      ContinuousLinearEquiv.symm_apply_apply, hJ]
  have hgs : ∀ᶠ z in 𝓝 (f p), ContMDiffAt 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) ∞ g z ∧ ∀ v,
      mfderiv 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) g z (mulI d v) =
        complexStructure d (mfderiv 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) g z v) := by
    filter_upwards [htarget] with z hz
    rw [hg]
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d))) (𝓡 (2 * d)) ∞
        (extChartAt (𝓡 (2 * d)) p).symm (realCoordinates d z) :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)
    have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d))) ∞
        (realCoordinates d) z := (realCoordinates d).contDiff.contMDiff.contMDiffAt
    refine ⟨h1.comp z h2, fun v => ?_⟩
    obtain ⟨x, hx, hxz⟩ : ∃ x ∈ (extChartAt (𝓡 (2 * d)) p).source,
        extChartAt (𝓡 (2 * d)) p x = realCoordinates d z :=
      ⟨_, (extChartAt (𝓡 (2 * d)) p).map_target hz, (extChartAt (𝓡 (2 * d)) p).right_inv hz⟩
    have h3 : mfderiv 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d))
        ((extChartAt (𝓡 (2 * d)) p).symm ∘ realCoordinates d) z =
          (tangentCoordChange (𝓡 (2 * d)) p x x).comp
            (realCoordinates d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))) := by
      have h4 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 (2 * d))
        (x₀ := p) (x := x) (by rwa [← extChartAt_source (𝓡 (2 * d))])
      rw [hxz, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h4
      rw [mfderiv_comp z (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)),
        ContinuousLinearEquiv.mfderiv_eq, h4]
      rfl
    rw [h3]
    show tangentCoordChange (𝓡 (2 * d)) p x x (realCoordinates d (mulI d v)) =
      complexStructure d (tangentCoordChange (𝓡 (2 * d)) p x x (realCoordinates d v))
    rw [← hM p x x hx (mem_extChartAt_source x), complexStructure_apply,
      ContinuousLinearEquiv.symm_apply_apply, hJ]
  have hgf : ∀ᶠ x in 𝓝 p, g (f x) = x := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 (2 * d)) p] with x hx
    rw [hg, hf, Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
      (extChartAt (𝓡 (2 * d)) p).left_inv hx]
  have hgp : g (f p) = p := hgf.self_of_nhds
  have hgc : Tendsto g (𝓝 (f p)) (𝓝 p) := by
    have := hgs.self_of_nhds.1.continuousAt
    rwa [ContinuousAt, hgp] at this
  have hfc : Tendsto f (𝓝 p) (𝓝 (f p)) := hfs.self_of_nhds.1.continuousAt
  -- the form in complex coordinates and a primitive there
  obtain ⟨β, hβ⟩ : ∃ β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ,
      β = Manifold.pullback 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) g α := ⟨_, rfl⟩
  have hβα : ∀ᶠ z in 𝓝 (f p), ContDiffAt ℝ ∞ β z ∧ extDeriv β z = 0 ∧
      β z ∈ holFiltration (mulI d) a (k + 1) := by
    filter_upwards [hgs.eventually_nhds, hgc.eventually hα] with z hz hz'
    refine ⟨?_, ?_, ?_⟩
    · rw [hβ]
      exact isSmoothFormAt_self_iff.1 (Manifold.contDiffWithinAt_formInChart_pullback
        (hz.mono fun _ h => h.1) hz'.1)
    · rw [← Manifold.extDeriv_self β, hβ]
      refine (Manifold.extDeriv_pullback_apply_of_contMDiffAt hz.self_of_nhds.1
        (hz'.1.differentiableWithinAt (by simp))).trans ?_
      ext v
      rw [Manifold.pullback_apply, hz'.2.1]
      rfl
    · rw [hβ]
      exact compContinuousLinearMap_mem_antiLT hz.self_of_nhds.2 hz'.2.2
  obtain ⟨u, hu⟩ := exists_extDeriv_eq_of_mem_holFiltration hJ ha (hβα.mono fun _ h => h.1)
    (hβα.mono fun _ h => h.2.1) (hβα.mono fun _ h => h.2.2)
  refine ⟨Manifold.pullback (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ) f u, ?_⟩
  filter_upwards [hfs.eventually_nhds, hfc.eventually hu, hgf.eventually_nhds,
    hfc.eventually hgs] with x hx hx' hx1 hx2
  have h1 := isSmoothFormAt_self_iff.2 hx'.1
  refine ⟨Manifold.contDiffWithinAt_formInChart_pullback (hx.mono fun _ h => h.1) h1,
    compContinuousLinearMap_mem_antiLT hx.self_of_nhds.2 hx'.2.1, ?_⟩
  rw [Manifold.extDeriv_pullback_apply_of_contMDiffAt hx.self_of_nhds.1
    (h1.differentiableWithinAt (by simp))]
  refine Eq.trans ?_ ((Manifold.pullback_pullback_apply
    (hx.self_of_nhds.1.mdifferentiableAt (by simp))
    (hx2.1.mdifferentiableAt (by simp)) α).trans
      ((Manifold.pullback_congr (g := id) hx1 α).trans ?_))
  · ext v
    rw [Manifold.pullback_apply, Manifold.extDeriv_self u, hx'.2.2, hβ]
    rfl
  · ext v
    rw [Manifold.pullback_apply, mfderiv_id]
    rfl

end FurtherNotions.DeligneWeight
