/-
Fields on the closed four-ball given by functions of the ambient coordinates.
-/
import Canon.Gauge.NahmPole.KernelElement.Witnesses.EuclideanBall
import Canon.Gauge.NahmPole.Polyhomogeneous
import Canon.Lemmas.Gauge.NahmPole.ChartCover
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Fields given by one-forms of the open ball

One-forms `a` and `h` smooth on the open ball give fields on the closed ball with connection `a`
and one-form `h`.  For `a dx⁰` and `h dx⁰` the components are smooth up to the boundary when the
functions `a` and `h` are.

## Main definitions and results

* `KapustinWitten.BallModel.formFields a h ha hh`: these fields.
* `KapustinWitten.BallModel.ambientFields a h ha hh`: those of `a dx⁰` and `h dx⁰`.
* `KapustinWitten.BallModel.connectionIn_ambientFields`, `higgsIn_ambientFields`: their components.
* `KapustinWitten.BallModel.exists_atlas_interiorPoint`: an atlas and a point of one of its
  regions.
* `KapustinWitten.BallModel.exists_one_sub_normSq_le`: in a chart `1 - ‖x‖²` is `O(y)`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.BallModel

/-- The point of `ℝ⁴` under a point of the interior. -/
def interiorVal (x : interiorOpens Ball) : EuclideanSpace ℝ (Fin 4) :=
  Manifold.ClosedBall.val x.1

theorem norm_interiorVal_lt (x : interiorOpens Ball) : ‖interiorVal x‖ < 1 := by
  have h : (x.1 : Ball) ∈ (𝓡∂ 4).interior Ball := x.2
  rw [Manifold.ClosedBall.interior_eq] at h
  exact h

/-- A one-form of the open ball on the interior. -/
def ambientForm (h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (x : interiorOpens Ball) :
    TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) ℝ 0
    ((h (interiorVal x)).comp (valDeriv x.1))

theorem ambientForm_apply (h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (x : interiorOpens Ball) (v : Fin 1 → EuclideanSpace ℝ (Fin 4)) :
    ambientForm h x v = h (interiorVal x) (valDeriv x.1 (v 0)) := rfl

/-- It is smooth where `h` is. -/
theorem contDiffOn_formInChartB_ambientForm
    {h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 1)) (x₀ : interiorOpens Ball) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) x₀ (ambientForm h))
      (extChartAt (𝓡∂ 4) x₀).target := by
  set e := extChartAt (𝓡∂ 4) x₀
  have hv : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ interiorVal :=
    Manifold.ClosedBall.contMDiff_val.comp contMDiff_subtype_val
  have hF : ContDiffOn ℝ ∞ (interiorVal ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hv.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))
  have hu : UniqueDiffOn ℝ e.target := uniqueDiffOn_extChartAt_target _
  have hDF := hF.fderivWithin (m := ∞) hu le_rfl
  let K := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4))
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  refine ((K.contDiff.comp_contDiffOn ((hh.comp hF fun z _ => ?_).clm_comp hDF))).congr fun z hz => ?_
  · simpa using norm_interiorVal_lt (e.symm z)
  · have hd : fderivWithin ℝ (interiorVal ∘ e.symm) e.target z = (valDeriv (e.symm z).1).comp
        (tangentCoordChange (𝓡∂ 4) x₀ (e.symm z) (e.symm z)) := by
      have h1 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 4) hz
      have h2 := mfderiv_comp_mfderivWithin z ((hv (e.symm z)).mdifferentiableAt (by simp))
        (h1.mono (extChartAt_target_subset_range _)) (hu z hz).uniqueMDiffWithinAt
      rw [mfderivWithin_eq_fderivWithin] at h2
      have h3 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) e.symm e.target z =
          tangentCoordChange (𝓡∂ 4) x₀ (e.symm z) (e.symm z) := by
        rw [(h1.hasMFDerivWithinAt.mono (extChartAt_target_subset_range _)).mfderivWithin
          (hu z hz).uniqueMDiffWithinAt, h1.mfderivWithin, tangentCoordChange_def,
          e.right_inv hz]
        simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq, e]
        rfl
      have h4 : mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) interiorVal (e.symm z) =
          valDeriv (e.symm z).1 := by
        show mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (Manifold.ClosedBall.val ∘ (Subtype.val : interiorOpens Ball → Ball)) _ = _
        rw [mfderiv_comp _ ((Manifold.ClosedBall.contMDiff_val _).mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
          Manifold.mfderiv_opens_subtype_val]
        exact ContinuousLinearMap.comp_id _
      rw [h3, h4] at h2
      exact h2
    ext v
    show ambientForm h _ (fun i => tangentCoordChange (𝓡∂ 4) x₀ _ _ (v i)) = _
    show _ = (K ((h ((interiorVal ∘ e.symm) z)).comp
      (fderivWithin ℝ (interiorVal ∘ e.symm) e.target z))) v
    rw [hd]
    rfl

/-- The fields with connection `a` and one-form `h`. -/
def formFields (a h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)) (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 1)) :
    Fields (bundle (⊤ : Submonoid ℝ)) where
  connection :=
    { form := fun _ => ambientForm a
      smoothOn := fun _ x₀ => (contDiffOn_formInChartB_ambientForm ha x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ _ _ _ => Gauge.mem_lieAlgebra_top _
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := ⟨fun _ => ambientForm h, fun _ x₀ => (contDiffOn_formInChartB_ambientForm hh x₀).mono
      inter_subset_left,
    fun _ _ _ => Submodule.subset_span (Gauge.mem_lieAlgebra_top _),
    fun _ _ h => (h trivial).elim, fun _ _ _ _ _ => by simp [interiorBundle, bundle]⟩

/-- The fields with connection `a dx⁰` and one-form `h dx⁰`. -/
def ambientFields (a h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)) (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 1)) :
    Fields (bundle (⊤ : Submonoid ℝ)) :=
  formFields (fun x => a x • (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
    (fun x => h x • (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
    (ha.smul contDiffOn_const) (hh.smul contDiffOn_const)

variable {a h : EuclideanSpace ℝ (Fin 4) → ℝ} {ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)}
  {hh : ContDiffOn ℝ ∞ h (Metric.ball 0 1)}
  {φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)} {i : PUnit}

/-- The components of the connection of `formFields`. -/
theorem connectionIn_formFields {a h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    {ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)} {hh : ContDiffOn ℝ ∞ h (Metric.ball 0 1)}
    {z : Coord} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) (hz : z ∈ domain φ)
    (hy : 0 < z 3) :
    (formFields a h ha hh).connectionIn φ i z =
      fun μ => a (param φ z).val (valDeriv (param φ z) (frame φ z μ)) := by
  funext μ
  have hp : param φ z ∈ interiorOpens Ball := (param_mem_interior_iff hφ hz).2 hy
  show component φ (ambientForm a) z μ = _
  rw [component, dif_pos hp]
  rfl

/-- The components of the one-form of `formFields`. -/
theorem higgsIn_formFields {a h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    {ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)} {hh : ContDiffOn ℝ ∞ h (Metric.ball 0 1)}
    {z : Coord} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) (hz : z ∈ domain φ)
    (hy : 0 < z 3) :
    (formFields a h ha hh).higgsIn φ i z =
      fun μ => h (param φ z).val (valDeriv (param φ z) (frame φ z μ)) := by
  funext μ
  have hp : param φ z ∈ interiorOpens Ball := (param_mem_interior_iff hφ hz).2 hy
  show component φ (ambientForm h) z μ = _
  rw [component, dif_pos hp]
  rfl

/-- The components of the connection. -/
theorem connectionIn_ambientFields {z : Coord} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball)
    (hz : z ∈ domain φ) (hy : 0 < z 3) :
    (ambientFields a h ha hh).connectionIn φ i z =
      fun μ => a (param φ z).val * ambientDeriv φ z μ 0 :=
  (connectionIn_formFields hφ hz hy).trans (funext fun _ => rfl)

/-- The components of the one-form. -/
theorem higgsIn_ambientFields {z : Coord} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball)
    (hz : z ∈ domain φ) (hy : 0 < z 3) :
    (ambientFields a h ha hh).higgsIn φ i z =
      fun μ => h (param φ z).val * ambientDeriv φ z μ 0 :=
  (higgsIn_formFields hφ hz hy).trans (funext fun _ => rfl)

/-- The components of `dx⁰` are smooth up to the boundary. -/
theorem contDiffOn_ambientDeriv (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) (k : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => fun μ => ambientDeriv φ z μ k) (domain φ) :=
  contDiffOn_pi.2 fun μ => (contDiffOn_pi.1 (((contDiffOn_ambient hφ).fderivWithin (m := ∞)
    (uniqueDiffOn_domain φ) le_rfl).clm_apply contDiffOn_const) k).congr
      fun z hz => ambientDeriv_eq hφ hz μ k

/-- Near a boundary point of a chart, `1 - ‖x‖²` is at most a multiple of the height. -/
theorem exists_one_sub_normSq_le (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) {z₀ : Coord}
    (h₀ : z₀ ∈ domain φ) (h3 : z₀ 3 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), z₀ + s • (Pi.single 3 1 : Coord) ∈ domain φ ∧
      1 - ‖(param φ (z₀ + s • (Pi.single 3 1 : Coord))).val‖ ^ 2 ≤ C * s := by
  have hb : ‖(param φ z₀).val‖ = 1 := by
    refine le_antisymm (Manifold.ClosedBall.norm_val_le _) (not_lt.1 fun hlt => ?_)
    have hi : param φ z₀ ∈ (𝓡∂ 4).interior Ball := by
      rw [Manifold.ClosedBall.interior_eq]; exact hlt
    exact absurd ((param_mem_interior_iff hφ h₀).1 hi) (by simp [h3])
  obtain ⟨D, hD, hDeq⟩ := exists_isOpen_domain_eq φ
  set L : ℝ → Coord := fun s => z₀ + s • (Pi.single 3 1 : Coord)
  have hL : ∀ᶠ s in 𝓝[≥] (0 : ℝ), L s ∈ domain φ := by
    have hc : Continuous L := by fun_prop
    filter_upwards [nhdsWithin_le_nhds ((hc.tendsto' 0 z₀ (by simp [L])).eventually
      (hD.mem_nhds (hDeq ▸ h₀ : _).1)), self_mem_nhdsWithin] with s hs (hs0 : 0 ≤ s)
    rw [hDeq]
    exact ⟨hs, show 0 ≤ L s 3 by simpa [L, h3] using hs0⟩
  set g : ℝ → ℝ := fun s => 1 - ‖(param φ (L s)).val‖ ^ 2
  have hval : ContDiffOn ℝ ∞ (fun z => (param φ z).val) (domain φ) :=
    contMDiffOn_iff_contDiffOn.1
      (Manifold.ClosedBall.contMDiff_val.comp_contMDiffOn (contMDiffOn_param hφ))
  obtain ⟨δ, hδ, hδL⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hL
  have hLd : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg : DifferentiableWithinAt ℝ g (Ico 0 δ) 0 :=
    (contDiffOn_const.sub ((hval.comp hLd.contDiffOn fun s hs => hδL hs).norm_sq ℝ)
      ).differentiableOn (by simp) 0 ⟨le_rfl, hδ⟩
  obtain ⟨C, hC'⟩ := (hg.hasDerivWithinAt.isBigO_sub).bound
  have hC := ((tendsto_id (x := 𝓝[Ico (0 : ℝ) δ] 0)).prodMk
    (tendsto_const_pure (b := (0 : ℝ)))).eventually hC'
  have hg0 : g 0 = 0 := by simp [g, L, hb]
  refine ⟨|C| + 1, by positivity, ?_⟩
  have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[Ico 0 δ] 0 := nhdsWithin_le_iff.2
    (mem_of_superset (Ioo_mem_nhdsGT hδ) Ioo_subset_Ico_self)
  filter_upwards [hle hC, nhdsWithin_mono _ Ioi_subset_Ici_self hL, self_mem_nhdsWithin]
    with s hs hsD (hs0 : 0 < s)
  refine ⟨hsD, ?_⟩
  simp only [id, hg0, sub_zero, Real.norm_eq_abs, abs_of_pos hs0] at hs
  calc g s ≤ |g s| := le_abs_self _
    _ ≤ C * s := hs
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hs0.le

/-- The ball has an atlas, and one of its regions has a point. -/
theorem exists_atlas_interiorPoint :
    ∃ 𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4),
      ∃ c, ∃ z : Coord, z ∈ 𝒰.region c := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, -, -, hbs, -, z, hz⟩ :=
    exists_chartCover_bump (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)
  exact ⟨⟨n + 1, φ, i, O, h1, h2, h3, h4, h5, h6⟩, (0 : Fin (n + 1)), z,
    hbs (subset_tsupport b (by rw [Function.mem_support, hz]; exact one_ne_zero))⟩

end KapustinWitten.BallModel

end
