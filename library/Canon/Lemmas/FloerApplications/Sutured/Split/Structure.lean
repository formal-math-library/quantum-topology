/-
The complex structure of a split stabilisation.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.Recharted
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularChart
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.Sutured.DiagramOfField.LevelSurface

/-!
# The complex structure of a split stabilisation

On the closure of the common part the second surface projects along a level chart of the first,
so the charts of the first extend to smooth positive charts of the second around this closure.
With a positive coordinate in which the two new circles are the axes, they define a complex
structure in which the overlap outside the ball is biholomorphic and the coordinate holomorphic.

## Main results

* `FarFloer.Sutured.exists_chart_extending_overlap`: the charts around the closure.
* `FarFloer.Sutured.exists_positive_axesChart`: the coordinate at the crossing.
* `FarFloer.Sutured.exists_splitStructure`: the diagram with the new structure.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured Sutured.BalancedDiagram

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ} {B : Set M}

/-- The overlap outside the ball preserves orientation. -/
theorem det_mfderiv_overlap_pos (hB : IsClosed B) (hBi : B ⊆ (𝓡∂ 3).interior M)
    (hdisc : Nonempty (↥(range D.inclusion ∩ B) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hr : range D.inclusion ∩ Bᶜ = range D'.inclusion ∩ Bᶜ)
    {j : OpenPartialHomeomorph D.Surface D'.Surface} (hjs : j.source = D.inclusion ⁻¹' Bᶜ)
    (hjι : ∀ x ∈ j.source, D'.inclusion (j x) = D.inclusion x) {x : D.Surface}
    (hx : x ∈ j.source) (hj : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j x) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j x : ℂ →L[ℝ] ℂ).det := by
  refine det_pos_of_common_tangent (x' := j x) (hjι x hx) (fun v => ?_)
    (mfderiv_height_field_pos_of_overlap hB hBi hdisc hr (hjs.subset hx))
  have he : D.inclusion =ᶠ[𝓝 x] D'.inclusion ∘ j :=
    eventually_of_mem (j.open_source.mem_nhds hx) fun y hy => (hjι y hy).symm
  rw [he.mfderiv_eq, mfderiv_comp x ((D'.contMDiff _).mdifferentiableAt (by simp)) hj]
  rfl

/-- **Charts extending the overlap.**  At a point of the closure of the common part the second
surface has a smooth positive chart that is, on the common part, a chart of the first after the
overlap. -/
theorem exists_chart_extending_overlap (hB : IsClosed B) (hBi : B ⊆ (𝓡∂ 3).interior M)
    (hdisc : Nonempty (↥(range D.inclusion ∩ B) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hr : range D.inclusion ∩ Bᶜ = range D'.inclusion ∩ Bᶜ)
    {j : OpenPartialHomeomorph D.Surface D'.Surface} (hjs : j.source = D.inclusion ⁻¹' Bᶜ)
    (hjt : j.target = D'.inclusion ⁻¹' Bᶜ)
    (hjι : ∀ x ∈ j.source, D'.inclusion (j x) = D.inclusion x)
    (hjd : ∀ x ∈ j.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j x) {x : D'.Surface}
    (hx : x ∈ closure j.target) :
    ∃ (g : OpenPartialHomeomorph D'.Surface ℂ) (y : D.Surface), x ∈ g.source ∧
      (ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g g.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g.symm g.target ∧
        ∀ p ∈ g.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g p : ℂ →L[ℝ] ℂ).det) ∧
      ∀ w ∈ g.source, w ∈ j.target →
        j.symm w ∈ (chartAt ℂ y).source ∧ g w = chartAt ℂ y (j.symm w) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D'.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : Nonempty D.Surface := (D.exists_disc_of_replacement hdisc).1
  obtain ⟨⟨y, hy⟩, htan⟩ := inclusion_mem_range_and_mfderiv_eq_zero (D := D') (D' := D) hB hr.symm
    (hjt ▸ hx)
  obtain ⟨hyi, hy0⟩ := D.range_inclusion.subset (mem_range_self y)
  obtain ⟨Φ, hpΦ, hΦi, hΦs, hΦs', hΦh⟩ :=
    exists_levelChart D.isGradientLike.2.1 hyi fun h0 => by
      have h := D.mfderiv_height_field_pos y
      rw [h0] at h
      exact lt_irrefl (0 : ℝ) h
  set G : D'.Surface → ℂ := fun w => (Φ (D'.inclusion w)).2
  set Q : ℂ → M := fun z => Φ.symm ((0 : ℝ), z)
  set π : D'.Surface → D.Surface := fun w => Function.invFun D.inclusion (Q (G w))
  have hsrc : IsOpen (D'.inclusion ⁻¹' Φ.source) := Φ.open_source.preimage D'.isEmbedding.continuous
  have hΓ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Φ ∘ D'.inclusion) (D'.inclusion ⁻¹' Φ.source) :=
    hΦs.comp D'.contMDiff.contMDiffOn fun w hw => hw
  have hGs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G (D'.inclusion ⁻¹' Φ.source) :=
    contDiff_snd.contMDiff.comp_contMDiffOn hΓ
  set N := D'.inclusion ⁻¹' Φ.source ∩ (fun w => ((0 : ℝ), G w)) ⁻¹' Φ.target
  have hN : IsOpen N :=
    (continuousOn_const.prodMk hGs.continuousOn).isOpen_inter_preimage hsrc Φ.open_target
  have hlevel : ∀ w, D'.inclusion w ∈ Φ.source → D.height (D'.inclusion w) = 0 →
      Φ (D'.inclusion w) = ((0 : ℝ), G w) := fun w hw h0 => Prod.ext ((hΦh _ hw).trans h0) rfl
  have hxΦ : D'.inclusion x ∈ Φ.source := hy ▸ hpΦ
  have hx0 : ((0 : ℝ), G x) = Φ (D'.inclusion x) := (hlevel x hxΦ (hy ▸ hy0)).symm
  have hxN : x ∈ N := ⟨hxΦ, show ((0 : ℝ), G x) ∈ Φ.target from hx0 ▸ Φ.map_source hxΦ⟩
  have hπ : ∀ w ∈ N, D.inclusion (π w) = Q (G w) := fun w hw => by
    refine Function.invFun_eq (D.range_inclusion.symm.subset ⟨hΦi (Φ.map_target hw.2), ?_⟩)
    rw [← hΦh _ (Φ.map_target hw.2), Φ.right_inv hw.2]
  have hπx : π x = y := D.isEmbedding.injective <| by
    rw [hπ x hxN]
    show Φ.symm ((0 : ℝ), G x) = _
    rw [hx0, Φ.left_inv hxΦ, hy]
  have hπs : ∀ w ∈ N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π w := fun w hw =>
    Manifold.contMDiffAt_of_immersion_comp D.contMDiff D.isEmbedding.isInducing
      (D.injective_mfderiv _) ((((hΦs'.contMDiffAt (Φ.open_target.mem_nhds hw.2)).comp w
        ((contMDiffAt_const (c := (0 : ℝ))).prodMk_space
          (hGs.contMDiffAt (hsrc.mem_nhds hw.1))))).congr_of_eventuallyEq
        (eventually_of_mem (hN.mem_nhds hw) hπ))
  have hπj : ∀ w ∈ N, w ∈ j.target → π w = j.symm w := fun w hw hwt => by
    have hjw : D'.inclusion w = D.inclusion (j.symm w) := by
      rw [← hjι _ (j.map_target hwt), j.right_inv hwt]
    refine D.isEmbedding.injective ((hπ w hw).trans ?_)
    show Φ.symm ((0 : ℝ), G w) = _
    rw [← hlevel w hw.1 (by rw [hjw]; exact (D.range_inclusion.subset (mem_range_self _)).2),
      Φ.left_inv hw.1, hjw]
  -- the reading of the projection
  set ψ := chartAt ℂ y
  have hψy : y ∈ ψ.source := mem_chart_source ℂ y
  set N₁ := N ∩ π ⁻¹' ψ.source
  have hN₁ : IsOpen N₁ :=
    (continuousOn_of_forall_continuousAt fun w hw => (hπs w hw).continuousAt).isOpen_inter_preimage
      hN ψ.open_source
  have hxN₁ : x ∈ N₁ := ⟨hxN, show π x ∈ ψ.source by rw [hπx]; exact hψy⟩
  have hψs : ∀ p ∈ ψ.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ p := fun p hp =>
    contMDiffOn_chart.contMDiffAt (ψ.open_source.mem_nhds hp)
  have hFs : ∀ w ∈ N₁, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ ∘ π) w := fun w hw =>
    (hψs _ hw.2).comp w (hπs w hw.1)
  have hFinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ π) x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    set Θ : ℂ → ℂ := fun z => (Φ (D.inclusion (ψ.symm z))).2
    have hΘ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Θ (ψ y) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (D.inclusion ∘ ψ.symm) (ψ y) :=
        (D.contMDiff _).comp _ (contMDiffOn_chart_symm.contMDiffAt
          (ψ.open_target.mem_nhds (ψ.map_source hψy)))
      have h2 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ ((D.inclusion ∘ ψ.symm) (ψ y)) :=
        hΦs.contMDiffAt (Φ.open_source.mem_nhds (by rw [comp_apply, ψ.left_inv hψy]; exact hpΦ))
      exact (contDiff_snd.contMDiff.contMDiffAt.comp (ψ y) (h2.comp _ h1)).mdifferentiableAt
        (by simp)
    have hGeq : G =ᶠ[𝓝 x] Θ ∘ (ψ ∘ π) := eventually_of_mem (hN₁.mem_nhds hxN₁) fun w hw => by
      simp only [Θ, comp_apply, ψ.left_inv hw.2, hπ w hw.1]
      show G w = (Φ (Φ.symm ((0 : ℝ), G w))).2
      rw [Φ.right_inv hw.1.2]
    have hGv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G x v = 0 := by
      rw [hGeq.mfderiv_eq]
      exact ((mfderiv_comp_apply x (g := Θ) (f := ψ ∘ π) (by rw [comp_apply, hπx]; exact hΘ)
        ((hFs x hxN₁).mdifferentiableAt (by simp)) v).trans (congrArg _ hv)).trans (map_zero _)
    have hΦd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℂ) Φ (D'.inclusion x) :=
      (hΦs.contMDiffAt (Φ.open_source.mem_nhds hxΦ)).mdifferentiableAt (by simp)
    have hι'd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion x :=
      (D'.contMDiff x).mdifferentiableAt (by simp)
    set u : ℝ × ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (Φ ∘ D'.inclusion) x v with hu
    have hΓd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (Φ ∘ D'.inclusion) x := hΦd.comp x hι'd
    have hu2 : u.2 = 0 := by
      have h := mfderiv_comp_apply x (g := (Prod.snd : ℝ × ℂ → ℂ)) (f := Φ ∘ D'.inclusion)
        differentiableAt_snd.mdifferentiableAt hΓd v
      rw [mfderiv_eq_fderiv, fderiv_snd] at h
      exact h.symm.trans hGv
    have hu1 : u.1 = 0 := by
      have h := mfderiv_comp_apply x (g := (Prod.fst : ℝ × ℂ → ℝ)) (f := Φ ∘ D'.inclusion)
        differentiableAt_fst.mdifferentiableAt hΓd v
      rw [mfderiv_eq_fderiv, fderiv_fst] at h
      have he : (Prod.fst ∘ (Φ ∘ D'.inclusion)) =ᶠ[𝓝 x] D.height ∘ D'.inclusion :=
        eventually_of_mem (hsrc.mem_nhds hxΦ) fun w hw => hΦh _ hw
      rw [he.mfderiv_eq] at h
      exact h.symm.trans ((mfderiv_comp_apply x
        ((D.isGradientLike.2.1 _).mdifferentiableAt (by simp)) hι'd v).trans (htan v))
    have hzero : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (Φ ∘ D'.inclusion) x v = 0 := Prod.ext hu1 hu2
    have hback : D'.inclusion =ᶠ[𝓝 x] Φ.symm ∘ (Φ ∘ D'.inclusion) :=
      eventually_of_mem (hsrc.mem_nhds hxΦ) fun w hw => (Φ.left_inv hw).symm
    refine D'.injective_mfderiv x (Eq.trans ?_ (map_zero _).symm)
    rw [hback.mfderiv_eq]
    exact ((mfderiv_comp_apply x
      ((hΦs'.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hxΦ))).mdifferentiableAt (by simp))
      hΓd v).trans (congrArg _ hzero)).trans (map_zero _)
  -- the reading in the chart of the second surface
  set φ := chartAt ℂ x
  have hφx : x ∈ φ.source := mem_chart_source ℂ x
  set V := φ.target ∩ φ.symm ⁻¹' N₁
  have hV : IsOpen V := φ.isOpen_inter_preimage_symm hN₁
  have hxV : φ x ∈ V := ⟨φ.map_source hφx, by rwa [mem_preimage, φ.left_inv hφx]⟩
  set R : ℂ → ℂ := (ψ ∘ π) ∘ φ.symm
  have hR : ContDiffOn ℝ ∞ R V := contMDiffOn_iff_contDiffOn.1 fun z hz =>
    ((hFs _ hz.2).comp z (contMDiffOn_chart_symm.contMDiffAt
      (φ.open_target.mem_nhds hz.1))).contMDiffWithinAt
  have hRd : ∀ z ∈ V, DifferentiableAt ℝ R z := fun z hz =>
    (hR.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
  have hchain : ∀ w ∈ N₁, w ∈ φ.source →
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ π) w : ℂ →L[ℝ] ℂ) =
        (fderiv ℝ R (φ w)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ w : ℂ →L[ℝ] ℂ) := fun w hw hws => by
    have he : ψ ∘ π =ᶠ[𝓝 w] R ∘ φ := eventually_of_mem (φ.open_source.mem_nhds hws) fun v hv => by
      simp only [R, comp_apply, φ.left_inv hv]
    rw [he.mfderiv_eq, mfderiv_comp w
      (hRd _ ⟨φ.map_source hws, by rwa [mem_preimage, φ.left_inv hws]⟩).mdifferentiableAt
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hws), mfderiv_eq_fderiv]
    rfl
  have hRinj : Injective (fderiv ℝ R (φ x)) := by
    have h := hFinj
    rw [hchain x hxN₁ hφx] at h
    refine Injective.of_comp_right (g := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ)) h ?_
    exact (LinearMap.equivOfDetNeZero
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x).toLinearMap)
      (FloerAnalysis.det_mfderiv_chartAt_pos hφx).ne').surjective
  have hdetc : ContinuousOn (fun z => (fderiv ℝ R z).det) V :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hR.continuousOn_fderiv_of_isOpen hV (by simp))
  -- positive on the common part
  have hposj : ∀ z ∈ V, φ.symm z ∈ j.target → 0 < (fderiv ℝ R z).det := fun z hz hzt => by
    set w := φ.symm z
    have hw : w ∈ N₁ := hz.2
    have hws : w ∈ φ.source := φ.map_target hz.1
    set p := j.symm w
    have hp : p ∈ j.source := j.map_target hzt
    have hjp : j p = w := j.right_inv hzt
    have hid : π ∘ j =ᶠ[𝓝 p] id := by
      filter_upwards [j.open_source.mem_nhds hp,
        (j.continuousAt hp).preimage_mem_nhds (hN.mem_nhds (hjp.symm ▸ hw.1))] with q hq hqN
      exact (hπj _ hqN (j.map_source hq)).trans (j.left_inv hq)
    have hπd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π w := (hπs w hw.1).mdifferentiableAt (by simp)
    have hdπ : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π w : ℂ →L[ℝ] ℂ).det := by
      rw [← hjp]
      exact FloerAnalysis.det_mfderiv_pos_of_leftInverse (by rw [hjp]; exact hπd)
        ((hjd p hp).mdifferentiableAt (by simp)) hid
        (det_mfderiv_overlap_pos hB hBi hdisc hr hjs hjι hp
          ((hjd p hp).mdifferentiableAt (by simp)))
    have hF : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ π) w : ℂ →L[ℝ] ℂ).det :=
      FloerAnalysis.BP.det_mfderiv_comp_pos hπd ((hψs _ hw.2).mdifferentiableAt (by simp)) hdπ
        (FloerAnalysis.det_mfderiv_chartAt_pos hw.2)
    have he := congrArg ContinuousLinearMap.det (hchain w hw hws)
    rw [φ.right_inv hz.1] at he
    refine pos_of_mul_pos_left (lt_of_lt_of_eq hF (he.trans ?_))
      (FloerAnalysis.det_mfderiv_chartAt_pos hws).le
    exact LinearMap.det_comp _ _
  have hdet0 : 0 < (fderiv ℝ R (φ x)).det := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_)
      (fun h0 => (LinearMap.bot_lt_ker_of_det_eq_zero h0.symm).ne' (LinearMap.ker_eq_bot.2 hRinj))
    obtain ⟨O, hO, hzO, hOneg⟩ : ∃ O : Set ℂ, IsOpen O ∧ φ x ∈ O ∧
        ∀ z ∈ O, z ∈ V ∧ (fderiv ℝ R z).det < 0 :=
      ⟨V ∩ (fun z => (fderiv ℝ R z).det) ⁻¹' Iio 0, hdetc.isOpen_inter_preimage hV isOpen_Iio,
        ⟨hxV, hlt⟩, fun z hz => hz⟩
    obtain ⟨w, ⟨hws, hwO⟩, hwt⟩ := mem_closure_iff.1 hx _ (φ.isOpen_inter_preimage hO) ⟨hφx, hzO⟩
    refine (hOneg _ hwO).2.not_gt (hposj _ (hOneg _ hwO).1 ?_)
    rwa [φ.left_inv hws]
  obtain ⟨H, hHx, hHV, hHR, hHs, hHs'⟩ := FloerAnalysis.TorusChart.exists_localDiffeo
    (hdetc.isOpen_inter_preimage hV isOpen_Ioi) ⟨hxV, hdet0⟩ (hR.mono inter_subset_left) hRinj
  refine ⟨φ.trans H, y, ⟨hφx, hHx⟩, ⟨?_, ?_, fun p hp => ?_⟩, fun w hw hwt => ?_⟩
  · exact hHs.contMDiffOn.comp (contMDiffOn_chart.mono inter_subset_left) fun w hw => hw.2
  · exact contMDiffOn_chart_symm.comp (hHs'.contMDiffOn.mono inter_subset_left) fun z hz => hz.2
  · rw [show (⇑(φ.trans H) : D'.Surface → ℂ) = R ∘ φ by rw [OpenPartialHomeomorph.coe_trans, hHR]]
    exact FloerAnalysis.BP.det_mfderiv_comp_pos
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hp.1)
      (hRd _ (hHV hp.2).1).mdifferentiableAt (FloerAnalysis.det_mfderiv_chartAt_pos hp.1)
      (lt_of_lt_of_eq (hHV hp.2).2 (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).symm)
  · have hwN : w ∈ N₁ := by
      have h : φ.symm (φ w) ∈ N₁ := (hHV hw.2).1.2
      rwa [φ.left_inv hw.1] at h
    refine ⟨hπj w hwN.1 hwt ▸ hwN.2, ?_⟩
    show H (φ w) = _
    rw [hHR]
    show ψ (π (φ.symm (φ w))) = _
    rw [φ.left_inv hw.1, hπj w hwN.1 hwt]

/-- **A positive coordinate at a crossing** with the two circles as axes. -/
theorem exists_positive_axesChart (D : BalancedDiagram γ) {i k : Fin D.size} {s t : Circle}
    (hst : D.upper k t = D.lower i s) :
    ∃ φ : OpenPartialHomeomorph D.Surface ℂ, D.lower i s ∈ φ.source ∧ φ (D.lower i s) = 0 ∧
      (ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target ∧
        ∀ p ∈ φ.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det) ∧
      ∀ p ∈ φ.source, (p ∈ range (D.lower i) ↔ (φ p).im = 0) ∧
        (p ∈ range (D.upper k) ↔ (φ p).re = 0) := by
  have : T2Space D.Surface := D.t2Space_surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hl := D.lower_isSmoothEmbedding i
  have hu := D.upper_isSmoothEmbedding k
  obtain ⟨H, hH0, hH, hHt, hHs, hHs', haxA, haxB⟩ :=
    FloerAnalysis.TorusChart.exists_crossingStraightening (s := s) (t := t)
      (hl.contMDiff.comp contMDiff_circleExp) (hu.contMDiff.comp contMDiff_circleExp)
      hl.isEmbedding.continuous hu.isEmbedding.continuous hl.isEmbedding.injective
      hu.isEmbedding.injective hst (D.transverse i k s t hst.symm)
  set c := D.lower i s
  set χ := chartAt ℂ c
  have hc : c ∈ χ.source := mem_chart_source ℂ c
  have hcH : χ c ∈ H.target := hH ▸ H.map_source hH0
  have hd' : DifferentiableAt ℝ H.symm (χ c) :=
    (hHs'.contDiffAt (H.open_target.mem_nhds hcH)).differentiableAt (by simp)
  -- the sign at the crossing
  have hne : (fderiv ℝ H.symm (χ c)).det ≠ 0 := fun h0 => by
    have h := fderiv_comp (0 : ℂ) (g := H.symm) (f := H) (by rw [hH]; exact hd')
      ((hHs.contDiffAt (H.open_source.mem_nhds hH0)).differentiableAt (by simp))
    have he : (H.symm ∘ H) =ᶠ[𝓝 0] id :=
      eventually_of_mem (H.open_source.mem_nhds hH0) fun z hz => H.left_inv hz
    rw [he.fderiv_eq, fderiv_id, hH] at h
    have h' : (ContinuousLinearMap.id ℝ ℂ).det =
        (fderiv ℝ H.symm (χ c)).det * (fderiv ℝ H 0).det :=
      (congrArg ContinuousLinearMap.det h).trans (LinearMap.det_comp _ _)
    rw [h0, zero_mul] at h'
    simp [ContinuousLinearMap.det] at h'
  obtain ⟨T, hT, hTre, hTim⟩ : ∃ T : ℂ ≃L[ℝ] ℂ,
      0 < (fderiv ℝ (T ∘ H.symm) (χ c)).det ∧
        (∀ z, (T z).re = 0 ↔ z.re = 0) ∧ ∀ z, (T z).im = 0 ↔ z.im = 0 := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine ⟨Complex.conjCLE, ?_, fun z => by simp, fun z => by simp⟩
      rw [fderiv_comp _ Complex.conjCLE.differentiableAt hd', ContinuousLinearEquiv.fderiv]
      refine lt_of_lt_of_eq (neg_pos.2 hneg) ?_
      refine Eq.trans ?_ (LinearMap.det_comp _ _).symm
      show _ = LinearMap.det (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) * _
      rw [show LinearMap.det (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 from
        Complex.det_conjAe]
      simp
    · exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, hpos, fun z => Iff.rfl, fun z => Iff.rfl⟩
  have hP : ContDiffOn ℝ ∞ (T ∘ H.symm) H.target := T.contDiff.comp_contDiffOn hHs'
  set U := H.target ∩ (fun z => (fderiv ℝ (T ∘ H.symm) z).det) ⁻¹' Ioi 0
  have hU : IsOpen U := (ContinuousLinearMap.continuous_det.comp_continuousOn
    (hP.continuousOn_fderiv_of_isOpen H.open_target (by simp))).isOpen_inter_preimage
      H.open_target isOpen_Ioi
  set H₁ := (H.symm.restrOpen U hU).trans T.toHomeomorph.toOpenPartialHomeomorph
  have hH₁ : (⇑H₁ : ℂ → ℂ) = T ∘ H.symm := rfl
  refine ⟨χ.trans H₁, ⟨hc, ⟨hcH, hcH, hT⟩, mem_univ _⟩, ?_, ⟨?_, ?_, fun p hp => ?_⟩,
    fun p hp => ?_⟩
  · show T (H.symm (χ c)) = 0
    rw [← hH, H.left_inv hH0, map_zero]
  · rw [show (⇑(χ.trans H₁) : D.Surface → ℂ) = (T ∘ H.symm) ∘ χ from rfl]
    exact hP.contMDiffOn.comp (contMDiffOn_chart.mono inter_subset_left) fun w hw => hw.2.1.1
  · rw [show (⇑(χ.trans H₁).symm : ℂ → D.Surface) = χ.symm ∘ (H ∘ T.symm) from rfl]
    refine contMDiffOn_chart_symm.comp ((hHs.comp T.symm.contDiff.contDiffOn
      (fun z hz => ?_)).contMDiffOn) fun z hz => hz.2
    exact hz.1.2.1
  · rw [show (⇑(χ.trans H₁) : D.Surface → ℂ) = (T ∘ H.symm) ∘ χ from rfl]
    exact FloerAnalysis.BP.det_mfderiv_comp_pos
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ c) hp.1)
      ((hP.contDiffAt (H.open_target.mem_nhds hp.2.1.1)).differentiableAt
        (by simp)).mdifferentiableAt
      (FloerAnalysis.det_mfderiv_chartAt_pos hp.1)
      (lt_of_lt_of_eq hp.2.1.2.2 (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).symm)
  · have hpH : χ p ∈ H.target := hp.2.1.1
    have hs := H.map_target hpH
    have hA := haxA _ hs
    have hB := haxB _ hs
    rw [H.right_inv hpH, χ.left_inv hp.1] at hA hB
    exact ⟨hA.trans (hTim _).symm, hB.trans (hTre _).symm⟩

/-- **The complex structure of a split stabilisation.**  A stabilisation inside a ball is
diffeomorphic by the identity of the manifold to one, with the same ball, in which the overlap
outside the ball is biholomorphic and the new circles are the axes of a holomorphic coordinate. -/
theorem exists_splitStructure {h : D'.size = D.size + 1} (hB : IsInteriorBall B)
    (hd : IsDiscReplacement (range D.inclusion) (range D'.inclusion) B)
    {a b : Fin (D.size + 1) ≃ Fin (D.size + 1)}
    (hold : ∀ i : Fin D.size, Disjoint (range (D.lowerInM i)) B ∧
      Disjoint (range (D.upperInM i)) B ∧
      range (D'.lowerInM (Fin.cast h.symm (a i.castSucc))) = range (D.lowerInM i) ∧
      range (D'.upperInM (Fin.cast h.symm (b i.castSucc))) = range (D.upperInM i))
    (hnew : MeetOnceInside B (range (D'.lowerInM (Fin.cast h.symm (a (Fin.last _)))))
      (range (D'.upperInM (Fin.cast h.symm (b (Fin.last _)))))) :
    ∃ (D₁ : BalancedDiagram γ) (h₁ : D₁.size = D.size + 1),
      D'.AreDiffeomorphic D₁ ∧ range D₁.inclusion = range D'.inclusion ∧
      IsDiscReplacement (range D.inclusion) (range D₁.inclusion) B ∧
      (∀ i : Fin D.size, Disjoint (range (D.lowerInM i)) B ∧
        Disjoint (range (D.upperInM i)) B ∧
        range (D₁.lowerInM (Fin.cast h₁.symm (a i.castSucc))) = range (D.lowerInM i) ∧
        range (D₁.upperInM (Fin.cast h₁.symm (b i.castSucc))) = range (D.upperInM i)) ∧
      MeetOnceInside B (range (D₁.lowerInM (Fin.cast h₁.symm (a (Fin.last _)))))
        (range (D₁.upperInM (Fin.cast h₁.symm (b (Fin.last _))))) ∧
      ∃ j : OpenPartialHomeomorph D.Surface D₁.Surface, j.source = D.inclusion ⁻¹' Bᶜ ∧
        j.target = D₁.inclusion ⁻¹' Bᶜ ∧ (∀ x ∈ j.source, D₁.inclusion (j x) = D.inclusion x) ∧
        ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω j j.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω j.symm j.target ∧
        ∃ (c : D₁.Surface) (φ : OpenPartialHomeomorph D₁.Surface ℂ),
          FloerAnalysis.Stab.IsCrossingCoord φ univ
            (range (D₁.lower (Fin.cast h₁.symm (a (Fin.last _)))))
            (range (D₁.upper (Fin.cast h₁.symm (b (Fin.last _))))) c := by
  classical
  obtain ⟨hin, hin', q, hq⟩ := id hnew
  have hBc : IsClosed B := hB.isClosed
  have hBi : B ⊆ (𝓡∂ 3).interior M := fun z hz => by
    obtain ⟨Φ, c', r, -, hsub, rfl⟩ := hB.exists_flat
    obtain ⟨u, hu, rfl⟩ := hz
    exact Manifold.isInteriorPoint_of_mem_flat_source (Φ.map_target' (hsub hu))
  have hr : range D.inclusion ∩ Bᶜ = range D'.inclusion ∩ Bᶜ := by
    ext z
    refine ⟨fun ⟨hz, hzB⟩ => ⟨?_, hzB⟩, fun ⟨hz, hzB⟩ => ⟨?_, hzB⟩⟩
    · exact (hd.2.symm.subset ⟨hz, fun h => hzB (interior_subset h)⟩).1
    · exact (hd.2.subset ⟨hz, fun h => hzB (interior_subset h)⟩).1
  obtain ⟨hne, -⟩ := D.exists_disc_of_replacement hd.1
  set la := Fin.cast h.symm (a (Fin.last _))
  set lb := Fin.cast h.symm (b (Fin.last _))
  have hne' : Nonempty D'.Surface := ⟨D'.lower la 1⟩
  have : T2Space D'.Surface := D'.t2Space_surface
  have : LocallyCompactSpace D'.Surface := ChartedSpace.locallyCompactSpace ℂ D'.Surface
  obtain ⟨j, hjs, hjt, hjι, hjι', hjd, -⟩ := exists_overlap D.contMDiff D'.contMDiff D.isEmbedding
    D'.isEmbedding D.injective_mfderiv D'.injective_mfderiv hBc.isOpen_compl hr
  -- the crossing
  obtain ⟨⟨s, hs⟩, t, ht⟩ : q ∈ range (D'.lowerInM la) ∧ q ∈ range (D'.upperInM lb) :=
    hq.symm.subset rfl
  have hst : D'.upper lb t = D'.lower la s := D'.isEmbedding.injective (ht.trans hs.symm)
  obtain ⟨φ₀, hcφ, hφ0, hφs, hax⟩ := exists_positive_axesChart D' hst
  set c := D'.lower la s
  set Bi := D'.inclusion ⁻¹' interior B
  have hBio : IsOpen Bi := isOpen_interior.preimage D'.isEmbedding.continuous
  have hcB : c ∈ Bi := hin ⟨s, rfl⟩
  set φ := φ₀.restrOpen Bi hBio
  set J := closure j.target
  have hJ : Disjoint J φ.source :=
    (Disjoint.closure_left (disjoint_left.2 fun w hw hwB => by
      rw [hjt] at hw
      exact hw (interior_subset hwB)) hBio).mono_right inter_subset_right
  obtain ⟨K, hK, hcK, hKφ⟩ := exists_compact_subset φ.open_source (x := c) ⟨hcφ, hcB⟩
  have hKc : IsClosed K := hK.isClosed
  choose g y hgx hgs hgj using fun (x : D'.Surface) (hx : x ∈ J) =>
    exists_chart_extending_overlap hBc hBi hd.1 hr hjs hjt hjι hjd hx
  -- the new charts
  let ch : D'.Surface → OpenPartialHomeomorph D'.Surface ℂ := fun x =>
    if hx : x ∈ J then (g x hx).restrOpen Kᶜ hKc.isOpen_compl
    else if x ∈ φ.source then φ
    else (chartAt ℂ x).restrOpen (J ∪ K)ᶜ (isClosed_closure.union hKc).isOpen_compl
  have chJ : ∀ x (hx : x ∈ J), ch x = (g x hx).restrOpen Kᶜ hKc.isOpen_compl :=
    fun x hx => dif_pos hx
  have chφ : ∀ x, x ∉ J → x ∈ φ.source → ch x = φ :=
    fun x hx hxφ => (dif_neg hx).trans (if_pos hxφ)
  have chn : ∀ x, x ∉ J → x ∉ φ.source →
      ch x = (chartAt ℂ x).restrOpen (J ∪ K)ᶜ (isClosed_closure.union hKc).isOpen_compl :=
    fun x hx hxφ => (dif_neg hx).trans (if_neg hxφ)
  have hch : ∀ x, x ∈ (ch x).source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ch x) (ch x).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ch x).symm (ch x).target ∧
      ∀ p ∈ (ch x).source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ch x) p : ℂ →L[ℝ] ℂ).det := fun x => by
    by_cases hx : x ∈ J
    · rw [chJ x hx]
      obtain ⟨h1, h2, h3⟩ := hgs x hx
      exact ⟨⟨hgx x hx, fun hxK => disjoint_left.1 hJ hx (hKφ hxK)⟩, h1.mono inter_subset_left,
        h2.mono inter_subset_left, fun p hp => h3 p hp.1⟩
    · by_cases hxφ : x ∈ φ.source
      · rw [chφ x hx hxφ]
        obtain ⟨h1, h2, h3⟩ := hφs
        exact ⟨hxφ, h1.mono inter_subset_left, h2.mono inter_subset_left, fun p hp => h3 p hp.1⟩
      · rw [chn x hx hxφ]
        exact ⟨⟨mem_chart_source ℂ x, fun hm => hm.elim hx fun hxK => hxφ (hKφ hxK)⟩,
          contMDiffOn_chart.mono inter_subset_left, contMDiffOn_chart_symm.mono inter_subset_left,
          fun p hp => FloerAnalysis.det_mfderiv_chartAt_pos hp.1⟩
  have hchJ : ∀ x p, p ∈ (ch x).source → p ∈ J → ∃ hx : x ∈ J,
      ch x = (g x hx).restrOpen Kᶜ hKc.isOpen_compl := fun x p hp hpJ => by
    by_cases hx : x ∈ J
    · exact ⟨hx, chJ x hx⟩
    · by_cases hxφ : x ∈ φ.source
      · rw [chφ x hx hxφ] at hp
        exact absurd hp (disjoint_left.1 hJ hpJ)
      · rw [chn x hx hxφ] at hp
        exact absurd (Or.inl hpJ) hp.2
  have hchK : ∀ x p, p ∈ (ch x).source → p ∈ K → ch x = φ := fun x p hp hpK => by
    by_cases hx : x ∈ J
    · rw [chJ x hx] at hp
      exact absurd hpK hp.2
    · by_cases hxφ : x ∈ φ.source
      · exact chφ x hx hxφ
      · rw [chn x hx hxφ] at hp
        exact absurd (Or.inr hpK) hp.2
  -- the changes are holomorphic on the common part and at the crossing
  have hallJ : ∀ p ∈ j.target, ∀ x x', p ∈ (ch x).source → p ∈ (ch x').source →
      DifferentiableAt ℂ (ch x' ∘ (ch x).symm) (ch x p) := fun p hp x x' hpx hpx' => by
    obtain ⟨hx, ex⟩ := hchJ x p hpx (subset_closure hp)
    obtain ⟨hx', ex'⟩ := hchJ x' p hpx' (subset_closure hp)
    rw [ex] at hpx
    rw [ex'] at hpx'
    rw [ex, ex']
    obtain ⟨hs₁, he₁⟩ := hgj x hx p hpx.1 hp
    obtain ⟨hs₂, he₂⟩ := hgj x' hx' p hpx'.1 hp
    set ψ := chartAt ℂ (y x hx)
    set ψ' := chartAt ℂ (y x' hx')
    have hd : DifferentiableAt ℂ (ψ' ∘ ψ.symm) (ψ (j.symm p)) := by
      refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (by rw [ψ.left_inv hs₁]; exact hs₂))
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) (ψ.map_source hs₁)))
    show DifferentiableAt ℂ (g x' hx' ∘ (g x hx).symm) (g x hx p)
    rw [he₁]
    refine hd.congr_of_eventuallyEq ?_
    have hz : ψ (j.symm p) ∈ (g x hx).target := he₁ ▸ (g x hx).map_source hpx.1
    have hback : (g x hx).symm (ψ (j.symm p)) = p := he₁ ▸ (g x hx).left_inv hpx.1
    filter_upwards [(g x hx).open_target.mem_nhds hz,
      ((g x hx).continuousAt_symm hz).preimage_mem_nhds
        (((g x' hx').open_source.inter j.open_target).mem_nhds (hback.symm ▸ ⟨hpx'.1, hp⟩))]
      with w hw hw'
    obtain ⟨h1, h2⟩ := hgj x hx _ ((g x hx).map_target hw) hw'.2
    rw [(g x hx).right_inv hw] at h2
    show g x' hx' ((g x hx).symm w) = ψ' (ψ.symm w)
    exact (hgj x' hx' _ hw'.1 hw'.2).2.trans
      (congrArg ψ' ((ψ.left_inv h1).symm.trans (congrArg ψ.symm h2.symm)))
  have hallK : ∀ p ∈ K, ∀ x x', p ∈ (ch x).source → p ∈ (ch x').source →
      DifferentiableAt ℂ (ch x' ∘ (ch x).symm) (ch x p) := fun p hp x x' hpx hpx' => by
    rw [hchK x p hpx hp, hchK x' p hpx' hp]
    have hps : φ p ∈ φ.target := φ.map_source (hKφ hp)
    exact differentiableAt_id.congr_of_eventuallyEq
      (eventually_of_mem (φ.open_target.mem_nhds hps) fun w hw => φ.right_inv hw)
  obtain ⟨D₁, e, h', hdiffeo, heι, hcirc, hconf⟩ :=
    exists_recharted D' ch (fun x => (hch x).1) fun x => (hch x).2
  have hrange : range D₁.inclusion = range D'.inclusion := by
    rw [← e.surjective.range_comp D₁.inclusion]
    exact congrArg range (funext heι)
  have hidx : ∀ k : Fin (D.size + 1), Fin.cast (h'.trans h).symm k =
      Fin.cast h'.symm (Fin.cast h.symm k) := fun k => rfl
  have hlowM : ∀ k : Fin (D.size + 1), D₁.lowerInM (Fin.cast (h'.trans h).symm k) =
      D'.lowerInM (Fin.cast h.symm k) := fun k => funext fun u => by
    rw [hidx]
    show D₁.inclusion (D₁.lower _ u) = _
    rw [(hcirc _).1]
    exact heι _
  have huppM : ∀ k : Fin (D.size + 1), D₁.upperInM (Fin.cast (h'.trans h).symm k) =
      D'.upperInM (Fin.cast h.symm k) := fun k => funext fun u => by
    rw [hidx]
    show D₁.inclusion (D₁.upper _ u) = _
    rw [(hcirc _).2]
    exact heι _
  refine ⟨D₁, h'.trans h, hdiffeo, hrange, ⟨hd.1, by rw [hrange]; exact hd.2⟩,
    fun i => ⟨(hold i).1, (hold i).2.1, by rw [hlowM]; exact (hold i).2.2.1,
      by rw [huppM]; exact (hold i).2.2.2⟩, by rw [hlowM, huppM]; exact hnew,
    j.trans e.toOpenPartialHomeomorph, ?_, ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · show j.source ∩ _ = _
    rw [hjs]
    exact inter_eq_left.2 fun _ _ => mem_univ _
  · ext w
    show w ∈ univ ∩ e.symm ⁻¹' j.target ↔ D₁.inclusion w ∉ B
    rw [hjt, univ_inter]
    show D'.inclusion (e.symm w) ∉ B ↔ _
    rw [← heι, e.apply_symm_apply]
  · show D₁.inclusion (e (j x)) = _
    rw [heι, hjι x hx.1]
  · refine StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
      (OpenPartialHomeomorph.open_source _) fun x hx => ?_
    set p := j x
    have hp : p ∈ j.target := j.map_source hx.1
    have hpJ : p ∈ J := subset_closure hp
    obtain ⟨hx₀, ex⟩ := hchJ p p (hch p).1 hpJ
    obtain ⟨-, hm⟩ := hconf p p (hch p).1 fun i k hi hk => hallJ p hp i k hi hk
    rw [ex] at hm
    have hpg := hgx p hx₀
    obtain ⟨hs₁, he₁⟩ := hgj p hx₀ p hpg hp
    have hxp : j.symm p = x := j.left_inv hx.1
    rw [hxp] at hs₁ he₁
    have hψ := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (y p hx₀)) hs₁
    have hm' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ (g p hx₀).symm) (chartAt ℂ (y p hx₀) x) :=
      he₁ ▸ hm
    refine ((hm'.comp x hψ).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [j.open_source.mem_nhds hx.1,
      (j.continuousAt hx.1).preimage_mem_nhds ((g p hx₀).open_source.mem_nhds hpg)] with w hw hwg
    obtain ⟨-, h2⟩ := hgj p hx₀ (j w) hwg (j.map_source hw)
    rw [j.left_inv hw] at h2
    show e (j w) = e ((g p hx₀).symm (chartAt ℂ (y p hx₀) w))
    rw [← h2, (g p hx₀).left_inv hwg]
  · refine StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
      (OpenPartialHomeomorph.open_target _) fun w hw => ?_
    set p := e.symm w
    have hp : p ∈ j.target := hw.2
    have hpJ : p ∈ J := subset_closure hp
    obtain ⟨hx₀, ex⟩ := hchJ p p (hch p).1 hpJ
    obtain ⟨hm, -⟩ := hconf p p (hch p).1 fun i k hi hk => hallJ p hp i k hi hk
    rw [ex, e.apply_symm_apply] at hm
    have hpg := hgx p hx₀
    obtain ⟨hs₁, he₁⟩ := hgj p hx₀ p hpg hp
    set ψ := chartAt ℂ (y p hx₀)
    have hψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ.symm (g p hx₀ p) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) (he₁ ▸ ψ.map_source hs₁)
    have hcomp := MDifferentiableAt.comp w (g := ψ.symm) (f := g p hx₀ ∘ e.symm) hψ hm
    refine (hcomp.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds
      (((g p hx₀).open_source.inter j.open_target).mem_nhds ⟨hpg, hp⟩)] with v hv
    obtain ⟨h1, h2⟩ := hgj p hx₀ _ hv.1 hv.2
    show j.symm (e.symm v) = ψ.symm (g p hx₀ (e.symm v))
    rw [h2, ψ.left_inv h1]
  -- the coordinate at the crossing
  have hKi : IsOpen (interior K) := isOpen_interior
  set φ₁ := e.symm.toOpenPartialHomeomorph.trans (φ.restrOpen (interior K) hKi)
  have hφ₁ : ∀ p ∈ φ.source ∩ interior K,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ ∘ e.symm) (e p) ∧
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ φ.symm) (φ p) := fun p hp => by
    have h := hconf p p (hch p).1 fun i k hi hk => hallK p (interior_subset hp.2) i k hi hk
    rwa [hchK p p (hch p).1 (interior_subset hp.2)] at h
  refine ⟨e c, φ₁,
    { mem_source := ?_
      apply_self := ?_
      source_subset := subset_univ _
      contMDiffOn := StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
        φ₁.open_source fun w hw => ?_
      contMDiffOn_symm := StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
        φ₁.open_target fun z hz => ?_
      mem_left_iff := fun w hw => ?_
      mem_right_iff := fun w hw => ?_ }⟩
  · exact ⟨mem_univ _, show e.symm (e c) ∈ φ.source ∩ interior K by
      rw [e.symm_apply_apply]; exact ⟨⟨hcφ, hcB⟩, hcK⟩⟩
  · show φ₀ (e.symm (e c)) = 0
    rw [e.symm_apply_apply, hφ0]
  · have hw' : e.symm w ∈ φ.source ∩ interior K := hw.2
    have h := (hφ₁ _ hw').1
    rw [e.apply_symm_apply] at h
    exact h.mdifferentiableWithinAt
  · have h := (hφ₁ _ ((φ.restrOpen (interior K) hKi).map_target hz.1)).2
    rw [show φ ((φ.restrOpen (interior K) hKi).symm z) = z from
      (φ.restrOpen (interior K) hKi).right_inv hz.1] at h
    exact h.mdifferentiableWithinAt
  · refine Iff.trans ?_ (hax _ hw.2.1.1).1
    rw [show D₁.lower (Fin.cast (h'.trans h).symm (a (Fin.last _))) = e ∘ D'.lower la from
      (hcirc la).1, range_comp]
    exact ⟨fun ⟨p, hp, hpe⟩ => show e.symm w ∈ _ by rw [← hpe, e.symm_apply_apply]; exact hp,
      fun hp => ⟨_, hp, e.apply_symm_apply w⟩⟩
  · refine Iff.trans ?_ (hax _ hw.2.1.1).2
    rw [show D₁.upper (Fin.cast (h'.trans h).symm (b (Fin.last _))) = e ∘ D'.upper lb from
      (hcirc lb).2, range_comp]
    exact ⟨fun ⟨p, hp, hpe⟩ => show e.symm w ∈ _ by rw [← hpe, e.symm_apply_apply]; exact hp,
      fun hp => ⟨_, hp, e.apply_symm_apply w⟩⟩

end FarFloer.Sutured

end
