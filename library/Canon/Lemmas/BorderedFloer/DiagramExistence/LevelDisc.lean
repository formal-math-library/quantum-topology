/-
A regular level as a Riemann surface with a prescribed complex coordinate on a disc.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Surface.CapOff.Transported
import Canon.Lemmas.Sutured.DiagramOfField.LevelSurface

/-!
# Regular levels with a holomorphic disc

A regular level of a function on an oriented three-manifold is a Riemann surface in which a given
positively parametrised disc of the level is a holomorphic disc: the complex structure is glued
from the parameter near a smaller closed disc and charts of the level away from it.

## Main results

* `Sutured.exists_levelSurface_disc`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M} {f : M → ℝ}

/-- A positive frame from a linear map of the plane stays positive under the linear maps of the
plane with positive determinant, and under no others. -/
theorem isPositiveFrame_map_iff {p : M} {u : TangentSpace (𝓡∂ 3) p}
    {T : ℂ →L[ℝ] TangentSpace (𝓡∂ 3) p} (h : IsPositiveFrame o p ![u, T 1, T Complex.I])
    (D : ℂ →L[ℝ] ℂ) :
    IsPositiveFrame o p ![u, T (D 1), T (D Complex.I)] ↔ 0 < D.det := by
  have hT : ∀ v : ℂ, T v = v.re • T 1 + v.im • T Complex.I := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.re_add_im]
  rw [hT (D 1), hT (D Complex.I), isPositiveFrame_combine_iff h, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, mul_comm]

/-- The plane part of a positive frame is injective. -/
theorem injective_of_isPositiveFrame {p : M} {u : TangentSpace (𝓡∂ 3) p}
    {T : ℂ →L[ℝ] TangentSpace (𝓡∂ 3) p} (h : IsPositiveFrame o p ![u, T 1, T Complex.I]) :
    Injective T := by
  refine (injective_iff_map_eq_zero T).2 fun v hv => by_contra fun hne => ?_
  have hT : v.re • T 1 + v.im • T Complex.I = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← hv]
    congr 1
    simp [Complex.re_add_im]
  have h1 := (isPositiveFrame_combine_iff h (a := v.re) (b := v.im) (c := -v.im) (d := v.re)).2
    (by linarith [Complex.normSq_pos.2 hne, Complex.normSq_apply v])
  rw [isPositiveFrame_iff_det, hT] at h1
  have h0 : frameDet ![u, (0 : TangentSpace (𝓡∂ 3) p), (-v.im) • T 1 + v.re • T Complex.I] = 0 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.map_coord_zero (i := 1) rfl
  rw [h0, mul_zero] at h1
  exact lt_irrefl _ h1

variable [T2Space M] [CompactSpace M]

/-- **A regular level with a holomorphic disc.**  If the function increases along the field at
its interior points of a level and `Ψ` parametrises part of these positively by the unit disc,
they form a Riemann surface smoothly included with the field as positive normal, in which `Ψ` is
holomorphic on each smaller disc. -/
theorem exists_levelSurface_disc (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {c : ℝ} (hwc : ∀ q ∈ (𝓡∂ 3).interior M, f q = c →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)))
    {Ψ : ℂ → M} (hΨs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ Ψ (ball 0 1))
    (hΨL : ∀ u ∈ ball (0 : ℂ) 1, Ψ u ∈ (𝓡∂ 3).interior M ∧ f (Ψ u) = c)
    (hΨi : InjOn Ψ (ball 0 1))
    (hΨp : ∀ u ∈ ball (0 : ℂ) 1, IsPositiveFrame o (Ψ u) ![w (Ψ u),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u Complex.I])
    {r : ℝ} (hr : r < 1) :
    ∃ _ : ChartedSpace ℂ {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = c},
      RiemannSurface {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = c} ∧
      let ι : {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = c} → M := Subtype.val
      ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι ∧
        (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z)) ∧
        (∀ z, IsPositiveFrame o (ι z) ![w (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I]) ∧
        (∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
          ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x) ∧
        ∃ e : OpenPartialHomeomorph {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = c} ℂ,
          e.target = ball 0 r ∧ (∀ u ∈ e.target, ι (e.symm u) = Ψ u) ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  classical
  set S := {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = c}
  set ι : S → M := Subtype.val
  obtain ⟨cs₀, hR₀, hι₀, hιi₀, hιp₀, hπ₀⟩ := exists_levelSurface (o := o) hf hw hwc
  have hmid : ∃ (ch : S → OpenPartialHomeomorph S ℂ) (e : OpenPartialHomeomorph S ℂ),
      (∀ x, x ∈ (ch x).source) ∧
      (∀ x y, ContDiffOn ℝ ∞ (ch y ∘ (ch x).symm) ((ch x).symm.trans (ch y)).source) ∧
      (∀ x y, ∀ u ∈ ((ch x).symm.trans (ch y)).source,
        0 < (fderiv ℝ (ch y ∘ (ch x).symm) u).det) ∧
      (∀ x, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (ι ∘ (ch x).symm) (ch x).target ∧
        (∀ u ∈ (ch x).target, IsPositiveFrame o (ι ((ch x).symm u)) ![w (ι ((ch x).symm u)),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ (ch x).symm) u (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ (ch x).symm) u Complex.I]) ∧
        ∀ y ∈ (ch x).source, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι y) ∧
          ∀ᶠ z in 𝓝 y, π (ι z) = ch x z) ∧
      e.target = ball 0 r ∧ (∀ u ∈ e.target, ι (e.symm u) = Ψ u) ∧
      ∀ y ∈ e.source, (∃ x, y ∈ (ch x).source) ∧
        ∀ x, y ∈ (ch x).source → e =ᶠ[𝓝 y] ch x := by
    let _ := cs₀
    have := hR₀
    have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
    -- the parameter as a map into the level
    set ψ : ℂ → S := fun u =>
      if hu : u ∈ ball (0 : ℂ) 1 then ⟨Ψ u, hΨL u hu⟩ else ⟨Ψ 0, hΨL 0 (by simp)⟩
    have hψ : ∀ u ∈ ball (0 : ℂ) 1, ι (ψ u) = Ψ u := fun u hu => by simp only [ψ, ι]; rw [dif_pos hu]
    have hψc : ∀ u ∈ ball (0 : ℂ) 1, ι ∘ ψ =ᶠ[𝓝 u] Ψ := fun u hu =>
      eventually_of_mem (isOpen_ball.mem_nhds hu) hψ
    have hψs : ∀ u ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ u := fun u hu => by
      have hΨu := hΨs.contMDiffAt (isOpen_ball.mem_nhds hu)
      have hcont : ContinuousAt ψ u := by
        refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
        exact hΨu.continuousAt.congr (hψc u hu).symm
      obtain ⟨π, hπs, hπe⟩ := hπ₀ (ψ u)
      refine contMDiffAt_iff_target.2 ⟨hcont, ?_⟩
      change ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι (ψ u)) at hπs
      rw [hψ u hu] at hπs
      refine (hπs.comp u hΨu).congr_of_eventuallyEq ?_
      filter_upwards [hcont.eventually hπe, hψc u hu] with v hv hv'
      simp only [comp_apply, extChartAt, modelWithCornersSelf_coe,
        OpenPartialHomeomorph.extend_coe, id] at hv' ⊢
      rw [← hv', hv]
    have hdψ : ∀ u ∈ ball (0 : ℂ) 1, ∀ v : ℂ,
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u v : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι (ψ u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ u v) := fun u hu v => by
      rw [← (hψc u hu).mfderiv_eq, mfderiv_comp u ((hι₀ _).mdifferentiableAt (by simp))
        ((hψs u hu).mdifferentiableAt (by simp))]
      rfl
    have hψdet : ∀ u ∈ ball (0 : ℂ) 1,
        0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ u : ℂ →L[ℝ] ℂ).det := fun u hu => by
      have h1 := hΨp u hu
      have key : ∀ q, ι (ψ u) = q →
          IsPositiveFrame o q ![w q, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u (1 : ℂ),
            mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u Complex.I] →
          IsPositiveFrame o (ι (ψ u)) ![w (ι (ψ u)),
            (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u (1 : ℂ) : EuclideanSpace ℝ (Fin 3)),
            mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Ψ u Complex.I] := by
        rintro q rfl h
        exact h
      have h2 := key _ (hψ u hu) h1
      rw [hdψ u hu, hdψ u hu] at h2
      exact (isPositiveFrame_map_iff (hιp₀ (ψ u)) _).1 h2
    have hψi : InjOn ψ (ball 0 1) := fun a ha b hb hab => hΨi ha hb (by
      rw [← hψ a ha, ← hψ b hb, hab])
    obtain ⟨e₀, he₀s, -, he₀, he₀m, he₀m'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
      (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (n := (∞ : WithTop ℕ∞)) isOpen_ball hψi fun u hu =>
      Port.isLocalDiffeomorphAt_of_injOn isOpen_ball
        (fun v hv => (hψs v hv).contMDiffWithinAt) hψi (fun v hv => by
          exact (LinearMap.equivOfDetNeZero
            (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ v).toLinearMap (hψdet v hv).ne').bijective) hu
    -- the smaller closed disc in the level
    set K : Set S := ψ '' closedBall 0 r
    have hrb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
    have hK : IsClosed K := ((isCompact_closedBall 0 r).image_of_continuousOn
      fun u hu => (hψs u (hrb hu)).continuousAt.continuousWithinAt).isClosed
    let ch : S → OpenPartialHomeomorph S ℂ := fun x =>
      if x ∈ K then e₀.symm else (chartAt ℂ x).restrOpen _ hK.isOpen_compl
    have hgood : ∀ x, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ch x) (ch x).source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ch x).symm (ch x).target ∧
        ∀ p ∈ (ch x).source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ch x) p : ℂ →L[ℝ] ℂ).det := by
      intro x
      by_cases hx : x ∈ K
      · rw [show ch x = e₀.symm from if_pos hx]
        refine ⟨he₀m', he₀m, fun p hp => ?_⟩
        have hu : e₀.symm p ∈ ball (0 : ℂ) 1 := he₀s ▸ e₀.map_target hp
        have h := FloerAnalysis.det_mfderiv_pos_of_leftInverse (g := e₀.symm) (f := e₀)
          (x := e₀.symm p)
          ((e₀.right_inv hp).symm ▸ (he₀m'.contMDiffAt (e₀.open_target.mem_nhds hp)).mdifferentiableAt
            (by simp))
          ((he₀m.contMDiffAt (e₀.open_source.mem_nhds (e₀.map_target hp))).mdifferentiableAt
            (by simp))
          (eventually_of_mem (e₀.open_source.mem_nhds (e₀.map_target hp)) fun q hq => e₀.left_inv hq)
          (he₀ ▸ hψdet _ hu)
        rwa [e₀.right_inv hp] at h
      · rw [show ch x = _ from if_neg hx]
        exact ⟨contMDiffOn_chart.mono inter_subset_left,
          contMDiffOn_chart_symm.mono inter_subset_left,
          fun p hp => FloerAnalysis.det_mfderiv_chartAt_pos hp.1⟩
    have hmem : ∀ x, x ∈ (ch x).source := fun x => by
      by_cases hx : x ∈ K
      · rw [show ch x = e₀.symm from if_pos hx]
        obtain ⟨u, hu, rfl⟩ := hx
        show ψ u ∈ e₀.target
        exact he₀ ▸ e₀.map_source (he₀s.symm ▸ hrb hu)
      · rw [show ch x = _ from if_neg hx]
        exact ⟨mem_chart_source ℂ x, hx⟩
    refine ⟨ch, (e₀.restrOpen (ball 0 r) isOpen_ball).symm, hmem, fun x y =>
      contMDiffOn_iff_contDiffOn.1 (((hgood y).1.comp ((hgood x).2.1.mono fun u hu => hu.1)
        fun u hu => hu.2)), fun x y u hu => Surface.CapOff.det_fderiv_change_pos (hgood x).1
        (hgood x).2.1 (hgood y).1 (hgood x).2.2 (hgood y).2.2 hu, fun x => ⟨?_, ?_, ?_⟩, ?_,
      fun u hu => ?_, fun y hy => ?_⟩
    · exact hι₀.comp_contMDiffOn (hgood x).2.1
    · intro u hu
      set p := (ch x).symm u
      have hp : p ∈ (ch x).source := (ch x).map_target hu
      have hd := (hgood x).1.contMDiffAt ((ch x).open_source.mem_nhds hp)
      have hd' := (hgood x).2.1.contMDiffAt ((ch x).open_target.mem_nhds hu)
      have hpos : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ch x).symm u : ℂ →L[ℝ] ℂ).det := by
        have h := FloerAnalysis.det_mfderiv_pos_of_leftInverse (g := (ch x).symm) (f := ch x)
          (x := p) (((ch x).right_inv hu).symm ▸ hd'.mdifferentiableAt (by simp))
          (hd.mdifferentiableAt (by simp))
          (eventually_of_mem ((ch x).open_source.mem_nhds hp) fun q hq => (ch x).left_inv hq)
          ((hgood x).2.2 p hp)
        rwa [(ch x).right_inv hu] at h
      rw [mfderiv_comp u ((hι₀ _).mdifferentiableAt (by simp)) (hd'.mdifferentiableAt (by simp))]
      exact (isPositiveFrame_map_iff (hιp₀ p) _).2 hpos
    · intro y hy
      obtain ⟨π, hπs, hπe⟩ := hπ₀ y
      have hy' := mem_chart_source ℂ y
      refine ⟨(ch x ∘ (chartAt ℂ y).symm) ∘ π, ?_, ?_⟩
      · refine ContMDiffAt.comp (ι y) ?_ hπs
        rw [show π (ι y) = chartAt ℂ y y from hπe.self_of_nhds]
        refine ContMDiffAt.comp (chartAt ℂ y y) ?_ (contMDiffOn_chart_symm.contMDiffAt
          ((chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source hy')))
        rw [(chartAt ℂ y).left_inv hy']
        exact (hgood x).1.contMDiffAt ((ch x).open_source.mem_nhds hy)
      · filter_upwards [hπe, (chartAt ℂ y).open_source.mem_nhds hy'] with z hz hz'
        show ch x ((chartAt ℂ y).symm (π (ι z))) = ch x z
        rw [hz, (chartAt ℂ y).left_inv hz']
    · show e₀.source ∩ ball 0 r = ball 0 r
      rw [he₀s, inter_eq_right.2 (ball_subset_ball hr.le)]
    · show ι (e₀ u) = Ψ u
      rw [he₀]
      exact hψ u (ball_subset_ball hr.le hu.2)
    · obtain ⟨hy, hyr⟩ : y ∈ e₀.target ∧ e₀.symm y ∈ ball (0 : ℂ) r :=
        ⟨hy.1, by simpa using hy.2⟩
      have hyK : y ∈ K := ⟨e₀.symm y, ball_subset_closedBall hyr, by
        rw [← he₀]
        exact e₀.right_inv hy⟩
      refine ⟨⟨y, hmem y⟩, fun x hx => ?_⟩
      by_cases hxK : x ∈ K
      · rw [show ch x = e₀.symm from if_pos hxK]
        exact .rfl
      · rw [show ch x = _ from if_neg hxK] at hx
        exact absurd hyK hx.2
  obtain ⟨ch, e, hmem, hsmooth, hdet, hch, het, heΨ, hech⟩ := hmid
  have : LocallyCompactSpace S := by
    let _ : ChartedSpace ℂ S :=
      { atlas := range ch, chartAt := ch, mem_chart_source := hmem,
        chart_mem_atlas := mem_range_self }
    exact ChartedSpace.locallyCompactSpace ℂ S
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology S :=
    Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  obtain ⟨cs, hR, hcompat⟩ :=
    Manifold.exists_riemannSurface_of_positiveCharts_conformal ch hmem hsmooth hdet
  let _ := cs
  have := hR
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hsrc : ∀ x p, p ∈ (ch x).source → ∀ y, p ∈ (chartAt ℂ y).source →
      ch x p ∈ ((ch x).symm.trans (chartAt ℂ y)).source ∧
      chartAt ℂ y p ∈ ((chartAt ℂ y).symm.trans (ch x)).source := fun x p hp y hy =>
    ⟨⟨(ch x).map_source hp, by simpa [(ch x).left_inv hp] using hy⟩,
      ⟨(chartAt ℂ y).map_source hy, by simpa [(chartAt ℂ y).left_inv hy] using hp⟩⟩
  -- the inclusion through the given charts
  have hι : ∀ z, ι =ᶠ[𝓝 z]
      ((ι ∘ (ch z).symm) ∘ (ch z ∘ (chartAt ℂ z).symm)) ∘ chartAt ℂ z := fun z => by
    filter_upwards [(chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z),
      (ch z).open_source.mem_nhds (hmem z)] with x hx hx'
    simp only [comp_apply, (chartAt ℂ z).left_inv hx, (ch z).left_inv hx']
  have hτz : ∀ z, (ch z ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) = ch z z := fun z => by
    simp [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
  have hτ : ∀ z, ContDiffAt ℝ ∞ (ch z ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := fun z =>
    (hcompat z z).2.1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
      (hsrc z z (hmem z) z (mem_chart_source ℂ z)).2)
  have hgs : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞
      ((ι ∘ (ch z).symm) ∘ (ch z ∘ (chartAt ℂ z).symm)) (chartAt ℂ z z) := fun z => by
    refine ContMDiffAt.comp (chartAt ℂ z z) ?_ (hτ z).contMDiffAt
    rw [hτz z]
    exact (hch z).1.contMDiffAt ((ch z).open_target.mem_nhds ((ch z).map_source (hmem z)))
  have hιs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι := fun z =>
    ((hgs z).comp z (contMDiffOn_chart.contMDiffAt
      ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)))).congr_of_eventuallyEq (hι z)
  have hframe : ∀ z, IsPositiveFrame o (ι z) ![w (ι z),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I] := fun z => by
    set D := fderiv ℝ (ch z ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)
    have hid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z) z = ContinuousLinearMap.id ℝ ℂ := by
      rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (mem_chart_source ℂ z)]
      ext v
      exact tangentCoordChange_self (mem_extChartAt_source z)
    have hdι : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z v : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ (ch z).symm) (ch z z) (D v) := fun v => by
      rw [(hι z).mfderiv_eq, mfderiv_comp z ((hgs z).mdifferentiableAt (by simp))
        ((contMDiffOn_chart (n := ∞)).contMDiffAt
          ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)) |>.mdifferentiableAt
            (by simp)), hid, mfderiv_comp (chartAt ℂ z z) ?_
        (((hτ z).differentiableAt (by simp)).mdifferentiableAt), hτz z, mfderiv_eq_fderiv]
      · rfl
      · rw [hτz z]
        exact ((hch z).1.contMDiffAt ((ch z).open_target.mem_nhds
          ((ch z).map_source (hmem z)))).mdifferentiableAt (by simp)
    have hDpos : 0 < D.det := by
      obtain ⟨h1, -, h3, -⟩ := hcompat z z
      have hz := (hsrc z z (hmem z) z (mem_chart_source ℂ z)).1
      have e1 : HasFDerivAt (ch z ∘ (chartAt ℂ z).symm) D
          ((chartAt ℂ z ∘ (ch z).symm) (ch z z)) := by
        rw [show (chartAt ℂ z ∘ (ch z).symm) (ch z z) = chartAt ℂ z z by
          simp [(ch z).left_inv (hmem z)]]
        exact ((hτ z).differentiableAt (by simp)).hasFDerivAt
      have e2 := e1.comp (ch z z) ((h1.contDiffAt
        ((OpenPartialHomeomorph.open_source _).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have e3 : (ch z ∘ (chartAt ℂ z).symm) ∘ (chartAt ℂ z ∘ (ch z).symm) =ᶠ[𝓝 (ch z z)] id := by
        filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds hz] with x hx
        show ch z ((chartAt ℂ z).symm (chartAt ℂ z ((ch z).symm x))) = x
        rw [(chartAt ℂ z).left_inv (x := (ch z).symm x) hx.2]
        exact (ch z).right_inv hx.1
      have e4 := e2.unique ((hasFDerivAt_id _).congr_of_eventuallyEq e3)
      have e5 : D.det * (fderiv ℝ (chartAt ℂ z ∘ (ch z).symm) (ch z z)).det = 1 := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
        exact (congrArg ContinuousLinearMap.det e4).trans LinearMap.det_id
      exact (pos_iff_pos_of_mul_pos (e5 ▸ one_pos)).2 (h3 _ hz)
    have hb := (hch z).2.1 (ch z z) ((ch z).map_source (hmem z))
    have key : ∀ q, (ch z).symm (ch z z) = q →
        IsPositiveFrame o (ι q) ![w (ι q),
          (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ (ch z).symm) (ch z z) (1 : ℂ) : EuclideanSpace ℝ (Fin 3)),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ (ch z).symm) (ch z z) Complex.I] := by
      rintro q rfl
      exact hb
    have hb' := key z ((ch z).left_inv (hmem z))
    rw [hdι, hdι]
    exact (isPositiveFrame_map_iff hb' D).2 hDpos
  refine ⟨cs, hR, hιs, fun z => injective_of_isPositiveFrame (hframe z), hframe, fun z => ?_,
    e, het, heΨ, fun y hy => ?_, fun u hu => ?_⟩
  · obtain ⟨π, hπs, hπe⟩ := (hch z).2.2 z (hmem z)
    refine ⟨(chartAt ℂ z ∘ (ch z).symm) ∘ π, ?_, ?_⟩
    · refine ContMDiffAt.comp (ι z) ?_ hπs
      rw [show π (ι z) = ch z z from hπe.self_of_nhds]
      exact ((hcompat z z).1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
        (hsrc z z (hmem z) z (mem_chart_source ℂ z)).1)).contMDiffAt
    · filter_upwards [hπe, (ch z).open_source.mem_nhds (hmem z)] with x hx hx'
      show chartAt ℂ z ((ch z).symm (π (ι x))) = chartAt ℂ z x
      rw [hx, (ch z).left_inv hx']
  -- the parameter and the new charts change holomorphically
  · obtain ⟨⟨x, hx⟩, heq⟩ := hech y hy
    have hy' := mem_chart_source ℂ y
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    rw [mdifferentiableAt_iff]
    refine ⟨e.continuousAt hy, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, comp_apply, id_eq, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, range_id, differentiableWithinAt_univ]
    refine (((hcompat x y).2.2.2 y ⟨hx, hy'⟩ fun i j hi hj => ?_).2).congr_of_eventuallyEq ?_
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      have hi' := heq i hi
      have hj' := heq j hj
      have h1 : ContinuousAt (ch i).symm (ch i y) :=
        (ch i).continuousAt_symm ((ch i).map_source hi)
      have h2 : Tendsto (ch i).symm (𝓝 (ch i y)) (𝓝 y) := by
        simpa [(ch i).left_inv hi] using h1.tendsto
      filter_upwards [h2.eventually (hj'.symm.trans hi'),
        (ch i).open_target.mem_nhds ((ch i).map_source hi)] with v hv hv'
      show ch j ((ch i).symm v) = v
      rw [hv, (ch i).right_inv hv']
    · have h1 : Tendsto (chartAt ℂ y).symm (𝓝 (chartAt ℂ y y)) (𝓝 y) := by
        simpa [(chartAt ℂ y).left_inv hy'] using
          ((chartAt ℂ y).continuousAt_symm ((chartAt ℂ y).map_source hy')).tendsto
      exact (h1.eventually (heq x hx)).mono fun v hv => hv
  · have hy : e.symm u ∈ e.source := e.map_target hu
    obtain ⟨⟨x, hx⟩, heq⟩ := hech _ hy
    have hy' := mem_chart_source ℂ (e.symm u)
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    rw [mdifferentiableAt_iff]
    refine ⟨e.continuousAt_symm hu, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, comp_apply, id_eq, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, range_id,
      differentiableWithinAt_univ]
    have hxu : ch x (e.symm u) = u := by
      rw [← (heq x hx).self_of_nhds, e.right_inv hu]
    have hd := ((hcompat x (e.symm u)).2.2.2 (e.symm u) ⟨hx, hy'⟩ fun i j hi hj => ?_).1
    · rw [hxu] at hd
      refine hd.congr_of_eventuallyEq ?_
      have h2 : Tendsto e.symm (𝓝 u) (𝓝 (e.symm u)) := (e.continuousAt_symm hu).tendsto
      filter_upwards [h2.eventually (heq x hx), e.open_target.mem_nhds hu,
        h2.eventually ((ch x).open_source.mem_nhds hx)] with v hv hv' hv''
      show chartAt ℂ (e.symm u) (e.symm v) = chartAt ℂ (e.symm u) ((ch x).symm v)
      rw [e.right_inv hv'] at hv
      conv_rhs => rw [hv, (ch x).left_inv hv'']
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      have h2 : Tendsto (ch i).symm (𝓝 (ch i (e.symm u))) (𝓝 (e.symm u)) := by
        simpa [(ch i).left_inv hi] using
          ((ch i).continuousAt_symm ((ch i).map_source hi)).tendsto
      filter_upwards [h2.eventually ((heq j hj).symm.trans (heq i hi)),
        (ch i).open_target.mem_nhds ((ch i).map_source hi)] with v hv hv'
      show ch j ((ch i).symm v) = v
      rw [hv, (ch i).right_inv hv']

end Sutured
