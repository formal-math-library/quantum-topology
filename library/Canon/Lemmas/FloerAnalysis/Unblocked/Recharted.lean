/-
A Riemann surface with another complex structure.
-/
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Surface.CapOff.Transported

/-!
# Other complex structures on a Riemann surface

Charts of a Riemann surface that are smooth and positive define, where they are holomorphically
related, another complex structure, and the identity is a diffeomorphism that preserves orientation.
So the complex structure can be changed to make a given diffeomorphism of an open piece with an open
piece of another surface holomorphic near a given closed part.

## Main results

* `FloerAnalysis.exists_recharted`: the surface with the new structure.
* `FloerAnalysis.exists_diffeomorph_mdifferentiableAt`: one for which a map is holomorphic.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FloerAnalysis

universe u v

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SigmaCompactSpace S]

/-- **Another complex structure.**  Smooth positive charts of a Riemann surface give another one,
diffeomorphic to it with orientation, in which a chart is holomorphic at the points where all
changes of the charts are. -/
theorem exists_recharted (c : S → OpenPartialHomeomorph S ℂ) (hmem : ∀ x, x ∈ (c x).source)
    (hc : ∀ x, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c x) (c x).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c x).symm (c x).target ∧
      ∀ p ∈ (c x).source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c x) p : ℂ →L[ℝ] ℂ).det) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
      (f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T),
      (∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ).det) ∧
      ∀ x, ∀ p ∈ (c x).source,
        (∀ i j, p ∈ (c i).source → p ∈ (c j).source →
          DifferentiableAt ℂ (c j ∘ (c i).symm) (c i p)) →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c x ∘ f.symm) (f p) ∧
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ (c x).symm) (c x p) := by
  let Φ : OpenPartialHomeomorph (ULift.{0} S) S := Homeomorph.ulift.toOpenPartialHomeomorph
  have : SigmaCompactSpace (ULift.{0} S) := Homeomorph.ulift.isClosedEmbedding.sigmaCompactSpace
  let c' : ULift.{0} S → OpenPartialHomeomorph (ULift.{0} S) ℂ := fun x => Φ.trans (c x.down)
  have hcs : ∀ x y : ULift.{0} S, ((c' x).symm.trans (c' y)).source
      ⊆ ((c x.down).symm.trans (c y.down)).source := fun x y z hz => ⟨hz.1.1, hz.2.2⟩
  have hmem' : ∀ x, x ∈ (c' x).source := fun x => ⟨mem_univ _, hmem _⟩
  obtain ⟨cs, hRS, hcomp⟩ := Manifold.exists_riemannSurface_of_positiveCharts_conformal c' hmem'
    (fun x y => (contMDiffOn_iff_contDiffOn.1 ((hc y.down).1.comp
      ((hc x.down).2.1.mono fun z hz => (hcs x y hz).1) fun z hz => (hcs x y hz).2)).congr
        fun z _ => rfl)
    (fun x y z hz => Surface.CapOff.det_fderiv_change_pos (hc x.down).1 (hc x.down).2.1
      (hc y.down).1 (hc x.down).2.2 (hc y.down).2.2 (hcs x y hz))
  let := cs
  have := hRS
  -- the given charts through those of the new structure
  have hin : ∀ {p q : ULift.{0} S}, q = p → q ∈ (chartAt ℂ p).source := fun h => by
    rw [h]
    exact mem_chart_source ℂ _
  have hev : ∀ x, ∀ p ∈ (c' x).source,
      (c' x : ULift.{0} S → ℂ) =ᶠ[𝓝 p] (c' x ∘ (chartAt ℂ p).symm) ∘ chartAt ℂ p := fun x p hp => by
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with q hq
    exact congrArg (c' x) ((chartAt ℂ p).left_inv hq).symm
  have hevs : ∀ x, ∀ p ∈ (c' x).source, ((c' x).symm : ℂ → ULift.{0} S) =ᶠ[𝓝 (c' x p)]
      (chartAt ℂ p).symm ∘ chartAt ℂ p ∘ (c' x).symm := fun x p hp => by
    filter_upwards [((c' x).continuousAt_symm ((c' x).map_source hp)).preimage_mem_nhds
      ((chartAt ℂ p).open_source.mem_nhds (hin ((c' x).left_inv hp)))] with w hw
    exact ((chartAt ℂ p).left_inv hw).symm
  have hsrc : ∀ x, ∀ p ∈ (c' x).source, c' x p ∈ ((c' x).symm.trans (chartAt ℂ p)).source :=
    fun x p hp => ⟨(c' x).map_source hp, hin ((c' x).left_inv hp)⟩
  have hsrc' : ∀ x, ∀ p ∈ (c' x).source,
      chartAt ℂ p p ∈ ((chartAt ℂ p).symm.trans (c' x)).source := fun x p hp => by
    refine ⟨(chartAt ℂ p).map_source (mem_chart_source ℂ p), ?_⟩
    show (chartAt ℂ p).symm (chartAt ℂ p p) ∈ (c' x).source
    rwa [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  have hsm : ∀ x, ∀ p ∈ (c' x).source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c' x) p := fun x p hp =>
    ((((hcomp x p).2.1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
      (hsrc' x p hp))).contMDiffAt).comp p (contMDiffOn_chart.contMDiffAt
        ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)))).congr_of_eventuallyEq
          (hev x p hp)
  have hsms : ∀ x, ∀ p ∈ (c' x).source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c' x).symm (c' x p) :=
    fun x p hp => by
    refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp (c' x p) ?_ ((hcomp x p).1.contDiffAt
      ((OpenPartialHomeomorph.open_source _).mem_nhds (hsrc x p hp))).contMDiffAt) (hevs x p hp)
    refine contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ p).open_target.mem_nhds ?_)
    exact (chartAt ℂ p).map_source (hin ((c' x).left_inv hp))
  -- the identity
  have hup : ∀ p : S, (ULift.up.{0} : S → ULift.{0} S) =ᶠ[𝓝 p] (c' ⟨p⟩).symm ∘ c p := fun p => by
    filter_upwards [(c p).open_source.mem_nhds (hmem p)] with w hw
    exact congrArg ULift.up.{0} ((c p).left_inv hw).symm
  have hUp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ULift.up.{0} : S → ULift.{0} S) := fun p =>
    (ContMDiffAt.comp p (hsms ⟨p⟩ ⟨p⟩ (hmem' _)) ((hc p).1.contMDiffAt
      ((c p).open_source.mem_nhds (hmem p)))).congr_of_eventuallyEq (hup p)
  have hDown : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ULift.down : ULift.{0} S → S) := fun p => by
    refine (ContMDiffAt.comp p ((hc p.down).2.1.contMDiffAt ((c p.down).open_target.mem_nhds
      ((c p.down).map_source (hmem _)))) (hsm p p (hmem' p))).congr_of_eventuallyEq ?_
    filter_upwards [(c' p).open_source.mem_nhds (hmem' p)] with w hw
    exact ((c p.down).left_inv hw.2).symm
  let f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ULift.{0} S := ⟨Equiv.ulift.symm, hUp, hDown⟩
  refine ⟨ULift.{0} S, inferInstance, cs, hRS, f, fun p => ?_, fun x p hp hall => ?_⟩
  · have h1 := BP.det_mfderiv_comp_pos (f := c p) (x := p)
      (((hc p).1.contMDiffAt ((c p).open_source.mem_nhds (hmem p))).mdifferentiableAt (by simp))
      (((hcomp ⟨p⟩ ⟨p⟩).1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
        (hsrc ⟨p⟩ ⟨p⟩ (hmem' _)))).contMDiffAt.mdifferentiableAt (by simp))
      ((hc p).2.2 p (hmem p)) (lt_of_lt_of_eq ((hcomp ⟨p⟩ ⟨p⟩).2.2.1 _ (hsrc ⟨p⟩ ⟨p⟩ (hmem' _)))
        (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).symm)
    have h2 := det_mfderiv_comp (g := chartAt ℂ (ULift.up.{0} p)) (f := ULift.up.{0}) (x := p)
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _))
      (hUp.mdifferentiableAt (by simp))
    have h3 := congrArg ContinuousLinearMap.det
      (((hup p).fun_comp (chartAt ℂ (ULift.up.{0} p))).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)))
    exact pos_of_mul_pos_right (lt_of_lt_of_eq h1 (h3.symm.trans h2))
      (det_mfderiv_chartAt_pos (mem_chart_source ℂ _)).le
  · have hpx : ULift.up.{0} p ∈ (c' ⟨x⟩).source := ⟨mem_univ _, hp⟩
    obtain ⟨hd, hd'⟩ := (hcomp ⟨x⟩ (ULift.up.{0} p)).2.2.2 _ ⟨hpx, mem_chart_source ℂ _⟩
      fun i j hi hj => hall i.down j.down hi.2 hj.2
    refine ⟨(hd'.mdifferentiableAt.comp (ULift.up.{0} p) (mdifferentiableAt_atlas
      (chart_mem_atlas ℂ _) (mem_chart_source ℂ _))).congr_of_eventuallyEq (hev ⟨x⟩ _ hpx),
      (MDifferentiableAt.comp (c x p) ?_ hd.mdifferentiableAt).congr_of_eventuallyEq
        (hevs ⟨x⟩ _ hpx)⟩
    exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _)
      ((chartAt ℂ _).map_source (hin ((c' ⟨x⟩).left_inv hpx)))

/-- **A complex structure for which a map is holomorphic.**  Let `e` be a diffeomorphism with
positive Jacobian of an open piece of a Riemann surface with one of another, and `K` a closed part
of the piece.  The surface is diffeomorphic, with orientation, to one on which `e` is holomorphic at
the points of `K`. -/
theorem exists_diffeomorph_mdifferentiableAt {S' : Type v} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] (e : OpenPartialHomeomorph S S')
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target)
    (hor : ∀ p ∈ e.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p : ℂ →L[ℝ] ℂ).det) {K : Set S}
    (hK : IsClosed K) (hKe : K ⊆ e.source) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
      (f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T),
      (∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ).det) ∧
      ∀ p ∈ K, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ f.symm) (f p) ∧
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ e.symm) (e p) := by
  classical
  let c : S → OpenPartialHomeomorph S ℂ := fun x =>
    if x ∈ e.source then e.trans (chartAt ℂ (e x)) else (chartAt ℂ x).restrOpen _ hK.isOpen_compl
  have hmem : ∀ x, x ∈ (c x).source := fun x => by
    by_cases hx : x ∈ e.source
    · rw [show c x = _ from if_pos hx]
      exact ⟨hx, mem_chart_source ℂ _⟩
    · rw [show c x = _ from if_neg hx]
      exact ⟨mem_chart_source ℂ x, fun h => hx (hKe h)⟩
  obtain ⟨T, i₁, i₂, i₃, f, hf, hhol⟩ := exists_recharted c hmem fun x => by
    by_cases hx : x ∈ e.source
    · rw [show c x = _ from if_pos hx]
      refine ⟨contMDiffOn_chart.comp (he.mono inter_subset_left) fun p hp => hp.2,
        hes.comp (contMDiffOn_chart_symm.mono inter_subset_left) fun z hz => hz.2, fun p hp => ?_⟩
      exact BP.det_mfderiv_comp_pos (f := e) (g := chartAt ℂ (e x))
        ((he.contMDiffAt (e.open_source.mem_nhds hp.1)).mdifferentiableAt (by simp))
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hp.2) (hor p hp.1)
        (det_mfderiv_chartAt_pos hp.2)
    · rw [show c x = _ from if_neg hx]
      exact ⟨contMDiffOn_chart.mono inter_subset_left,
        contMDiffOn_chart_symm.mono inter_subset_left, fun p hp => det_mfderiv_chartAt_pos hp.1⟩
  refine ⟨T, i₁, i₂, i₃, f, hf, fun p hp => ?_⟩
  have hps := hKe hp
  -- at a point of `K` only the charts of the other surface occur
  have honly : ∀ i, p ∈ (c i).source → c i = e.trans (chartAt ℂ (e i)) := fun i hi => by
    by_cases hx : i ∈ e.source
    · exact if_pos hx
    · rw [show c i = _ from if_neg hx] at hi
      exact absurd hp hi.2
  obtain ⟨h1, h2⟩ := hhol p p (hmem p) fun i j hi hj => by
    have ei := honly i hi
    have ej := honly j hj
    rw [ei] at hi
    rw [ej] at hj
    rw [ei, ej]
    refine (Surface.CapOff.chartChange (chart_mem_atlas ℂ (e i)) (chart_mem_atlas ℂ (e j)) hi.2
      hj.2).1.congr_of_eventuallyEq ?_
    have hmap := (chartAt ℂ (e i)).map_source hi.2
    filter_upwards [((chartAt ℂ (e i)).continuousAt_symm hmap).preimage_mem_nhds
      (e.open_target.mem_nhds (by
        rw [(chartAt ℂ (e i)).left_inv hi.2]
        exact e.map_source hps))] with z hz
    exact congrArg (chartAt ℂ (e j)) (e.right_inv hz)
  rw [honly p (hmem p)] at h1 h2
  set φ := chartAt ℂ (e p)
  have hφ : e p ∈ φ.source := mem_chart_source ℂ _
  have hfp : f.symm (f p) = p := f.symm_apply_apply p
  constructor
  · refine (MDifferentiableAt.comp (f p) (g := φ.symm) ?_ h1).congr_of_eventuallyEq ?_
    · refine mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) (φ.map_source ?_)
      show e (f.symm (f p)) ∈ φ.source
      rwa [hfp]
    · have hc : ContinuousAt (e ∘ f.symm) (f p) := ContinuousAt.comp
        (by rw [hfp]; exact e.continuousAt hps) f.symm.continuous.continuousAt
      filter_upwards [hc.preimage_mem_nhds (φ.open_source.mem_nhds (by
        show e (f.symm (f p)) ∈ φ.source
        rwa [hfp]))] with w hw
      exact (φ.left_inv hw).symm
  · refine (MDifferentiableAt.comp (e p) (f := φ) h2 (mdifferentiableAt_atlas (chart_mem_atlas ℂ _)
      hφ)).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hφ] with w hw
    exact congrArg (f ∘ e.symm) (φ.left_inv hw).symm

end FloerAnalysis
