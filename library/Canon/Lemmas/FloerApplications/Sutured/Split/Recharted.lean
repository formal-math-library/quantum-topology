/-
A balanced diagram with another complex structure on its surface.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.OverlapOrientation
import Canon.Lemmas.Surface.CapOff.Transported
import Canon.Lemmas.Sutured.Diffeomorphism.DiagramMap

/-!
# Balanced diagrams with other complex structures

Charts of the surface of a balanced diagram that are smooth and positive define, where they are
holomorphically related, a complex structure on it.  The diagram with this structure is
diffeomorphic to the given one by the identity.

## Main results

* `FarFloer.Sutured.exists_recharted`: the diagram with the new structure.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured Sutured.BalancedDiagram

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Another complex structure.**  Smooth positive charts of the surface of a balanced diagram
give a diagram diffeomorphic to it by the identity, in which a chart is holomorphic at the points
where all changes of the charts are. -/
theorem exists_recharted (D : BalancedDiagram γ)
    (c : D.Surface → OpenPartialHomeomorph D.Surface ℂ) (hmem : ∀ x, x ∈ (c x).source)
    (hc : ∀ x, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c x) (c x).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c x).symm (c x).target ∧
      ∀ p ∈ (c x).source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c x) p : ℂ →L[ℝ] ℂ).det) :
    ∃ (D₁ : BalancedDiagram γ) (e : D.Surface ≃ₜ D₁.Surface) (h : D₁.size = D.size),
      D.AreDiffeomorphic D₁ ∧ (∀ x, D₁.inclusion (e x) = D.inclusion x) ∧
      (∀ i, D₁.lower (Fin.cast h.symm i) = e ∘ D.lower i ∧
        D₁.upper (Fin.cast h.symm i) = e ∘ D.upper i) ∧
      ∀ x, ∀ p ∈ (c x).source,
        (∀ i j, p ∈ (c i).source → p ∈ (c j).source →
          DifferentiableAt ℂ (c j ∘ (c i).symm) (c i p)) →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c x ∘ e.symm) (e p) ∧
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ (c x).symm) (c x p) := by
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  let Φ : OpenPartialHomeomorph (ULift.{0} D.Surface) D.Surface :=
    Homeomorph.ulift.toOpenPartialHomeomorph
  have : SigmaCompactSpace (ULift.{0} D.Surface) :=
    Homeomorph.ulift.isClosedEmbedding.sigmaCompactSpace
  let c' : ULift.{0} D.Surface → OpenPartialHomeomorph (ULift.{0} D.Surface) ℂ :=
    fun x => Φ.trans (c x.down)
  have hcs : ∀ x y : ULift.{0} D.Surface, ((c' x).symm.trans (c' y)).source
      ⊆ ((c x.down).symm.trans (c y.down)).source := fun x y z hz => ⟨hz.1.1, hz.2.2⟩
  obtain ⟨cs, hRS, hcomp⟩ := Manifold.exists_riemannSurface_of_positiveCharts_conformal c'
    (fun x => ⟨mem_univ _, hmem _⟩)
    (fun x y => (contMDiffOn_iff_contDiffOn.1 ((hc y.down).1.comp
      ((hc x.down).2.1.mono fun z hz => (hcs x y hz).1) fun z hz => (hcs x y hz).2)).congr
        fun z _ => rfl)
    (fun x y z hz => Surface.CapOff.det_fderiv_change_pos (hc x.down).1 (hc x.down).2.1
      (hc y.down).1 (hc x.down).2.2 (hc y.down).2.2 (hcs x y hz))
  let := cs
  have := hRS
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (ULift.{0} D.Surface) :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  -- the identity in charts
  have hsrc : ∀ p : D.Surface, c p p ∈ ((c' ⟨p⟩).symm.trans
      (chartAt ℂ (ULift.up.{0} p))).source := fun p => by
    refine ⟨(c' ⟨p⟩).map_source (x := ⟨p⟩) ⟨mem_univ _, hmem p⟩, ?_⟩
    show (⟨(c p).symm (c p p)⟩ : ULift.{0} D.Surface) ∈ (chartAt ℂ (ULift.up.{0} p)).source
    rw [(c p).left_inv (hmem p)]
    exact mem_chart_source ℂ _
  have hup : ∀ p : D.Surface, ∀ᶠ w in 𝓝 p, chartAt ℂ (ULift.up.{0} p) (ULift.up.{0} w) =
      (chartAt ℂ (ULift.up.{0} p) ∘ (c' ⟨p⟩).symm) (c p w) := fun p => by
    filter_upwards [(c p).open_source.mem_nhds (hmem p)] with w hw
    exact congrArg (chartAt ℂ (ULift.up.{0} p))
      (congrArg ULift.up.{0} ((c p).left_inv hw).symm)
  have hchange : ∀ p : D.Surface, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (chartAt ℂ (ULift.up.{0} p) ∘ (c' ⟨p⟩).symm) (c p p) := fun p =>
    ((hcomp ⟨p⟩ ⟨p⟩).1.contDiffAt (OpenPartialHomeomorph.open_source _ |>.mem_nhds
      (hsrc p))).contMDiffAt
  have hread : ∀ p : D.Surface, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (chartAt ℂ (ULift.up.{0} p) ∘ ULift.up.{0}) p ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (ULift.up.{0} p) ∘ ULift.up.{0}) p :
        ℂ →L[ℝ] ℂ).det := fun p => by
    have h0 := (hc p).1.contMDiffAt ((c p).open_source.mem_nhds (hmem p))
    refine ⟨((hchange p).comp p h0).congr_of_eventuallyEq (hup p), ?_⟩
    refine lt_of_lt_of_eq ?_
      (congrArg ContinuousLinearMap.det (Filter.EventuallyEq.mfderiv_eq (hup p)).symm)
    refine FloerAnalysis.BP.det_mfderiv_comp_pos (f := c p)
      (g := chartAt ℂ (ULift.up.{0} p) ∘ (c' ⟨p⟩).symm) (h0.mdifferentiableAt (by simp))
      ((hchange p).mdifferentiableAt (by simp)) ((hc p).2.2 p (hmem p)) ?_
    exact lt_of_lt_of_eq ((hcomp ⟨p⟩ ⟨p⟩).2.2.1 _ (hsrc p))
      (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).symm
  have hUp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ULift.up.{0} : D.Surface → ULift.{0} D.Surface) :=
    fun p => by
    refine ((contMDiffOn_chart_symm.contMDiffAt
      ((chartAt ℂ (ULift.up.{0} p)).open_target.mem_nhds
        ((chartAt ℂ _).map_source (mem_chart_source ℂ _)))).comp p
      (hread p).1).congr_of_eventuallyEq ?_
    filter_upwards [continuous_uliftUp.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (ULift.up.{0} p)).open_source.mem_nhds (mem_chart_source ℂ _))] with w hw
    exact ((chartAt ℂ (ULift.up.{0} p)).left_inv hw).symm
  have hDown : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ULift.down : ULift.{0} D.Surface → D.Surface) := by
    rintro ⟨p⟩
    set φ := chartAt ℂ (⟨p⟩ : ULift.{0} D.Surface)
    have hφ : (⟨p⟩ : ULift.{0} D.Surface) ∈ φ.source := mem_chart_source ℂ _
    have hz : φ ⟨p⟩ ∈ (φ.symm.trans (c' ⟨p⟩)).source := by
      refine ⟨φ.map_source hφ, ?_⟩
      show φ.symm (φ ⟨p⟩) ∈ (c' ⟨p⟩).source
      rw [φ.left_inv hφ]
      exact ⟨mem_univ _, hmem p⟩
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c p).symm ((c' ⟨p⟩ ∘ φ.symm) (φ ⟨p⟩)) :=
      (hc p).2.1.contMDiffAt ((c p).open_target.mem_nhds (by
        rw [comp_apply, φ.left_inv hφ]
        exact (c p).map_source (hmem p)))
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (⟨p⟩ : ULift.{0} D.Surface) :=
      contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds hφ)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c' ⟨p⟩ ∘ φ.symm) (φ ⟨p⟩) :=
      ((hcomp ⟨p⟩ ⟨p⟩).2.1.contDiffAt
        ((φ.symm.trans (c' ⟨p⟩)).open_source.mem_nhds hz)).contMDiffAt
    have h21 := h2.comp (⟨p⟩ : ULift.{0} D.Surface) h1
    refine (h3.comp (⟨p⟩ : ULift.{0} D.Surface) h21).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hφ,
      (c' ⟨p⟩).open_source.mem_nhds ⟨mem_univ _, hmem p⟩] with w hw hw'
    show w.down = (c p).symm (c p (φ.symm (φ w)).down)
    rw [φ.left_inv hw]
    exact ((c p).left_inv hw'.2).symm
  have hdetUp : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ULift.up.{0} p : ℂ →L[ℝ] ℂ).det :=
    fun p => by
    have h := FloerAnalysis.det_mfderiv_comp (g := chartAt ℂ (ULift.up.{0} p))
      (f := ULift.up.{0}) (x := p)
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _))
      (hUp.mdifferentiableAt (by simp))
    exact pos_of_mul_pos_right (h ▸ (hread p).2)
      (FloerAnalysis.det_mfderiv_chartAt_pos (mem_chart_source ℂ _)).le
  have hdetDown : ∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (ULift.down : ULift.{0} D.Surface → D.Surface) q : ℂ →L[ℝ] ℂ).det := fun q =>
    FloerAnalysis.det_mfderiv_pos_of_leftInverse (f := ULift.up.{0}) (x := q.down)
      (hDown.mdifferentiableAt (by simp)) (hUp.mdifferentiableAt (by simp))
      (Eventually.of_forall fun _ => rfl) (hdetUp _)
  let eH : D.Surface ≃ₜ ULift.{0} D.Surface := Homeomorph.ulift.symm
  have hinj : ∀ L : ℂ →L[ℝ] ℂ, 0 < L.det → Injective L := fun L hL =>
    (LinearMap.equivOfDetNeZero (L : ℂ →ₗ[ℝ] ℂ) hL.ne').injective
  have hinjDown : ∀ q, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (ULift.down : ULift.{0} D.Surface → D.Surface) q : ℂ →L[ℝ] ℂ) := fun q =>
    hinj _ (hdetDown q)
  have hinjUp : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ULift.up.{0} p : ℂ →L[ℝ] ℂ) := fun p =>
    hinj _ (hdetUp p)
  obtain ⟨hla, hua, hcr⟩ := exists_circles_overlap (j := eH.toOpenPartialHomeomorph)
    (fun x _ => hUp x) (fun x _ => hinjUp x) D.lower_isSmoothEmbedding D.upper_isSmoothEmbedding
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) D.transverse
  have hιrange : range (D.inclusion ∘ ULift.down) = range D.inclusion :=
    (show Surjective (ULift.down : ULift.{0} D.Surface → D.Surface) from
      fun x => ⟨⟨x⟩, rfl⟩).range_comp _
  have himg : ∀ s : Set D.Surface, (D.inclusion ∘ ULift.down) '' (eH '' s) = D.inclusion '' s :=
    fun s => (image_image _ _ _).trans rfl
  have hreach : ∀ {n : ℕ} (a : Fin n → Circle → D.Surface),
      (∀ p ∉ Manifold3.circleSet a,
        (closure (D.inclusion '' connectedComponentIn (Manifold3.circleSet a)ᶜ p) ∩
          (𝓡∂ 3).boundary M).Nonempty) →
      ∀ q ∉ Manifold3.circleSet (fun i => eH ∘ a i),
        (closure ((D.inclusion ∘ ULift.down) ''
          connectedComponentIn (Manifold3.circleSet fun i => eH ∘ a i)ᶜ q) ∩
            (𝓡∂ 3).boundary M).Nonempty := fun {n} a h q hq => by
    have hset : (Manifold3.circleSet fun i => eH ∘ a i) = eH '' Manifold3.circleSet a := by
      simp only [Manifold3.circleSet, image_iUnion, range_comp]
    obtain ⟨p, rfl⟩ := eH.surjective q
    have hp : p ∉ Manifold3.circleSet a := fun hp => hq (hset ▸ mem_image_of_mem eH hp)
    rw [hset, ← image_compl_eq eH.bijective, ← eH.image_connectedComponentIn hp, himg]
    exact h p hp
  let D₁ : BalancedDiagram γ :=
    { size := D.size
      Surface := ULift.{0} D.Surface
      inclusion := D.inclusion ∘ ULift.down
      lower := fun i => eH ∘ D.lower i
      upper := fun i => eH ∘ D.upper i
      field := D.field
      height := D.height
      lowerZero := D.lowerZero
      upperZero := D.upperZero
      tori_eq_empty := D.tori_eq_empty
      isGradientLike := D.isGradientLike
      isEmbedding := D.isEmbedding.comp Homeomorph.ulift.isEmbedding
      contMDiff := D.contMDiff.comp hDown
      injective_mfderiv := fun q => by
        rw [mfderiv_comp q ((D.contMDiff _).mdifferentiableAt (by simp))
          ((hDown q).mdifferentiableAt (by simp))]
        exact (D.injective_mfderiv _).comp (hinjDown q)
      range_inclusion := hιrange.trans D.range_inclusion
      positive := fun q => by
        set L : ℂ →L[ℝ] ℂ :=
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ULift.down : ULift.{0} D.Surface → D.Surface) q
        set κ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion q.down
        have hL : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ ULift.down) q v :
            EuclideanSpace ℝ (Fin 3)) = κ (L v) :=
          mfderiv_comp_apply q ((D.contMDiff _).mdifferentiableAt (by simp))
            ((hDown q).mdifferentiableAt (by simp))
        have h := (isPositiveFrame_iff_det _ _).1 (D.positive q.down)
        refine (isPositiveFrame_iff_det _ _).2 ?_
        show 0 < o.sign spaceBasis.orientation (D.inclusion q.down) *
          spaceDet ![D.field (D.inclusion q.down),
            (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ ULift.down) q (1 : ℂ) :
              EuclideanSpace ℝ (Fin 3)),
            (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ ULift.down) q Complex.I :
              EuclideanSpace ℝ (Fin 3))]
        rw [hL 1, hL Complex.I]
        exact lt_of_lt_of_eq (mul_pos (hdetDown q) h)
          ((mul_left_comm _ _ _).trans (congrArg _ (spaceDet_comp_plane _ κ L).symm))
      lower_isSmoothEmbedding := hla
      upper_isSmoothEmbedding := hua
      range_lower := fun i => by
        rw [range_comp eH, himg, D.range_lower i, hιrange]
      range_upper := fun i => by
        rw [range_comp eH, himg, D.range_upper i, hιrange]
      transverse := hcr
      lower_reaches := hreach D.lower D.lower_reaches
      upper_reaches := hreach D.upper D.upper_reaches }
  refine ⟨D₁, eH, rfl, ?_, fun x => rfl, fun i => ⟨rfl, rfl⟩, fun x p hp hall => ?_⟩
  · refine ⟨fun _ => Diffeomorph.refl (𝓡∂ 3) M ∞, contMDiff_snd, fun q => rfl,
      fun _ => ⟨image_id _, image_id _, fun i => image_id _⟩, (image_id _).trans hιrange.symm,
      rfl, Equiv.refl _, Equiv.refl _, fun i => ⟨?_, ?_⟩⟩ <;>
    exact (image_id _).trans rfl
  · set φ := chartAt ℂ (ULift.up.{0} p)
    have hφ : ULift.up.{0} p ∈ φ.source := mem_chart_source ℂ _
    have hpx : ULift.up.{0} p ∈ (c' ⟨x⟩).source := ⟨mem_univ _, hp⟩
    obtain ⟨hd, hd'⟩ := (hcomp ⟨x⟩ (ULift.up.{0} p)).2.2.2 _ ⟨hpx, hφ⟩ fun i j hi hj =>
      hall i.down j.down hi.2 hj.2
    constructor
    · refine (hd'.mdifferentiableAt.comp (ULift.up.{0} p)
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hφ)).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hφ] with w hw
      show c x w.down = c x (φ.symm (φ w)).down
      rw [φ.left_inv hw]
    · have hz : (c' ⟨x⟩).symm (c x p) = ULift.up.{0} p := congrArg ULift.up.{0} ((c x).left_inv hp)
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ ((c' ⟨x⟩).symm (c x p))) :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) (by rw [hz]; exact φ.map_source hφ)
      refine (h2.comp (c x p) hd.mdifferentiableAt).congr_of_eventuallyEq ?_
      filter_upwards [((c' ⟨x⟩).continuousAt_symm ((c' ⟨x⟩).map_source hpx)).preimage_mem_nhds
        (φ.open_source.mem_nhds (hz.symm ▸ hφ))] with w hw
      exact (φ.left_inv hw).symm

end FarFloer.Sutured

end
