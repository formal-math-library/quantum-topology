/-
The components of the complement of a link and the gauge transformations that fix a structure.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Basic
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement

/-!
# The components of the complement of a link

A framed link in the interior of a bordism of surfaces does not disconnect it.  So two frames
over the complement of the link are joined by a path of frames exactly when their points lie in
one component of the bordism, and a change of marks fixes a structure exactly when it comes from
a function of the components.

## Main definitions

* `Canon.LinkedBordism.frameComponent p`: the component under a frame over the complement.

## Main results

* `Canon.LinkedBordism.joined_of_frameComponent_eq`
* `Canon.LinkedBordism.gauge_eq_self_iff`
* `Canon.LinkedBordism.finite_connectedComponents`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ι : Type*} [Countable ι] {γ : ι → ℝ → M} {K : Set M}

/-- A closed set of interior points covered by countably many curves does not disconnect a
component of a manifold of dimension at least three, and leaves it non-empty. -/
theorem isPathConnected_connectedComponent_diff_curves (hE : 2 < finrank ℝ E)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I 1 (γ i)) (hKc : IsClosed K) (hK : K ⊆ ⋃ i, range (γ i))
    (hKi : K ⊆ I.interior M) (a : M) : IsPathConnected (connectedComponent a \ K) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have hopen : IsOpen (connectedComponent a) := isOpen_connectedComponent
  -- the pieces of the curves in the chart at a point
  have hball : ∀ x ∈ I.interior M, ∃ r > 0,
      Metric.ball (extChartAt I x x) r ⊆ (extChartAt I x).target := fun x hx => by
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1
      (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx))
    exact ⟨r, hr, h⟩
  have hdiff : ∀ (x : M) i, ∀ t ∈ γ i ⁻¹' (extChartAt I x).source,
      ContDiffAt ℝ 1 (extChartAt I x ∘ γ i) t := fun x i t ht =>
    contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_extChartAt' (n := 1) (by simpa using ht))).comp t
      (hγ i t))
  have himg : ∀ x : M, extChartAt I x '' ((extChartAt I x).source ∩ K) ⊆
      ⋃ i, (extChartAt I x ∘ γ i) '' (γ i ⁻¹' (extChartAt I x).source) := by
    rintro x _ ⟨y, ⟨hy, hyK⟩, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hK hyK)
    exact mem_iUnion.2 ⟨i, t, hy, rfl⟩
  have hint : interior K = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨r, hr, hrt⟩ := hball x (hKi (interior_subset hx))
    have hnhds : (extChartAt I x).symm ⁻¹' interior K ∈ 𝓝[range I] (extChartAt I x x) := by
      refine (continuousAt_extChartAt_symm x).continuousWithinAt.preimage_mem_nhdsWithin ?_
      rw [extChartAt_to_inv]
      exact isOpen_interior.mem_nhds hx
    have hdim : dimH (extChartAt I x '' ((extChartAt I x).source ∩ K)) ≤ 1 := by
      refine (dimH_mono (himg x)).trans ?_
      rw [dimH_iUnion]
      exact iSup_le fun i => (dimH_image_le_of_contDiffAt (hdiff x i)).trans (by simp)
    have hmem : extChartAt I x '' ((extChartAt I x).source ∩ K) ∈ 𝓝 (extChartAt I x x) := by
      have hr' : range I ∈ 𝓝 (extChartAt I x x) :=
        mem_of_superset (Metric.ball_mem_nhds _ hr)
          (hrt.trans (extChartAt_target_subset_range x))
      rw [nhdsWithin_eq_nhds.2 hr'] at hnhds
      filter_upwards [hnhds, Metric.ball_mem_nhds _ hr] with z hz hzb
      exact ⟨_, ⟨(extChartAt I x).map_target (hrt hzb), interior_subset hz⟩,
        (extChartAt I x).right_inv (hrt hzb)⟩
    rw [Real.dimH_of_mem_nhds hmem] at hdim
    exact absurd hdim (by exact_mod_cast not_le.2 (by omega : 1 < finrank ℝ E))
  have hpre : IsPreconnected (connectedComponent a \ K) := by
    have : PreconnectedSpace (connectedComponent a) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponent
    have hK' : IsClosed ((↑) ⁻¹' K : Set (connectedComponent a)) :=
      hKc.preimage continuous_subtype_val
    have hint' : interior ((↑) ⁻¹' K : Set (connectedComponent a)) = ∅ := by
      rw [← hopen.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage
        continuous_subtype_val, hint, preimage_empty]
    have h := isPreconnected_compl_of_locally hK' hint' fun x hx => ?_
    · have h' := h.image Subtype.val continuous_subtype_val.continuousOn
      rwa [← preimage_compl, Subtype.image_preimage_coe, ← Set.sdiff_eq] at h'
    · obtain ⟨r, hr, hrt⟩ := hball x (hKi hx)
      set φ := extChartAt I (x : M)
      have hN : φ.symm '' Metric.ball (φ x) r ∈ 𝓝 (x : M) := by
        rw [φ.symm_image_eq_source_inter_preimage hrt]
        exact inter_mem (extChartAt_source_mem_nhds _)
          ((continuousAt_extChartAt _).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
      have hNc : φ.symm '' Metric.ball (φ x) r ⊆ connectedComponent a := by
        refine (IsPreconnected.subset_connectedComponent
          ((convex_ball _ _).isPreconnected.image _
            ((continuousOn_extChartAt_symm _).mono hrt))
          ⟨φ x, Metric.mem_ball_self hr, φ.left_inv (mem_extChartAt_source _)⟩).trans
          (connectedComponent_eq x.2).symm.subset
      refine ⟨(↑) ⁻¹' (φ.symm '' Metric.ball (φ x) r),
        continuous_subtype_val.continuousAt.preimage_mem_nhds hN, ?_⟩
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_sdiff Subtype.val_injective,
        Subtype.image_preimage_coe, Subtype.image_preimage_coe, inter_eq_right.2 hNc]
      rw [show φ.symm '' Metric.ball (φ x) r \ (connectedComponent a ∩ K) =
        φ.symm '' (Metric.ball (φ x) r \ φ '' (φ.source ∩ K)) from ?_]
      · exact (Convex.isPreconnected_diff_curves hE (convex_ball _ r) Metric.isOpen_ball
          (hdiff x) (inter_subset_left.trans (himg x))).image _
            ((continuousOn_extChartAt_symm _).mono (sdiff_subset.trans hrt))
      · ext y
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hy⟩
          refine ⟨z, ⟨hz, ?_⟩, rfl⟩
          rintro ⟨y', ⟨hy's, hy'⟩, rfl⟩
          exact hy ⟨hNc ⟨_, hz, rfl⟩, by rwa [φ.left_inv hy's]⟩
        · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
          exact ⟨⟨z, hz, rfl⟩, fun h => hz' ⟨φ.symm z, ⟨φ.map_target (hrt hz), h.2⟩,
            φ.right_inv (hrt hz)⟩⟩
  refine ((hopen.sdiff hKc).isConnected_iff_isPathConnected).1 ⟨?_, hpre⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  exact notMem_empty a (hint.subset (interior_maximal h hopen mem_connectedComponent))

namespace LinkedBordism

variable {X Y : ExtendedSurface} (W : LinkedBordism X Y)

/-- Each component without the link is path connected. -/
theorem isPathConnected_component_diff_link (a : W.bordism.carrier) :
    IsPathConnected (connectedComponent a \ W.link.image) := by
  refine isPathConnected_connectedComponent_diff_curves (γ := W.link.curve) (by simp)
    (fun i => (W.link.isFramedLinkBand.contMDiff_proj i).of_le (by simp)) ?_
    (FramedLink.image_eq_iUnion _).subset W.link_subset_interior a
  rw [W.link.image_eq_iUnion]
  exact isClosed_iUnion_of_finite W.link.isClosed_range_curve

/-- A bordism has finitely many components, and their space is discrete. -/
theorem discreteTopology_connectedComponents :
    DiscreteTopology (ConnectedComponents W.bordism.carrier) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (collarModel 2)
    W.bordism.carrier
  infer_instance

/-- A bordism has finitely many components. -/
theorem finite_connectedComponents : Finite (ConnectedComponents W.bordism.carrier) := by
  have := W.discreteTopology_connectedComponents
  exact finite_of_compact_of_discrete

/-- The component of the bordism under a frame over the complement of the link. -/
def frameComponent (p : _root_.Manifold.OrientedFrameBundle W.freeOrientation) :
    ConnectedComponents W.bordism.carrier :=
  ConnectedComponents.mk (proj p).1

/-- Every component carries a frame over the complement. -/
theorem surjective_frameComponent : Surjective W.frameComponent := by
  intro c
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨b, hb, hbK⟩ := (W.isPathConnected_component_diff_link a).nonempty
  obtain ⟨p, hp⟩ := exists_proj_eq W.freeOrientation (by simp) ⟨b, mem_linkFree.2 hbK⟩
  refine ⟨p, ?_⟩
  exact (congrArg (fun z : W.linkFree => ConnectedComponents.mk z.1) hp).trans
    (ConnectedComponents.coe_eq_coe'.2 hb)

/-- Frames with one component are joined. -/
theorem joined_of_frameComponent_eq {p q : _root_.Manifold.OrientedFrameBundle W.freeOrientation}
    (h : W.frameComponent p = W.frameComponent q) : Joined p q := by
  have hj := (W.isPathConnected_component_diff_link (proj p).1).joinedIn (proj p).1
    ⟨mem_connectedComponent, mem_linkFree.1 (proj p).2⟩ (proj q).1
    ⟨ConnectedComponents.coe_eq_coe'.1 h.symm, mem_linkFree.1 (proj q).2⟩
  let γ : C(unitInterval, W.linkFree) :=
    ⟨fun t => ⟨hj.somePath t, mem_linkFree.2 (hj.somePath_mem t).2⟩,
      hj.somePath.continuous.subtype_mk _⟩
  obtain ⟨ℓ, h0, hℓ⟩ := exists_lift W.freeOrientation γ p (Subtype.ext hj.somePath.source.symm)
  obtain ⟨δ, -⟩ := exists_path_forall_proj_eq (ℓ 1) q
    ((hℓ 1).trans (Subtype.ext hj.somePath.target))
  exact Joined.trans ⟨⟨ℓ, h0, rfl⟩⟩ ⟨δ⟩

/-- The ends of a path of frames have one component. -/
theorem frameComponent_eq_of_path {p q : _root_.Manifold.OrientedFrameBundle W.freeOrientation}
    (γ : Path p q) : W.frameComponent p = W.frameComponent q := by
  have := W.discreteTopology_connectedComponents
  have hc : Continuous fun t => W.frameComponent (γ t) :=
    ConnectedComponents.continuous_coe.comp (continuous_subtype_val.comp
      ((continuous_fst.comp continuous_subtype_val).comp γ.continuous))
  simpa using (isPreconnected_range hc).subsingleton ⟨0, rfl⟩ ⟨1, rfl⟩

/-- **A change of marks fixes a transport exactly when it comes from a function of the
components.** -/
theorem gauge_eq_self_iff
    (τ : PathTransport (_root_.Manifold.OrientedFrameBundle W.freeOrientation) ℤˣ)
    {h : _root_.Manifold.OrientedFrameBundle W.freeOrientation → ℤˣ} :
    τ.gauge h = τ ↔ ∃ t, h = t ∘ W.frameComponent := by
  constructor
  · intro e
    refine ⟨fun c => h (surjInv W.surjective_frameComponent c), funext fun p => ?_⟩
    obtain ⟨γ⟩ := W.joined_of_frameComponent_eq
      (surjInv_eq W.surjective_frameComponent (W.frameComponent p))
    have h1 := congrArg (fun ρ : PathTransport _ ℤˣ => ρ.toFun γ) e
    simp only [PathTransport.gauge_toFun] at h1
    rw [mul_comm _ (τ.toFun γ), mul_assoc, mul_eq_left, inv_mul_eq_one] at h1
    exact h1.symm
  · rintro ⟨t, rfl⟩
    refine PathTransport.ext' fun {a b} γ => ?_
    rw [PathTransport.gauge_toFun, comp_apply, comp_apply, W.frameComponent_eq_of_path γ,
      mul_comm _ (τ.toFun γ), mul_assoc, inv_mul_cancel, mul_one]

end LinkedBordism

end Canon

end
