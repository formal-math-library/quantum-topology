/-
Charts along the boundary edges of an oriented surface, and edges that are lines.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Skein.BoundaryEdgeOrder
import Canon.Lemmas.Topology.LineOrCircle
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart

/-!
# Boundary edges

Finitely many points of one boundary edge lie on the boundary line of one embedded oriented
half-plane, also inside a prescribed open set.  An edge that is not compact is an embedded line;
in a punctured surface this is so for every edge inside a boundary component with a puncture.

## Main statements

* `Export.exists_openEdgeChart`: the half-plane through given points of an edge.
* `Export.exists_boundaryLine`: an edge that is not compact is an embedded line.
* `Export.not_isCompact_edge`: the edges next to a puncture are not compact.
-/

noncomputable section

open Set Function Topology Filter Module
open Skein.HalfPlaneBoundary
open scoped Manifold ContDiff

namespace Export

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}
  {ψ ψ' : EuclideanHalfSpace 2 → F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The boundary points of the half-plane in the two parts of the library agree. -/
theorem edgePoint_eq_bpt (u : ℝ) : Canon.Skein.edgePoint u = bpt u :=
  (eq_bpt (x := Canon.Skein.edgePoint u) (by simp [Canon.Skein.edgePoint_val])).trans
    (by simp [Canon.Skein.edgePoint_val])

/-- An open embedded oriented half-plane of the other part of the library is an oriented half-disc. -/
theorem isOrientedHalfDisc_of_isPositiveHalfPlaneChart
    (h : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ) : Skein.IsOrientedHalfDisc o ψ := by
  refine ⟨h.2.1, (Manifold.Orientation.preserves_toOther_iff _ _ ψ).1 fun p => ?_,
    h.1.injective.injOn, fun p => ⟨fun hp => h.zero_of_isBoundaryPoint hp,
      fun hp => h.isBoundaryPoint hp⟩⟩
  set A := (Canon.differential (𝓡∂ 2) (𝓡∂ 2) ψ p).toLinearMap
  set v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
    fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)
  have hAv := h.2.2 p
  have hind : LinearIndependent ℝ fun i => A (v i) := by
    obtain ⟨g, hg, -, hpos⟩ := hAv
    by_contra hd
    exact hpos.ne' (g.map_linearDependent _ hd)
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨⟨0, by simp⟩⟩
  have hA : Bijective A := by
    have hsurj : Surjective A := LinearMap.range_eq_top.1 (top_unique
      ((hind.span_eq_top_of_card_eq_finrank (by simp)).ge.trans (Submodule.span_le.2
        (by rintro _ ⟨i, rfl⟩; exact LinearMap.mem_range_self A (v i)))))
    exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  refine Canon.preservesOrientation_of_isPositiveFrame hA (v := v) ?_ rfl hAv
  show Canon.IsPositiveFrame (Skein.halfPlaneOrientation.toFun p) v
  show Canon.IsPositiveFrame (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
    (finCongr _) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) v
  rw [← Module.Basis.orientation_reindex, Canon.Basis.isPositiveFrame_orientation,
    Module.Basis.det_reindex]
  rw [show v ∘ finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm =
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis by funext i; simp [v]]
  rw [Module.Basis.det_self]
  exact zero_lt_one

/-- A boundary point in the range of an embedded half-plane lies on its boundary line. -/
theorem exists_bpt_eq (h : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ) {x : F}
    (hx : x ∈ (𝓡∂ 2).boundary F) (hr : x ∈ range ψ) : ∃ s, ψ (bpt s) = x := by
  obtain ⟨s, hs⟩ := h.eq_edgePoint hx hr
  exact ⟨s, edgePoint_eq_bpt s ▸ hs⟩

/-- Finitely many points of one connected piece of the boundary inside an open set lie on the
boundary line of an embedded oriented half-plane inside this set. -/
theorem exists_openEdgeChart [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F)
    {U : Set F} (hU : IsOpen U)
    {x : F} (hx : x ∈ (𝓡∂ 2).boundary F) (hxU : x ∈ U) {A : Set F} (hA : A.Finite)
    {K : Set F} (hK : IsPreconnected K) (hKU : K ⊆ U ∩ (𝓡∂ 2).boundary F) (hxK : x ∈ K)
    (hAK : A ⊆ K) :
    ∃ ψ, Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ ∧ range ψ ⊆ U ∧
      insert x A ⊆ range ψ := by
  let W : TopologicalSpace.Opens F := ⟨U, hU⟩
  have hbd : ∀ z : W, z ∈ (𝓡∂ 2).boundary W ↔ (z : F) ∈ (𝓡∂ 2).boundary F := fun z =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
  have hK' : IsPreconnected (Subtype.val ⁻¹' K : Set W) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.1
      (by
        show IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' K : Set U))
        rwa [Subtype.image_preimage_val, inter_eq_right.2 fun z hz => (hKU hz).1])
  obtain ⟨ψ, hψ, hr⟩ := Canon.Skein.exists_edgeChart_finite (F := W)
    (o := (o.restrictOpens W).toOther) (x := ⟨x, hxU⟩) ((hbd _).2 hx)
    (hA.preimage Subtype.val_injective.injOn) fun y hy =>
      hK'.subset_connectedComponentIn (x := (⟨x, hxU⟩ : W)) hxK
        (fun z hz => (hbd z).2 (hKU hz).2) (hAK hy)
  refine ⟨fun p => (ψ p : F), ⟨W.isOpen.isOpenEmbedding_subtypeVal.comp hψ.1,
    contMDiff_subtype_val.comp hψ.2.1, fun p => ?_⟩, fun _ ⟨p, hp⟩ => hp ▸ (ψ p).2, ?_⟩
  · obtain ⟨hd, h'⟩ := ((o.restrictOpens W).preserves_toOther_iff o Subtype.val).2
      (o.restrictOpens_preserves W) (ψ p)
    refine (congrArg (Canon.IsPositiveFrame _) (funext fun i => ?_)).mp ((h' _).1 (hψ.2.2 p))
    simp only [Canon.frameMap, Canon.differential]
    exact (congrArg (fun L => L
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)))
      (mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hψ.2.1.mdifferentiableAt (by simp)))).symm
  · rintro z hz
    have hzU : z ∈ U := by
      rcases hz with rfl | hz
      exacts [hxU, (hKU (hAK hz)).1]
    obtain ⟨p, hp⟩ := hr (show (⟨z, hzU⟩ : W) ∈ insert ⟨x, hxU⟩ (Subtype.val ⁻¹' A) from
      hz.imp (fun e => Subtype.ext e) id)
    exact ⟨p, congrArg Subtype.val hp⟩

/-- An edge that is not compact is an embedded line. -/
theorem exists_boundaryLine [T2Space F] [SecondCountableTopology F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {x : F} (hx : x ∈ (𝓡∂ 2).boundary F)
    (hnc : ¬IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x)) :
    ∃ β : ℝ → F, IsEmbedding β ∧ (∀ s, β s ∈ (𝓡∂ 2).boundary F) ∧
      range β = connectedComponentIn ((𝓡∂ 2).boundary F) x := by
  set C := connectedComponentIn ((𝓡∂ 2).boundary F) x
  have hCb : C ⊆ (𝓡∂ 2).boundary F := connectedComponentIn_subset _ _
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1
    (isConnected_connectedComponentIn_iff.2 hx)
  have harc : ∀ z : C, ∃ g : ℝ → C, IsOpenEmbedding g ∧ z ∈ range g := by
    intro z
    obtain ⟨ψ, hψ, hψz, -⟩ := Canon.Skein.exists_isPositiveHalfPlaneChart (o := o.toOther)
      (hCb z.2) univ_mem
    obtain ⟨s₀, hs₀⟩ := exists_bpt_eq hψ (hCb z.2) ⟨_, hψz⟩
    have hcont : Continuous fun s => ψ (bpt s) :=
      hψ.1.continuous.comp Skein.BoundaryDirection.continuous_bpt
    have hgC : ∀ s, ψ (bpt s) ∈ C := fun s => by
      show ψ (bpt s) ∈ connectedComponentIn _ _
      rw [connectedComponentIn_eq z.2]
      exact (isPreconnected_range hcont).subset_connectedComponentIn ⟨s₀, hs₀⟩
        (range_subset_iff.2 fun r =>
          ((isOrientedHalfDisc_of_isPositiveHalfPlaneChart hψ).2.2.2 _).2 (bpt_val_zero r))
        ⟨s, rfl⟩
    refine ⟨fun s => ⟨ψ (bpt s), hgC s⟩, ⟨?_, ?_⟩, s₀, Subtype.ext hs₀⟩
    · refine (hψ.1.isEmbedding.comp (Function.LeftInverse.isEmbedding
        (f := fun x : EuclideanHalfSpace 2 => x.1 1) (g := bpt) (fun s => bpt_val_one s)
        ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
        Skein.BoundaryDirection.continuous_bpt)).codRestrict C hgC
    · refine isOpen_induced_iff.2 ⟨range ψ, hψ.1.isOpen_range, ?_⟩
      ext y
      exact ⟨fun hy => (exists_bpt_eq hψ (hCb y.2) hy).imp fun s hs => Subtype.ext hs,
        fun ⟨s, hs⟩ => ⟨bpt s, congrArg Subtype.val hs⟩⟩
  rcases OpenArc.nonempty_homeomorph_real_or_circle harc with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · refine ⟨fun s => (e.symm s : F), Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding,
      fun s => hCb (e.symm s).2, ?_⟩
    rw [← Function.comp_def, range_comp, e.symm.range_coe, image_univ, Subtype.range_coe]
  · exact absurd (isCompact_iff_compactSpace.2 e.symm.compactSpace) hnc

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- In an open part of a surface an edge inside a boundary component of the surface that leaves
the part is not compact. -/
theorem not_isCompact_edge {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {U : TopologicalSpace.Opens S} (oU : Manifold.Orientation (𝓡∂ 2) U) {x : U}
    (hx : x ∈ (𝓡∂ 2).boundary U)
    (hout : (connectedComponentIn ((𝓡∂ 2).boundary S) (x : S) ∩ (U : Set S)ᶜ).Nonempty) :
    ¬IsCompact (connectedComponentIn ((𝓡∂ 2).boundary U) x) := by
  intro hc
  set C := connectedComponentIn ((𝓡∂ 2).boundary U) x
  have hbd : ∀ z : U, z ∈ (𝓡∂ 2).boundary U ↔ (z : S) ∈ (𝓡∂ 2).boundary S := fun z =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
  have hloc : ∀ z ∈ C, ∃ V : Set S, IsOpen V ∧ (z : S) ∈ V ∧
      V ∩ (𝓡∂ 2).boundary S ⊆ Subtype.val '' C := by
    intro z hz
    obtain ⟨ψ, hψ, hψz, -⟩ := Canon.Skein.exists_isPositiveHalfPlaneChart (o := oU.toOther)
      (show z ∈ (𝓡∂ 2).boundary U from connectedComponentIn_subset _ _ hz) univ_mem
    refine ⟨Subtype.val '' range ψ, U.isOpen.isOpenMap_subtype_val _ hψ.1.isOpen_range,
      ⟨z, ⟨_, hψz⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hyb⟩
    have hline : IsPreconnected (range fun s => ψ (bpt s)) :=
      isPreconnected_range (hψ.1.continuous.comp Skein.BoundaryDirection.continuous_bpt)
    obtain ⟨s, hs⟩ := exists_bpt_eq hψ (connectedComponentIn_subset _ _ hz) ⟨_, hψz⟩
    refine ⟨y, ?_, rfl⟩
    show y ∈ connectedComponentIn _ _
    rw [connectedComponentIn_eq hz]
    exact hline.subset_connectedComponentIn ⟨s, hs⟩ (range_subset_iff.2 fun r =>
      ((isOrientedHalfDisc_of_isPositiveHalfPlaneChart hψ).2.2.2 _).2 (bpt_val_zero r))
      (exists_bpt_eq hψ ((hbd y).2 hyb) hy)
  choose V hVo hzV hVC using hloc
  set W := ⋃ (z) (hz : z ∈ C), V z hz
  set K := Subtype.val '' C
  have hK : IsClosed K := (hc.image continuous_subtype_val).isClosed
  obtain ⟨y, hy, hyU⟩ := hout
  have hKW : connectedComponentIn ((𝓡∂ 2).boundary S) (x : S) ⊆ K := by
    intro u hu
    by_contra huK
    obtain ⟨w, hw, hwW, hwK⟩ := isPreconnected_connectedComponentIn
      (F := (𝓡∂ 2).boundary S) (x := (x : S)) W Kᶜ
      (isOpen_iUnion fun z => isOpen_iUnion fun hz => hVo z hz)
      hK.isOpen_compl
      (fun w _ => (em (w ∈ K)).imp (fun ⟨z, hz, e⟩ => mem_iUnion₂.2 ⟨z, hz, e ▸ hzV z hz⟩) id)
      ⟨x, mem_connectedComponentIn ((hbd x).1 hx),
        mem_iUnion₂.2 ⟨x, mem_connectedComponentIn hx, hzV x _⟩⟩ ⟨u, hu, huK⟩
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hwW
    exact hwK (hVC z hz ⟨hwz, connectedComponentIn_subset _ _ hw⟩)
  obtain ⟨z, -, rfl⟩ := hKW hy
  exact hyU z.2

end Export

end
