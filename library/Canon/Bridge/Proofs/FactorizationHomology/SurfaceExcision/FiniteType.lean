/-
Finitary surfaces have finite type.
-/
import Canon.Bridge.Proofs.Surface.Ends.FiniteType
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.Lemmas.FactorizationHomology.GoodCover
import Canon.Lemmas.Manifold.Orientation.OfFraming
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Topology.GoodCoverLoops
import Canon.Surface.FiniteType

/-!
# Finitary surfaces have finite type

The traces on the interior of the members of a good cover of a surface with boundary are planes
and so are their intersections: they carry all loops of every component of the interior into a
compact set.  So each component is a closed orientable surface less finitely many points, and
there are finitely many components.

## Main results

* `FactorizationHomology.Surface.isFiniteType_interior`: the interior of a finitary surface is a
  surface of finite type.
-/

noncomputable section

open Set TopologicalSpace Topology
open scoped Manifold ContDiff

universe u

namespace FactorizationHomology

/-- The planar points of an open subset that is homeomorphic to the plane or to the closed
half-plane form a simply connected set. -/
theorem isSimplyConnected_setOf_isPlanarAt_inter {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsOpen S)
    (h : Nonempty (S ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨ Nonempty (S ≃ₜ EuclideanHalfSpace 2)) :
    IsSimplyConnected ({x | _root_.Surface.IsPlanarAt x} ∩ S) := by
  have hval : IsOpenEmbedding (Subtype.val : S → X) := hS.isOpenEmbedding_subtypeVal
  have himage : ∀ T : Set S, (∀ x, x ∈ T ↔ _root_.Surface.IsPlanarAt x) →
      IsSimplyConnected T → IsSimplyConnected ({x | _root_.Surface.IsPlanarAt x} ∩ S) := by
    intro T hT hsc
    convert hval.isEmbedding.isSimplyConnected_image.2 hsc using 1
    ext x
    constructor
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨x, hxS⟩, (hT _).2 (_root_.Surface.IsPlanarAt.comap hval hx), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_root_.Surface.IsPlanarAt.map hval ((hT y).1 hy), y.2⟩
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · refine himage univ (fun x => iff_of_true (mem_univ x) ?_) ?_
    · exact (_root_.Surface.isPlanarAt_homeomorph_iff e).1
        (_root_.Surface.isPlanarAt_euclideanSpace _)
    · exact ((Homeomorph.Set.univ S).trans e).toHomotopyEquiv.simplyConnectedSpace
  · refine himage (e ⁻¹' {y | 0 < y.1 0}) (fun x => ?_)
      ((e.isSimplyConnected_preimage).2 ?_)
    · have h1 := Set.ext_iff.1 (_root_.Surface.interior_eq_setOf_isPlanarAt (I := 𝓡∂ 2)
        (S := EuclideanHalfSpace 2) finrank_euclideanSpace_fin) (e x)
      rw [← _root_.Surface.isPlanarAt_homeomorph_iff e]
      refine Iff.trans ?_ h1
      show 0 < (e x).1 0 ↔ extChartAt (𝓡∂ 2) (e x) (e x) ∈ interior (range (𝓡∂ 2))
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      simp
      rfl
    · have hemb : IsEmbedding (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
        .subtypeVal
      refine hemb.isSimplyConnected_image.1 ?_
      have himg : Subtype.val '' {y : EuclideanHalfSpace 2 | 0 < y.1 0} =
          {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} := by
        ext y
        exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz,
          fun hy => ⟨⟨y, le_of_lt (show 0 < y 0 from hy)⟩, hy, rfl⟩⟩
      rw [himg]
      have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} :=
        (convex_Ioi (0 : ℝ)).linear_preimage
          (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
      have : ContractibleSpace {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} :=
        hconv.contractibleSpace ⟨EuclideanSpace.single 0 1, by simp⟩
      show SimplyConnectedSpace _
      infer_instance

namespace Surface

variable {s : Bool}

/-- A framed or oriented surface is orientable. -/
theorem nonempty_orientation : ∀ {s : Bool} (M : Surface.{u} s),
    Nonempty (Manifold.Orientation M.corners M)
  | true, M => M.isTangentFraming_framing.nonempty_orientation
  | false, M => ⟨M.orientation⟩

/-- **A finitary surface has finite type.**  The interior of a surface with a finite good cover
has finitely many components, each of which is a closed orientable surface less finitely many
points. -/
theorem isFiniteType_interior (M : Surface.{u} s) (h : IsFinitaryManifoldWithBoundary 2 M) :
    _root_.Surface.IsFiniteType (M.corners.interior M) := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  set N : Set M := M.corners.interior M
  have hN : IsOpen N := M.corners.isOpen_interior (n := ∞) (by simp)
  have hNP : N = {x | _root_.Surface.IsPlanarAt x} :=
    _root_.Surface.interior_eq_setOf_isPlanarAt (I := M.corners) finrank_euclideanSpace_fin
  have hcover : ∀ x : M, ∃ i, x ∈ (U i : Set M) := fun x =>
    Opens.mem_iSup.1 (hU ▸ Opens.mem_top x : x ∈ ⨆ i, U i)
  have hsc : ∀ t : Finset (Fin m), t.Nonempty → (⋂ i ∈ t, (U i : Set M)).Nonempty →
      IsSimplyConnected (N ∩ ⋂ i ∈ t, (U i : Set M)) := fun t ht hne => hNP ▸
    isSimplyConnected_setOf_isPlanarAt_inter
      (isOpen_biInter_finset fun i _ => (U i).isOpen) (hint t ht hne)
  have hsc₁ : ∀ i, (N ∩ U i).Nonempty → IsSimplyConnected (N ∩ U i) := fun i hne => by
    have := hsc {i} (Finset.singleton_nonempty i) (by simpa using hne.mono inter_subset_right)
    simpa using this
  have hsc₂ : ∀ i j, (N ∩ (U i ∩ U j : Set M)).Nonempty →
      IsSimplyConnected (N ∩ (U i ∩ U j : Set M)) := fun i j hne => by
    have := hsc {i, j} (Finset.insert_nonempty _ _)
      (by simpa using hne.mono inter_subset_right)
    simpa using this
  -- the members are second countable, so the surface is
  have : SecondCountableTopology M := by
    have : SecondCountableTopology M.model := M.corners.secondCountableTopology
    have hUo : ∀ i, SecondCountableTopology (U i : Set M) := fun i => by
      rcases (U i : Set M).eq_empty_or_nonempty with he | hne
      · have : IsEmpty (U i : Set M) := isEmpty_coe_sort.2 he
        infer_instance
      have hne' : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)).Nonempty := by simpa using hne
      have hset : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)) = U i := by simp
      have hh := hint {i} (Finset.singleton_nonempty i) hne'
      rw [hset] at hh
      rcases hh with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact e.secondCountableTopology
      · have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
        exact e.secondCountableTopology
    exact secondCountableTopology_of_countable_cover (fun i => (U i).isOpen)
      (eq_univ_of_forall fun x => mem_iUnion.2 (hcover x))
  -- the traces of the members on the interior
  let V : Fin m → Set N := fun i => Subtype.val ⁻¹' (U i : Set M)
  have hV : ∀ i, Subtype.val '' V i = N ∩ U i := fun i => Subtype.image_preimage_coe N _
  have hVU : ⋃ i, V i = univ := eq_univ_of_forall fun x => mem_iUnion.2 (hcover x)
  have hVp : ∀ i, IsPreconnected (V i) := fun i => by
    rcases (V i).eq_empty_or_nonempty with he | hne
    · rw [he]; exact isPreconnected_empty
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hV]
    exact (hsc₁ i (hV i ▸ hne.image _)).isPathConnected.isConnected.isPreconnected
  let N' : Opens M := ⟨N, hN⟩
  have : BoundarylessManifold M.corners N' :=
    ⟨fun y => M.corners.isInteriorPoint_iff_isInteriorPoint_val.2 y.2⟩
  have : LocallyConnectedSpace N := by
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2))
      (Manifold.OverVectorSpace M.corners N')
    exact (Manifold.OverVectorSpace.diffeomorph M.corners N' ∞).toHomeomorph.isOpenEmbedding
      |>.locallyConnectedSpace
  refine ⟨?_, fun x => ?_⟩
  · have : DiscreteTopology (ConnectedComponents N) :=
      ConnectedComponents.discreteTopology_iff.2 fun y => isOpen_connectedComponent
    have hfin := finite_range_of_iUnion_isPreconnected V hVU hVp
      (ConnectedComponents.mk : N → ConnectedComponents N) ConnectedComponents.continuous_coe
    rw [ConnectedComponents.surjective_coe.range_eq] at hfin
    exact Set.finite_univ_iff.1 hfin
  -- one component, as a surface without boundary
  set C : Set M := Subtype.val '' connectedComponent x with hCdef
  have hCo : IsOpen C := hN.isOpenMap_subtype_val _ isOpen_connectedComponent
  have hCN : C ⊆ N := image_subset_iff.2 fun y _ => y.2
  let W : Opens M := ⟨C, hCo⟩
  have : BoundarylessManifold M.corners W :=
    ⟨fun y => M.corners.isInteriorPoint_iff_isInteriorPoint_val.2 (hCN y.2)⟩
  have hCc : IsConnected C :=
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have : ConnectedSpace W := isConnected_iff_connectedSpace.1 hCc
  obtain ⟨o⟩ := M.nonempty_orientation
  have hsub : ∀ i, (N ∩ U i ∩ C).Nonempty → N ∩ U i ⊆ C := by
    rintro i ⟨y, ⟨hyN, hyU⟩, hyC⟩
    rw [← hV i]
    obtain ⟨z, hz, rfl⟩ := hyC
    refine image_mono ?_
    rw [connectedComponent_eq hz]
    exact (hVp i).subset_connectedComponent hyU
  let V' : Fin m → Set W := fun i => Subtype.val ⁻¹' (U i : Set M)
  have hemb : Topology.IsEmbedding (Subtype.val : W → M.carrier) := .subtypeVal
  have hV' : ∀ i, (V' i).Nonempty → Subtype.val '' V' i = N ∩ U i := by
    rintro i ⟨y, hy⟩
    have hs := hsub i ⟨y, ⟨hCN y.2, hy⟩, y.2⟩
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨hCN w.2, hw⟩, fun hz => ⟨⟨z, hs hz⟩, hz.2, rfl⟩⟩
  obtain ⟨K, hK, hkill⟩ := Topology.exists_isCompact_forall_map_homotopic_refl V'
    (fun i => (U i).isOpen.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => mem_iUnion.2 (hcover y))
    (fun i hi => by
      rw [← hemb.isSimplyConnected_image, hV' i hi]
      exact hsc₁ i (hV' i hi ▸ hi.image _))
    (fun i j hij => by
      have hi : (V' i).Nonempty := hij.mono inter_subset_left
      have hj : (V' j).Nonempty := hij.mono inter_subset_right
      have e : Subtype.val '' (V' i ∩ V' j) = N ∩ (U i ∩ U j : Set M) := by
        rw [image_inter Subtype.val_injective, hV' i hi, hV' j hj]
        ext z
        simp only [mem_inter_iff]
        tauto
      rw [hemb.isInducing.isPathConnected_iff, e]
      exact (hsc₂ i j (e ▸ hij.image _)).isPathConnected)
  obtain ⟨g, p, hgp⟩ := _root_.Surface.exists_isOfType_of_killsLoops (o.restrictOpens W) hK hkill
  exact ⟨g, p, hgp.of_homeomorph
    (Topology.IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).symm⟩

end Surface

end FactorizationHomology

end
