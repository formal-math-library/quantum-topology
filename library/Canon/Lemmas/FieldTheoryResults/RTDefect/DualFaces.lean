/-
The faces of a graph dual to a triangulation of a surface are discs.
-/
import Canon.Lemmas.Gauge.CellTorsion.PotentialFrames
import Canon.Lemmas.Port.Manifold.Surface.DiscNeighbourhood
import Canon.Lemmas.Port.Manifold.Surface.OpenPlane
import Canon.Lemmas.Surface.PlaneDiscs
import Canon.Lemmas.FieldTheoryResults.RTDefect.DualFaces.Corners

/-!
# The faces of a dual graph are discs

In a closed surface with a triangulation let a closed set avoid the vertices, meet each edge once
and each triangle in a connected set.  A component of its complement lies in the open star of a
vertex, which is a plane; there the set together with the outside of the star is connected, so
the component is a disc.

Route: separation of the corners by crossing paths in a triangle (`DualFaces.Corners`); the open
star is a plane, being simply connected and not compact; a bounded plane domain with connected
complement is a disc.

## Main results

* `FieldTheoryResults.RTDefect.nonempty_connectedComponentIn_compl_homeomorph`: the faces are planes.
-/

open Set Metric Topology AbstractSimplicialComplex

namespace FieldTheoryResults.RTDefect.DualFaces

/-- The outside of a disc is connected. -/
theorem isPreconnected_compl_ball : IsPreconnected (ball (0 : ℂ) 1)ᶜ := by
  have h : (ball (0 : ℂ) 1)ᶜ =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) '' Ici 1 ×ˢ univ := by
    refine Set.ext fun z => ⟨fun hz => ⟨(‖z‖, Complex.arg z), ⟨?_, trivial⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩, ?_⟩
    · simpa using hz
    · rintro ⟨⟨r, a⟩, ⟨hr, -⟩, rfl⟩
      have hr' : (1 : ℝ) ≤ r := hr
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (zero_le_one.trans hr')] using hr'
  rw [h]
  exact (isPreconnected_Ici.prod isPreconnected_univ).image _ (by fun_prop)

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The coordinates of a point of a triangulated space. -/
abbrev coords (y : X) : Fin T.numVertices → ℝ :=
  (T.toHomeomorph.symm y).1

/-- The coordinates embed the space. -/
theorem isEmbedding_coords : IsEmbedding (coords T) :=
  IsEmbedding.subtypeVal.comp T.toHomeomorph.symm.isEmbedding

/-- The coordinates of a simplex fill its closed face. -/
theorem image_coords_inter_simplex (S : Set X) {s : Finset (Fin T.numVertices)} :
    coords T '' (S ∩ T.simplex s) = coords T '' S ∩ closedFace s := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, w, hw, rfl⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hy, by simpa [coords] using hw⟩
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨y, ⟨hy, _, hz, T.toHomeomorph.apply_symm_apply y⟩, rfl⟩

end DualFaces

open DualFaces

/-- **The faces of a dual graph are planes.**  Off a closed set that avoids the vertices, meets
every edge once and every triangle in a connected set, every component is a plane. -/
theorem nonempty_connectedComponentIn_compl_homeomorph {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hX : Port.HasPlaneCharts X) (T : TriangulationB X)
    (hpure : ∀ s ∈ T.faces, ∃ t ∈ T.faces, s ⊆ t ∧ t.card = 3) {S : Set X} (hS : IsClosed S)
    (hvert : ∀ v, Disjoint S (T.simplex {v}))
    (hedge : ∀ s ∈ T.faces, s.card = 2 → ∃! y, y ∈ S ∩ T.simplex s)
    (hconn : ∀ t ∈ T.faces, t.card = 3 → IsPreconnected (S ∩ T.simplex t)) {x : X} (hx : x ∉ S) :
    Nonempty (connectedComponentIn Sᶜ x ≃ₜ ℝ × ℝ) := by
  have hemb := isEmbedding_coords T
  have hZ : IsClosed (coords T '' S) := (hS.isCompact.image hemb.continuous).isClosed
  set C := connectedComponentIn Sᶜ x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  obtain ⟨v, -, hv⟩ := exists_forall_ne_zero (F := T.faces) (Z := coords T '' S) hpure
    (fun t ht s hs hne => T.down_closed t ht s hs hne) hZ (fun w hw => by
      obtain ⟨y, hy, e⟩ := hw
      refine (hvert w).notMem_of_mem_left hy ⟨_, ?_, T.toHomeomorph.apply_symm_apply y⟩
      show coords T y ∈ closedFace {w}
      rw [e]
      exact single_mem_closedFace (Finset.mem_singleton_self w))
    (fun s hs h2 => by
      obtain ⟨y, hy, huniq⟩ := hedge s hs h2
      rw [← image_coords_inter_simplex T S]
      refine ⟨_, mem_image_of_mem _ hy, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      rw [huniq y' hy'])
    (fun t ht h3 => image_coords_inter_simplex T S ▸
      (hconn t ht h3).image _ hemb.continuous.continuousOn)
    (isPreconnected_connectedComponentIn.image (coords T) hemb.continuous.continuousOn)
    (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨(T.toHomeomorph.symm y).2, fun h => connectedComponentIn_subset _ _ hy ?_⟩
      exact (hemb.injective.mem_set_image).1 h)
    ⟨_, mem_image_of_mem _ hxC⟩
  -- the open star is a plane
  let st : Set X := {y | coords T y v ≠ 0}
  have hst : IsOpen st :=
    isOpen_ne.preimage ((continuous_apply v).comp hemb.continuous)
  have hsimp : SimplyConnectedSpace st := by
    have h := Gauge.IsReidemeisterTorsion.isSimplyConnected_openStarB_singleton T v
    have e : Gauge.IsReidemeisterTorsion.openStarB T {v} = st := by
      ext y
      simp [Gauge.IsReidemeisterTorsion.openStarB, Homeomorph.image_eq_preimage_symm, st, coords]
    rw [e] at h
    exact h.simplyConnectedSpace
  have hnc : ¬ CompactSpace st := fun h => by
    have hcl : IsClosed st := (isCompact_iff_compactSpace.2 h).isClosed
    obtain ⟨t, ht, hvt, h3⟩ := hpure {v} (T.singleton_mem v)
    rw [Finset.singleton_subset_iff] at hvt
    obtain ⟨w, hwt, hwv⟩ : ∃ w ∈ t, w ≠ v := Finset.exists_mem_ne (by omega) v
    have hseg : segment ℝ (Pi.single v 1 : Fin T.numVertices → ℝ) (Pi.single w 1) ⊆
        range (coords T) := fun z hz =>
      ⟨T.toHomeomorph ⟨z, mem_iUnion₂.2 ⟨t, ht, (convex_closedFace t).segment_subset
        (single_mem_closedFace hvt) (single_mem_closedFace hwt) hz⟩⟩, by simp [coords]⟩
    have hA : IsPreconnected (coords T ⁻¹' segment ℝ (Pi.single v 1) (Pi.single w 1)) := by
      rw [← hemb.isInducing.isPreconnected_image, image_preimage_eq_of_subset hseg]
      exact (convex_segment _ _).isPreconnected
    obtain ⟨a, ha⟩ := hseg (left_mem_segment ℝ _ _)
    obtain ⟨b, hb⟩ := hseg (right_mem_segment ℝ _ _)
    have hbst : b ∈ st := hA.subset_isClopen ⟨hcl, hst⟩
      ⟨a, by rw [mem_preimage, ha]; exact left_mem_segment ℝ _ _,
        show coords T a v ≠ 0 by rw [ha]; simp⟩
      (show coords T b ∈ segment ℝ _ _ by rw [hb]; exact right_mem_segment ℝ _ _)
    exact hbst (by rw [hb]; simp [hwv.symm])
  have : SecondCountableTopology X := hemb.isInducing.secondCountableTopology
  have : LocallyCompactSpace st := hst.locallyCompactSpace
  obtain ⟨h⟩ := (hX.subtype hst).nonempty_homeomorph_complex hnc
  let ψ : st → ℂ := fun y => (Homeomorph.unitBall (h.symm y) : ball (0 : ℂ) 1)
  have hψ : IsOpenEmbedding ψ := isOpen_ball.isOpenEmbedding_subtypeVal.comp
    (h.symm.trans Homeomorph.unitBall).isOpenEmbedding
  have hψr : range ψ = ball 0 1 := Subset.antisymm
    (range_subset_iff.2 fun y => (Homeomorph.unitBall (h.symm y)).2)
    fun z hz => ⟨h (Homeomorph.unitBall.symm ⟨z, hz⟩), by simp [ψ]⟩
  -- the set and the outside of the star are connected
  set F : Set ℂ := (ψ '' (Subtype.val ⁻¹' Sᶜ))ᶜ with hFdef
  have hF : IsClosed F :=
    (hψ.isOpenMap _ (hS.isOpen_compl.preimage continuous_subtype_val)).isClosed_compl
  have hB₀ : (ball (0 : ℂ) 1)ᶜ ⊆ F :=
    compl_subset_compl.2 ((image_subset_range _ _).trans hψr.subset)
  have key : ∀ u w : Set ℂ, IsClosed u → IsClosed w → F ⊆ u ∪ w → F ∩ (u ∩ w) = ∅ →
      (ball (0 : ℂ) 1)ᶜ ⊆ u → F ∩ w = ∅ := by
    intro u w hu hw hcov hdisj hball
    have hBr : F ∩ w ⊆ range ψ := fun z hz => by
      rw [hψr]
      by_contra hz'
      exact eq_empty_iff_forall_notMem.1 hdisj z ⟨hz.1, hball hz', hz.2⟩
    have hBc : IsCompact (F ∩ w) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hF.inter hw) ((hBr.trans hψr.subset).trans ball_subset_closedBall)
    set B : Set X := Subtype.val '' (ψ ⁻¹' (F ∩ w))
    have hB : IsClosed B := by
      refine (IsCompact.image ?_ continuous_subtype_val).isClosed
      rw [hψ.isInducing.isCompact_iff, image_preimage_eq_of_subset hBr]
      exact hBc
    set O : Set X := Subtype.val '' (ψ ⁻¹' uᶜ)
    have hO : IsOpen O := hst.isOpenMap_subtype_val _ (hu.isOpen_compl.preimage hψ.continuous)
    have hBS : ∀ y ∈ B, y ∈ S ∧ y ∈ st ∧ y ∈ O := by
      rintro _ ⟨⟨y, hy⟩, hyB, rfl⟩
      refine ⟨by_contra fun hyS => hyB.1 ⟨⟨y, hy⟩, hyS, rfl⟩, hy, ⟨y, hy⟩, fun hyu => ?_, rfl⟩
      exact eq_empty_iff_forall_notMem.1 hdisj _ ⟨hyB.1, hyu, hyB.2⟩
    have hOB : ∀ y ∈ S, y ∈ O → y ∈ B := by
      rintro _ hyS ⟨⟨y, hy⟩, hyu, rfl⟩
      have hyF : ψ ⟨y, hy⟩ ∈ F := by
        rintro ⟨y', hy', e⟩
        rw [hψ.injective e] at hy'
        exact hy' hyS
      exact ⟨⟨y, hy⟩, ⟨hyF, (hcov hyF).resolve_left hyu⟩, rfl⟩
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨⟨y, hy⟩, rfl⟩ := hBr hz
    have hyB : y ∈ B := ⟨⟨y, hy⟩, hz, rfl⟩
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm y).2
    obtain ⟨t, ht, hst', h3⟩ := hpure s hs
    have hyt : y ∈ S ∩ T.simplex t :=
      ⟨(hBS y hyB).1, _, closedFace_mono hst' hys, T.toHomeomorph.apply_symm_apply y⟩
    -- the triangle meets the set outside the star
    have hvt : v ∈ t := mem_of_mem_closedFace_of_ne_zero (closedFace_mono hst' hys) hy
    obtain ⟨z', hz', -⟩ := hedge (t.erase v)
      (T.down_closed t ht _ (Finset.erase_subset v t)
        (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hvt, h3]; omega)))
      (by rw [Finset.card_erase_of_mem hvt, h3])
    have hz't : z' ∈ S ∩ T.simplex t :=
      ⟨hz'.1, image_mono (preimage_mono (closedFace_mono (Finset.erase_subset v t))) hz'.2⟩
    have hz'v : coords T z' v = 0 := by
      obtain ⟨q, hq, rfl⟩ := hz'.2
      simpa [coords] using hq.2 v (Finset.notMem_erase v t)
    have hcov' : S ∩ T.simplex t ⊆ B ∪ Oᶜ := fun q hq =>
      (em (q ∈ O)).imp (hOB q hq.1) id
    obtain ⟨q, -, hqB, hqO⟩ := isPreconnected_closed_iff.1 (hconn t ht h3) B Oᶜ hB
      hO.isClosed_compl hcov' ⟨y, hyt, hyB⟩ ⟨z', hz't, fun hO' =>
        (hBS z' (hOB z' hz't.1 hO')).2.1 hz'v⟩
    exact hqO (hBS q hqB).2.2
  have hFc : IsPreconnected F := isPreconnected_closed_iff.2 fun u w hu hw hcov hnu hnw => by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_compl_ball u w hu hw
        (hB₀.trans hcov) (eq_empty_of_forall_notMem fun z hz =>
          eq_empty_iff_forall_notMem.1 hne z ⟨hB₀ hz.1, hz.2⟩) with h₁ | h₁
    · exact hnw.ne_empty (key u w hu hw hcov hne h₁)
    · exact hnu.ne_empty (key w u hw hu (union_comm u w ▸ hcov) (inter_comm u w ▸ hne) h₁)
  -- the component in the plane
  have hCst : C ⊆ st := fun y hy => hv _ (mem_image_of_mem _ hy)
  set Ω : Set ℂ := ψ '' (Subtype.val ⁻¹' C)
  have hCsub : C ⊆ range (Subtype.val : st → X) := fun y hy => ⟨⟨y, hCst hy⟩, rfl⟩
  have hP : IsPreconnected (Subtype.val ⁻¹' C : Set st) := by
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hCsub]
    exact isPreconnected_connectedComponentIn
  have hxΩ : ψ ⟨x, hCst hxC⟩ ∈ Ω := ⟨⟨x, hCst hxC⟩, hxC, rfl⟩
  have hΩeq : Ω = connectedComponentIn Fᶜ (ψ ⟨x, hCst hxC⟩) := by
    refine Subset.antisymm ((hP.image ψ hψ.continuous.continuousOn).subset_connectedComponentIn
      hxΩ (by rw [hFdef, compl_compl]; exact image_mono (preimage_mono
        (connectedComponentIn_subset _ _)))) fun z hz => ?_
    set D := connectedComponentIn Fᶜ (ψ ⟨x, hCst hxC⟩)
    have hDr : D ⊆ range ψ := (connectedComponentIn_subset _ _).trans
      (by rw [hFdef, compl_compl]; exact image_subset_range _ _)
    have hD : IsPreconnected (ψ ⁻¹' D) := by
      rw [← hψ.isInducing.isPreconnected_image, image_preimage_eq_of_subset hDr]
      exact isPreconnected_connectedComponentIn
    obtain ⟨⟨y, hy⟩, rfl⟩ := hDr hz
    refine ⟨⟨y, hy⟩, (hD.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (x := x) ⟨⟨x, hCst hxC⟩, mem_connectedComponentIn ?_, rfl⟩ ?_ ⟨⟨y, hy⟩, hz, rfl⟩, rfl⟩
    · rw [hFdef, compl_compl]
      exact ⟨_, hx, rfl⟩
    · rintro _ ⟨⟨q, hq⟩, hqD, rfl⟩
      obtain ⟨q', hq', e⟩ := (compl_compl (ψ '' (Subtype.val ⁻¹' Sᶜ))).subset
        (connectedComponentIn_subset _ _ hqD)
      rw [hψ.injective e] at hq'
      exact hq'
  obtain ⟨η, hη, hηr⟩ := Surface.exists_isOpenEmbedding_range_eq (Ω := Ω)
    (hΩeq ▸ hF.isOpen_compl.connectedComponentIn)
    ⟨⟨_, hxΩ⟩, hP.image ψ hψ.continuous.continuousOn⟩
    (isBounded_ball.subset ((image_subset_range _ _).trans hψr.subset))
    (by
      rw [hΩeq]
      exact Surface.isPreconnected_compl_connectedComponentIn hF hFc
        ⟨2, hB₀ (by simp)⟩ _)
  let e₁ : (Subtype.val ⁻¹' C : Set st) ≃ₜ Ω :=
    (hψ.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr (by
      rw [range_comp, Subtype.range_coe]))
  let e₂ : (Subtype.val ⁻¹' C : Set st) ≃ₜ C :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by
        rw [range_comp, Subtype.range_coe, image_preimage_eq_of_subset hCsub]))
  exact ⟨((e₂.symm.trans e₁).trans ((hη.isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr hηr)).symm).trans Complex.equivRealProdCLM.toHomeomorph⟩

end FieldTheoryResults.RTDefect
