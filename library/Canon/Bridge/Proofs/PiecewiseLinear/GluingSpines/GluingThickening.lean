/-
A thickening of a gluing about a spine gives the space off the vertices.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.FrameOfSpine
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.FrameUnique
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GapShear
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineRealisation
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Thickening
import Canon.Lemmas.Manifold.HomeomorphPullback

/-!
# Thickenings of gluings

A gluing thickens a spine `Q` of a three-manifold complex when a compact neighbourhood of its
dual spine is embedded as a neighbourhood of `Q`, the dual spine going onto `Q`.  Then the glued
space less the vertices is the frame of the spine less its boundary, by a map which near the dual
spine is the embedding.

## Main definitions and results

* `Canon.GluingSpines.IsThickening`: such an embedded neighbourhood.
* `Canon.GluingSpines.IsThickening.exists_homeomorph`: the space off the vertices.
* `Canon.GluingSpines.IsThickening.nonempty_homeomorph`: two gluings thickening spines of one
  manifold are homeomorphic off their vertices.
* `Canon.GluingSpines.isThickening_secondWeights`: one read in the second subdivision.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : Type}
  {K : _root_.TetrahedralGluing σ} {M : SimplicialComplex ℝ E} {T D Q : Set E}

/-- A compact neighbourhood of the dual spine embedded about `Q`, the dual spine onto `Q`. -/
structure IsThickening (M : SimplicialComplex ℝ E) (Q : Set E) (f : K.space → E)
    (N : Set K.space) : Prop where
  /-- The neighbourhood is compact. -/
  isCompact : IsCompact N
  /-- The dual spine is inside it. -/
  spineSet_subset : K.spineSet ⊆ interior N
  /-- The map is continuous there. -/
  continuousOn : ContinuousOn f N
  /-- It is injective there. -/
  injOn : InjOn f N
  /-- It takes values in the complex. -/
  mapsTo : MapsTo f N M.space
  /-- The dual spine goes onto the spine. -/
  image_spineSet : f '' K.spineSet = Q
  /-- The image is a neighbourhood of the spine in the complex. -/
  image_mem_nhdsWithin : ∀ y ∈ Q, f '' N ∈ 𝓝[M.space] y

/-- Every gluing with a tetrahedron has a point on its dual spine. -/
theorem nonempty_spineSet [Nonempty σ] (K : _root_.TetrahedralGluing σ) : K.spineSet.Nonempty :=
  ⟨Quot.mk _ ⟨Classical.arbitrary σ, fun _ => 1 / 4, fun _ => by norm_num, by simp⟩,
    (K.mk_mem_spineSet_iff _).2 ⟨0, 1, by decide, rfl, fun _ => le_rfl⟩⟩

/-- Part of a thickening with no vertex is a thickening. -/
theorem IsThickening.restrict [Finite σ] {f : K.space → E} {N : Set K.space}
    (h : IsThickening M Q f N) :
    IsThickening M Q f (N ∩ K.spaceGap ⁻¹' Iic (1 / 2)) where
  isCompact := h.isCompact.inter_right (isClosed_Iic.preimage K.continuous_spaceGap)
  spineSet_subset := by
    rw [interior_inter]
    exact subset_inter h.spineSet_subset fun x hx =>
      interior_maximal (preimage_mono Iio_subset_Iic_self)
        (isOpen_Iio.preimage K.continuous_spaceGap) (by
          rw [mem_preimage, (K.spaceGap_eq_zero_iff x).2 hx, mem_Iio]; norm_num)
  continuousOn := h.continuousOn.mono inter_subset_left
  injOn := h.injOn.mono inter_subset_left
  mapsTo := h.mapsTo.mono_left inter_subset_left
  image_spineSet := h.image_spineSet
  image_mem_nhdsWithin y hy := by
    have hc : IsCompact (f '' (N ∩ K.spaceGap ⁻¹' Ici (1 / 2))) :=
      (h.isCompact.inter_right (isClosed_Ici.preimage K.continuous_spaceGap)).image_of_continuousOn
        (h.continuousOn.mono inter_subset_left)
    obtain ⟨d, hd, rfl⟩ := h.image_spineSet.superset hy
    have hdN : d ∈ N := interior_subset (h.spineSet_subset hd)
    have hn : f d ∉ f '' (N ∩ K.spaceGap ⁻¹' Ici (1 / 2)) := fun ⟨x, ⟨hxN, hx⟩, hxd⟩ => by
      rw [mem_preimage, h.injOn hxN hdN hxd, (K.spaceGap_eq_zero_iff d).2 hd, mem_Ici] at hx
      norm_num at hx
    filter_upwards [h.image_mem_nhdsWithin _ (h.image_spineSet ▸ mem_image_of_mem f hd),
      nhdsWithin_le_nhds (hc.isClosed.isOpen_compl.mem_nhds hn)] with z hz hz'
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, ⟨hx, show K.spaceGap x ≤ 1 / 2 from
      le_of_not_ge fun hg => hz' ⟨x, ⟨hx, hg⟩, rfl⟩⟩, rfl⟩

/-- **The thickened manifold**: off the vertices the gluing is the frame less its boundary, by a
map which about the dual spine is the embedding. -/
theorem IsThickening.exists_homeomorph [Finite σ] [Nonempty σ] {f : K.space → E}
    {N : Set K.space} (h : IsThickening M Q f N) (hF : IsSpineFrame M T D)
    (hQ : IsSpineRelBoundary T D Q) :
    ∃ (G : K.offVertices ≃ₜ ↥(T \ D)) (U : Set K.offVertices), IsOpen U ∧
      K.spineEnd.core ⊆ U ∧ ∀ x ∈ U, x.1 ∈ N ∧ (G x : E) = f x.1 := by
  have := K.t2Space_space
  have h' := h.restrict
  set N' := N ∩ K.spaceGap ⁻¹' Iic (1 / 2)
  have hV : N' ⊆ K.offVertices := fun x hx hv => by
    have hx2 : K.spaceGap x ≤ 1 / 2 := hx.2
    rw [(K.spaceGap_eq_one_iff x).2 hv] at hx2
    norm_num at hx2
  have hi : IsEmbedding (Subtype.val : K.offVertices → K.space) := IsEmbedding.subtypeVal
  have himg : Subtype.val '' (Subtype.val ⁻¹' N' : Set K.offVertices) = N' := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hV]
  have hcore : Subtype.val '' K.spineEnd.core = K.spineSet := by
    rw [K.core_spineEnd, Subtype.image_preimage_coe, inter_eq_right.2]
    exact (h'.spineSet_subset.trans interior_subset).trans hV
  have hne : (Subtype.val '' K.spineEnd.core).Nonempty := hcore.symm ▸ nonempty_spineSet K
  obtain ⟨G, U, hU, hcU, hUN, hG⟩ := hF.exists_homeomorph_of_thickening hQ K.spineEnd
    (g := fun x => f x.1) (N := Subtype.val ⁻¹' N')
    (image_nonempty.1 hne)
    (hi.isInducing.isCompact_iff.2 (himg.symm ▸ h'.isCompact))
    (fun x hx => preimage_interior_subset_interior_preimage continuous_subtype_val
      (h'.spineSet_subset (hcore.subset (mem_image_of_mem _ hx))))
    (h'.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
    (fun x hx y hy e => Subtype.ext (h'.injOn hx hy e))
    (fun x hx => h'.mapsTo hx)
    (by rw [← image_image f Subtype.val, hcore]; exact h.image_spineSet)
    (fun y hy => by rw [← image_image f Subtype.val, himg]; exact h'.image_mem_nhdsWithin y hy)
  exact ⟨G, U, hU, hcU, fun x hx => ⟨(hUN hx).1, hG x hx⟩⟩

/-- An embedded neighbourhood of the dual spine in the second subdivision is a thickening. -/
theorem isThickening_secondWeights [Finite σ] [DecidableEq K.secondSubdivision.Vertices]
    [Fintype K.secondSubdivision.Vertices] {φ : (K.secondSubdivision.Vertices → ℝ) → E}
    {N : Set (K.secondSubdivision.Vertices → ℝ)} (hN : IsCompact N)
    (hDN : ∀ y ∈ K.dualSpineComplex.space, N ∈ 𝓝[range K.secondWeights] y)
    (hφc : ContinuousOn φ N) (hφi : InjOn φ N) (hφM : MapsTo φ (N ∩ range K.secondWeights) M.space)
    (hφQ : φ '' K.dualSpineComplex.space = Q)
    (hφN : ∀ y ∈ Q, φ '' (N ∩ range K.secondWeights) ∈ 𝓝[M.space] y) :
    IsThickening M Q (φ ∘ K.secondWeights) (K.secondWeights ⁻¹' N) where
  isCompact := by
    have := K.compactSpace_space
    exact (hN.isClosed.preimage K.continuous_secondWeights).isCompact
  spineSet_subset x hx := mem_interior_iff_mem_nhds.2 <|
    (tendsto_nhdsWithin_iff.2 ⟨K.continuous_secondWeights.continuousAt,
      Filter.Eventually.of_forall fun z => mem_range_self z⟩)
      (hDN _ ((K.secondWeights_mem_dualSpineComplex_iff x).2 hx))
  continuousOn := hφc.comp K.continuous_secondWeights.continuousOn fun _ hx => hx
  injOn x hx y hy h := K.injective_secondWeights (hφi hx hy h)
  mapsTo x hx := hφM ⟨hx, mem_range_self x⟩
  image_spineSet := by
    rw [image_comp, K.isSpineRealisation_secondWeights.image_eq, hφQ]
  image_mem_nhdsWithin y hy := by
    rw [image_comp, image_preimage_eq_inter_range]
    exact hφN y hy

variable [FiniteDimensional ℝ E] [DecidableEq E]

/-- Off the vertices a thickening gluing has charts in space. -/
theorem IsThickening.nonempty_chartedSpace [Finite σ] [Nonempty σ] {f : K.space → E}
    {N : Set K.space} (h : IsThickening M Q f N) (hM : M.IsCombinatorialManifoldWithBoundary 3)
    (hQ : IsSpine M Q) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) K.offVertices) := by
  obtain ⟨_, -, hF, -, hQT, -⟩ := exists_spineFrame hQ
  obtain ⟨G, -⟩ := h.exists_homeomorph hF hQT
  obtain ⟨_⟩ := hF.nonempty_chartedSpace hM
  exact ⟨G.chartedSpacePullback⟩

/-- **One manifold, one space off the vertices**: gluings thickening two spines of a connected
manifold are homeomorphic off their vertices. -/
theorem IsThickening.nonempty_homeomorph [Finite σ] [Nonempty σ] {τ : Type} [Finite τ]
    [Nonempty τ] {L : _root_.TetrahedralGluing τ} {Q' : Set E} {f : K.space → E} {N : Set K.space}
    {f' : L.space → E} {N' : Set L.space} (h : IsThickening M Q f N)
    (h' : IsThickening M Q' f' N') (hM : M.IsCombinatorialManifoldWithBoundary 3)
    (hc : IsConnected M.space) (hQ : IsSpine M Q) (hQ' : IsSpine M Q') :
    Nonempty (K.offVertices ≃ₜ L.offVertices) := by
  obtain ⟨_, -, hF, -, hQT, -, hcase⟩ := exists_spineFrame hQ
  obtain ⟨_, -, hF', -, hQT', -, hcase'⟩ := exists_spineFrame hQ'
  obtain ⟨G, -⟩ := h.exists_homeomorph hF hQT
  obtain ⟨G', -⟩ := h'.exists_homeomorph hF' hQT'
  obtain ⟨e⟩ := nonempty_homeomorph_frames hM hc hF hQT hcase hF' hQT' hcase'
  exact ⟨(G.trans e).trans G'.symm⟩

end Canon.GluingSpines
