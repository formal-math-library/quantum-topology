import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs


noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Boundary


lemma circ_range :
    range (fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ).toFun) =
      ⋃ s ∈ (stdSimplexBoundary 2).faces,
        convexHull ℝ ((Finsupp.lcoeFun : (Fin (2 + 1) →₀ ℝ) →ₗ[ℝ] _) '' (s : Set _)) := by
  have : range (fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ).toFun) =
      (Finsupp.lcoeFun : (Fin (2 + 1) →₀ ℝ) →ₗ[ℝ] _) '' (stdSimplexBoundary 2).space := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  rw [this, SimplicialComplex.space, image_iUnion₂]
  simp only [LinearMap.image_convexHull]

lemma circ_compact : CompactSpace stdPLCircle := by
  have hind : IsInducing (fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ).toFun) := ⟨rfl⟩
  rw [← isCompact_univ_iff, hind.isCompact_iff, image_univ, circ_range]
  have hfin : (stdSimplexBoundary 2).faces.Finite :=
    (Set.toFinite {s : Finset (Fin (2 + 1)) | s.Nonempty ∧ s ≠ Finset.univ}).image _
  exact hfin.isCompact_biUnion fun s _ =>
    (s.finite_toSet.image (Finsupp.lcoeFun : (Fin (2 + 1) →₀ ℝ) →ₗ[ℝ] _)).isCompact_convexHull ℝ


lemma param_idx (Y : ExtendedSurface) {i k : Y.boundaryIndex} {s t : stdPLCircle}
    (h : Y.param i s = Y.param k t) : i = k := by
  by_contra hne
  exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨s, rfl⟩ ⟨t, h.symm⟩

lemma exists_relInt (Y : ExtendedSurface) (x : Y.pl.complex.space) :
    ∃ s ∈ Y.pl.complex.faces, (x : EuclideanSpace ℝ (Fin Y.pl.N)) ∈ relInt s := by
  classical
  have hex : ∃ k, ∃ s ∈ Y.pl.complex.faces, s.card = k ∧
      (x : EuclideanSpace ℝ (Fin Y.pl.N)) ∈ convexHull ℝ (s : Set _) := by
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 x.2
    exact ⟨_, s, hs, rfl, hx⟩
  obtain ⟨s, hs, hcard, hx⟩ := Nat.find_spec hex
  refine ⟨s, hs, hx, fun t hts hxt => ?_⟩
  have htne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp at hxt
  have ht : t ∈ Y.pl.complex.faces := Y.pl.complex.down_closed hs hts.subset htne
  have h1 := Nat.find_min' hex ⟨t, ht, rfl, hxt⟩
  have h2 := Finset.card_lt_card hts
  omega

lemma bd_iff (h1 : FaceCard) (h2 : BdFace 3) (h3 : BdFace 2) (h4 : BdVtxS) (h5 : BdVtxB)
    (Y : ExtendedSurface) (x : Y.pl.complex.space) :
    (x : EuclideanSpace ℝ (Fin Y.pl.N)) ∈ (Y.pl.complex.boundary 2).space ↔ Bd x := by
  obtain ⟨s, hs, hx⟩ := exists_relInt Y x
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simpa using hx.1
  have hle := h1 Y s hs
  have hpos := hne.card_pos
  interval_cases hc : s.card
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
    have hxv : (x : EuclideanSpace ℝ (Fin Y.pl.N)) = v := by
      simpa using hx.1
    have hv : v ∈ Y.pl.complex.vertices := hs
    rcases Y.pl.isCombinatorialManifoldWithBoundary.2 v hv with hS | hB
    · obtain ⟨hb, hv'⟩ := h4 Y v hv hS x hxv
      rw [hxv]
      exact iff_of_false hv' hb
    · obtain ⟨hb, hv'⟩ := h5 Y v hv hB x hxv
      rw [hxv]
      exact iff_of_true hv' hb
  · exact (h3 Y s hs hc x hx).symm
  · exact (h2 Y s hs hc x hx).symm



def seams (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) : Set Y.carrier :=
  ⋃ k, ⋃ (_ : τ k ≠ k), range (Y.param k)

lemma seams_closed (h8 : SurfTop) (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) :
    IsClosed (seams Y τ) := by
  have := circ_compact
  obtain ⟨_, _, _, _, hc⟩ := h8 Y
  exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
    (isCompact_range (hc k)).isClosed

lemma mem_seams_of_rel {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {u u' : Y.carrier}
    (h : Y.GluingRel τ u u') : u ∈ seams Y τ := by
  obtain ⟨k, hk, s, t, -, rfl, -⟩ := h
  exact mem_iUnion₂.2 ⟨k, hk.1, s, rfl⟩

lemma eq_of_not_seams (h7 : Fibre) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    (hτ : Function.Involutive τ) {u u' : Y.carrier} (hu : u ∉ seams Y τ)
    (h : Y.gluingMap τ u = Y.gluingMap τ u') : u = u' :=
  ((h7 Y τ hτ u u').1 h).resolve_right fun hr => hu (mem_seams_of_rel hr)

lemma isOpenEmbedding_off (h7 : Fibre) (h8 : SurfTop) {Y : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} (hτ : Function.Involutive τ) {Z : ExtendedSurface}
    (e : Z.carrier ≃ₜ Y.GluedSpace τ) :
    IsOpenEmbedding fun u : ((seams Y τ)ᶜ : Set Y.carrier) => e.symm (Y.gluingMap τ u) := by
  have hSc : IsOpen (seams Y τ)ᶜ := (seams_closed h8 Y τ).isOpen_compl
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact e.symm.continuous.comp ((Y.gluingMap τ).continuous.comp continuous_subtype_val)
  · intro u u' huu
    exact Subtype.ext (eq_of_not_seams h7 hτ u.2 (e.symm.injective huu))
  · intro V hV
    have hV' : IsOpen (Subtype.val '' V) := hSc.isOpenMap_subtype_val V hV
    have hq : IsOpen (Y.gluingMap τ '' (Subtype.val '' V)) := by
      rw [isOpen_coinduced]
      convert hV' using 1
      ext u
      constructor
      · rintro ⟨v, ⟨w, hw, rfl⟩, hwu⟩
        rw [← eq_of_not_seams h7 hτ w.2 hwu]
        exact ⟨w, hw, rfl⟩
      · intro hu
        exact ⟨u, hu, rfl⟩
    have := e.symm.isOpenMap _ hq
    rwa [image_image, image_image] at this

end Boundary

open DijkgraafWitten.Boundary

namespace Boundary
theorem bdryTop (h1 : FaceCard) (h2 : BdFace 3) (h3 : BdFace 2) (h4 : BdVtxS) (h5 : BdVtxB)
    (h6 : BdLocal) : BdryTop := by
  intro Y y
  have hy : (∃ i, y ∈ range (Y.param i)) ↔ y ∈ ⋃ i, range (Y.param i) := mem_iUnion.symm
  rw [hy, Y.iUnion_range_param]
  have hB : Bd y ↔ Bd (Y.pl.homeo.symm y) := by
    have := h6 _ _ _ Y.pl.homeo.isOpenEmbedding (Y.pl.homeo.symm y)
    rwa [Homeomorph.apply_symm_apply] at this
  rw [hB, ← bd_iff h1 h2 h3 h4 h5 Y]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Homeomorph.symm_apply_apply]
  · intro h
    exact ⟨_, h, Homeomorph.apply_symm_apply _ _⟩
end Boundary

namespace Boundary
theorem homeoBdry (h : BdryTop) (h6 : BdLocal) : HomeoBdry := by
  intro Y₁ Y₂ f hf j
  have hb : Bd (Y₂.param j (vtx 0)) := (h Y₂ _).1 ⟨j, vtx 0, rfl⟩
  have hb' : Bd (f.symm (Y₂.param j (vtx 0))) :=
    (h6 _ _ _ f.symm.isOpenEmbedding _).2 hb
  obtain ⟨i, s, hs⟩ := (h Y₁ _).2 hb'
  obtain ⟨j', hj'⟩ := hf i
  have hjj : j' = j := by
    refine param_idx Y₂ (s := s) (t := vtx 0) ?_
    rw [← hj', hs, Homeomorph.apply_symm_apply]
  subst hjj
  exact ⟨i, fun t => by rw [← hj', Homeomorph.symm_apply_apply]⟩
end Boundary

namespace Boundary
theorem glueBdry (h : BdryTop) (h6 : BdLocal) (h7 : Fibre) (h8 : SurfTop) : GlueBdry := by
  intro Y τ Z e he i hi
  have hSc : IsOpen (seams Y τ)ᶜ := (seams_closed h8 Y τ).isOpen_compl
  have hy : Y.param i (vtx 0) ∉ seams Y τ := by
    intro hmem
    obtain ⟨k, hk, s, hs⟩ := mem_iUnion₂.1 hmem
    obtain rfl := param_idx Y hs
    exact hk hi
  have hb : Bd (Y.param i (vtx 0)) := (h Y _).1 ⟨i, vtx 0, rfl⟩
  have hb1 : Bd (⟨_, hy⟩ : ((seams Y τ)ᶜ : Set Y.carrier)) :=
    (h6 _ _ _ hSc.isOpenEmbedding_subtypeVal _).1 hb
  have hb2 := (h6 _ _ _ (isOpenEmbedding_off h7 h8 he.1 e) _).2 hb1
  obtain ⟨j, t₁, ht₁⟩ := (h Z _).2 hb2
  obtain ⟨i', hi', hj⟩ := he.2.2.2.2 j
  have h1 : Y.gluingMap τ (Y.param i' t₁) = Y.gluingMap τ (Y.param i (vtx 0)) := by
    rw [← hj, ht₁]
    exact e.apply_symm_apply _
  have h2 : Y.param i' t₁ = Y.param i (vtx 0) := by
    rcases (h7 Y τ he.1 _ _).1 h1 with h2 | hr
    · exact h2
    · obtain ⟨k, hk, s, t, -, hks, -⟩ := hr
      obtain rfl := param_idx Y hks
      exact absurd hi' hk.1
  obtain rfl := param_idx Y h2
  exact ⟨j, hj⟩

end Boundary

end DijkgraafWitten
