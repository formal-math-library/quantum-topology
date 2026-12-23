/-
Engulfing of sets of dimension two in dimension five.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Arcs
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.OneMove

/-!
# Engulfing in dimension five

A compact set of dimension two in a piecewise-linear manifold of dimension five that can be deformed
into an open set `U` is contained in the image of `U` under a homeomorphism.  For `U` can be pushed
back along the deformation, after it has swallowed the finitely many arcs that lie in the way of
each move.

## Main results

* `KirbySiebenmann.hasMoves_of_isPathCompressible`: moves in charts lead back to engulfed sets.
* `KirbySiebenmann.exists_homeo_subset_image`: the engulfing theorem.
-/

open Set Metric Topology PLBlob PLTopology

namespace KirbySiebenmann

variable {W : Manifold 5} {O U : Set W}

/-- If paths in `O` can be deformed into `U`, then moves of a set of dimension two in charts lead
back to engulfed sets. -/
theorem hasMoves_of_isPathCompressible (hO : IsOpen O) (hrim : Disjoint O W.rim) (hU : IsOpen U)
    (hOU : IsPathCompressible O U) {P : Set (Fin W.ambientDim → ℝ)} [CompactSpace P]
    (hP : IsThin 2 P) (A : Set P) : HasMoves (PLCube.toChart (O := O)) A (plEmbeddings W P A)
      {f | IsEngulfed O U (range f)} := by
  intro c f hf f' v K hK hff' hA hfK hfK' hv N hN
  obtain ⟨g, hg, Γ, u, hΓ, -, hΓ1, hΓ2, hpush⟩ := exists_move c hf hK hff' hA hfK hfK' hv hN
    (hP.mono (Subtype.coe_image_subset P Aᶜ)) hP (by norm_num)
  refine ⟨g, hg, fun hgU => ?_⟩
  have hg2 : IsThin 2 (Subtype.val '' range g) := by
    obtain ⟨G, hG⟩ := exists_extension g
    have hGP : IsPLOn G P := isPLOn_of_isCompact (isCompact_iff_compactSpace.2 ‹_›)
      ((isPL_iff_isPLOn hG).1 hg.1.1)
    refine (hP.image hGP).mono ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, x.2, hG x⟩
  -- the arcs are swallowed one after the other
  obtain ⟨k, hk, D, hDO, hD, hkD⟩ := hgU.union_segments hO hrim hU hOU (fun Q hQ hQ2 B hB =>
    have := isCompact_iff_compactSpace.1 hQ
    hasMoves_of_isThin hU hB hQ2 (by norm_num)) (isCompact_range (map_continuous g)) hg2 c hΓ hΓ1
    hΓ2
  obtain ⟨h, hh, C, hCO, hC, hhC⟩ := hpush (k '' U) (k.toHomeomorph.isOpenMap U hU)
    (subset_union_left.trans hk) fun γ hγ r hr =>
      hk (.inr (mem_iUnion₂.2 ⟨γ, hγ, mem_image_of_mem _ hr⟩))
  exact (IsEngulfed.of_mapsTo ⟨k, subset_rfl, D, hDO, hD, hkD⟩ (mapsTo_range_iff.2 hh) hCO hC hhC :)

/-- **Engulfing.**  A compact set of dimension two that can be deformed into `U`, with moving points
only in the open set `O` off the boundary, is contained in the image of `U` under a piecewise-linear
homeomorphism that is the identity off a compact subset of `O`. -/
theorem exists_homeo_subset_image {X X₁ : Set W} (hO : IsOpen O) (hrim : Disjoint O W.rim)
    (hU : IsOpen U) (hOU : IsPathCompressible O U) (hX : IsCompact X)
    (hthin : IsThin 2 (Subtype.val '' X)) (hX₁ : IsCompact X₁) (F : C(unitInterval × X, W))
    (hF₀ : ∀ x, F (0, x) = x) (hF₁ : ∀ x, F (1, x) ∈ U)
    (hin : ∀ t, ∀ x : X, x.1 ∈ X₁ → F (t, x) ∈ O)
    (hout : ∀ t, ∀ x : X, x.1 ∉ X₁ → F (t, x) = x) :
    ∃ h : W.Homeo W, X ⊆ h '' U ∧ ∃ C ⊆ O, IsCompact C ∧ ∀ x ∉ C, h x = x := by
  have : CompactSpace (Subtype.val '' X) :=
    isCompact_iff_compactSpace.1 (hX.image continuous_subtype_val)
  exact IsEngulfed.of_homotopy hO hrim hX hX₁.isClosed
    (hasMoves_of_isPathCompressible hO hrim hU hOU hthin _) hU
    ⟨.refl _, fun x hx => ⟨x, hx, rfl⟩, ∅, empty_subset _, isCompact_empty, fun _ _ => rfl⟩
    F hF₀ hF₁ hin hout

end KirbySiebenmann
