/-
Points of the exterior of a knot moved inside all its fillings at once.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TrivialFilling
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Port.Manifold.Supported.Diffeomorph

/-!
# Moving a point of the exterior inside the fillings

A diffeomorphism of the complement of a knot with compact support extends by the identity to every
filling.  So one such diffeomorphism, which may fix a tube of the knot, brings a point of the
exterior to another one and carries diagrams on one surface in the complement to diagrams with a
prescribed basepoint in all the fillings at once.

## Main results

* `FloerAnalysis.Surgery.Filling.exists_diffeomorph_extend`: the extension.
* `FloerAnalysis.Surgery.exists_diffeomorph_apply_eq`: the motion of the point.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FloerAnalysis.Surgery

universe w

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {p q r s : ℤ}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **A compactly supported motion of the complement extends to a filling** by the identity,
preserving its orientation if it preserves every orientation of the complement. -/
theorem Filling.exists_diffeomorph_extend (FF : Filling oY T p q r s M oM) [Nonempty K.complement]
    (g : K.complement ≃ₘ⟮𝓡 3, 𝓡 3⟯ K.complement)
    (hgo : ∀ o : Manifold.Orientation (𝓡 3) K.complement, o.Preserves o g) {C : Set K.complement}
    (hC : IsCompact C) (hgC : ∀ x, x ∉ C → g x = x) :
    ∃ Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧
      (∀ x : K.complement, Ψ (FF.extend x) = FF.extend (g x : Y)) ∧
      ∀ z ∉ range FF.e, Ψ z = z := by
  obtain ⟨oU, -, hU⟩ := FF.orientation
  have hd : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) FF.e x) := fun x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hU x)
  obtain ⟨Φ, -, hΦ, -, hout⟩ := Port.exists_diffeomorph_extend (P := ℝ) (J := 𝓡 3) (I := 𝓡 3)
    FF.isOpenEmbedding FF.contMDiff_e hd (g := fun _ => g) (g.contMDiff.comp contMDiff_snd)
    (fun _ => g.bijective)
    (fun _ x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo oU x)) hC
    fun _ x hx => hgC x hx
  refine ⟨Φ 0, fun y => ?_, fun x => by rw [FF.extend_apply, FF.extend_apply, hΦ],
    fun z hz => hout 0 z fun h => hz (image_subset_range _ _ h)⟩
  by_cases hy : y ∈ range FF.e
  · obtain ⟨x, rfl⟩ := hy
    have he : MDifferentiableAt (𝓡 3) (𝓡 3) FF.e x := FF.contMDiff_e.mdifferentiableAt (by simp)
    have h : oU.PreservesAt oM (⇑(Φ 0) ∘ FF.e) x :=
      (Manifold.Orientation.PreservesAt.comp (hU (g x)) (hgo oU x)
        (FF.contMDiff_e.mdifferentiableAt (by simp))
        (g.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (hΦ 0 z).symm)
    exact Manifold.Orientation.PreservesAt.of_comp_right (hU x) h
      ((Φ 0).contMDiff.mdifferentiableAt (by simp)) he
  · refine (oM.preservesAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [(hC.image FF.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
      fun h => hy (image_subset_range _ _ h)] with z hz
    exact (hout 0 z hz).symm

/-- **A point off the closed tube of a knot is moved to another** by a diffeomorphism of the
complement with compact support that fixes the tube and preserves every orientation. -/
theorem exists_supported_diffeomorph_apply_eq [CompactSpace Y] [ConnectedSpace Y]
    (T : Knot.Tube K) {x y : K.complement} (hx : (x : Y) ∉ T.closedTube)
    (hy : (y : Y) ∉ T.closedTube) :
    ∃ g : K.complement ≃ₘ⟮𝓡 3, 𝓡 3⟯ K.complement, g x = y ∧
      (∀ z : K.complement, (z : Y) ∈ T.closedTube → g z = z) ∧
      (∀ o : Manifold.Orientation (𝓡 3) K.complement, o.Preserves o g) ∧
      ∃ C : Set K.complement, IsCompact C ∧ ∀ z, z ∉ C → g z = z := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  obtain ⟨e⟩ := T.nonempty_complement_homeomorph_interior_exterior
  have hsub : T.exterior ⊆ range (Subtype.val : K.complement → Y) := fun z hz =>
    ⟨⟨z, Manifold3.SurgeryData.exterior_subset_complement T hz⟩, rfl⟩
  have himg {A : Set Y} (hA : A ⊆ T.exterior) :
      Subtype.val '' (Subtype.val ⁻¹' A : Set K.complement) = A :=
    image_preimage_eq_of_subset (hA.trans hsub)
  have hint : T.closedTubeᶜ ⊆ T.exterior := T.interior_exterior ▸ interior_subset
  have hconn : IsPreconnected T.closedTubeᶜ := by
    rw [← T.interior_exterior]
    exact (isPathConnected_iff_pathConnectedSpace.2
      (e.surjective.pathConnectedSpace e.continuous)).isConnected.isPreconnected
  obtain ⟨g, hg, hgW, hgo, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) (M := K.complement)
    (T.isClosed_closedTube.isOpen_compl.preimage continuous_subtype_val)
    (Topology.IsInducing.subtypeVal.isPreconnected_image.1
      ((congrArg IsPreconnected (himg hint)).mpr hconn))
    (fun z _ => BoundarylessManifold.isInteriorPoint) hx hy
  exact ⟨g, hg, fun z hz => hgW z fun h => h hz, hgo, Subtype.val ⁻¹' T.exterior,
    Subtype.isCompact_iff.2 ((congrArg IsCompact (himg subset_rfl)).mpr
      T.isClosed_exterior.isCompact), fun z hz => hgW z fun h => hz (hint h)⟩

/-- **A point off the closed tube of a knot is moved to another in all fillings at once**: the
motion fixes the tube, and some motion of any filling agrees with it on the complement. -/
theorem exists_diffeomorph_apply_eq [CompactSpace Y] [ConnectedSpace Y]
    (hT : T.PreservesOrientation oY) {x y : Y} (hx : x ∉ T.closedTube) (hy : y ∉ T.closedTube) :
    ∃ Ψ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Ψ x = y ∧ (∀ z ∈ T.closedTube, Ψ z = z) ∧
      ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {p q r s : ℤ}
        (F : Filling oY T p q r s M oM), ∃ Θ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Θ ∧
          ∀ z ∈ K.complement, Θ (F.extend z) = F.extend (Ψ z) := by
  have hcompl {z : Y} (hz : z ∉ T.closedTube) : z ∈ K.complement :=
    Manifold3.SurgeryData.exterior_subset_complement T (T.interior_exterior ▸ interior_subset <| hz)
  obtain ⟨g, hg, hgT, hgo, C, hC, hgC⟩ := exists_supported_diffeomorph_apply_eq T
    (x := ⟨x, hcompl hx⟩) (y := ⟨y, hcompl hy⟩) hx hy
  have : Nonempty K.complement := ⟨⟨x, hcompl hx⟩⟩
  obtain ⟨Ψ, -, hΨ, hΨK⟩ := (Filling.meridian hT).exists_diffeomorph_extend g hgo hC hgC
  have hΨg (z : K.complement) : Ψ z = g z := by
    simpa only [Filling.extend_meridian hT (Subtype.mem _)] using hΨ z
  refine ⟨Ψ, (hΨg ⟨x, hcompl hx⟩).trans (congrArg Subtype.val hg), fun z hz => ?_,
    fun M _ _ _ _ oM p q r s F => ?_⟩
  · by_cases hzK : z ∈ K.complement
    · exact (hΨg ⟨z, hzK⟩).trans (congrArg Subtype.val (hgT ⟨z, hzK⟩ hz))
    · exact hΨK z fun ⟨z', hz'⟩ => hzK (hz' ▸ z'.2)
  · obtain ⟨Θ, hΘ, hΘg, -⟩ := F.exists_diffeomorph_extend g hgo hC hgC
    exact ⟨Θ, hΘ, fun z hz => (hΘg ⟨z, hz⟩).trans (congrArg F.extend (hΨg ⟨z, hz⟩).symm)⟩

end FloerAnalysis.Surgery

end
