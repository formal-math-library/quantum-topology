/-
The inner and outer side of a bounded torus of a drilled level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CablingSplit
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledToral
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.TorusSides
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Peripheral
import Canon.Lemmas.TopManifold.MonotoneSublevel

/-!
# The sides of a cabling torus

A bounded inner torus of a drilled level that is not peripheral and separates the torus of the
level from that of the tube gives a split of the level into two bounded pieces: the outer side,
and the inner side with the tube filled in.

## Main results

* `LowDimensionalTopology.Tower.isIrreducible_of_union`: a piece is irreducible when the rest of an
  irreducible piece is connected and reaches the frontier.
* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_isCablingSplit`.
-/

open Set Metric Topology TopManifold
open NormalSurfaces.TorusUniqueness (IsToralPiece IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **A piece of an irreducible piece is irreducible** when the rest is connected and reaches the
frontier: a ball whose sphere lies inside the piece misses the rest. -/
theorem isIrreducible_of_union {X V C : Set E3} (hirr : Manifold3.IsIrreducible X) (hVX : V ⊆ X)
    (hXC : X ⊆ V ∪ C) (hC : IsPreconnected C) (hCX : C ⊆ X) (hdis : Disjoint (interior V) C)
    (hCf : (C ∩ frontier X).Nonempty) : Manifold3.IsIrreducible V := by
  intro c hc
  have hcE : IsOpenEmbedding fun q => (c q).1 := by
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    exact Manifold3.isOpenEmbedding_of_continuous_of_injective (F := E3) rfl
      (fun q => ⟨chartAt E3 q, mem_chart_source _ q⟩)
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
  have hcV : ∀ q, (c q).1 ∈ interior V := fun q =>
    interior_maximal (range_subset_iff.2 fun q => (c q).2) hcE.isOpen_range ⟨q, rfl⟩
  let d : sphere (0 : E3) 1 × ℝ → X := fun q => ⟨(c q).1, hVX (c q).2⟩
  have hd : IsOpenEmbedding d := by
    refine ⟨IsEmbedding.of_comp ((continuous_subtype_val.comp hc.continuous).subtype_mk _)
      continuous_subtype_val hcE.isEmbedding, ?_⟩
    convert hcE.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ X))) using 1
    ext z
    exact ⟨fun ⟨q, hq⟩ => ⟨q, hq ▸ rfl⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  obtain ⟨f, hf, hfo, hfS⟩ := hirr d hd
  have hg : IsEmbedding fun x => (f x).1 := IsEmbedding.subtypeVal.comp hf
  have hgo : IsOpen ((fun x => (f x).1) '' {x | ‖(x : E3)‖ < 1}) :=
    Brouwer.isOpen_image_ball_of_continuous_of_injective (F := E3) (H := E3) (ι := id) rfl
      continuous_id Function.injective_id
      (fun q => ⟨OpenPartialHomeomorph.refl E3, mem_univ q⟩) hg.continuous hg.injective
  let D : Set X := Subtype.val ⁻¹' C
  have hD : IsPreconnected D := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCX]
  have hout : Disjoint D (range f) := by
    refine (Manifold3.subset_image_or_disjoint_range hf hfo hD ?_).resolve_left fun hin => ?_
    · rw [hfS, disjoint_left]
      rintro p hp ⟨s, rfl⟩
      exact disjoint_left.1 hdis (hcV (s, 0)) hp
    · obtain ⟨x, hxC, hxX⟩ := hCf
      obtain ⟨y, hy, hyx⟩ := hin (show (⟨x, hCX hxC⟩ : X) ∈ D from hxC)
      exact hxX.2 (interior_maximal (image_subset_iff.2 fun y _ => (f y).2) hgo
        ⟨y, hy, congrArg Subtype.val hyx⟩)
  have hsub : ∀ x, (f x).1 ∈ V := fun x =>
    (hXC (f x).2).resolve_right fun h => disjoint_left.1 hout h (mem_range_self x)
  refine ⟨fun x => ⟨(f x).1, hsub x⟩, IsEmbedding.of_comp (hg.continuous.subtype_mk _)
    continuous_subtype_val hg, ?_, ?_⟩
  · convert hgo.preimage (continuous_subtype_val (p := (· ∈ V))) using 1
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, congrArg Subtype.val hxy⟩,
      fun ⟨x, hx, hxy⟩ => ⟨x, hx, Subtype.ext hxy⟩⟩
  · have h := congrArg (Subtype.val '' ·) hfS
    simp only [image_image, ← range_comp] at h
    apply Subtype.val_injective.image_injective
    rw [image_image, ← range_comp]
    exact h

namespace IsCollarDrilled

variable {X T : Set E3} {h : ∀ x : X, FundamentalGroup X x} {t N u s : ℕ}
  {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ} {χ : ℂ → E3} {d : E3 → ℂ} {τ : SolidTori 1}

/-- **A bounded torus splits a drilled level.**  The outer side and the inner side without the
tube are bounded toral pieces, and the inner side is an irreducible piece. -/
theorem exists_isCablingSplit (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hu : IsPolyhedronWith u (X \ τ.openSet))
    (hTP : T ⊆ interior (X \ τ.openSet)) (hT : IsPolyhedronWith s T)
    (hTi : IsInnerTorus (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)))
    (hnp : ∀ y : (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)),
      ¬ IsPeripheral (y : ↥(X \ τ.openSet))
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C((Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)), ↥(X \ τ.openSet))) y).range)
    (hsep : ∀ a b : ↥(X \ τ.openSet), (a : E3) ∈ frontier X → (b : E3) ∈ frontier τ.openSet →
      connectedComponentIn (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet))ᶜ a ≠
        connectedComponentIn (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet))ᶜ b) :
    ∃ V C, IsCablingSplit ((128 * (t + u + s) + 2) ^ 12) X τ T V C ∧
      Manifold3.IsIrreducible V ∧ frontier (V \ τ.openSet) = frontier τ.openSet ∪ T ∧
      closure (V \ τ.openSet) = V \ τ.openSet ∧
      ∀ S, S = C ∨ S = V \ τ.openSet →
        IsPolyhedronWith ((128 * (t + u + s) + 2) ^ 12) S ∧ IsConnected S ∧
          IsTopologicalManifold 3 S ∧ Manifold3.IsIrreducible S ∧
          (∀ z ∈ frontier S,
            Nonempty (connectedComponentIn (frontier S) z ≃ₜ Circle × Circle)) ∧
          IsToralPiece S := by
  have hXc := hX.polyhedron.isCompact
  have hτ := hd.closure_subset
  obtain ⟨γ, hγ, hnull⟩ := hd.exists_core hX
  have hfr := frontier_drilled hXc.isClosed hτ
  have htube : IsPreconnected (frontier τ.openSet) := by
    rw [frontier_openSet_eq]; exact τ.isPreconnected_torus 0
  obtain ⟨b₀, hb₀⟩ : (frontier τ.openSet).Nonempty := by
    rw [frontier_openSet_eq]
    exact ⟨_, mem_image_of_mem _ ((mk_mem_prod (mem_univ (1 : Circle))
      (mem_sphere_zero_iff_norm.2 norm_one : (1 : ℂ) ∈ sphere 0 1)))⟩
  obtain ⟨a₀, ha₀⟩ := hconn.nonempty
  have hmem : ∀ {z}, z ∈ frontier X ∪ frontier τ.openSet → z ∈ X \ τ.openSet :=
    fun hz => hu.isClosed.frontier_subset (hfr ▸ hz)
  obtain ⟨C, W, hCW, hCWT, hfC, hfW, hside⟩ := exists_torus_sides hu
    (isConnected_drilled hXc.isClosed hX.isConnected hτ)
    (isTopologicalManifold_drilled hX.isManifold hτ)
    (isIrreducible_drilled hX.isIrreducible hτ hγ hnull)
    (fun _ hx => frontier_tori_drilled hXc.isClosed hτ hX.tori hx)
    hconn.isPreconnected htube hfr hTP hT hTi
    (a := ⟨a₀, hmem (Or.inl ha₀)⟩) (b := ⟨b₀, hmem (Or.inr hb₀)⟩) ha₀ hb₀ (hsep _ _ ha₀ hb₀)
  obtain ⟨hCp, hCc, hCm, hCi, -, -⟩ := hside C (Or.inl rfl)
  obtain ⟨hWp, hWc, hWm, -, -, -⟩ := hside W (Or.inr rfl)
  have hCP : C ⊆ X \ τ.openSet := hCW ▸ subset_union_left
  have hWP : W ⊆ X \ τ.openSet := hCW ▸ subset_union_right
  have htX : closure τ.openSet ⊆ X := hτ.trans interior_subset
  have hBW : frontier τ.openSet ⊆ W := fun z hz =>
    hWp.isClosed.frontier_subset (hfW.superset (Or.inl hz))
  have hTτ : Disjoint T (closure τ.openSet) := disjoint_left.2 fun z hz hzτ => by
    rcases closure_eq_self_union_frontier τ.openSet ▸ hzτ with h' | h'
    · exact (interior_subset (hTP hz)).2 h'
    · exact (hfr.superset (Or.inr h') : z ∈ frontier (X \ τ.openSet)).2 (hTP hz)
  have hCτ : Disjoint C (closure τ.openSet) := disjoint_left.2 fun z hz hzτ => by
    rcases closure_eq_self_union_frontier τ.openSet ▸ hzτ with h' | h'
    · exact (hCP hz).2 h'
    · exact disjoint_left.1 hTτ (hCWT.subset ⟨hz, hBW h'⟩) hzτ
  set V := W ∪ closure τ.openSet with hV
  have hunion : V ∪ C = X := by
    refine (union_subset (union_subset (hWP.trans sdiff_subset) htX)
      (hCP.trans sdiff_subset)).antisymm fun z hz => ?_
    by_cases hzτ : z ∈ τ.openSet
    · exact Or.inl (Or.inr (subset_closure hzτ))
    · rcases hCW.superset ⟨hz, hzτ⟩ with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Or.inl h')
  have hinter : V ∩ C = T := by
    rw [hV, union_inter_distrib_right, inter_comm W C, hCWT,
      (hCτ.symm : Disjoint (closure τ.openSet) C).inter_eq, union_empty]
  have hVcl : IsClosed V := hWp.isClosed.union isClosed_closure
  have hVX : V ⊆ X := hunion ▸ subset_union_left
  have hin : ∀ z ∈ interior X, z ∉ C → z ∈ interior V := fun z hz hzC =>
    interior_maximal (fun y hy => (hunion.superset (interior_subset hy.1)).resolve_right hy.2)
      (isOpen_interior.inter hCp.isClosed.isOpen_compl) ⟨hz, hzC⟩
  have htube' : closure τ.openSet ⊆ interior V := fun z hz =>
    hin z (hτ hz) (disjoint_right.1 hCτ hz)
  have hTV : T ⊆ V := hinter ▸ inter_subset_left
  have hTi' : ∀ z ∈ T, z ∉ interior V := fun z hz hzi => by
    refine (hfW.superset (Or.inr hz) : z ∈ frontier W).2 ?_
    exact interior_maximal (fun y hy => (interior_subset hy.1 : y ∈ V).resolve_right hy.2)
      (isOpen_interior.inter isClosed_closure.isOpen_compl) ⟨hzi, disjoint_left.1 hTτ hz⟩
  have hfV : frontier V = T := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ⟨subset_closure (hTV hz), hTi' z hz⟩
    have hzV : z ∈ V := hVcl.frontier_subset hz
    by_contra hzT
    have hzC : z ∉ C := fun h' => hzT (hinter.subset ⟨hzV, h'⟩)
    by_cases hzX : z ∈ interior X
    · exact hz.2 (hin z hzX hzC)
    · exact hzC (hCp.isClosed.frontier_subset
        (hfC.superset (Or.inl ⟨subset_closure (hVX hzV), hzX⟩)))
  have hVd : V \ τ.openSet = W := by
    refine Subset.antisymm (fun z hz => hz.1.elim id fun h' => ?_) fun z hz =>
      ⟨Or.inl hz, (hWP hz).2⟩
    exact hBW ((τ.isOpen_openSet.frontier_eq).superset ⟨h', hz.2⟩)
  have hτc : IsPreconnected (closure τ.openSet) := by
    rw [show τ.openSet = τ.openPart 0 by ext; simp [SolidTori.openSet, Fin.exists_fin_one]]
    exact (τ.isPreconnected_openPart 0).closure
  have hVconn : IsConnected V := ⟨hWc.nonempty.mono subset_union_left,
    hWc.isPreconnected.union b₀ (hBW hb₀) (frontier_subset_closure hb₀) hτc⟩
  have hVm : IsTopologicalManifold 3 V := by
    refine ⟨inferInstance, inferInstance, fun x => ?_⟩
    by_cases hx : (x : E3) ∈ closure τ.openSet
    · exact Or.inl (exists_chart_of_mem_nhds (by simp)
        (mem_interior_iff_mem_nhds.1 (htube' hx)))
    · let U : Set V := Subtype.val ⁻¹' (closure τ.openSet)ᶜ
      have hU : IsOpen U := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
      let j : U → W := fun w => ⟨w.1.1, w.1.2.resolve_right w.2⟩
      have hj : IsOpenEmbedding j := by
        refine ⟨IsEmbedding.of_comp ((continuous_subtype_val.comp
          continuous_subtype_val).subtype_mk _) continuous_subtype_val ?_, ?_⟩
        · show IsEmbedding ((Subtype.val : V → _) ∘ (Subtype.val : U → _))
          exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
        convert (isClosed_closure (s := τ.openSet)).isOpen_compl.preimage
          (continuous_subtype_val (p := (· ∈ W)))
        ext z
        exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨⟨z.1, Or.inl z.2⟩, hz⟩, rfl⟩⟩
      obtain ⟨Φ, hΦ⟩ := hWm.exists_halfSpace_chart (j ⟨x, hx⟩)
      have : Nonempty U := ⟨⟨x, hx⟩⟩
      refine (exists_chart_of_mem_source
        ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
          ((hj.toOpenPartialHomeomorph j).trans Φ)) ?_).imp_right fun hΨ => ⟨inferInstance, hΨ⟩
      have he : (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm x = ⟨x, hx⟩ :=
        (hU.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph_left_inv (x := ⟨x, hx⟩)
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨⟨⟨x, hx⟩, mem_univ _, rfl⟩, ?_⟩
      rw [mem_preimage, he, OpenPartialHomeomorph.trans_source]
      exact ⟨mem_univ _, hΦ⟩
  have hVirr : Manifold3.IsIrreducible V := by
    refine isIrreducible_of_union hX.isIrreducible hVX hunion.superset hCc.isPreconnected
      (hCP.trans sdiff_subset) (disjoint_left.2 fun z hz hzC => ?_) ⟨a₀, ?_, ha₀⟩
    · exact hTi' z (hinter.subset ⟨interior_subset hz, hzC⟩) hz
    · exact hCp.isClosed.frontier_subset (hfC.superset (Or.inl ha₀))
  have hle : (128 * (u + s) + 2) ^ 12 ≤ (128 * (t + u + s) + 2) ^ 12 :=
    Nat.pow_le_pow_left (by omega) 12
  have hVp : IsPolyhedronWith ((128 * (t + u + s) + 2) ^ 12) V := by
    obtain ⟨n, Q, -, hQ, hQK⟩ := exists_closures_components_diff hX.polyhedron hT
    have hb : b₀ ∈ X \ T := ⟨htX (frontier_subset_closure hb₀),
      disjoint_right.1 hTτ (frontier_subset_closure hb₀)⟩
    obtain ⟨i, hi⟩ := hQK b₀ hb
    suffices Q i = V by
      exact this ▸ (hQ i).mono (Nat.pow_le_pow_left (by omega) 12)
    rw [hi]
    refine (closure_minimal (fun z hz => ?_) hVcl).antisymm ?_
    · set K := connectedComponentIn (X \ T) b₀ with hK
      refine (hunion.superset (connectedComponentIn_subset _ _ hz).1).resolve_right fun hzC => ?_
      obtain ⟨y, hy, hyV, hyC⟩ := isPreconnected_closed_iff.1
        (hK ▸ isPreconnected_connectedComponentIn)
        V C hVcl hCp.isClosed (fun y hy => hunion.superset (connectedComponentIn_subset _ _ hy).1)
        ⟨b₀, mem_connectedComponentIn hb, Or.inl (hBW hb₀)⟩ ⟨z, hz, hzC⟩
      exact (connectedComponentIn_subset _ _ hy).2 (hinter.subset ⟨hyV, hyC⟩)
    · have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVconn.isPreconnected
      have hint : Canon.manifoldInterior 3 V = Subtype.val ⁻¹' interior V := by
        have hb' := boundary_eq_preimage_frontier hVm
        rw [hVm.boundary_eq_other] at hb'
        rw [← compl_compl (Canon.manifoldInterior 3 V), show (Canon.manifoldInterior 3 V)ᶜ =
          Canon.manifoldBoundary 3 V from rfl, hb']
        ext w
        simp [hVcl.frontier_eq]
      have himg : Subtype.val '' (Subtype.val ⁻¹' interior V : Set V) = interior V :=
        image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact interior_subset)
      have hsub : interior V ⊆ connectedComponentIn (X \ T) b₀ := by
        refine IsPreconnected.subset_connectedComponentIn ?_
          (htube' (frontier_subset_closure hb₀))
          fun z hz => ⟨hVX (interior_subset hz), fun hzT => hTi' z hzT hz⟩
        have := hVm.toOther.isPreconnected_manifoldInterior.image _
          continuous_subtype_val.continuousOn
        rwa [hint, himg] at this
      intro z hz
      refine closure_mono hsub ?_
      rw [← himg]
      refine image_closure_subset_closure_image continuous_subtype_val ⟨⟨z, hz⟩, ?_, rfl⟩
      rw [← hint, hVm.toOther.dense_manifoldInterior.closure_eq]
      exact mem_univ _
  refine ⟨V, C, ⟨hunion, hinter, hfV, hfC, htube', hTP, hTi, ?_, hVp, hCp.mono hle, hVconn,
    hCc, hVm, hCm⟩, hVirr, hVd.symm ▸ hfW, ?_, ?_⟩
  · intro a _ Z hpar
    obtain ⟨⟨e, he, -, heT⟩, -⟩ := id hTi
    exact hnp ⟨e ((1, 1), 0), heT.subset ⟨(1, 1), rfl⟩⟩ (isPeripheral_of_isParallelBy hpar _)
  · rw [hVd, hWp.isClosed.closure_eq]
  · rw [hVd]
    intro S hS
    obtain ⟨hp, hrest⟩ := hside S hS
    exact ⟨hp.mono hle, hrest⟩

end IsCollarDrilled

end LowDimensionalTopology.Tower

end
