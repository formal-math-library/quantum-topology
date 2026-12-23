/-
The piece of a taut balanced sutured manifold is taut.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.Sutured.GradientLikeExistence
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Bridge.Proofs.Sutured.PieceBridge.Discs
import Canon.Bridge.Proofs.Sutured.PieceBridge.DoubleLevel
import Canon.Lemmas.Surface.ChiMinusParts
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Lemmas.Sutured.Balanced

/-!
# A taut sutured manifold as a taut piece

The piece of a taut balanced sutured manifold is taut.  Spheres bound balls in it by
irreducibility.  A competitor, doubled, represents the class of `R(γ)`, so by minimality twice its
complexity is at least the sum of those of `R₊` and `R₋`; with incompressible `R(γ)` it has no
more discs than either, so its Euler characteristic is at most theirs.

## Main results

* `Sutured.SuturedManifold.IsPieceModel.isTaut`
* `Sutured.SuturedManifold.IsTaut.exists_taut_piece`
-/

open scoped Manifold ContDiff
open Set Filter Function Metric Topology

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Canon.Sutured.Piece N} {e : M → N}

/-- The interior of an irreducible sutured manifold is irreducible. -/
theorem isIrreducible_manifoldInterior (ht : γ.IsTaut) :
    Canon.IsIrreducible ↥(Canon.manifoldInterior 3 M) :=
  (ht.1.toOther (TopManifold.isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩)).isIrreducible_manifoldInterior

namespace IsPieceModel

/-- The open piece is the image of the interior. -/
theorem image_manifoldInterior (hm : γ.IsPieceModel P e) :
    e '' Canon.manifoldInterior 3 M = {n | 0 < P.height n} := by
  rw [show Canon.manifoldInterior 3 M = ((𝓡∂ 3).boundary M)ᶜ by
      rw [← Canon.manifoldBoundary_eq_boundary]; exact (compl_compl _).symm,
    image_compl_eq_range_sdiff_image hm.isEmbedding.injective, hm.range_eq, hm.image_boundary]
  ext n
  exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),
    fun h => ⟨show 0 ≤ P.height n from le_of_lt h, show P.height n ≠ 0 from ne_of_gt h⟩⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] (o₀ : Manifold.Orientation (𝓡 3) N)

include o₀ in
/-- Spheres in the open piece of a taut sutured manifold bound balls there. -/
theorem spheresBoundBalls (hm : γ.IsPieceModel P e) (ht : γ.IsTaut) :
    Canon.Chartwise.SpheresBoundBalls {n | 0 < P.height n} :=
  Canon.Chartwise.spheresBoundBalls_of_isIrreducible o₀.toOther
    ⟨{n | 0 < P.height n}, isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous⟩
    ((isIrreducible_manifoldInterior ht).of_homeomorph
      ((hm.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hm.image_manifoldInterior)))

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Every component of the edge of the piece of a balanced sutured manifold has a suture. -/
theorem hasEdgeSutures (hm : γ.IsPieceModel P e) (hb : γ.IsBalanced) : P.HasEdgeSutures := by
  intro n hn
  obtain ⟨x, hx, rfl⟩ := hm.image_boundary.symm.subset hn
  obtain ⟨y, hy, hyA⟩ := hb.2.2 x hx
  obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hyA
  have hline : IsPreconnected (range fun s : ℝ => γ.collar i (z, s)) :=
    isPreconnected_range ((γ.collar i).contMDiff.continuous.comp (.prodMk_right z))
  have hC : IsPreconnected (connectedComponentIn ((𝓡∂ 3).boundary M) x ∪
      range fun s : ℝ => γ.collar i (z, s)) :=
    isPreconnected_connectedComponentIn.union _ hy (mem_range_self t) hline
  have hsub : connectedComponentIn ((𝓡∂ 3).boundary M) x ∪
      range (fun s : ℝ => γ.collar i (z, s)) ⊆ (𝓡∂ 3).boundary M :=
    union_subset (connectedComponentIn_subset _ _)
      (range_subset_iff.2 fun s => γ.collar_subset i (mem_range_self _))
  refine ⟨e (γ.suture i z), ?_, (hm.sutures_eq hb.tori_eq_empty).superset
    (mem_iUnion.2 ⟨i, z, rfl⟩)⟩
  exact (hC.image e hm.contMDiff.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem e (Or.inl (mem_connectedComponentIn hx)))
    (hm.image_boundary ▸ image_mono hsub) (mem_image_of_mem e (Or.inr ⟨0, rfl⟩))

variable [SigmaCompactSpace N]

include o₀ in
/-- The piece of a taut balanced sutured manifold is taut. -/
theorem isTaut (hm : γ.IsPieceModel P e) (hb : γ.IsBalanced) (ht : γ.IsTaut) : P.IsTaut := by
  have hT := hb.tori_eq_empty
  obtain ⟨hp, hn⟩ := hm.eulerCharacteristic_parts hT
  refine ⟨hm.spheresBoundBalls o₀ ht, by rw [hp, hn, hb.2.1], fun g hg => ?_⟩
  obtain ⟨-, -, hI, c, hc, hmin⟩ := ht
  have hS := hm.isSidedHeight_comp hg
  obtain ⟨cS, hcS⟩ := hS.toIsRegularHeight.exists_hasChiMinus o
  obtain ⟨S, hSR, hSc⟩ := hS.exists_isHomologousToR hcS
  have hle := hmin S _ hSR hSc
  -- the two parts of `R(γ)`
  let A : Set γ.surfaceR := Subtype.val ⁻¹' γ.rPlus
  let B : Set γ.surfaceR := Subtype.val ⁻¹' γ.rMinus
  have hAB : Aᶜ = B := by
    ext x
    exact ⟨fun h => x.2.resolve_left h, fun h => disjoint_right.1 γ.disjoint_rPlus_rMinus h⟩
  have hA : IsClopen A := ⟨γ.isClosed_rPlus.preimage continuous_subtype_val, by
    rw [← isClosed_compl_iff, hAB]
    exact γ.isClosed_rMinus.preimage continuous_subtype_val⟩
  obtain ⟨a, b, ha, hb', hab⟩ := hc.exists_parts hA (hAB ▸ hA.compl)
    (hAB ▸ disjoint_compl_right)
  replace ha : Surface.HasChiMinus γ.rPlus a := ha.of_homeomorph
    ((IsEmbedding.subtypeVal.homeomorphImage A).trans (Homeomorph.setCongr
      (Subtype.image_preimage_coe _ _ |>.trans (inter_eq_right.2 subset_union_left))))
  replace hb' : Surface.HasChiMinus γ.rMinus b := hb'.of_homeomorph
    ((IsEmbedding.subtypeVal.homeomorphImage B).trans (Homeomorph.setCongr
      (Subtype.image_preimage_coe _ _ |>.trans (inter_eq_right.2 subset_union_right))))
  obtain ⟨hfinP, χP, hχP, hPle, -⟩ := ha.exists_hasEulerChar_discs
  obtain ⟨hfinM, χM, hχM, hMle, -⟩ := hb'.exists_hasEulerChar_discs
  obtain ⟨-, χS, hχS, -, hSeq⟩ := hcS.exists_hasEulerChar_discs
  obtain ⟨η, hns⟩ := hm.exists_levelHomeomorph_comp hg
  have hdP := hm.ncard_discComponents_le hT hI (hm.isSideOfPiece_rPlus hT)
    (by rw [show γ.surfaceR \ γ.rPlus = γ.rMinus from
      union_sdiff_cancel_left (disjoint_iff_inter_eq_empty.1 γ.disjoint_rPlus_rMinus).subset]
        exact γ.isClosed_rMinus) hfinP hg
  have hdM := hm.ncard_discComponents_le hT hI (hm.isSideOfPiece_rMinus hT)
    (by rw [show γ.surfaceR \ γ.rMinus = γ.rPlus from
      union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.1 γ.disjoint_rPlus_rMinus).subset]
        exact γ.isClosed_rPlus) hfinM hg
  have hbal : χP = χM := by
    rw [← hχP.eulerCharacteristic_eq, ← hχM.eulerCharacteristic_eq,
      ← AlgebraicTopology.eulerCharacteristic_eq_other,
      ← AlgebraicTopology.eulerCharacteristic_eq_other]
    exact hb.2.1
  rw [(hχS.of_homeomorph η).eulerCharacteristic_eq, hp,
    AlgebraicTopology.eulerCharacteristic_eq_other, hχP.eulerCharacteristic_eq]
  have hSχ := hSeq hns
  omega

end IsPieceModel

/-- A connected taut balanced sutured manifold is a taut piece in an oriented manifold without
boundary in which spheres bound balls, every component of the edge having a suture. -/
theorem IsTaut.exists_taut_piece [ConnectedSpace M] (ht : γ.IsTaut) (hb : γ.IsBalanced) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o₀ : Manifold.Orientation (𝓡 3) N)
      (P : Canon.Sutured.Piece N) (e : M → N),
      γ.IsPieceModel P e ∧ P.IsTaut ∧ P.HasEdgeSutures ∧
        Canon.Chartwise.SpheresBoundBalls (univ : Set N) ∧
        ∀ x, (𝓡∂ 3).IsInteriorPoint x → o.PreservesAt o₀ e x := by
  obtain ⟨N, _, _, _, _, _, _, o₀, P, e, hm, ⟨ψ⟩, ho⟩ := γ.exists_pieceModel hb.tori_eq_empty
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o₀, P, e, hm, hm.isTaut o₀ hb ht, hm.hasEdgeSutures hb, ?_, ho⟩
  exact Canon.Chartwise.spheresBoundBalls_of_isIrreducible o₀.toOther ⊤
    ((isIrreducible_manifoldInterior ht).of_homeomorph
      (ψ.symm.trans (Homeomorph.Set.univ N).symm))

end Sutured.SuturedManifold
