/-
Twist moves and S-moves are edges of the graph of moves.
-/
import Canon.Lemmas.BordismPresentation.Markings.IsotopySteps
import Canon.Lemmas.BordismPresentation.Markings.Lego.BoundaryParallel
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.BordismPresentation.Markings.Lego.SeamLoop
import Canon.Lemmas.BordismPresentation.Markings.Lego.TwistSupport
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType

/-!
# Twist moves and S-moves are moves of level one

The homeomorphism of such a move is isotopic to one supported in a place of moves: the piece
around the curve of the twist, the pair of pants next to the boundary circle, or the one-holed
torus of the S-move.  So when it changes the class it joins two vertices of the graph of moves.

## Main results

* `BordismPresentation.Markings.moveGraph_adj_of_isTwistMove`
* `BordismPresentation.Markings.moveGraph_adj_of_isSMove`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M M' : Marking X}

omit [T2Space S] in
/-- A marking and its image under a class with a representative supported in a place of moves
are joined by an edge, unless their classes agree. -/
theorem moveGraph_adj_of_supported {h F : homeoGroup X.orientation (∅ : Set S)} {U : Set S}
    (hU : M.IsAdapted U) (hU' : Marking.IsMovePiece U)
    (hF : ∀ x ∉ U, (F : S ≃ₜ S) x = x) (e : HomeoMod.mk F = HomeoMod.mk h)
    (hi : Marking.IsImage (h : S ≃ₜ S) M M') (hne : M.toClass ≠ M'.toClass) :
    (moveGraph X).Adj M.toClass M'.toClass := by
  obtain ⟨D, hD, hcut⟩ := hU
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, .inl ⟨M, imageMarking F M, U, rfl,
    eq_imageMarking h hi ▸ toClass_imageMarking_of_mk_eq e M, hU',
    agreeOutside_of_fixed_compl hF hD hcut (isImage_imageMarking F M)⟩⟩

/-- A twist move between different classes is an edge of the graph of moves. -/
theorem moveGraph_adj_of_isTwistMove (h : M.IsTwistMove M') (hne : M.toClass ≠ M'.toClass) :
    (moveGraph X).Adj M.toClass M'.toClass := by
  obtain ⟨c, t, hc, ht, hi⟩ := h
  rcases hc with hc | ⟨d, hd, hcd⟩
  · obtain ⟨U, hU, hcU, -, hmp⟩ := exists_isMovePiece_of_curve hc
    obtain ⟨F, hF, hfix⟩ := exists_rep_supported ht (isOpen_of_isAdapted hU) hcU
    exact moveGraph_adj_of_supported hU hmp hfix hF hi hne
  -- push the curve into the pair of pants at the boundary circle
  have hcl : IsClosed (⋃₀ M.curves) := by
    rw [sUnion_eq_biUnion]
    exact M.finite_curves.isClosed_biUnion fun k hk => isClosed_curve M hk
  obtain ⟨d', Γ, hΓ, hd'⟩ := exists_isParallelChart_toBoundary X.finrank_eq_two ht hcd
    hcl.isOpen_compl fun x hx ⟨k, hk, hxk⟩ =>
      disjoint_left.1 (M.disjoint_boundary k hk) hxk (subset_boundary_of_isBoundaryCircle hd hx)
  have hd'r : d' ⊆ region I M.curves := fun x hx => by
    refine mem_region.2 ⟨?_, fun k hk hxk => hd' hx ⟨k, hk, hxk⟩⟩
    obtain ⟨p, -, rfl⟩ := hΓ.image_one.symm.subset hx
    exact hΓ.range_subset (mem_range_self p)
  have hd'c : IsConnected d' := hΓ.image_one ▸
    (isConnected_univ.prod isConnected_singleton).image _ hΓ.isOpenEmbedding.continuous.continuousOn
  obtain ⟨x, hx⟩ := hd'c.nonempty
  obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M (hd'r hx)
  obtain ⟨q, hq, hqc⟩ := exists_isIsotopy_carry X hΓ disjoint_compl_left
  obtain ⟨F, hF, hfix⟩ := exists_rep_supported (hqc ▸ isLeftDehnTwist_conj q ht)
    (isOpen_of_isAdapted hP.isAdapted)
    (subset_of_isPreconnected hP hd'c.isPreconnected hd'r ⟨x, hx, hxP⟩)
  refine moveGraph_adj_of_supported hP.isAdapted (Or.inl hP.isOfType) hfix (hF.trans ?_) hi hne
  simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq ⊢
  rw [hq, one_mul, inv_one, mul_one]

/-- An S-move between different classes is an edge of the graph of moves. -/
theorem moveGraph_adj_of_isSMove (h : M.IsSMove M') (hne : M.toClass ≠ M'.toClass) :
    (moveGraph X).Adj M.toClass M'.toClass := by
  obtain ⟨c, hc, φ, hφ, hhole, tc, tb, t, htc, htb, ht, hi⟩ := h
  obtain ⟨U, hU, hcU, -, hmp⟩ := exists_isMovePiece_of_curve hc
  have hV := subsingleton_points_inter hc
  obtain ⟨-, hlc⟩ := map_leftPoint_eq_rightPoint hφ.1 hhole hV
  have hbU : φ '' Planar.longitude ⊆ U := by
    obtain ⟨D, hD, hcut⟩ := id hU
    have hcD : ∀ k ∈ D, k ≠ c := fun k hk e =>
      (mem_region.1 (subset_region hcut (hcU hlc))).2 k hk (e ▸ hlc)
    refine subset_of_isPreconnected hcut
      (isSimpleClosedCurve_longitude hc hφ.1 hhole hV).isConnected.isPreconnected
      ((image_longitude_subset hφ.1 hhole hV).trans (union_subset
        ((subset_region hφ.1.2.2.1).trans (region_anti hD)) fun x hx => mem_region.2
          ⟨disjoint_left.1 (M.disjoint_boundary c hc) hx,
            fun k hk => disjoint_left.1 (M.pairwise_disjoint hc (hD hk) (hcD k hk).symm) hx⟩))
      ⟨φ Planar.leftPoint, mem_image_of_mem φ (left_mem_segment ℝ _ _), hcU hlc⟩
  obtain ⟨F, hF, hfix⟩ := exists_rep_supported htc (isOpen_of_isAdapted hU) hcU
  obtain ⟨G, hG, hfix'⟩ := exists_rep_supported htb (isOpen_of_isAdapted hU) hbU
  refine moveGraph_adj_of_supported (F := (F * G * F)⁻¹) (h := t⁻¹) hU hmp (fun x hx => ?_) ?_
    hi.symm hne
  · refine (Homeomorph.symm_apply_eq _).2 ?_
    show x = (F : S ≃ₜ S) ((G : S ≃ₜ S) ((F : S ≃ₜ S) x))
    rw [hfix x hx, hfix' x hx, hfix x hx]
  · simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hF hG ht ⊢
    rw [hF, hG, ht]

end BordismPresentation.Markings
