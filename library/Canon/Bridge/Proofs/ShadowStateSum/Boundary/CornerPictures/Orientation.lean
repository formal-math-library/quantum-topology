/-
The orientation of the pictures in the corners.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Basic
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Halved
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeSymmetry
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Charts
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Surgery
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTree

/-!
# The orientation of the pictures in the corners

Read on an oriented manifold that maps onto the level set, two pictures over exactly mirrored
faces preserve orientation together.  The blocks at a vertex are joined by such pairs, so they have
one sign, and exchanging the two halves of all blocks at a vertex changes it.  So some choice of
halves at each vertex makes every picture preserve orientation.

## Main results

* `Canon.ShadowRow.IsCornerPictures.exists_exchange`: the choice.
-/

open Set Function Filter Topology Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open scoped Manifold

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}

omit [Nonempty (Triangle (restrict K X))] in
/-- The other side of a pair within a vertex is one too. -/
theorem sideKey_not {x : RowJoint ε F × Bool} (h : sideKey ε F x = .inl x) :
    sideKey ε F (x.1, !x.2) = .inl (x.1, !x.2) := by
  obtain ⟨(e | _ | _) | (e | _ | _), b⟩ := x <;> simp [sideKey] at h ⊢

variable {A : E → Bool → Set E} {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ} {rim : RowBlock ε F → Fin 10 → Set E}
  {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  (hT : IsSpineComplex (restrict K X)) (hP : IsCornerPictures K X ε F A ends reg face coord rim
    angle P) {ξ η : RowBlock ε F} {k l : Fin 5} {c : RowJoint ε F} {b : Bool}
  (hk : k ∈ blockFingers ε F ξ) (hl : l ∈ blockFingers ε F η)
  (hkc : fingerKey ε F ξ k = .inl (c, b)) (hlc : fingerKey ε F η l = .inl (c, !b))

include hT hP hk hl hkc hlc

/-- Only the two blocks of a pair at their vertex meet its face. -/
theorem IsCornerPictures.eq_or_eq_of_mem_face {ζ : RowBlock ε F}
    (hζ : blockVertex ε F ζ = blockVertex ε F ξ) {y : E} (hy : y ∈ face c) (hyζ : y ∈ reg ζ) :
    ζ = ξ ∨ ζ = η := by
  have hkc' : (blockSide ε F ξ k).1 = c := congrArg Prod.fst (blockSide_of_fingerKey ε F hkc)
  have hyξ : y ∈ reg ξ := hP.face_subset ξ k hk (hkc' ▸ hy)
  by_cases hne : ζ = ξ
  · exact .inl hne
  obtain ⟨c', hyc', ⟨m, hm, hmc⟩, ⟨n, hn, hnc⟩⟩ := hP.meet ζ ξ hne hζ y ⟨hyζ, hyξ⟩
  obtain rfl : k = n := (P ξ).eq_of_mem_faces hk hn hyξ (hkc' ▸ hy) (hnc ▸ hyc')
  obtain rfl : c' = c := hnc.symm.trans hkc'
  have key : ∀ θ n', n' ∈ blockFingers ε F θ → blockSide ε F θ n' = blockSide ε F ζ m → ζ = θ :=
    fun θ n' hn' e => congrArg Prod.fst ((existsUnique_blockSide ε F hT _).unique
      (y₁ := (ζ, m)) (y₂ := (θ, n')) ⟨hm, rfl⟩ ⟨hn', e⟩)
  by_cases hb : (blockSide ε F ζ m).2 = b
  · exact .inl (key ξ k hk (by rw [blockSide_of_fingerKey ε F hkc, ← hb, ← hmc]))
  · refine .inr (key η l hl ?_)
    rw [blockSide_of_fingerKey ε F hlc, ← hmc]
    refine Prod.ext rfl ?_
    revert hb
    cases b <;> cases (blockSide ε F ζ m).2 <;> simp

/-- A point of a face inside a pair, off the rims, is in no third block and no triangle's piece. -/
theorem IsCornerPictures.notMem_others {y : E} (hy : y ∈ face c)
    (hrim : ∀ j ∈ blockArcSet ε F ξ, y ∉ rim ξ j) :
    (∀ ζ, ζ ≠ ξ → ζ ≠ η → y ∉ reg ζ) ∧
      ∀ t ∈ (restrict K X).faces, t.card = 3 → y ∉ levelPiece K X t := by
  have hkc' : (blockSide ε F ξ k).1 = c := congrArg Prod.fst (blockSide_of_fingerKey ε F hkc)
  have hyξ : y ∈ reg ξ := hP.face_subset ξ k hk (hkc' ▸ hy)
  have hlc' : (blockSide ε F η l).1 = c := congrArg Prod.fst (blockSide_of_fingerKey ε F hlc)
  refine ⟨fun ζ hζξ hζη hyζ => ?_, fun t ht htc hyt => ?_⟩
  · set v := blockVertex ε F ξ with hv
    set w := blockVertex ε F ζ
    by_cases hvw : w = v
    · exact (hP.eq_or_eq_of_mem_face hT hk hl hkc hlc hvw hy hyζ).elim hζξ hζη
    obtain ⟨y₁, hn₁⟩ := exists_isNode_blockVertex ε F ξ
    obtain ⟨y₂, hn₂⟩ := exists_isNode_blockVertex ε F ζ
    obtain ⟨he, hyf⟩ := mem_facesAt_of_mem_inter hT.card_le (singleton_mem_of_isNode hn₁)
      (singleton_mem_of_isNode hn₂) (Ne.symm hvw)
      ⟨hP.reg_subset ξ hyξ, hP.reg_subset ζ hyζ⟩
    have hnode : IsNode (restrict K X) v w := by
      by_cases hs : (restrict K X).IsSingularEdge v w
      exacts [.inl hs, .inr ⟨Ne.symm hvw, he.1, hs⟩]
    obtain ⟨⟨θ, m⟩, ⟨hm, hme⟩, -⟩ := existsUnique_fingerKey_node ε F hT hnode
    have hθ : v = blockVertex ε F θ := fst_eq_blockVertex ε F hm hme
    have hfe : y ∈ face (blockSide ε F θ m).1 := by
      rw [hP.face_edge θ m hm w (by rw [← hθ]; exact hme), ← hθ]
      exact hyf
    rcases hP.eq_or_eq_of_mem_face hT hk hl hkc hlc hθ.symm hy (hP.face_subset θ m hm hfe)
      with rfl | rfl
    · obtain rfl := (P θ).eq_of_mem_faces hk hm hyξ (hkc' ▸ hy) hfe
      exact Sum.inl_ne_inr (hkc.symm.trans hme)
    · obtain rfl := (P θ).eq_of_mem_faces hl hm (hP.face_subset θ l hl (hlc' ▸ hy)) (hlc' ▸ hy) hfe
      exact Sum.inl_ne_inr (hlc.symm.trans hme)
  · obtain ⟨j, -, hj⟩ := hP.exists_rim ξ t ht htc y ⟨hyξ, hyt⟩
    exact hrim _ ((mem_blockArcSet ε F ξ).2 j.2) hj

variable [FiniteDimensional ℝ E] (hK : K.faces.Finite) {Y : ClosedOrientedManifold 3} {e : Y.carrier → E}
  (he : Continuous e) (hei : Injective e) (her : range e = levelSet K X)
include hK he hei her

/-- **Pictures over exactly mirrored faces have one sign.** -/
theorem IsCornerPictures.exists_same_sign (hne : ξ ≠ η)
    (hv : blockVertex ε F ξ = blockVertex ε F η) :
    ∃ a ∈ interior (e ⁻¹' reg ξ), ∃ a' ∈ interior (e ⁻¹' reg η),
      ∀ o : ManifoldOrientation (𝓡 3) Y.carrier,
        IsTopologicallyOrientationPreservingAt o (ManifoldOrientation.sphere 3)
            ((P ξ).picture ∘ e) a ↔
          IsTopologicallyOrientationPreservingAt o (ManifoldOrientation.sphere 3)
            ((P η).picture ∘ e) a' := by
  have hsub : ∀ θ, reg θ ⊆ range e := fun θ y hy =>
    her ▸ cornerPiece_subset_levelSet _ (hP.reg_subset θ hy)
  have hkc' : (blockSide ε F ξ k).1 = c := congrArg Prod.fst (blockSide_of_fingerKey ε F hkc)
  have hlc' : (blockSide ε F η l).1 = c := congrArg Prod.fst (blockSide_of_fingerKey ε F hlc)
  have hcompact : ∀ θ, IsCompact (e ⁻¹' reg θ) := fun θ =>
    ((hP.isCompact_reg θ).isClosed.preimage he).isCompact
  refine ((P ξ).comap he hei (hsub ξ)).exists_same_sign ((P η).comap he hei (hsub η)) (hcompact ξ)
    (hcompact η) hk hl (by rw [hkc', hlc'])
    (fun y hy => ⟨hP.face_subset ξ k hk hy,
      hP.face_subset η l hl (by rw [hlc']; exact hkc' ▸ hy)⟩)
    (fun y hy => ?_) (fun y hy hr => ?_)
    fun y hy => hP.mirror ξ η k hk l hl c b hkc hlc (e y) (hkc' ▸ hy)
  · obtain ⟨c', hyc, ⟨m, hm, rfl⟩, -⟩ := hP.meet ξ η hne hv (e y) hy
    exact ⟨m, hm, hyc⟩
  · obtain ⟨hno, hnt⟩ := hP.notMem_others hT hk hl hkc hlc (hkc' ▸ hy) hr
    have : Finite (RowBlock ε F) := finite_rowBlock ε F hT
    let others : Set E := (⋃ θ : {θ // θ ≠ ξ ∧ θ ≠ η}, reg θ.1) ∪
      ⋃ t ∈ {t | t ∈ (restrict K X).faces ∧ t.card = 3}, levelPiece K X t
    have hclosed : IsClosed others :=
      (isClosed_iUnion_of_finite fun θ : {θ // θ ≠ ξ ∧ θ ≠ η} => (hP.isCompact_reg θ.1).isClosed).union
        ((hT.finite.subset fun t (ht : t ∈ {t | t ∈ (restrict K X).faces ∧ t.card = 3}) => ht.1).isClosed_biUnion fun t _ =>
          (isCompact_levelPiece hK t).isClosed)
    have hyno : e y ∉ others := by
      rintro (h | h)
      · obtain ⟨⟨θ, hθ⟩, hyθ⟩ := mem_iUnion.1 h
        exact hno θ hθ.1 hθ.2 hyθ
      · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 h
        exact hnt t ht.1 ht.2 hyt
    refine mem_of_superset ((hclosed.preimage he).isOpen_compl.mem_nhds hyno) fun z hz => ?_
    have hzl : e z ∈ levelSet K X := her ▸ mem_range_self z
    rw [levelSet_eq_corners hT.card_le] at hzl
    rcases hzl with h | h
    · obtain ⟨v, hvf, hzv⟩ := mem_iUnion₂.1 h
      obtain ⟨θ, -, hzθ⟩ := hP.cover v hvf _ hzv
      by_contra hcon
      rw [mem_union, not_or] at hcon
      exact hz (.inl (mem_iUnion.2
        ⟨⟨θ, fun e' => hcon.1 (show e z ∈ reg ξ from e' ▸ hzθ),
          fun e' => hcon.2 (show e z ∈ reg η from e' ▸ hzθ)⟩, hzθ⟩))
    · exact absurd (.inr h) hz

omit hk hl hkc hlc

variable {side : RowBlock ε F → Bool → Set E} {ball : RowBlock ε F → Bool → E → E3}
  {flip : RowBlock ε F → Bool}
  (hhalf : ∀ ξ, IsHalvedPicture (P ξ).picture (reg ξ) (side ξ) (ball ξ) (flip ξ))
include hhalf

/-- **Some exchange of the halves at each vertex makes all pictures preserve orientation.** -/
theorem IsCornerPictures.exists_exchange :
    ∃ c : E → Bool, ∀ (ξ : RowBlock ε F) (pic' : E → SphereThree),
      IsHalvedPicture pic' (reg ξ) (side ξ) (ball ξ) (xor (flip ξ) (c (blockVertex ε F ξ))) →
      ContinuousOn pic' (reg ξ) → InjOn pic' (reg ξ) →
        ∀ y ∈ interior (e ⁻¹' reg ξ), IsTopologicallyOrientationPreservingAt Y.orientation
          orientedSphereThree.orientation (pic' ∘ e) y := by
  classical
  have : ConnectedSpace orientedSphereThree.carrier := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hsub : ∀ θ, reg θ ⊆ range e := fun θ y hy =>
    her ▸ cornerPiece_subset_levelSet _ (hP.reg_subset θ hy)
  have hH := fun θ => (hhalf θ).comap he hei (hsub θ)
  have hc : ∀ θ, ContinuousOn ((P θ).picture ∘ e) (e ⁻¹' reg θ) := fun θ =>
    (P θ).continuousOn_picture.comp he.continuousOn fun _ h => h
  have hi : ∀ θ, InjOn ((P θ).picture ∘ e) (e ⁻¹' reg θ) := fun θ =>
    (P θ).injOn_picture.comp hei.injOn fun _ h => h
  have hsign : ∀ θ, ∃ s : Bool, ∀ y ∈ interior (e ⁻¹' reg θ),
      IsTopologicallyOrientationPreservingAt (bif s then -Y.orientation else Y.orientation)
        (ManifoldOrientation.sphere 3) ((P θ).picture ∘ e) y := fun θ => by
    rcases forall_isTopologicallyOrientationPreservingAt_or_neg (M := Y) (N := orientedSphereThree)
      (f := (P θ).picture ∘ e) isOpen_interior ((hH θ).isPreconnected_interior (hc θ) (hi θ))
      ((hc θ).mono interior_subset) ((hi θ).mono interior_subset) with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  choose s hs using hsign
  have hjoin : ∀ θ θ' k' l' c' b', k' ∈ blockFingers ε F θ → l' ∈ blockFingers ε F θ' →
      fingerKey ε F θ k' = .inl (c', b') → fingerKey ε F θ' l' = .inl (c', !b') → θ ≠ θ' →
      blockVertex ε F θ = blockVertex ε F θ' → s θ = s θ' := by
    intro θ θ' k' l' c' b' hk' hl' hk'c hl'c hne hv
    obtain ⟨a, ha, a', ha', hsame⟩ :=
      hP.exists_same_sign hT hk' hl' hk'c hl'c hK he hei her hne hv
    by_contra hss
    have h1 := (hsame _).1 (hs θ a ha)
    have h2 := hs θ' a' ha'
    refine h2.not_neg_left (((hc θ').mono interior_subset).continuousAt
      (isOpen_interior.mem_nhds ha')) ?_
    revert h1 hss
    cases s θ <;> cases s θ' <;> simp
  refine ⟨fun v => decide (∃ θ, blockVertex ε F θ = v ∧ s θ = true),
    fun θ pic' hpic hc' hi' y hy => ?_⟩
  have hsθ : decide (∃ θ', blockVertex ε F θ' = blockVertex ε F θ ∧ s θ' = true) = s θ := by
    obtain ⟨y₀, hn⟩ := exists_isNode_blockVertex ε F θ
    obtain ⟨t⟩ := exists_vertexTree ε F hT hn
    have hroot : ∀ i : VertexBlock ε F (blockVertex ε F θ), s i.1 = s t.root.1 := fun i => by
      induction hr : t.rank i using Nat.strong_induction_on generalizing i with
      | _ n ih =>
        by_cases hi : i = t.root
        · rw [hi]
        · obtain ⟨x, hx⟩ := t.fingerKey_ownNode i hi
          have hsk : sideKey ε F x = .inl x := by
            rw [← blockSide_of_fingerKey ε F hx, sideKey_blockSide ε F hT (t.ownNode i hi).2, hx,
              blockSide_of_fingerKey ε F hx]
          have hup : fingerKey ε F (t.parent i).1 (t.upNode i hi).1 = .inl (x.1, !x.2) := by
            rw [← sideKey_blockSide ε F hT (t.upNode i hi).2, t.side_upNode i hi,
              blockSide_of_fingerKey ε F hx, sideKey_not hsk]
          have hrank := t.rank_parent i hi
          rw [hjoin i.1 (t.parent i).1 _ _ x.1 x.2 (t.ownNode i hi).2 (t.upNode i hi).2 hx hup
            (fun e' => by rw [← Subtype.ext e'] at hrank; exact lt_irrefl _ hrank)
            (i.2.trans (t.parent i).2.symm)]
          exact ih _ (hr ▸ hrank) _ rfl
    have hall : ∀ θ', blockVertex ε F θ' = blockVertex ε F θ → s θ' = s θ := fun θ' h =>
      (hroot ⟨θ', h⟩).trans (hroot ⟨θ, rfl⟩).symm
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun ⟨θ', h, hθ'⟩ => (hall θ' h) ▸ hθ', fun h => ⟨θ, rfl, h⟩⟩
  beta_reduce at hpic
  rw [hsθ] at hpic
  refine (hH θ).preserves_exchange (hpic.comap he hei (hsub θ)) (hc θ) (hi θ)
    (hc'.comp he.continuousOn fun _ h => h) (hi'.comp hei.injOn fun _ h => h) (fun z hz => ?_) y hy
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  exact hs θ z hz

end Canon.ShadowRow

end
