/-
The balls after a compression along a bigon.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Traces

/-!
# The balls after a compression

When the old disc goes and the two new discs come, the ball at the bigon leaves two outer balls,
its middle part joins the ball on the other side through the old slab, and the other balls stay.
In each of them the components of the boundary part are open.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.splitCut`: the union of the new balls.
* `SkeinStructure.Guts.DiscSystem.joinedBall`: the middle part with the slab and the ball beyond.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.splitCut_eq`.
* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.nonempty_homeomorph_splitCut`.
* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.face_mem_nhdsWithin_splitCut`.
-/

open Set Metric Topology Filter TopManifold

noncomputable section

namespace SkeinStructure.Guts

/-- Of two disjoint closed pieces of a set each is relatively open. -/
theorem mem_nhdsWithin_of_union_eq {Y : Type*} [TopologicalSpace Y] {s K L : Set Y}
    (hs : s = K ∪ L) (hL : IsClosed L) (hd : Disjoint K L) {y : Y} (hy : y ∈ K) : K ∈ 𝓝[s] y := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hL.isOpen_compl.mem_nhds (disjoint_left.1 hd hy))] with z hz hzL
  exact (hs.subset hz).resolve_right hzL

/-- In a union of two closed sets with relatively open components the components are relatively
open. -/
theorem connectedComponentIn_union_mem_nhdsWithin {Y : Type*} [TopologicalSpace Y] {A B : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (hA' : ∀ x ∈ A, connectedComponentIn A x ∈ 𝓝[A] x)
    (hB' : ∀ x ∈ B, connectedComponentIn B x ∈ 𝓝[B] x) (x : Y) :
    connectedComponentIn (A ∪ B) x ∈ 𝓝[A ∪ B] x := by
  have h := connectedComponentIn_iUnion_mem_nhdsWithin (A := fun k : Bool => bif k then A else B)
    (fun k => by cases k <;> assumption) (fun k => by cases k <;> assumption) (x := x)
  rwa [← union_eq_iUnion] at h

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The union of the new balls: the old ones less the two new open slabs, with the old one. -/
def splitCut (D : DiscSystem P m) (i : Fin m) (s s' : closedBall (0 : ℂ) 1 × ℝ → X) : Set X :=
  D.cut \ (s '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∪ s' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) ∪
    D.slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}

/-- The middle part with the old slab and the ball beyond it. -/
def joinedBall (D : DiscSystem P m) (i : Fin m) (b : Bool) (M : Set X) : Set X :=
  M ∪ D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1) ∪ connectedComponentIn D.cut (D.side i (!b) 0)

/-- The other balls. -/
def otherBalls (D : DiscSystem P m) (i : Fin m) (b : Bool) : Set X :=
  D.cut \ (connectedComponentIn D.cut (D.side i b 0) ∪
    connectedComponentIn D.cut (D.side i (!b) 0))

variable {D : DiscSystem P m} {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)} {c ε : ℝ}
  {τ : ℂ → X} {s s' : closedBall (0 : ℂ) 1 × ℝ → X} {M O O' : Set X}

/-- The order of the new discs does not matter. -/
theorem splitCut_comm : splitCut D i s s' = splitCut D i s' s := by
  rw [splitCut, splitCut, union_comm (s '' _)]

variable [T2Space X]

/-- A ball in the manifold is closed and preconnected. -/
theorem isClosed_isPreconnected_of_homeomorph (hM : IsTopologicalManifold 3 X) {B : Set X}
    (h : Nonempty (B ≃ₜ closedBall (0 : ℂ × ℝ) 1)) : IsClosed B ∧ IsPreconnected B :=
  ⟨(isBallPair_of_homeomorph hM h).isClosed,
    (isBallPair_of_homeomorph hM h).isConnected.isPreconnected⟩

omit [T2Space X] in
/-- A ball of a system is closed. -/
theorem isClosed_component {x : X} (hx : x ∈ D.cut) :
    IsClosed (connectedComponentIn D.cut x) :=
  closure_subset_iff_isClosed.1 (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx))
    (isClosed_cut.closure_subset_iff.2 (connectedComponentIn_subset _ _)))

/-- The other balls form a closed set. -/
theorem isClosed_otherBalls (hM : IsTopologicalManifold 3 X) : IsClosed (otherBalls D i b) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have hyc : y ∈ D.cut := (isClosed_cut.closure_subset_iff.2 sdiff_subset) hy
  refine ⟨hyc, fun h => ?_⟩
  have hn : connectedComponentIn D.cut y ∈ 𝓝[D.cut] y :=
    connectedComponentIn_cut_mem_nhdsWithin hM hyc
  obtain ⟨U, hU, hUy, hUs⟩ := mem_nhdsWithin.1 hn
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 hy U hU hUy
  refine hz.2 (h.imp (fun h => ?_) fun h => ?_) <;>
    exact connectedComponentIn_eq h ▸ hUs ⟨hzU, hz.1⟩

namespace IsBigonSplit

variable (hs : IsBigonSplit D i b j j' ε τ s s' M O O')
include hs

omit [T2Space X] in
/-- The parts lie in the ball at the bigon. -/
theorem subset_ball : M ∪ O ∪ O' ⊆ connectedComponentIn D.cut (D.side i b 0) :=
  hs.split ▸ sdiff_subset

omit [T2Space X] in
/-- The closed old slab meets the cut in its two sides. -/
theorem inter_slab_eq (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) :
    M ∩ D.slab i '' (univ ×ˢ Icc (-1) 1) = range (D.side i b) ∧
      connectedComponentIn D.cut (D.side i (!b) 0) ∩ D.slab i '' (univ ×ˢ Icc (-1) 1) =
        range (D.side i (!b)) := by
  have key : ∀ (a : Bool) (K : Set X), K ⊆ connectedComponentIn D.cut (D.side i a 0) →
      connectedComponentIn D.cut (D.side i a 0) ≠ connectedComponentIn D.cut (D.side i (!a) 0) →
      range (D.side i a) ⊆ K →
      K ∩ D.slab i '' (univ ×ˢ Icc (-1) 1) = range (D.side i a) := by
    intro a K hK hne hKa
    refine Subset.antisymm ?_ fun x hx => ⟨hKa hx, ?_⟩
    · rintro x ⟨hxK, hxS⟩
      obtain ⟨a', z, rfl⟩ :=
        exists_side_eq_of_mem (connectedComponentIn_subset _ _ (hK hxK)) hxS
      rcases Bool.eq_or_eq_not a' a with rfl | rfl
      · exact ⟨z, rfl⟩
      · exact absurd ((connectedComponentIn_eq (hK hxK)).trans
          (connectedComponentIn_side_eq i (!a) z 0)) hne
    · obtain ⟨z, rfl⟩ := hx
      exact ⟨(z, height a), ⟨mem_univ _, by cases a <;> simp [height]⟩, rfl⟩
  refine ⟨key b M (fun x hx => hs.subset_ball (Or.inl (Or.inl hx))) hsep hs.side_subset,
    key (!b) _ subset_rfl (by simpa using hsep.symm) ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [connectedComponentIn_side_eq i (!b) 0 z]
  exact mem_connectedComponentIn (range_side_subset_cut i _ ⟨z, rfl⟩)

/-- The new balls: the outer parts, the joined ball and the other balls, disjoint and closed. -/
theorem splitCut_eq (hM : IsTopologicalManifold 3 X)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) :
    splitCut D i s s' = O ∪ (O' ∪ joinedBall D i b M ∪ otherBalls D i b) ∧
      IsClosed (joinedBall D i b M) ∧ Disjoint O (O' ∪ joinedBall D i b M ∪ otherBalls D i b) ∧
      Disjoint (joinedBall D i b M) (O ∪ O' ∪ otherBalls D i b) := by
  obtain ⟨hMS, hBS⟩ := hs.inter_slab_eq hsep
  set B := connectedComponentIn D.cut (D.side i b 0)
  set B' := connectedComponentIn D.cut (D.side i (!b) 0)
  set S := D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hMB : M ⊆ B := fun x hx => hs.subset_ball (Or.inl (Or.inl hx))
  have hOB : O ⊆ B := fun x hx => hs.subset_ball (Or.inl (Or.inr hx))
  have hOB' : O' ⊆ B := fun x hx => hs.subset_ball (Or.inr hx)
  have hBB : Disjoint B B' := disjoint_left.2 fun x h h' =>
    hsep ((connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm)
  have hBcut : B ⊆ D.cut := connectedComponentIn_subset _ _
  have hB'cut : B' ⊆ D.cut := connectedComponentIn_subset _ _
  -- the slab meets a ball in its sides only
  have hSout : ∀ x ∈ S, x ∈ D.cut → x ∈ M ∨ x ∈ B' := by
    intro x hxS hx
    obtain ⟨a, z, rfl⟩ := exists_side_eq_of_mem hx hxS
    rcases Bool.eq_or_eq_not a b with rfl | rfl
    · exact Or.inl (hs.side_subset ⟨z, rfl⟩)
    · exact Or.inr (hBS.symm.subset ⟨z, rfl⟩).1
  have hJ : ∀ x ∈ joinedBall D i b M, x ∉ O ∧ x ∉ O' ∧ x ∉ otherBalls D i b := by
    intro x hx
    have key : x ∈ M ∨ x ∈ B' ∨ x ∈ S ∧ x ∉ D.cut := by
      rcases hx with (hx | hx) | hx
      · exact Or.inl hx
      · by_cases h : x ∈ D.cut
        · exact (hSout x hx h).imp_right Or.inl
        · exact Or.inr (Or.inr ⟨hx, h⟩)
      · exact Or.inr (Or.inl hx)
    rcases key with h | h | ⟨-, h⟩
    · exact ⟨disjoint_left.1 hs.disjoint_fst h, disjoint_left.1 hs.disjoint_snd h,
        fun ho => ho.2 (Or.inl (hMB h))⟩
    · exact ⟨fun ho => disjoint_left.1 hBB (hOB ho) h, fun ho => disjoint_left.1 hBB (hOB' ho) h,
        fun ho => ho.2 (Or.inr h)⟩
    · exact ⟨fun ho => h (hBcut (hOB ho)), fun ho => h (hBcut (hOB' ho)), fun ho => h ho.1⟩
  have hcl : IsClosed (joinedBall D i b M) :=
    ((isClosed_isPreconnected_of_homeomorph hM hs.ball_middle).1.union
      (isCompact_image_slab i isCompact_Icc).isClosed).union
      (isClosed_component (range_side_subset_cut i _ ⟨0, rfl⟩))
  refine ⟨?_, hcl, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro x (⟨hxc, hxn⟩ | hx)
      · by_cases hxB : x ∈ B
        · rcases hs.split.subset ⟨hxB, hxn⟩ with (h | h) | h
          · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl h))))
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inl h))
        · by_cases hxB' : x ∈ B'
          · exact Or.inr (Or.inl (Or.inr (Or.inr hxB')))
          · exact Or.inr (Or.inr ⟨hxc, fun h => h.elim hxB hxB'⟩)
      · obtain ⟨p, hp, rfl⟩ := hx
        exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr
          ⟨p, ⟨mem_univ _, Ioo_subset_Icc_self hp⟩, rfl⟩))))
    · -- the new slabs lie in the ball at the bigon
      have hnew : ∀ y ∈ s '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∪ s' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1},
          y ∈ B := fun y hy => hy.elim (fun h => (hs.range_fst (image_subset_range _ _ h)).1)
            fun h => (hs.range_snd (image_subset_range _ _ h)).1
      have hpiece : ∀ x, x ∈ M ∪ O ∪ O' → x ∈ splitCut D i s s' := fun x hx =>
        Or.inl ⟨hBcut (hs.subset_ball hx), (hs.split.symm.subset hx).2⟩
      have hB' : ∀ x ∈ B', x ∈ splitCut D i s s' := fun x hx =>
        Or.inl ⟨hB'cut hx, fun h => disjoint_left.1 hBB (hnew x h) hx⟩
      rintro x (hx | ((hx | (hx | hx) | hx) | hx))
      · exact hpiece x (Or.inl (Or.inr hx))
      · exact hpiece x (Or.inr hx)
      · exact hpiece x (Or.inl (Or.inl hx))
      · by_cases h : x ∈ D.cut
        · exact (hSout x hx h).elim (fun h => hpiece x (Or.inl (Or.inl h))) (hB' x)
        · obtain ⟨⟨z, t⟩, -, rfl⟩ := hx
          refine Or.inr ⟨(z, t), ?_, rfl⟩
          by_contra ht
          exact h ((slab_mem_cut_iff i _).2 ht)
      · exact hB' x hx
      · exact Or.inl ⟨hx.1, fun h => hx.2 (Or.inl (hnew x h))⟩
  · refine disjoint_left.2 fun x hxO hx => ?_
    rcases hx with (hx | hx) | hx
    · exact disjoint_left.1 hs.disjoint_outer hxO hx
    · exact (hJ x hx).1 hxO
    · exact hx.2 (Or.inl (hOB hxO))
  · refine disjoint_left.2 fun x hxJ hx => ?_
    rcases hx with (hx | hx) | hx
    exacts [(hJ x hxJ).1 hx, (hJ x hxJ).2.1 hx, (hJ x hxJ).2.2 hx]

/-- An outer part is a relatively open piece of the new balls. -/
theorem mem_nhdsWithin_fst (hM : IsTopologicalManifold 3 X)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) :
    O ⊆ splitCut D i s s' ∧ ∀ y ∈ O, O ∈ 𝓝[splitCut D i s s'] y := by
  obtain ⟨e, hcl, hd, -⟩ := hs.splitCut_eq hM hsep
  exact ⟨e ▸ subset_union_left, fun y hy => mem_nhdsWithin_of_union_eq e
    (((isClosed_isPreconnected_of_homeomorph hM hs.ball_snd).1.union hcl).union
      (isClosed_otherBalls hM)) hd hy⟩

/-- The joined ball is a relatively open piece of the new balls. -/
theorem mem_nhdsWithin_joinedBall (hM : IsTopologicalManifold 3 X)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) :
    joinedBall D i b M ⊆ splitCut D i s s' ∧
      ∀ y ∈ joinedBall D i b M, joinedBall D i b M ∈ 𝓝[splitCut D i s s'] y := by
  obtain ⟨e, hcl, -, hd⟩ := hs.splitCut_eq hM hsep
  have e' : splitCut D i s s' = joinedBall D i b M ∪ (O ∪ O' ∪ otherBalls D i b) := by
    rw [e]
    ext x
    simp only [mem_union]
    tauto
  exact ⟨e' ▸ subset_union_left, fun y hy => mem_nhdsWithin_of_union_eq e'
    (((isClosed_isPreconnected_of_homeomorph hM hs.ball_fst).1.union
      (isClosed_isPreconnected_of_homeomorph hM hs.ball_snd).1).union
      (isClosed_otherBalls hM)) hd hy⟩

/-- An old ball other than the two is a relatively open piece of the new balls. -/
theorem mem_nhdsWithin_otherBalls (hM : IsTopologicalManifold 3 X)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) {x : X} (hx : x ∈ otherBalls D i b) :
    connectedComponentIn D.cut x ⊆ otherBalls D i b ∧
      connectedComponentIn D.cut x ⊆ splitCut D i s s' ∧
      ∀ y ∈ connectedComponentIn D.cut x,
        connectedComponentIn D.cut x ∈ 𝓝[splitCut D i s s'] y := by
  obtain ⟨e, hcl, hd, hd'⟩ := hs.splitCut_eq hM hsep
  have hsub : connectedComponentIn D.cut x ⊆ otherBalls D i b := fun y hy => by
    refine ⟨connectedComponentIn_subset _ _ hy, fun h => hx.2 ?_⟩
    rcases h with h | h
    · refine Or.inl ?_
      rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hx.1
    · refine Or.inr ?_
      rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hx.1
  refine ⟨hsub, fun y hy => e ▸ Or.inr (Or.inr (hsub hy)), fun y hy => ?_⟩
  have hy' : connectedComponentIn D.cut x ∈ 𝓝[D.cut] y :=
    connectedComponentIn_eq hy ▸
      connectedComponentIn_cut_mem_nhdsWithin hM (connectedComponentIn_subset _ _ hy)
  obtain ⟨U, hU, hyU, hUs⟩ := mem_nhdsWithin.1 hy'
  have hclosed : IsClosed (O ∪ O' ∪ joinedBall D i b M) :=
    ((isClosed_isPreconnected_of_homeomorph hM hs.ball_fst).1.union
      (isClosed_isPreconnected_of_homeomorph hM hs.ball_snd).1).union hcl
  have hyn : y ∉ O ∪ O' ∪ joinedBall D i b M := by
    rintro ((h | h) | h)
    · exact disjoint_left.1 hd h (Or.inr (hsub hy))
    · exact (hsub hy).2 (Or.inl (hs.subset_ball (Or.inr h)))
    · exact disjoint_left.1 hd' h (Or.inr (hsub hy))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU),
    mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hyn)] with z hz hzU hzn
  rcases e.subset hz with h | (h | h) | h
  exacts [absurd (Or.inl (Or.inl h)) hzn, absurd (Or.inl (Or.inr h)) hzn, absurd (Or.inr h) hzn,
    hUs ⟨hzU, h.1⟩]

/-- The components of the union of the new balls. -/
theorem connectedComponentIn_splitCut (hM : IsTopologicalManifold 3 X)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) :
    (∀ x ∈ O, connectedComponentIn (splitCut D i s s') x = O) ∧
      (∀ x ∈ O', connectedComponentIn (splitCut D i s s') x = O') ∧
      (∀ x ∈ joinedBall D i b M,
        connectedComponentIn (splitCut D i s s') x = joinedBall D i b M) ∧
      ∀ x ∈ otherBalls D i b,
        connectedComponentIn (splitCut D i s s') x = connectedComponentIn D.cut x := by
  obtain ⟨hO, hOn⟩ := hs.mem_nhdsWithin_fst hM hsep
  obtain ⟨hO', hOn'⟩ := hs.swap.mem_nhdsWithin_fst hM hsep
  obtain ⟨hJ, hJn⟩ := hs.mem_nhdsWithin_joinedBall hM hsep
  rw [splitCut_comm] at hO'
  simp only [splitCut_comm (s := s') (s' := s)] at hOn'
  obtain ⟨hc, hp⟩ := isClosed_isPreconnected_of_homeomorph hM hs.ball_fst
  obtain ⟨hc', hp'⟩ := isClosed_isPreconnected_of_homeomorph hM hs.ball_snd
  obtain ⟨hMc, hMp⟩ := isClosed_isPreconnected_of_homeomorph hM hs.ball_middle
  obtain ⟨hMS, hBS⟩ := hs.inter_slab_eq hsep
  have hB' := range_side_subset_cut (D := D) i (!b) ⟨0, rfl⟩
  have hSp : IsPreconnected (D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
    exact (isPreconnected_univ.prod isPreconnected_Icc).image _
      (D.isOpenEmbedding_slab i).continuous.continuousOn
  have hJp : IsPreconnected (joinedBall D i b M) := by
    refine (hMp.union' ?_ hSp).union' ?_ isPreconnected_connectedComponentIn
    · exact hMS.symm ▸ ⟨_, mem_range_self (0 : closedBall (0 : ℂ) 1)⟩
    · refine ⟨D.side i (!b) 0, Or.inr ?_, (mem_connectedComponentIn hB')⟩
      exact (hBS.symm.subset (mem_range_self (0 : closedBall (0 : ℂ) 1))).2
  refine ⟨fun x hx => connectedComponentIn_eq_piece hO hp hc hOn hx,
    fun x hx => connectedComponentIn_eq_piece hO' hp' hc' hOn' hx,
    fun x hx => connectedComponentIn_eq_piece hJ hJp (hs.splitCut_eq hM hsep).2.1 hJn hx,
    fun x hx => ?_⟩
  obtain ⟨-, h1, h2⟩ := hs.mem_nhdsWithin_otherBalls hM hsep hx
  exact connectedComponentIn_eq_piece h1 isPreconnected_connectedComponentIn
    (isClosed_component hx.1) h2 (mem_connectedComponentIn hx.1)

/-- The new balls are balls. -/
theorem nonempty_homeomorph_splitCut (hM : IsTopologicalManifold 3 X)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) {x : X} (hx : x ∈ splitCut D i s s') :
    Nonempty (↥(connectedComponentIn (splitCut D i s s') x) ≃ₜ closedBall (0 : ℂ × ℝ) 1) := by
  obtain ⟨hO, hO', hJ, hR⟩ := hs.connectedComponentIn_splitCut hM hsep
  obtain ⟨e, -⟩ := hs.splitCut_eq hM hsep
  rw [e] at hx
  rcases hx with h | (h | h) | h
  · exact (hO x h).symm ▸ hs.ball_fst
  · exact (hO' x h).symm ▸ hs.ball_snd
  · obtain ⟨hMS, hBS⟩ := hs.inter_slab_eq hsep
    have hB := nonempty_homeomorph_cylinder (D.nonempty_homeomorph_ball (D.side i (!b) 0)
      (range_side_subset_cut i _ ⟨0, rfl⟩))
    have hd : Disjoint M (connectedComponentIn D.cut (D.side i (!b) 0)) :=
      disjoint_left.2 fun y hy hy' => hsep ((connectedComponentIn_eq
        (hs.subset_ball (Or.inl (Or.inl hy)))).trans (connectedComponentIn_eq hy').symm)
    rw [hJ x h]
    cases b
    · rw [joinedBall, union_comm, union_comm M, ← union_assoc]
      exact nonempty_homeomorph_join hM i hB hs.ball_middle hd.symm hBS hMS
    · exact nonempty_homeomorph_join hM i hs.ball_middle hB hd hMS hBS
  · exact (hR x h).symm ▸ nonempty_homeomorph_cylinder (D.nonempty_homeomorph_ball x h.1)

/-- The components of `P` in an outer part are relatively open. -/
theorem face_mem_nhdsWithin_fst (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') (hX : IsPared P)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) {x : X} (hx : x ∈ P ∩ O) :
    connectedComponentIn (P ∩ splitCut D i s s') x ∈ 𝓝[P ∩ splitCut D i s s'] x := by
  obtain ⟨hO, hOn⟩ := hs.mem_nhdsWithin_fst hX.isManifold hsep
  have hc := (isClosed_isPreconnected_of_homeomorph hX.isManifold hs.ball_fst).1
  rw [connectedComponentIn_inter_piece hO hc hOn hx, hs.connectedComponentIn_fst h hne hX hx]
  have hOc : O ⊆ D.cut := fun y hy =>
    connectedComponentIn_subset _ _ (hs.subset_ball (Or.inl (Or.inr hy)))
  have hO1 : O ∈ 𝓝[P ∩ splitCut D i s s'] x := nhdsWithin_mono x inter_subset_right (hOn x hx.2)
  obtain ⟨U, hU, hxU, hUs⟩ := mem_nhdsWithin.1 (D.face_mem_nhdsWithin x hx.1 (hOc hx.2))
  filter_upwards [self_mem_nhdsWithin, hO1, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)]
    with y hy hyO hyU
  exact ⟨hUs ⟨hyU, hy.1, hOc hyO⟩, hyO⟩

/-- The components of `P` in the new balls are relatively open. -/
theorem face_mem_nhdsWithin_splitCut (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j')
    (hface : D.edgeFace i b j = D.edgeFace i b j') (hX : IsPared P)
    (hsep : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0)) {x : X} (hxP : x ∈ P)
    (hx : x ∈ splitCut D i s s') :
    connectedComponentIn (P ∩ splitCut D i s s') x ∈ 𝓝[P ∩ splitCut D i s s'] x := by
  have hM := hX.isManifold
  obtain ⟨e, hJc, -⟩ := hs.splitCut_eq hM hsep
  rcases e.subset hx with hxO | (hxO | hxJ) | hxR
  · exact hs.face_mem_nhdsWithin_fst h hne hX hsep ⟨hxP, hxO⟩
  · have := hs.swap.face_mem_nhdsWithin_fst (h.neg hne hface) hne.symm hX hsep ⟨hxP, hxO⟩
    rwa [splitCut_comm] at this
  · obtain ⟨hJ, hJn⟩ := hs.mem_nhdsWithin_joinedBall hM hsep
    rw [connectedComponentIn_inter_piece hJ hJc hJn ⟨hxP, hxJ⟩]
    have hB := range_side_subset_cut (D := D) i (!b) ⟨0, rfl⟩
    set B' := connectedComponentIn D.cut (D.side i (!b) 0) with hB'
    -- the components in the three parts
    have hMid : ∀ y ∈ P ∩ M, connectedComponentIn (P ∩ M) y ∈ 𝓝[P ∩ M] y := by
      intro y _
      rw [hs.inter_middle_eq h hne hX]
      refine connectedComponentIn_union_mem_nhdsWithin
        (isClosed_iUnion_of_finite fun l => (isClosed_isPreconnected_edgePiece c l).1)
        h.isClosed_isPreconnected_stripPiece.1 (fun z _ => ?_) (fun z hz => ?_) y
      · exact connectedComponentIn_iUnion_mem_nhdsWithin
          (fun l => (isClosed_isPreconnected_edgePiece c l).1) fun l w hw =>
            connectedComponentIn_mem_nhdsWithin_of_isPreconnected
              (isClosed_isPreconnected_edgePiece c l).2 hw
      · exact connectedComponentIn_mem_nhdsWithin_of_isPreconnected
          h.isClosed_isPreconnected_stripPiece.2 hz
    have hSlab : ∀ y ∈ P ∩ D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1),
        connectedComponentIn (P ∩ D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1)) y ∈
          𝓝[P ∩ D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1)] y := by
      intro y _
      have eq : P ∩ D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1) =
          ⋃ l, D.slab i '' (D.edgeArc i l ×ˢ Icc (-1 : ℝ) 1) := by
        refine Subset.antisymm ?_ (iUnion_subset fun l => ?_)
        · rintro _ ⟨hp, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩
          obtain ⟨l, hl⟩ := exists_mem_edgeArc ((D.slab_mem_iff i (z, t)).1 hp) j.pos.ne'
          exact mem_iUnion.2 ⟨l, (z, t), ⟨hl, ht⟩, rfl⟩
        · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
          exact ⟨(D.slab_mem_iff i _).2 (edgeArc_subset_edges i l hz),
            (z, t), ⟨mem_univ _, ht⟩, rfl⟩
      rw [eq]
      exact connectedComponentIn_iUnion_mem_nhdsWithin
        (fun l => (((isClosed_edgeArc i l).isCompact.prod isCompact_Icc).image
          (D.isOpenEmbedding_slab i).continuous).isClosed) fun l w hw =>
          connectedComponentIn_mem_nhdsWithin_of_isPreconnected
            (((isPreconnected_edgeArc i l).prod isPreconnected_Icc).image _
              (D.isOpenEmbedding_slab i).continuous.continuousOn) hw
    have hFar : ∀ y ∈ P ∩ B', connectedComponentIn (P ∩ B') y ∈ 𝓝[P ∩ B'] y := by
      intro y hy
      have hB'n : ∀ z ∈ B', B' ∈ 𝓝[D.cut] z := fun z hz => by
        rw [hB', connectedComponentIn_eq hz]
        exact connectedComponentIn_cut_mem_nhdsWithin hM (connectedComponentIn_subset _ _ hz)
      rw [← connectedComponentIn_inter_piece (connectedComponentIn_subset _ _)
        (isClosed_component hB) hB'n hy]
      exact nhdsWithin_mono y (inter_subset_inter_right P (connectedComponentIn_subset _ _))
        (D.face_mem_nhdsWithin y hy.1 (connectedComponentIn_subset _ _ hy.2))
    have hMc := hX.isClosed.inter (isClosed_isPreconnected_of_homeomorph hM hs.ball_middle).1
    have hSc := hX.isClosed.inter
      (isCompact_image_slab (D := D) i (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).isClosed
    refine nhdsWithin_le_iff.2 ?_ (show connectedComponentIn (P ∩ joinedBall D i b M) x ∈
      𝓝[P ∩ joinedBall D i b M] x from ?_)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono x inter_subset_right (hJn x hxJ)]
        with z hz hzJ
      exact ⟨hz.1, hzJ⟩
    rw [joinedBall, inter_union_distrib_left, inter_union_distrib_left]
    exact connectedComponentIn_union_mem_nhdsWithin (hMc.union hSc)
      (hX.isClosed.inter (isClosed_component hB))
      (fun y _ => connectedComponentIn_union_mem_nhdsWithin hMc hSc hMid hSlab y) hFar x
  · obtain ⟨-, hK, hKn⟩ := hs.mem_nhdsWithin_otherBalls hM hsep hxR
    have hmem : x ∈ P ∩ connectedComponentIn D.cut x := ⟨hxP, mem_connectedComponentIn hxR.1⟩
    have hKc := isClosed_component (D := D) hxR.1
    rw [connectedComponentIn_inter_piece hK hKc hKn hmem,
      ← connectedComponentIn_inter_piece (connectedComponentIn_subset _ _) hKc
        (fun y hy => connectedComponentIn_eq hy ▸
          connectedComponentIn_cut_mem_nhdsWithin hM (connectedComponentIn_subset _ _ hy)) hmem]
    have hK1 : connectedComponentIn D.cut x ∈ 𝓝[P ∩ splitCut D i s s'] x :=
      nhdsWithin_mono x inter_subset_right (hKn x hmem.2)
    obtain ⟨U, hU, hxU, hUs⟩ := mem_nhdsWithin.1 (D.face_mem_nhdsWithin x hxP hxR.1)
    filter_upwards [self_mem_nhdsWithin, hK1, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)]
      with y hy hyK hyU
    exact hUs ⟨hyU, hy.1, connectedComponentIn_subset _ _ hyK⟩

end IsBigonSplit

end DiscSystem

end SkeinStructure.Guts

end
