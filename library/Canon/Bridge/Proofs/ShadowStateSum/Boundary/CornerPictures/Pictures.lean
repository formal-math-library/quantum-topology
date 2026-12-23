/-
The pictures in the corners from their cuts into blocks.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.BlockPicture
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Labels
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Pictures.Faces
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Pictures.Segment
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Tree
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Untwists
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeSymmetry.Holes
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Charts
import Canon.Bridge.Proofs.ShadowStateSum.Rows.UpFinger

/-!
# The pictures in the corners

With untwistings at all fingers, corners cut into blocks at all vertices give the pictures: that of
each block from its two balls, the faces named by the pairs.  The pictures at a pair within a
vertex are exact mirror images, and on each side of a block the picture is the lift of the half,
moved by a homeomorphism that fixes the far points.

## Main results

* `Canon.ShadowRow.exists_cornerPictures`: the pictures.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open scoped Real

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {X : Set E}
  [Nonempty (Triangle (restrict K X))] {ε : (restrict K X).RegionOrientation}
  {F : (restrict K X).GermFrame}

/-- **The pictures of the blocks in the corners.** -/
theorem exists_cornerPictures (hK : IsSpineComplex (restrict K X)) {A : E → Bool → Set E}
    (hA : ∀ v, {v} ∈ (restrict K X).faces → IsVertexCut K X v (A v))
    {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
    {θ : ∀ v, facesAt K X v 3 → Bool → E → ℝ}
    (hθ : ∀ v, {v} ∈ (restrict K X).faces → IsVertexAngles (A v) (ends v) (θ v))
    (U : RowUntwist ε F) {exchanged : ∀ v, VertexBlock ε F v → Bool}
    {Q : ∀ v, ∀ i : VertexBlock ε F v, BallPair E (BlockNode ε F i.1) (BlockBand ε F i.1)}
    (h : ∀ v, {v} ∈ (restrict K X).faces →
      IsCornerCut K X ε F (A v) (ends v) (θ v) U.g (exchanged v) (Q v)) :
    ∃ (reg : RowBlock ε F → Set E) (face : RowJoint ε F → Set E)
      (coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ) (rim : RowBlock ε F → Fin 10 → Set E)
      (angle : RowBlock ε F → Fin 10 → E → Circle)
      (P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
        (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)),
      IsCornerPictures K X ε F A ends reg face coord rim angle P ∧
      ∀ ξ, reg ξ = (Q (blockVertex ε F ξ) ⟨ξ, rfl⟩).support ∧
        ∃ S : Bool → SphereThree ≃ₜ SphereThree,
          (∀ c, ∀ y ∈ (Q (blockVertex ε F ξ) ⟨ξ, rfl⟩).side c, (P ξ).picture y =
            S c (halfLift c ((Q (blockVertex ε F ξ) ⟨ξ, rfl⟩).toBall c y))) ∧
          (∀ c, S c SphereThree.northPole = SphereThree.northPole) ∧
          ∀ c (p : E3), 25 ≤ p 1 → S c (toSphereThree p) = toSphereThree p := by
  classical
  have hmem : ∀ ξ : RowBlock ε F, ({blockVertex ε F ξ} : Finset E) ∈ (restrict K X).faces :=
    fun ξ => by
      obtain ⟨y, hy⟩ := exists_isNode_blockVertex ε F ξ
      exact (restrict K X).down_closed (IsNode.mem_facesAt hy).1
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)
  let V : RowBlock ε F → E := blockVertex ε F
  have hc := fun ξ => h (V ξ) (hmem ξ)
  let Qb : ∀ ξ, BallPair E (BlockNode ε F ξ) (BlockBand ε F ξ) := fun ξ => Q (V ξ) ⟨ξ, rfl⟩
  let ex : RowBlock ε F → Bool := fun ξ => exchanged (V ξ) ⟨ξ, rfl⟩
  have hfig : ∀ ξ c, (Qb ξ).figure c = rowFigure ε F ξ := fun ξ => (hc ξ).figure_eq ⟨ξ, rfl⟩
  have hside : ∀ ξ c, (Qb ξ).side c = (Qb ξ).support ∩ A (V ξ) (xor c (ex ξ)) :=
    fun ξ => (hc ξ).side_eq ⟨ξ, rfl⟩
  -- the faces and the rims
  let face : RowJoint ε F → Set E := fun c =>
    {y | ∃ ξ, ∃ k : BlockNode ε F ξ, (blockSide ε F ξ k).1 = c ∧ y ∈ (Qb ξ).nodePart k}
  have hface : ∀ ξ (k : BlockNode ε F ξ),
      face (blockSide ε F ξ k).1 = (Qb ξ).nodePart k := fun ξ k => by
    refine Subset.antisymm (fun y ⟨η, l, hl, hy⟩ => ?_) fun y hy => ⟨ξ, k, rfl, hy⟩
    rwa [nodePart_eq_of_blockSide hK hc k l hl.symm]
  let rim : RowBlock ε F → Fin 10 → Set E := fun ξ j => {y | ∃ hj, y ∈ (Qb ξ).bandPart ⟨j, hj⟩}
  have hrim : ∀ ξ (j : BlockBand ε F ξ), rim ξ j = (Qb ξ).bandPart j := fun ξ j =>
    Subset.antisymm (fun y ⟨_, hy⟩ => hy) fun y hy => ⟨j.2, hy⟩
  have hsupp : ∀ ξ (k : BlockNode ε F ξ), (Qb ξ).nodePart k ⊆ (Qb ξ).support :=
    fun ξ k y ⟨c, hy, _⟩ => by cases c; exacts [.inr hy, .inl hy]
  choose coord angle P S hpic hpole hfix hcoord hband using fun ξ =>
    exists_blockPicture ε F ξ (Qb ξ) (hfig ξ) (face := fun k => face (blockSide ε F ξ k).1)
      (rim := rim ξ) (fun k y _ => by rw [hface ξ k]) (fun j y _ => by rw [hrim ξ j])
      (fun k hk => U.isUntwist ξ k hk) (U.turns_add ξ)
  -- the halves cover
  have hcov : ∀ v, {v} ∈ (restrict K X).faces → cornerPiece K X v ⊆ A v true ∪ A v false := by
    intro v hv y hy
    obtain ⟨i, hi⟩ := (h v hv).cover y hy
    rcases hi with hi | hi <;> have := (((h v hv).side_eq i _).subset hi).2 <;>
      cases hxy : exchanged v i <;> simp [hxy] at this <;> simp [this]
  refine ⟨fun ξ => (Qb ξ).support, face, coord, rim, angle, P, ?_,
    fun ξ => ⟨rfl, S ξ, hpic ξ, hpole ξ, hfix ξ⟩⟩
  refine ⟨fun ξ => ((Qb ξ).isCompact_side true).union ((Qb ξ).isCompact_side false),
    fun ξ => (hc ξ).support_subset ⟨ξ, rfl⟩, fun v hv y hy => ?_,
    fun ξ k hk => (hface ξ ⟨k, hk⟩).trans_subset (hsupp ξ ⟨k, hk⟩), fun ξ k hk y e => ?_,
    fun ξ η hne hv y hy => ?_, fun ξ η k hk l hl c b e e' y hy => ?_,
    fun ξ k hk y e => ?_, fun ξ j hj => ?_, fun ξ t ht htc y hy => ?_, fun ξ j t ht => ?_⟩
  · obtain ⟨⟨ξ, rfl⟩, hi⟩ := (h v hv).cover y hy
    exact ⟨ξ, rfl, hi⟩
  · rw [hface ξ ⟨k, hk⟩]
    exact (hc ξ).node_edge ⟨ξ, rfl⟩ ⟨k, hk⟩ y e
  · have hQ : ∀ v (hv : blockVertex ε F η = v), (Q v ⟨η, hv⟩).support = (Qb η).support := by
      rintro v rfl
      rfl
    obtain ⟨k, l, c, b, e, e', hk, -⟩ := (hc ξ).meet ⟨ξ, rfl⟩ ⟨η, hv.symm⟩
      (fun he => hne (congrArg Subtype.val he)) y ⟨hy.1, (hQ _ hv.symm).symm ▸ hy.2⟩
    exact ⟨c, ⟨ξ, k, congrArg Prod.fst (blockSide_of_fingerKey ε F e), hk⟩,
      ⟨k, k.2, congrArg Prod.fst (blockSide_of_fingerKey ε F e)⟩,
      l, l.2, congrArg Prod.fst (blockSide_of_fingerKey ε F e')⟩
  · -- exact mirror images within a vertex
    have key : ∀ (θ' ζ : RowBlock ε F) (k : BlockNode ε F θ') (l : BlockNode ε F ζ) (b : Bool),
        fingerKey ε F θ' k = .inl (c, b) → fingerKey ε F ζ l = .inl (c, !b) →
          upFinger ε F ζ = some l.1 → coord ζ l y = fingerMirror (coord θ' k y) := by
      intro θ' ζ k l b e e' hup
      have hv : blockVertex ε F ζ = V θ' := (blockVertex_eq ε F l.2 e').trans
        (blockVertex_eq ε F k.2 e).symm
      have hQ : ∀ v (hv : blockVertex ε F ζ = v) s, (Q v ⟨ζ, hv⟩).side s = (Qb ζ).side s ∧
          (Q v ⟨ζ, hv⟩).toBall s = (Qb ζ).toBall s := by
        rintro v rfl s
        exact ⟨rfl, rfl⟩
      have hs : blockSide ε F ζ l =
          ((blockSide ε F θ' k).1, !(blockSide ε F θ' k).2) := by
        rw [blockSide_of_fingerKey ε F e', blockSide_of_fingerKey ε F e]
      have hyk : y ∈ (Qb θ').nodePart k := by
        rwa [← hface θ' k, congrArg Prod.fst (blockSide_of_fingerKey ε F e)]
      obtain ⟨s, hys, z, hz, hzy⟩ := hyk
      rw [hfig] at hzy
      obtain ⟨-, hjoin⟩ := (hc θ').join ⟨θ', rfl⟩ ⟨ζ, hv⟩ k l c b e e' hup
      obtain ⟨hyl, hql⟩ := (hjoin s y _ ((bijOn_nodeChart _).mapsTo hz)).1
        ⟨hys, by rw [hzy, node_rowFigure]⟩
      rw [(hQ _ hv _).1] at hyl
      rw [(hQ _ hv _).2] at hql
      obtain ⟨hperm, hswap⟩ := fingerPerm_upFinger ε F hup
      have htw := fingerTwist_upFinger ε F hup
      have hS : planarSlots ε F ζ l = (trueSlots K X ε F θ' k).image Fin.rev := by
        ext n
        have h₁ := mem_trueSlots_rev hK k.2 l.2 hs n
        rw [trueSlots, hperm] at h₁
        simp only [Equiv.Perm.coe_one, Finset.image_id] at h₁
        rw [h₁, Finset.mem_image]
        exact ⟨fun hn => ⟨n.rev, hn, Fin.rev_rev n⟩, by rintro ⟨m, hm, rfl⟩; simpa using hm⟩
      set p := U.g θ' k (nodeChart (planarSlots ε F θ' k) z)
      have hp : p ∈ nodePatch (trueSlots K X ε F θ' k) :=
        (U.isUntwist θ' k k.2).bijOn_node.mapsTo ((bijOn_nodeChart _).mapsTo hz)
      obtain ⟨w, hw, hwe⟩ := (bijOn_nodeChart (planarSlots ε F ζ l)).surjOn
        (show ((-p.1, p.2) : ℝ × ℝ) ∈ nodePatch (planarSlots ε F ζ l) by
          rw [hS]; exact (mem_nodePatch_mirror_iff _ _ _).2 hp)
      rw [hcoord θ' s k y hys z hz hzy,
        hcoord ζ _ l y hyl w hw (by rw [hql, node_rowFigure, hwe]), hswap, U.eq_id ζ l htw hperm,
        Bool.xor_false, id, hwe, hperm]
      simp only [Equiv.Perm.coe_one, Finset.image_id]
      rw [hS]
      exact usedNodeCoord_mirror _ _ _
    rcases (upFinger_or hK hk hl e e').symm with hup | hup
    · rw [key ξ η ⟨k, hk⟩ ⟨l, hl⟩ b e e' hup, fingerMirror_fingerMirror]
    · exact key η ξ ⟨l, hl⟩ ⟨k, hk⟩ (!b) e' (by rwa [Bool.not_not]) hup
  · -- the halves at an edge
    refine ⟨xor (ex ξ) (isCrossFinger ε F ξ k), fun b => ?_⟩
    rw [hface ξ ⟨k, hk⟩]
    have hu := U.isUntwist ξ k hk
    have hb : xor (xor b (ex ξ)) (ex ξ) = b := by simp
    apply Subset.antisymm
    · rintro _ ⟨z, ⟨hz, hzA⟩, rfl⟩
      have hzs : z ∈ (Qb ξ).side (xor b (ex ξ)) := by
        rw [hside, hb]
        exact ⟨hsupp ξ _ hz, hzA⟩
      obtain ⟨w, hw, hwe⟩ := BallPair.exists_node_of_mem (hfig ξ) hz hzs
      rw [hcoord ξ _ ⟨k, hk⟩ z hzs w hw hwe, ← Bool.xor_assoc]
      exact mapsTo_usedNodeCoord _ _ (hu.bijOn_node.mapsTo ((bijOn_nodeChart _).mapsTo hw))
    · intro u hu'
      obtain ⟨p, hp, rfl⟩ := (bijOn_usedNodeCoord _ _).surjOn hu'
      obtain ⟨p₀, hp₀, rfl⟩ := hu.bijOn_node.surjOn hp
      obtain ⟨w, hw, rfl⟩ := (bijOn_nodeChart _).surjOn hp₀
      obtain ⟨z, hz, hze⟩ := ((Qb ξ).bijOn_toBall (xor b (ex ξ))).surjOn
        (sphere_subset_closedBall ((rowFigure ε F ξ).node ⟨k, hk⟩ w).2)
      refine ⟨z, ⟨⟨_, hz, w, hw, by rw [hze, hfig]⟩, ?_⟩, ?_⟩
      · have := ((hside ξ _).subset hz).2
        rwa [hb] at this
      · rw [hcoord ξ _ ⟨k, hk⟩ z hz w hw hze, ← Bool.xor_assoc]
        rfl
  · intro y hy
    obtain ⟨hj', c, hy', -⟩ := hy
    cases c
    exacts [.inr hy', .inl hy']
  · obtain ⟨j, hj, hy'⟩ := (hc ξ).exists_band ⟨ξ, rfl⟩ t ht htc y hy
    exact ⟨j, hj, by rw [hrim]; exact hy'⟩
  · -- the segments
    obtain ⟨lo, hi, σ, hne, hlo, hhi, hb⟩ := (hc ξ).band ⟨ξ, rfl⟩ j t ht
    have hv := hmem ξ
    obtain ⟨base, hbc, hbi, hbe, hbim⟩ :=
      (hθ _ hv).exists_bandBase (hA _ hv) (hcov _ hv) t σ (ex ξ)
    obtain ⟨place, β, hpc, hp0, hp1, hβc, hβ, hband⟩ := hband ξ j
    let par : ℝ → ℝ := fun s => (s - lo) / (hi - lo)
    have hpar : Continuous par := (continuous_id.sub continuous_const).div_const _
    have e0 : par lo = 0 := by simp [par]
    have e1 : par hi = 1 := div_self (sub_ne_zero.2 hne.symm)
    have hrimiff : ∀ y, y ∈ rim ξ j ↔ y ∈ cornerPiece K X (V ξ) ∩ levelPiece K X t ∧
        pathPlace K t (ends (V ξ) t false) (ends (V ξ) t true) y ∈ uIcc lo hi := fun y => by
      rw [hrim]
      exact mem_bandPart_iff_pathPlace (hfig ξ) (hA _ hv) (hθ _ hv) (hcov _ hv) hne hb y
    have hpoint : ∀ y ∈ rim ξ j, ∃ c, y ∈ (Qb ξ).side c ∧ ∃ p ∈ bandDomain,
        (Qb ξ).toBall c y = (rowFigure ε F ξ).band j p ∧
          par (pathPlace K t (ends (V ξ) t false) (ends (V ξ) t true) y) = p.1 ∧
          base (fibrePoint K t y) = circleOver c p.2 := fun y hy => by
      rw [hrim] at hy
      obtain ⟨c, hy, p, hp, he⟩ := hy
      rw [hfig] at he
      obtain ⟨hbs, hpath⟩ := (hb c y p hp).1 ⟨hy, he⟩
      refine ⟨c, hy, p, hp, he, ?_, ?_⟩
      · show par (pathCoord (ends (V ξ)) (θ (V ξ)) t (xor c (ex ξ)) y).1 = p.1
        rw [hpath]
        simp [par, bandPlace, sub_ne_zero.2 hne.symm]
      · have hfib : fibrePoint K t y ∈ levelFibre K X t ∩ A (V ξ) (xor c (ex ξ)) :=
          ⟨(fibrePoint_spec t.2.1.2 ⟨_, t.2.2.1⟩ hbs.1.2).1,
            ((hA _ hv).fibrePoint_iff _ t t.2.1 t.2.2.1 y hbs.1.2).2 hbs.2⟩
        have h2 : θ (V ξ) t (xor c (ex ξ)) (fibrePoint K t y) = (bandFlip σ p).2 :=
          congrArg Prod.snd hpath
        rw [hbe _ _ hfib, h2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        cases σ <;> simp [bandFlip]
    refine ⟨lo, hi, fun s => place (par s), fun s => β (par s), hne, hlo, hhi,
      hpc.comp hpar.continuousOn fun s hs => (exists_add_mul_eq_of_mem_uIcc hne hs).1,
      by simp only [e0]; exact hp0, by simp only [e1]; exact hp1, hβc.comp hpar,
      by simp only [e0, e1]; exact hβ,
      hrimiff, fun y hy => ?_, base, hbc, hbi, fun y hy => ?_, hbim⟩
    · obtain ⟨c, hyc, p, hp, he, hp', -⟩ := hpoint y hy
      show _ = toSphereThree (ribbonTube _ (place (par _), _))
      rw [hp']
      exact (hband c y hyc p hp he).1
    · obtain ⟨c, hyc, p, hp, he, hp', hbase⟩ := hpoint y hy
      show _ = Circle.exp (2 * π * β (par _)) * _
      rw [hp', hbase]
      refine Subtype.ext ?_
      rw [Circle.coe_mul, (hband c y hyc p hp he).2]
      congr 1
      exact Complex.ext (circleOver_re_im c hp.2).1.symm (circleOver_re_im c hp.2).2.symm

end Canon.ShadowRow

end
