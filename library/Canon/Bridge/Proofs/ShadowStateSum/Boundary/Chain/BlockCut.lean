/-
A pair of balls cut into the pairs of the blocks of a tree.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.Blocks

/-!
# A pair of balls cut into blocks

The figure of the tree drops out: what is left is where the ball of each block lies in the ball of
either side of the pair, with its nodes and bands over those of the pair.

## Main definitions

* `Canon.ShadowRow.BlockTree.IsBlockCut`: the pairs of the blocks and the places of their balls.

## Main results

* `Canon.ShadowRow.BlockTree.exists_blockCut`: a pair with the incidences of a tree is cut so;
* `Canon.ShadowRow.BlockTree.IsBlockCut.mem_band_iff`, `mem_node_iff`: bands and nodes.
-/

open Set Metric Function Topology Relation

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace BlockTree

variable {ι : Type} {Node Band : ι → Type} {G : ∀ i, RibbonFigure TwoSphere (Node i) (Band i)}
  (T : BlockTree G) {N B : Type} {Y : Type*} [TopologicalSpace Y]

/-- The pairs `Q` are the blocks of `P`: the ball of the block `i` on the side `c` lies by
`place i c` in the ball of `P` on that side, exchanged or not. -/
structure IsBlockCut (S : Finset ι) (outer : N → Σ k, Node k) (label : (Σ k, Band k) → B)
    (P : BallPair Y N B) (Q : ∀ i : S, BallPair Y (Node i) (Band i))
    (place : ι → Bool → E3 → E3) : Prop where
  figure_eq : ∀ i : S, (Q i).figure = fun _ => G i
  outer_mem : ∀ n, outer n ∈ T.outerNodes S
  continuousOn_place : ∀ i ∈ S, ∀ c, ContinuousOn (place i c) (closedBall 0 1)
  injOn_place : ∀ i ∈ S, ∀ c, InjOn (place i c) (closedBall 0 1)
  mapsTo_place : ∀ i ∈ S, ∀ c, MapsTo (place i c) (closedBall 0 1) (closedBall 0 1)
  toBall_iff : ∀ (i : S) c y, ∀ x ∈ closedBall (0 : E3) 1,
    y ∈ P.side (xor c (T.exchanged i)) ∧ P.toBall (xor c (T.exchanged i)) y = place i c x ↔
      y ∈ (Q i).side c ∧ (Q i).toBall c y = x
  cover : ⋃ i, (Q i).support = P.support
  side_eq : ∀ (i : S) c, (Q i).side c = (Q i).support ∩ P.side (xor c (T.exchanged i))
  meet : ∀ i j : S, i ≠ j → ∀ y, y ∈ (Q i).support → y ∈ (Q j).support →
    ∃ (k : S) (h : (k : ι) ≠ T.root), ((i : ι) = T.parent k ∧ j = k ∨
        (j : ι) = T.parent k ∧ i = k) ∧
      ∃ c, y ∈ (Q k).side c ∧ ∃ w ∈ closedBall (0 : ℂ) 1,
        (Q k).toBall c y = nodeMap (G := G) (T.ownNode h) w
  join : ∀ (i p : S) (h : (i : ι) ≠ T.root), (p : ι) = T.parent i → ∀ c y, ∀ w ∈ closedBall (0 : ℂ) 1,
    (y ∈ (Q p).side c ∧ (Q p).toBall c y = nodeMap (G := G) (T.upNode h) w) ↔
      y ∈ (Q i).side (xor c (xor (T.exchanged p) (T.exchanged i))) ∧
        (Q i).toBall (xor c (xor (T.exchanged p) (T.exchanged i))) y =
          nodeMap (G := G) (T.ownNode h) w
  norm_eq_one_iff : ∀ i ∈ S, ∀ c, ∀ x ∈ closedBall (0 : E3) 1, (‖place i c x‖ = 1 ↔
    ‖x‖ = 1 ∧ ∀ k, T.IsJoined S ⟨i, k⟩ → ∀ w ∈ ball (0 : ℂ) 1, x ≠ (G i).node k w)
  image_node : ∀ n c, place (outer n).1 c '' (nodeMap (G := G) (outer n) '' closedBall 0 1) =
    (fun z => ((P.figure (xor c (T.exchanged (outer n).1))).node n z : E3)) '' closedBall 0 1
  band_eq : ∀ x : Σ k, Band k, x.1 ∈ S → ∃ lo hi σ, lo ≠ hi ∧ lo ∈ Icc (0 : ℝ) 1 ∧
    hi ∈ Icc (0 : ℝ) 1 ∧ ∀ c, ∀ p ∈ bandDomain, place x.1 c ((G x.1).band x.2 p) =
      (P.figure (xor c (T.exchanged x.1))).band (label x) (bandPlace lo hi σ p)
  band_surj : ∀ b β, ∀ p ∈ bandDomain, ∃ x : Σ k, Band k, x.1 ∈ S ∧ label x = β ∧
    ∃ q ∈ bandDomain,
      place x.1 (xor b (T.exchanged x.1)) ((G x.1).band x.2 q) = (P.figure b).band β p

variable {T} {S : Finset ι} {outer : N → Σ k, Node k} {label : (Σ k, Band k) → B}

/-- **The cut into blocks.** -/
theorem exists_blockCut [T2Space Y] [Finite N] [Finite B] [∀ i, Nonempty (Band i)]
    (hS : T.IsRooted S) (hN : BijOn outer univ (T.outerNodes S))
    (hB : BijOn label (T.topBands S) univ) (hlabel : T.IsPathLabel S label)
    (hG : (G T.root).support ≠ univ) (P : BallPair Y N B)
    (hloop : ∀ β, (P.figure true).ends β false ≠ (P.figure true).ends β true)
    (hinc : ∀ n β, (∃ c, (P.figure true).ends β c = n) ↔
      ∃ e, (∃ b, (G (outer n).1).ends e b = (outer n).2) ∧ label ⟨_, e⟩ = β)
    (hconn : (P.figure true).Connected) (hsupp : (P.figure true).support ≠ univ)
    (hsides : ∀ n, ∀ x ∈ (P.figure true).free,
      (x ∈ (P.figure true).node n '' closedBall 0 1 ↔
        x ∈ (P.figure false).node n '' closedBall 0 1))
    (hval : ∀ n, ((P.figure true).endsAt n).ncard ≤ 3)
    (hlink : ∀ u v, ((P.figure true).endsAt u).ncard = 3 → ((P.figure true).endsAt v).ncard = 3 →
      ReflTransGen (P.figure true).Linked u v) :
    ∃ Q place, T.IsBlockCut S outer label P Q place := by
  obtain ⟨F, piece, σ, P', H, hA, hF, hside, hto, hHn, hHb⟩ :=
    exists_blocks hS hN hB hlabel hG P hloop hinc hconn hsupp hsides hval hlink
  obtain ⟨Q, hQ, hQs, hcover⟩ := hA.exists_cut P' hF
  set R : Bool → E3 ≃ₜ E3 := fun b => radialHomeomorph (H b) with hR
  let place : ι → Bool → E3 → E3 := fun i c => (R (xor c (T.exchanged i))).symm ∘ piece i
  have hnorm : ∀ b (x : E3), ‖(R b).symm x‖ = ‖x‖ := fun b x => by
    conv_rhs => rw [← (R b).apply_symm_apply x]
    exact (norm_radialHomeomorph _ _).symm
  have hball : ∀ b (x : E3), (R b).symm x ∈ closedBall (0 : E3) 1 ↔ x ∈ closedBall (0 : E3) 1 :=
    fun b x => by rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hnorm]
  have hband : ∀ b β, ∀ p ∈ bandDomain, (R b).symm (F.band β p : E3) =
      (P.figure b).band β (bandFlip (σ β) p) := fun b β p hp => by
    rw [Homeomorph.symm_apply_eq, hR]
    simp only [radialHomeomorph_coe]
    rw [hHb b β _ (bandFlip_mem hp), bandFlip_bandFlip]
  refine ⟨Q, place, ⟨hQ, hA.outer_mem, fun i hi c => ?_, fun i hi c => ?_, fun i hi c x hx => ?_,
    fun i c y x hx => ?_, ?_, fun i c => ?_, fun i j hne y hi hj => hA.mem_joint_of_mem_inter hQs hne hi hj,
    fun i p h hp c y w hw => hA.toBall_join_iff hQs h hp hw, fun i hi c x hx => ?_,
    fun n c => ?_, fun x hx => ?_, fun b β p hp => ?_⟩⟩
  · exact (R _).symm.continuous.comp_continuousOn (hA.continuousOn_piece i hi)
  · exact (R _).symm.injective.comp_injOn (hA.injOn_piece i hi)
  · exact (hball _ _).2 (hA.piece_mem hi hx)
  · rw [← (hQs i).toBall_eq_iff (hA.injOn_piece i i.2) hx, hside, hto]
    simp only [place, comp_apply]
    rw [Homeomorph.eq_symm_apply]
  · rw [hcover, BallPair.support, BallPair.support, hside]
  · rw [← hside]
    refine Subset.antisymm (fun y hy => ⟨BallPair.mem_support_iff.2 ⟨c, hy⟩,
      (((hQs i).side_eq c).subset hy).1⟩) fun y ⟨hy, hy'⟩ => ?_
    obtain ⟨c', hc'⟩ := BallPair.mem_support_iff.1 hy
    obtain ⟨hb, hmem⟩ := ((hQs i).side_eq c').subset hc'
    refine ((hQs i).side_eq c).superset ⟨hy', ?_⟩
    suffices e : P'.toBall (xor c (T.exchanged i)) y = P'.toBall (xor c' (T.exchanged i)) y by
      rwa [e]
    generalize xor c (T.exchanged i) = b at hy' ⊢
    generalize xor c' (T.exchanged i) = b' at hb ⊢
    cases b <;> cases b'
    exacts [rfl, (P'.toBall_eq y ⟨hb, hy'⟩).symm, P'.toBall_eq y ⟨hy', hb⟩, rfl]
  · simp only [place, comp_apply]
    rw [hnorm, hA.norm_eq_one_iff i hi x hx]
  · have h1 : ∀ z ∈ closedBall (0 : ℂ) 1,
        piece (outer n).1 (nodeMap (G := G) (outer n) z) = F.node n z := hA.node_eq n
    ext u
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ :=
        (hHn (xor c (T.exchanged (outer n).1)) n).superset (mem_image_of_mem _ hz)
      refine ⟨w, hw, ?_⟩
      simp only [place, comp_apply]
      rw [h1 z hz, Homeomorph.eq_symm_apply, hR, radialHomeomorph_coe, e]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := (hHn (xor c (T.exchanged (outer n).1)) n).subset
        (mem_image_of_mem _ (mem_image_of_mem _ hw))
      refine ⟨_, mem_image_of_mem _ hz, ?_⟩
      simp only [place, comp_apply]
      rw [h1 z hz, Homeomorph.symm_apply_eq, hR, radialHomeomorph_coe, e]
  · obtain ⟨lo, hi, τ, hne, hlo, hhi, hp⟩ := hA.band_eq x hx
    refine ⟨lo, hi, xor (σ (label x)) τ, hne, hlo, hhi, fun c p hp' => ?_⟩
    simp only [place, comp_apply]
    rw [hp p hp', hband _ _ _ (bandPlace_mem hlo hhi hp'), bandFlip_bandPlace]
  · obtain ⟨x, hx, hl, q, hq, e⟩ := hA.band_surj β _ (bandFlip_mem (s := σ β) hp)
    refine ⟨x, hx, hl, q, hq, ?_⟩
    simp only [place, comp_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [e, hband b β _ (bandFlip_mem hp), bandFlip_bandFlip]

variable {P : BallPair Y N B} {Q : ∀ i : S, BallPair Y (Node i) (Band i)}
  {place : ι → Bool → E3 → E3} (h : T.IsBlockCut S outer label P Q place)

include h

/-- Over a band of a block is a segment of the band of the pair. -/
theorem IsBlockCut.mem_band_iff {i : S} {e : Band i} {c : Bool} {y : Y} {lo hi : ℝ} {σ : Bool}
    (hp : ∀ p ∈ bandDomain, place i c ((G i).band e p) =
      (P.figure (xor c (T.exchanged i))).band (label ⟨i, e⟩) (bandPlace lo hi σ p))
    {p : ℝ × ℝ} (hp' : p ∈ bandDomain) :
    y ∈ (Q i).side c ∧ (Q i).toBall c y = (G i).band e p ↔
      y ∈ P.side (xor c (T.exchanged i)) ∧ P.toBall (xor c (T.exchanged i)) y =
        (P.figure (xor c (T.exchanged i))).band (label ⟨i, e⟩) (bandPlace lo hi σ p) := by
  rw [← h.toBall_iff i c y _ (sphere_subset_closedBall ((G i).band e p).2), hp p hp']

/-- Over an outer node of a block is the node of the pair. -/
theorem IsBlockCut.mem_node_iff (n : N) {c : Bool} {y : Y} :
    (y ∈ (Q ⟨(outer n).1, (h.outer_mem n).1⟩).side c ∧
        (Q ⟨(outer n).1, (h.outer_mem n).1⟩).toBall c y ∈
          nodeMap (G := G) (outer n) '' closedBall 0 1) ↔
      y ∈ P.side (xor c (T.exchanged (outer n).1)) ∧
        P.toBall (xor c (T.exchanged (outer n).1)) y ∈
          (fun z => ((P.figure (xor c (T.exchanged (outer n).1))).node n z : E3)) ''
            closedBall 0 1 := by
  rw [← h.image_node n c]
  constructor
  · rintro ⟨hy, z, hz, e⟩
    obtain ⟨h₁, h₂⟩ := (h.toBall_iff _ c y _ (nodeMap_mem _ z)).2 ⟨hy, e.symm⟩
    exact ⟨h₁, _, mem_image_of_mem _ hz, h₂.symm⟩
  · rintro ⟨hy, _, ⟨z, hz, rfl⟩, e⟩
    obtain ⟨h₁, h₂⟩ := (h.toBall_iff ⟨_, (h.outer_mem n).1⟩ c y _ (nodeMap_mem _ z)).1 ⟨hy, e.symm⟩
    exact ⟨h₁, z, hz, h₂.symm⟩

end BlockTree

end Canon.ShadowRow

end
