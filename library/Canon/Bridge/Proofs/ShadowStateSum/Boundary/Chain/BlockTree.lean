/-
Blocks joined at nodes along a tree.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.Cut

/-!
# Trees of blocks

Blocks, each a figure on the sphere of a ball, are joined along a tree: every block but the root
has one node glued to a node of its parent, band to band.  The blocks of a set closed under
parents have nodes left over, the outer ones, and their bands run on in paths, each counted by
its segment nearest to the root.

## Main definitions

* `Canon.ShadowRow.RibbonFigure.relabel`: a figure with other names for its nodes and bands;
* `Canon.ShadowRow.bandPlace`: a segment of a band, turned over or not;
* `Canon.ShadowRow.BlockTree`: the tree, with `upNode`, `ownNode`, `outerNodes`, `topBands`;
* `Canon.ShadowRow.BlockTree.IsAssembly`: a figure made of the blocks of a set, and the balls.

## Main results

* `Canon.ShadowRow.BlockTree.IsAssembly.exists_ends_eq_iff`: the bands at an outer node.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace RibbonFigure

variable {X : Type*} [TopologicalSpace X] {N B N' B' : Type*} (F : RibbonFigure X N B)

/-- The figure with other names for its nodes and bands. -/
@[simps]
def relabel (eN : N' ≃ N) (eB : B' ≃ B) : RibbonFigure X N' B' where
  node n := F.node (eN n)
  band e := F.band (eB e)
  ends e b := eN.symm (F.ends (eB e) b)
  continuousOn_node n := F.continuousOn_node _
  injOn_node n := F.injOn_node _
  continuousOn_band e := F.continuousOn_band _
  injOn_band e := F.injOn_band _
  disjoint_node _ _ h := F.disjoint_node (eN.injective.ne h)
  disjoint_band _ _ h := F.disjoint_band (eB.injective.ne h)
  band_end e b a ha := by simpa using F.band_end (eB e) b a ha
  band_node e n x hx h := by
    obtain ⟨b, hb, hn⟩ := F.band_node (eB e) (eN n) x hx h
    exact ⟨b, hb, by simp [hn]⟩

theorem free_relabel (eN : N' ≃ N) (eB : B' ≃ B) : (F.relabel eN eB).free = F.free := by
  simp only [free, relabel_node, relabel_band]
  rw [eN.surjective.iUnion_comp fun n => F.node n '' ball 0 1,
    eB.surjective.iUnion_comp fun e => F.band e '' openBand]

end RibbonFigure

/-- The segment from `lo` to `hi` of a band, turned over across its length or not. -/
def bandPlace (lo hi : ℝ) (σ : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lo + (hi - lo) * p.1, (bandFlip σ p).2)

theorem bandPlace_mem {lo hi : ℝ} (hlo : lo ∈ Icc (0 : ℝ) 1) (hhi : hi ∈ Icc (0 : ℝ) 1)
    {σ : Bool} {p : ℝ × ℝ} (hp : p ∈ bandDomain) : bandPlace lo hi σ p ∈ bandDomain := by
  refine ⟨?_, (bandFlip_mem hp).2⟩
  obtain ⟨⟨h₀, h₁⟩, -⟩ := hp
  have := (convex_Icc (0 : ℝ) 1) hlo hhi (sub_nonneg.2 h₁) h₀ (sub_add_cancel 1 p.1)
  simp only [smul_eq_mul] at this
  simp only [bandPlace]
  rwa [show lo + (hi - lo) * p.1 = (1 - p.1) * lo + p.1 * hi by ring]

theorem bandPlace_bandPlace (lo hi lo' hi' : ℝ) (σ σ' : Bool) (p : ℝ × ℝ) :
    bandPlace lo hi σ (bandPlace lo' hi' σ' p) =
      bandPlace (lo + (hi - lo) * lo') (lo + (hi - lo) * hi') (xor σ σ') p :=
  Prod.ext (by simp only [bandPlace]; ring)
    (by cases σ <;> cases σ' <;> simp [bandPlace, bandFlip])

@[simp]
theorem bandPlace_zero_one (p : ℝ × ℝ) : bandPlace 0 1 false p = p :=
  Prod.ext (by simp [bandPlace]) rfl

variable {ι : Type} {Node Band : ι → Type}

/-- Blocks joined along a tree, each node in one joint at most, and which of them see the sides
exchanged. -/
structure BlockTree (G : ∀ i, RibbonFigure TwoSphere (Node i) (Band i)) where
  /-- The root. -/
  root : ι
  /-- The block before one in the tree. -/
  parent : ι → ι
  /-- The distance from the root. -/
  rank : ι → ℕ
  rank_parent : ∀ i, i ≠ root → rank (parent i) < rank i
  /-- Whether a block sees the two sides exchanged. -/
  exchanged : ι → Bool
  /-- The joint of a block and the one before. -/
  joint : ∀ i, i ≠ root → Joint (G (parent i)).ends (G i).ends
  isMatched : ∀ i h, (joint i h).IsMatched
  upNode_inj : ∀ i j hi hj, (⟨parent i, (joint i hi).node₁⟩ : Σ k, Node k) =
    ⟨parent j, (joint j hj).node₁⟩ → i = j
  upNode_ne : ∀ i j hi hj,
    (⟨parent i, (joint i hi).node₁⟩ : Σ k, Node k) ≠ ⟨j, (joint j hj).node₂⟩
  isClosed_free : ∀ i, IsClosed (G i).free
  ends_ne : ∀ i e, (G i).ends e false ≠ (G i).ends e true

namespace BlockTree

variable {G : ∀ i, RibbonFigure TwoSphere (Node i) (Band i)} (T : BlockTree G)

/-- The node of the parent at the joint of a block. -/
def upNode {i : ι} (h : i ≠ T.root) : Σ k, Node k :=
  ⟨T.parent i, (T.joint i h).node₁⟩

/-- The node of a block at its joint with the parent. -/
def ownNode {i : ι} (h : i ≠ T.root) : Σ k, Node k :=
  ⟨i, (T.joint i h).node₂⟩

/-- The chart of a node, as a map into the ball. -/
def nodeMap (x : Σ k, Node k) (z : ℂ) : E3 :=
  (G x.1).node x.2 z

theorem nodeMap_mem (x : Σ k, Node k) (z : ℂ) : nodeMap (G := G) x z ∈ closedBall (0 : E3) 1 :=
  sphere_subset_closedBall ((G x.1).node x.2 z).2

/-- A point of one node chart of a block is of no other. -/
theorem nodeMap_inj {x y : Σ k, Node k} (h : x.1 = y.1) {z w : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1)
    (e : nodeMap (G := G) x z = nodeMap (G := G) y w) : x = y ∧ z = w := by
  obtain ⟨i, m⟩ := x
  obtain ⟨j, m'⟩ := y
  dsimp only at h
  subst h
  have hm : m = m' := by_contra fun hne => disjoint_left.1 ((G i).disjoint_node hne)
    (mem_image_of_mem _ hz) ⟨w, hw, (Subtype.ext e).symm⟩
  subst hm
  exact ⟨rfl, (G i).injOn_node m hz hw (Subtype.ext e)⟩

/-- A set of blocks with the root and the parents of all. -/
def IsRooted (S : Finset ι) : Prop :=
  T.root ∈ S ∧ ∀ i ∈ S, i ≠ T.root → T.parent i ∈ S

/-- A node at a joint within a set of blocks. -/
def IsJoined (S : Finset ι) (x : Σ k, Node k) : Prop :=
  ∃ i ∈ S, ∃ h : i ≠ T.root, x = T.upNode h ∨ x = T.ownNode h

/-- The nodes left over by the joints of a set of blocks. -/
def outerNodes (S : Finset ι) : Set (Σ k, Node k) :=
  {x | x.1 ∈ S ∧ ¬T.IsJoined S x}

/-- The segments that start the paths of bands of a set of blocks. -/
def topBands (S : Finset ι) : Set (Σ k, Band k) :=
  {x | x.1 ∈ S ∧ ∀ h : x.1 ≠ T.root, ∀ b, (G x.1).ends x.2 b ≠ (T.joint x.1 h).node₂}

/-- Partners have one label. -/
def IsPathLabel {B : Type} (S : Finset ι) (label : (Σ k, Band k) → B) : Prop :=
  ∀ i ∈ S, ∀ (h : i ≠ T.root) e, (∃ b, (G (T.parent i)).ends e b = (T.joint i h).node₁) →
    label ⟨i, (T.joint i h).partner e⟩ = label ⟨T.parent i, e⟩

/-- The figure `F` with nodes `N` and bands `B` is that of the blocks of `S` glued along the
joints, `piece i` being the place of the ball of the block `i` in the ball. -/
structure IsAssembly (S : Finset ι) {N B : Type} (outer : N → Σ k, Node k)
    (label : (Σ k, Band k) → B) (F : RibbonFigure TwoSphere N B) (piece : ι → E3 → E3) : Prop where
  outer_mem : ∀ n, outer n ∈ T.outerNodes S
  isClosed_free : IsClosed F.free
  ends_ne : ∀ β, F.ends β false ≠ F.ends β true
  continuousOn_piece : ∀ i ∈ S, ContinuousOn (piece i) (closedBall 0 1)
  injOn_piece : ∀ i ∈ S, InjOn (piece i) (closedBall 0 1)
  cover : (⋃ i ∈ S, piece i '' closedBall 0 1) = closedBall 0 1
  eq_imp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ closedBall (0 : E3) 1, ∀ y ∈ closedBall (0 : E3) 1,
    piece i x = piece j y → ∃ k ∈ S, ∃ h : k ≠ T.root, ∃ w ∈ closedBall (0 : ℂ) 1,
      (i = T.parent k ∧ j = k ∧ x = nodeMap (G := G) (T.upNode h) w ∧
          y = nodeMap (G := G) (T.ownNode h) w) ∨
        (j = T.parent k ∧ i = k ∧ y = nodeMap (G := G) (T.upNode h) w ∧
          x = nodeMap (G := G) (T.ownNode h) w)
  join : ∀ k ∈ S, ∀ h : k ≠ T.root, ∀ w ∈ closedBall (0 : ℂ) 1,
    piece (T.parent k) (nodeMap (G := G) (T.upNode h) w) =
      piece k (nodeMap (G := G) (T.ownNode h) w)
  norm_eq_one_iff : ∀ i ∈ S, ∀ x ∈ closedBall (0 : E3) 1, (‖piece i x‖ = 1 ↔
    ‖x‖ = 1 ∧ ∀ k, T.IsJoined S ⟨i, k⟩ → ∀ w ∈ ball (0 : ℂ) 1, x ≠ (G i).node k w)
  node_eq : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1,
    piece (outer n).1 (nodeMap (G := G) (outer n) z) = F.node n z
  band_eq : ∀ x : Σ k, Band k, x.1 ∈ S → ∃ lo hi σ, lo ≠ hi ∧ lo ∈ Icc (0 : ℝ) 1 ∧
    hi ∈ Icc (0 : ℝ) 1 ∧ ∀ p ∈ bandDomain,
      piece x.1 ((G x.1).band x.2 p) = F.band (label x) (bandPlace lo hi σ p)
  band_surj : ∀ β, ∀ p ∈ bandDomain, ∃ x : Σ k, Band k, x.1 ∈ S ∧ label x = β ∧
    ∃ q ∈ bandDomain, piece x.1 ((G x.1).band x.2 q) = F.band β p
  mem_free_iff : ∀ i ∈ S, ∀ x ∈ closedBall (0 : E3) 1,
    piece i x ∈ Subtype.val '' F.free ↔ x ∈ Subtype.val '' (G i).free

variable {T} {S : Finset ι} {N B : Type} {outer : N → Σ k, Node k} {label : (Σ k, Band k) → B}
  {F : RibbonFigure TwoSphere N B} {piece : ι → E3 → E3} (hA : T.IsAssembly S outer label F piece)

include hA

theorem IsAssembly.piece_mem {i : ι} (hi : i ∈ S) {x : E3} (hx : x ∈ closedBall (0 : E3) 1) :
    piece i x ∈ closedBall (0 : E3) 1 :=
  hA.cover.subset (mem_biUnion hi (mem_image_of_mem _ hx))

/-- A point that goes to an outer node comes from it. -/
theorem IsAssembly.eq_of_piece_eq_node {n : N} {j : ι} (hj : j ∈ S) {y : E3}
    (hy : y ∈ closedBall (0 : E3) 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h : piece j y = F.node n z) : j = (outer n).1 ∧ y = nodeMap (G := G) (outer n) z := by
  obtain ⟨hm, hout⟩ := hA.outer_mem n
  rw [← hA.node_eq n z hz] at h
  by_cases hne : j = (outer n).1
  · subst hne
    exact ⟨rfl, hA.injOn_piece _ hj hy (nodeMap_mem _ z) h⟩
  · refine absurd ?_ hout
    obtain ⟨k, hk, hr, w, hw, ⟨-, hi, -, e⟩ | ⟨hi, -, e, -⟩⟩ :=
      hA.eq_imp j hj _ hm hne y hy _ (nodeMap_mem _ z) h <;>
    refine ⟨k, hk, hr, ?_⟩
    exacts [.inr (nodeMap_inj hi hz hw e).1, .inl (nodeMap_inj hi hz hw e).1]

/-- The end of a segment at an outer node is the end of its path there. -/
theorem IsAssembly.place_end {n : N} {e : Band (outer n).1} {b : Bool}
    (hb : (G (outer n).1).ends e b = (outer n).2) {lo hi : ℝ} {σ : Bool}
    (hlo : lo ∈ Icc (0 : ℝ) 1) (hhi : hi ∈ Icc (0 : ℝ) 1)
    (hp : ∀ p ∈ bandDomain,
      piece (outer n).1 ((G (outer n).1).band e p) =
        F.band (label ⟨_, e⟩) (bandPlace lo hi σ p)) :
    ∃ c, lo + (hi - lo) * endTime b = endTime c ∧ F.ends (label ⟨_, e⟩) c = n := by
  have h0 : (endTime b, (0 : ℝ)) ∈ bandDomain := ⟨endTime_mem b, by norm_num, zero_le_one⟩
  obtain ⟨z, hz, he⟩ := (G _).band_end e b 0 ⟨by norm_num, zero_le_one⟩
  rw [hb] at he
  obtain ⟨c, hc, hn⟩ := F.band_node (label ⟨_, e⟩) n _ (bandPlace_mem hlo hhi (σ := σ) h0)
    ⟨z, sphere_subset_closedBall hz, Subtype.ext (by
      rw [← hA.node_eq n z (sphere_subset_closedBall hz), ← hp _ h0, ← he]; rfl)⟩
  exact ⟨c, hc, hn⟩

/-- The bands at an outer node are those that end there. -/
theorem IsAssembly.exists_ends_eq_iff {n : N} {β : B} :
    (∃ c, F.ends β c = n) ↔
      ∃ e, (∃ b, (G (outer n).1).ends e b = (outer n).2) ∧ label ⟨_, e⟩ = β := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨z, hz, he⟩ := F.band_end β c 0 ⟨by norm_num, zero_le_one⟩
    rw [hc] at he
    obtain ⟨⟨j, e⟩, hj, hlab, q, hq, hq'⟩ :=
      hA.band_surj β (endTime c, 0) ⟨endTime_mem c, by norm_num, zero_le_one⟩
    dsimp only at hj hq'
    rw [← he] at hq'
    obtain ⟨rfl, hy⟩ := hA.eq_of_piece_eq_node hj
      (sphere_subset_closedBall ((G j).band e q).2) (sphere_subset_closedBall hz) hq'
    obtain ⟨b, -, hb⟩ := (G _).band_node e (outer n).2 q hq
      ⟨z, sphere_subset_closedBall hz, (Subtype.ext hy).symm⟩
    exact ⟨e, ⟨b, hb⟩, hlab⟩
  · rintro ⟨e, ⟨b, hb⟩, rfl⟩
    obtain ⟨lo, hi, σ, -, hlo, hhi, hp⟩ := hA.band_eq ⟨_, e⟩ (hA.outer_mem n).1
    obtain ⟨c, -, hc⟩ := hA.place_end hb hlo hhi hp
    exact ⟨c, hc⟩

/-- Two segments at an outer node are on two paths. -/
theorem IsAssembly.label_inj {n : N} {e f : Band (outer n).1} {b b' : Bool}
    (hb : (G (outer n).1).ends e b = (outer n).2) (hb' : (G (outer n).1).ends f b' = (outer n).2)
    (h : label ⟨_, e⟩ = label ⟨_, f⟩) : e = f := by
  obtain ⟨lo, hi, σ, -, hlo, hhi, hp⟩ := hA.band_eq ⟨_, e⟩ (hA.outer_mem n).1
  obtain ⟨lo', hi', σ', -, hlo', hhi', hp'⟩ := hA.band_eq ⟨_, f⟩ (hA.outer_mem n).1
  dsimp only at hp hp'
  obtain ⟨c, hc, hn⟩ := hA.place_end hb hlo hhi hp
  obtain ⟨c', hc', hn'⟩ := hA.place_end hb' hlo' hhi' hp'
  have hcc : c = c' := by
    rw [← h] at hn'
    by_contra hne
    cases c <;> cases c' <;> first | exact hne rfl | exact hA.ends_ne _ (hn.trans hn'.symm) |
      exact hA.ends_ne _ (hn'.trans hn.symm)
  subst hcc
  have h0 : ∀ s, (endTime s, (0 : ℝ)) ∈ bandDomain :=
    fun s => ⟨endTime_mem s, by norm_num, zero_le_one⟩
  by_contra hne
  refine disjoint_left.1 ((G (outer n).1).disjoint_band hne) (mem_image_of_mem _ (h0 b))
    ⟨_, h0 b', ?_⟩
  refine Subtype.ext (hA.injOn_piece _ (hA.outer_mem n).1
    (sphere_subset_closedBall ((G _).band f _).2) (sphere_subset_closedBall ((G _).band e _).2) ?_)
  rw [hp' _ (h0 b'), hp _ (h0 b), h]
  congr 2
  exact Prod.ext (hc'.trans hc.symm) (by cases σ <;> cases σ' <;> simp [bandPlace, bandFlip])

end BlockTree

end Canon.ShadowRow

end
