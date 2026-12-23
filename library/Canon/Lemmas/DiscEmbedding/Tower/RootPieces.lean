/-
Root pieces of a first stage from a node step.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.RoomStep
import Canon.Lemmas.DiscEmbedding.HandleModel.StageModels
import Canon.Lemmas.DiscEmbedding.Tower.RootRoom

/-!
# Root pieces of a first stage

The root of a tower needs no chambers, so its block is one stage, with halved children.  Let the
model of this stage be embedded in the interior of a 4-manifold, and let each child circle have a
node state in an open set off the image, disjoint for different children.  A node step puts a piece
on each child, whose part below the levels still carries a state of the thinner circle; pulled
back into the long handle of the child this part is the room of the child.  So the stage with
these rooms is a good first block for an extension step of the model embedded in the manifold.

## Main definitions

* `DiscEmbedding.rootHandle`, `DiscEmbedding.rootBlock`, `DiscEmbedding.rootHandles`: the block.

## Main results

* `DiscEmbedding.exists_rootPieces`: the step, the first blocks and the map of their model.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (SolidTorus StageKind)

attribute [local instance] ChartedPattern.finite BingWhitehead.Tower.finite

/-- A child of the first block: a child of the stage, halved. -/
def rootHandle (n : ℕ) (c : Fin n × Bool) : ℂ × ℂ → ℂ × ℂ :=
  StageHandle.child n c ∘ halfHandle

theorem isLevelled_rootHandle {n : ℕ} (c : Fin n × Bool) :
    IsLevelled (rootHandle n c) ((StageHandle.pattern n c).comp StageHandle.halfTorus) :=
  (StageHandle.isLevelled_child c).comp isLevelled_halfHandle

theorem norm_rootHandle_fst_lt {n : ℕ} (c : Fin n × Bool) {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) : ‖(rootHandle n c z).1‖ < 1 :=
  have h := handle_bound (isHandleMap_halfHandle.mapsTo hz)
  StageHandle.norm_child_fst_lt c h.1 h.2

theorem disjoint_rootHandle (n : ℕ) :
    Pairwise (Disjoint on fun c => rootHandle n c '' closedBall 0 1) := fun c d h => by
  show Disjoint ((_ ∘ halfHandle) '' _) ((_ ∘ halfHandle) '' _)
  rw [image_comp, image_comp]
  exact (StageHandle.disjoint_child_handle h).mono
    (image_mono isHandleMap_halfHandle.mapsTo.image_subset)
    (image_mono isHandleMap_halfHandle.mapsTo.image_subset)

theorem count_emptyTower (k : ℕ) : ∀ m, emptyTower.count k m = k - m
  | 0 => rfl
  | m + 1 => by
    show emptyTower.count k m - 1 = _
    rw [count_emptyTower k m]
    rfl

/-- The first block of a stage with `n` punctured tori, for any number of chambers: its stages
before the last are empty but for the root. -/
def rootBlock (n k : ℕ) : Block Unit k where
  tower := consTower emptyTower Unit .bing Empty.elim (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim)
  root := inferInstanceAs (Unique Unit)
  length := k
  count_eq_zero := by
    cases k with
    | zero => rfl
    | succ m =>
      refine (count_consTower emptyTower Unit .bing Empty.elim _ _ _ (m + 1) m).trans ?_
      exact (count_emptyTower _ _).trans (Nat.sub_self m)
  pattern _ := StageHandle.chartedPattern n
  next _ _ := ()

/-- The handles of the first block. -/
def rootHandles (n k : ℕ) : (rootBlock n k).Handles where
  map c := rootHandle n c.2
  isHandleMap := by
    cases k with
    | zero => exact fun c => (isLevelled_rootHandle c.2).isHandleMap
    | succ m => exact fun c => Empty.elim c.1
  norm_fst_lt c _ hz := norm_rootHandle_fst_lt c.2 hz
  disjoint := by
    cases k with
    | zero => exact fun c d h => disjoint_rootHandle n fun e => h (Sigma.ext rfl (heq_of_eq e))
    | succ m => exact fun c => Empty.elim c.1

/-- Without chambers every child of the stage is a child of the first block. -/
theorem blockDom_rootHandles {n k : ℕ} (hk : k = 0) (r t : ℝ) :
    blockDom r t (rootHandles n k).map = blockDom r t (rootHandle n) := by
  subst hk
  refine congrArg ({z : ℂ × ℂ | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ t} \ ·) (Subset.antisymm
    (iUnion_subset fun c => subset_iUnion (fun d => longMap r (rootHandle n d) '' _) c.2)
    (iUnion_subset fun d =>
      subset_iUnion (fun c => longMap r ((rootHandles n 0).map c) '' _) ⟨(), d⟩))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- **Root pieces.**  An embedded model of a stage with halved children, the children with node
states in disjoint open sets off it, gives an extension step, good first blocks for it and a map
of their model which is the given one on the stage and lies in those open sets elsewhere. -/
theorem exists_rootPieces [T2Space M] (hN : IsNodeStep M) {n : ℕ} {ψ : ℂ × ℂ → M}
    {Y : Fin n × Bool → Set M}
    (hc : ContinuousOn ψ (blockDom (cellRadius []) (topRadius []) (rootHandle n)))
    (hi : InjOn ψ (blockDom (cellRadius []) (topRadius []) (rootHandle n)))
    (hint : MapsTo ψ (blockDom (cellRadius []) (topRadius []) (rootHandle n))
      ((𝓡∂ 4).interior M))
    (hY : ∀ c, IsOpen (Y c)) (hYi : ∀ c, Y c ⊆ (𝓡∂ 4).interior M)
    (hYd : Pairwise (Disjoint on Y))
    (hYψ : ∀ c, Disjoint (Y c)
      (ψ '' blockDom (cellRadius []) (topRadius []) (rootHandle n)))
    (hs : ∀ c, IsNodeState (topRadius [true])
      (fun z => ψ (longMap (cellRadius []) (rootHandle n c) z)) (Y c)) :
    ∃ (G : List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop) (R : ∀ k, RootPiece k)
      (κ : ℂ × ℂ → M), IsExtensionStep G ∧ (∀ k, (R k).IsGood G) ∧
      ContinuousOn κ (R rootChambers).model ∧ InjOn κ (R rootChambers).model ∧
      MapsTo κ (R rootChambers).model ((𝓡∂ 4).interior M) ∧
      ∀ z ∈ (R rootChambers).model,
        (z ∈ blockDom (cellRadius []) (topRadius []) (rootHandle n) ∧ κ z = ψ z) ∨
          (‖z.1‖ < 1 ∧ κ z ∈ ⋃ c, Y c) := by
  classical
  set r := cellRadius [] with hrdef
  set T := topRadius [] with hTdef
  set D := blockDom r T (rootHandle n) with hD
  have hr : 0 < r := cellRadius_pos []
  have hrT : r ≤ T := (cellRadius_lt_topRadius []).le
  have hT : topRadius [true] = T := topRadius_cons_true []
  have hF := fun c => (isLevelled_rootHandle (n := n) c).isHandleMap
  have hL := fun c => (hF c).isLong hr
  have hedge : ∀ c, ∀ q ∈ edge T, longMap r (rootHandle n c) q ∈ D := fun c q hq => by
    rw [hD, ← blockDom_rootHandles (n := n) (k := 0) rfl r T]
    exact (rootHandles n 0).longMap_mem_blockDom hr hrT ⟨(), c⟩ hq
  have hout : ∀ c, ∀ q : ℂ × ℂ, ‖q.1‖ < 1 → longMap r (rootHandle n c) q ∉ D :=
    fun c q hq h => h.2 (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  -- the pieces on the children
  choose P hP _ hlow using fun c => hN [true] _ (Y c) (hY c) (hYi c) (hs c) 0 {Y c}
    ⟨fun U hU => (hU : U = Y c) ▸ hY c, (sUnion_singleton (Y c)).symm.subset⟩
  let E : ∀ _c : Fin n × Bool, Set (ℂ × ℂ) := fun c =>
    blockDom (cellRadius [true]) (topRadius [true]) (P c).handles.map
  let K : Fin n × Bool → Set (ℂ × ℂ) := fun c => longMap r (rootHandle n c) '' E c
  have hEc : ∀ c, IsCompact (E c) := fun c =>
    isCompact_blockDom (cellRadius_pos _) (P c).handles.isHandleMap
  have hKc : ∀ c, IsCompact (K c) := fun c =>
    (hEc c).image_of_continuousOn ((hL c).continuousOn.mono fun _ h => h.1.1)
  have hKd : ∀ {c d : Fin n × Bool} {q q' : ℂ × ℂ}, q ∈ E c → q' ∈ E d →
      longMap r (rootHandle n c) q = longMap r (rootHandle n d) q' → c = d ∧ q = q' := by
    intro c d q q' hq hq' he
    obtain rfl : c = d := by_contra fun h => disjoint_left.1
      ((hF c).disjoint_longMap hr (hF d) (disjoint_rootHandle n h)) ⟨q, hq.1.1, rfl⟩
      ⟨q', hq'.1.1, he.symm⟩
    exact ⟨rfl, (hL c).injOn hq.1.1 hq'.1.1 he⟩
  -- the glued map
  let e : ℂ × ℂ → M := fun z =>
    if z ∈ D then ψ z else if h : ∃ c, z ∈ K c then
      (P h.choose).map (invFunOn (longMap r (rootHandle n h.choose)) (E h.choose) z)
    else ψ z
  have heD : EqOn e ψ D := fun z hz => if_pos hz
  have heK : ∀ c, ∀ q ∈ E c, e (longMap r (rootHandle n c) q) = (P c).map q := fun c q hq => by
    rcases hq.1.1.lt_or_eq with h1 | h1
    · have hex : ∃ d, longMap r (rootHandle n c) q ∈ K d := ⟨c, q, hq, rfl⟩
      simp only [e, if_neg (hout c q h1), dif_pos hex]
      obtain ⟨q', hq', he⟩ := hex.choose_spec
      obtain ⟨hd, -⟩ := hKd hq' hq he
      rw [hd, ((hL c).injOn.mono fun x hx => hx.1.1).leftInvOn_invFunOn hq]
    · rw [heD (hedge c q ⟨h1, hq.1.2.trans_eq hT⟩)]
      exact ((hP c).eqOn_edge ⟨h1, hq.1.2⟩).symm
  have hcases : ∀ z ∈ D ∪ ⋃ c, K c, z ∈ D ∨
      ∃ c, ∃ q ∈ E c, ‖q.1‖ < 1 ∧ longMap r (rootHandle n c) q = z := by
    rintro z (hz | hz)
    · exact Or.inl hz
    obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hz
    rcases hq.1.1.lt_or_eq with h1 | h1
    · exact Or.inr ⟨c, q, hq, h1, rfl⟩
    · exact Or.inl (hedge c q ⟨h1, hq.1.2.trans_eq hT⟩)
  have hnew : ∀ c, ∀ q ∈ E c, ‖q.1‖ < 1 → e (longMap r (rootHandle n c) q) ∈ Y c :=
    fun c q hq h1 => (heK c q hq).symm ▸ (hP c).mapsTo_room ⟨hq, h1⟩
  set Q := D ∪ ⋃ c, K c with hQdef
  have hQ : IsCompact Q := (isCompact_blockDom hr hF).union (isCompact_iUnion hKc)
  have hec : ContinuousOn e Q := by
    let A : Option (Fin n × Bool) → Set (ℂ × ℂ) := fun o => o.elim D K
    refine ((locallyFinite_of_finite A).continuousOn_iUnion ?_ ?_).mono fun z hz => ?_
    · rintro (_ | c)
      exacts [(isCompact_blockDom hr hF).isClosed, (hKc c).isClosed]
    · rintro (_ | c)
      · exact hc.congr heD
      · refine (continuousOn_comp_invFunOn (g := (P c).map) (hEc c) Subset.rfl
          ((hL c).continuousOn.mono fun _ h => h.1.1) ((hL c).injOn.mono fun _ h => h.1.1)
          (hP c).continuousOn).congr ?_
        rintro _ ⟨q, hq, rfl⟩
        rw [heK c q hq]
        exact congrArg _
          (((hL c).injOn.mono fun x hx => hx.1.1).leftInvOn_invFunOn hq).symm
    · rcases hz with hz | hz
      · exact mem_iUnion.2 ⟨none, hz⟩
      · obtain ⟨c, hc'⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨some c, hc'⟩
  have hei : InjOn e Q := by
    intro z hz z' hz' he
    rcases hcases z hz with hz | ⟨c, q, hq, h1, rfl⟩ <;>
      rcases hcases z' hz' with hz' | ⟨d, q', hq', h1', rfl⟩
    · exact hi hz hz' (by rwa [heD hz, heD hz'] at he)
    · rw [heD hz] at he
      exact absurd ⟨z, hz, he⟩ (disjoint_left.1 (hYψ d) (hnew d q' hq' h1'))
    · rw [heD hz'] at he
      exact absurd ⟨z', hz', he.symm⟩ (disjoint_left.1 (hYψ c) (hnew c q hq h1))
    · obtain rfl : c = d := by_contra fun h =>
        disjoint_left.1 (hYd h) (hnew c q hq h1) (he ▸ hnew d q' hq' h1')
      rw [heK c q hq, heK c q' hq'] at he
      rw [(hP c).injOn hq hq' he]
  have heint : MapsTo e Q ((𝓡∂ 4).interior M) := fun z hz => by
    rcases hcases z hz with hz | ⟨c, q, hq, h1, rfl⟩
    exacts [(heD hz).symm ▸ hint hz, hYi c (hnew c q hq h1)]
  -- the rooms
  let W : Fin n × Bool → Set (ℂ × ℂ) := fun c =>
    blockLow (cellRadius [true]) (bottomRadius [true]) (P c).handles.map ∩
      (P c).map ⁻¹' (⋃ d, (P c).region d)ᶜ
  let V : Fin n × Bool → Set (ℂ × ℂ) := fun c => longMap r (rootHandle n c) '' W c
  have hlowE : ∀ c, W c ⊆ E c := fun c z hz =>
    blockLow_subset_blockDom (bottomRadius_lt_topRadius [true]).le _ hz.1
  have heV : ∀ c, e '' V c = (P c).lowRoom [true] := fun c => by
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      show e (longMap r (rootHandle n c) q) ∈ _
      rw [heK c q (hlowE c hq)]
      exact ⟨⟨q, hq.1, rfl⟩, hq.2⟩
    · rintro _ ⟨⟨q, hq, rfl⟩, hn⟩
      exact ⟨q, ⟨hq, hn⟩, heK c q (hlowE c ⟨hq, hn⟩)⟩
  have hVQ : ∀ c, V c ⊆ Q := fun c =>
    (image_mono (hlowE c)).trans ((subset_iUnion K c).trans subset_union_right)
  have hVo : ∀ c, IsOpen (V c) := fun c => by
    refine (hL c).isOpen_image ?_ fun z hz => hz.1.1.1
    exact ((hP c).continuousOn.mono (blockLow_subset_blockDom
      (bottomRadius_lt_topRadius [true]).le _)).isOpen_inter_preimage
        (BlockPiece.blockLow_isOpen (cellRadius_pos _) (P c).handles.isHandleMap)
        (isClosed_iUnion_of_finite fun d => ((hP c).isCompact_region d).isClosed).isOpen_compl
  let R : ∀ k, RootPiece k := fun k => ⟨rootBlock n k, rootHandles n k, fun c => V c.2⟩
  have h512 : topRadius [false] ≤ T :=
    (topRadius_false_lt_bottomRadius_true []).le.trans
      ((bottomRadius_lt_topRadius [true]).le.trans_eq hT)
  have hgood : ∀ k, (R k).IsGood (roomGood e Q) := fun k =>
    { isOpen_room := fun c => hVo c.2
      room_subset := fun c => image_mono fun z hz => hz.1.1
      good := fun c => ⟨hVQ c.2, fun q hq => Or.inl (hedge c.2 q ⟨hq.1, hq.2.trans h512⟩), by
        show IsNodeState (topRadius [false]) _ (e '' V c.2)
        rw [show e '' V c.2 = (P c.2).lowRoom [true] from heV c.2]
        exact (hlow c.2 _ (topRadius_false_lt_bottomRadius_true [])).mono le_rfl fun q hq =>
          heD (hedge c.2 q ⟨hq.1, hq.2.trans h512⟩)⟩ }
  have hmodel : (R rootChambers).model ⊆ Q := by
    refine union_subset ?_ (iUnion_subset fun c => hVQ c.2)
    rw [blockDom_rootHandles rootChambers_eq_zero]
    exact fun z hz => Or.inl ⟨⟨hz.1.1, hz.1.2.trans (le_of_eq_of_le
      (by norm_num [topRadius, sheetRadius, levelAt]) h512)⟩, hz.2⟩
  refine ⟨roomGood e Q, R, e, isExtensionStep_roomGood hN hQ hec hei heint, hgood,
    hec.mono hmodel, hei.mono hmodel, heint.mono_left hmodel, fun z hz => ?_⟩
  rcases hcases z (hmodel hz) with h | ⟨c, q, hq, h1, rfl⟩
  exacts [Or.inl ⟨h, heD h⟩, Or.inr ⟨(hL c).mapsTo_open h1, mem_iUnion.2 ⟨c, hnew c q hq h1⟩⟩]

end DiscEmbedding
