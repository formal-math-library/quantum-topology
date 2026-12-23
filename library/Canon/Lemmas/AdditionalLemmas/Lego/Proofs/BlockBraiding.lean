/-
The exchange of the two blocks of a node of a bracketing is a braiding move.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Fusion
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BlockExchange
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsSteps

/-!
# Braiding moves at the nodes of bracketings

In a parametrisation of a surface of genus zero, a braiding move in the pair of pants of a node
leads from the marking of a bracketing, read after the exchange of the two blocks of the node, to
the marking of the bracketing with these blocks exchanged.  The two markings agree outside this pair
of pants.

## Main definition

* `AdditionalLemmas.Lego.IsExchange x t t'`: the blocks of the node `x` of `t` are exchanged in `t'`.

## Main results

* `AdditionalLemmas.Lego.exists_isExchange`: the blocks of every node can be exchanged.
* `AdditionalLemmas.Lego.IsExchange.isBraidingBy`: the braiding move.
* `AdditionalLemmas.Lego.IsExchange.agreeOutside`: it changes nothing outside the node.
-/

open scoped Manifold ContDiff
open Metric Set BordismPresentation.GenusZero Surface

noncomputable section

namespace AdditionalLemmas.Lego

variable {k s : ℕ} {t t' : Bracketing Unit} {x y : ℕ × ℕ × ℕ}

/-! ### Exchanging the blocks of a node -/

/-- The first letter of the node `y` after the two blocks of the node `x` have changed places. -/
def exchangeStart (x y : ℕ × ℕ × ℕ) : ℕ :=
  if x.1 ≤ y.1 ∧ y.1 + y.2.1 + y.2.2 ≤ x.1 + x.2.1 then y.1 + x.2.2
  else if x.1 + x.2.1 ≤ y.1 ∧ y.1 + y.2.1 + y.2.2 ≤ x.1 + x.2.1 + x.2.2 then y.1 - x.2.1
  else y.1

/-- The node `y` after the two blocks of the node `x` have changed places. -/
def exchangeNode (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if y = x then (x.1, x.2.2, x.2.1) else (exchangeStart x y, y.2)

/-- The bracketing `t'` is `t` with the two blocks of the node `x` exchanged. -/
structure IsExchange (x : ℕ × ℕ × ℕ) (t t' : Bracketing Unit) : Prop where
  /-- It is a node of the first bracketing. -/
  mem : x ∈ pieces 0 t
  /-- The numbers of letters agree. -/
  size_eq : size t' = size t
  /-- The nodes move with the blocks. -/
  mem_iff : ∀ z, z ∈ pieces 0 t' ↔ ∃ y ∈ pieces 0 t, exchangeNode x y = z

/-- The nodes of a bracketing which starts at a later letter. -/
theorem mem_pieces_add {m : ℕ} : x ∈ pieces (s + m) t ↔ ∃ y ∈ pieces s t, (y.1 + m, y.2) = x := by
  induction t generalizing s with
  | leaf a => simp [pieces]
  | join l r hl hr =>
    simp only [pieces, List.mem_cons, List.mem_append]
    rw [hl, show s + m + size l = s + size l + m by omega, hr]
    constructor
    · rintro (rfl | ⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      exacts [⟨_, .inl rfl, rfl⟩, ⟨y, .inr (.inl hy), h⟩, ⟨y, .inr (.inr hy), h⟩]
    · rintro ⟨y, rfl | hy | hy, rfl⟩
      exacts [.inl rfl, .inr (.inl ⟨y, hy, rfl⟩), .inr (.inr ⟨y, hy, rfl⟩)]

/-- Nodes outside the two blocks stay. -/
theorem exchangeNode_of_notMem (hne : y ≠ x) (h : ¬ (x.1 ≤ y.1 ∧ y.1 + y.2.1 + y.2.2 ≤ x.1 + x.2.1))
    (h' : ¬ (x.1 + x.2.1 ≤ y.1 ∧ y.1 + y.2.1 + y.2.2 ≤ x.1 + x.2.1 + x.2.2)) :
    exchangeNode x y = y := by
  rw [exchangeNode, if_neg hne, exchangeStart, if_neg h, if_neg h']

/-- The blocks of a node can be exchanged. -/
theorem exists_exchange (hx : x ∈ pieces s t) : ∃ t', size t' = size t ∧
    ∀ z, z ∈ pieces s t' ↔ ∃ y ∈ pieces s t, exchangeNode x y = z := by
  induction t generalizing s with
  | leaf a => simp [pieces] at hx
  | join l r hl hr =>
    have h1 := one_le_size l
    have h2 := one_le_size r
    simp only [pieces, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · refine ⟨.join r l, by rw [size_join, size_join, add_comm], fun z => ?_⟩
      simp only [pieces, List.mem_cons, List.mem_append]
      have hL : ∀ y ∈ pieces s l, exchangeNode (s, size l, size r) y = (y.1 + size r, y.2) :=
        fun y hy => by
          have := mem_pieces hy
          rw [exchangeNode, if_neg (by rintro rfl; simp only at this; omega), exchangeStart,
            if_pos ⟨by simp only; omega, by simp only; omega⟩]
      have hR : ∀ y ∈ pieces s r, exchangeNode (s, size l, size r) (y.1 + size l, y.2) = y :=
        fun y hy => by
          have := mem_pieces hy
          rw [exchangeNode, if_neg (by simp only [Prod.ext_iff]; omega), exchangeStart,
            if_neg (by simp only; omega), if_pos ⟨by simp only; omega, by simp only; omega⟩]
          simp
      constructor
      · rintro (rfl | hz | hz)
        · exact ⟨_, .inl rfl, if_pos rfl⟩
        · exact ⟨_, .inr (.inr (mem_pieces_add.2 ⟨z, hz, rfl⟩)), hR z hz⟩
        · obtain ⟨y, hy, rfl⟩ := mem_pieces_add.1 hz
          exact ⟨y, .inr (.inl hy), hL y hy⟩
      · rintro ⟨y, rfl | hy | hy, rfl⟩
        · exact .inl (if_pos rfl)
        · exact .inr (.inr (mem_pieces_add.2 ⟨y, hy, (hL y hy).symm⟩))
        · obtain ⟨w, hw, rfl⟩ := mem_pieces_add.1 hy
          exact .inr (.inl (by rwa [hR w hw]))
    · obtain ⟨l', hs, hl'⟩ := hl hx
      have hxl := mem_pieces hx
      refine ⟨.join l' r, by rw [size_join, size_join, hs], fun z => ?_⟩
      simp only [pieces, List.mem_cons, List.mem_append, hs, hl']
      have h3 : exchangeNode x (s, size l, size r) = (s, size l, size r) :=
        exchangeNode_of_notMem (by rintro rfl; simp only at hxl; omega) (by simp only; omega)
          (by simp only; omega)
      have h4 : ∀ y ∈ pieces (s + size l) r, exchangeNode x y = y := fun y hy => by
        have := mem_pieces hy
        exact exchangeNode_of_notMem (by rintro rfl; omega) (by omega) (by omega)
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩ | hz)
        exacts [⟨_, .inl rfl, h3⟩, ⟨y, .inr (.inl hy), rfl⟩, ⟨z, .inr (.inr hz), h4 z hz⟩]
      · rintro ⟨y, rfl | hy | hy, rfl⟩
        exacts [.inl h3, .inr (.inl ⟨y, hy, rfl⟩), .inr (.inr (by rwa [h4 y hy]))]
    · obtain ⟨r', hs, hr'⟩ := hr hx
      have hxr := mem_pieces hx
      refine ⟨.join l r', by rw [size_join, size_join, hs], fun z => ?_⟩
      simp only [pieces, List.mem_cons, List.mem_append, hs, hr']
      have h3 : exchangeNode x (s, size l, size r) = (s, size l, size r) :=
        exchangeNode_of_notMem (by rintro rfl; simp only at hxr; omega) (by simp only; omega)
          (by simp only; omega)
      have h4 : ∀ y ∈ pieces s l, exchangeNode x y = y := fun y hy => by
        have := mem_pieces hy
        exact exchangeNode_of_notMem (by rintro rfl; omega) (by omega) (by omega)
      constructor
      · rintro (rfl | hz | ⟨y, hy, rfl⟩)
        exacts [⟨_, .inl rfl, h3⟩, ⟨z, .inr (.inl hz), h4 z hz⟩, ⟨y, .inr (.inr hy), rfl⟩]
      · rintro ⟨y, rfl | hy | hy, rfl⟩
        exacts [.inl h3, .inr (.inl (by rwa [h4 y hy])), .inr (.inr ⟨y, hy, rfl⟩)]

/-- **The blocks of every node can be exchanged.** -/
theorem exists_isExchange (hx : x ∈ pieces 0 t) : ∃ t', IsExchange x t t' :=
  let ⟨t', h, h'⟩ := exists_exchange hx
  ⟨t', hx, h, h'⟩

/-- A node keeps its number of letters. -/
theorem size_exchangeNode (x y : ℕ × ℕ × ℕ) :
    (exchangeNode x y).2.1 + (exchangeNode x y).2.2 = y.2.1 + y.2.2 := by
  rw [exchangeNode]
  split_ifs with h
  · rw [h, add_comm]
  · rfl

/-- The blocks stay nonempty. -/
theorem one_le_exchangeNode (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) :
    1 ≤ (exchangeNode x y).2.1 ∧ 1 ≤ (exchangeNode x y).2.2 := by
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hx
  obtain ⟨hyp, hyq, -, -⟩ := mem_pieces hy
  rw [exchangeNode]
  split_ifs
  exacts [⟨hq, hp⟩, ⟨hyp, hyq⟩]

/-- Only the node itself becomes the node of the exchanged blocks. -/
theorem exchangeNode_ne (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) (hne : y ≠ x) :
    exchangeNode x y ≠ exchangeNode x x := by
  have h1 := mem_pieces hx
  have h2 := mem_pieces hy
  have h3 := (pieces_laminar hy hx).resolve_left hne
  rw [exchangeNode, if_neg hne, exchangeNode, if_pos rfl, exchangeStart]
  simp only [IsBelow] at h3
  split_ifs <;> simp only [ne_eq, Prod.ext_iff] <;> omega

/-- Exchanging the blocks again gives the old nodes. -/
theorem exchangeNode_exchangeNode (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) :
    exchangeNode (exchangeNode x x) (exchangeNode x y) = y := by
  have hxx : exchangeNode x x = (x.1, x.2.2, x.2.1) := if_pos rfl
  rcases eq_or_ne y x with rfl | hne
  · rw [exchangeNode, if_pos rfl, hxx]
  have h1 := mem_pieces hx
  have h2 := mem_pieces hy
  have h3 := (pieces_laminar hy hx).resolve_left hne
  have h4 : exchangeNode x y = (exchangeStart x y, y.2) := if_neg hne
  rw [exchangeNode, if_neg (exchangeNode_ne hx hy hne), hxx, h4]
  refine Prod.ext ?_ rfl
  simp only [exchangeStart]
  simp only [IsBelow] at h3
  split_ifs <;> omega

/-- Exchanging the blocks again gives the old bracketing. -/
theorem IsExchange.symm (h : IsExchange x t t') : IsExchange (exchangeNode x x) t' t where
  mem := (h.mem_iff _).2 ⟨x, h.mem, rfl⟩
  size_eq := h.size_eq.symm
  mem_iff z := by
    constructor
    · exact fun hz => ⟨_, (h.mem_iff _).2 ⟨z, hz, rfl⟩, exchangeNode_exchangeNode h.mem hz⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (h.mem_iff _).1 hw
      rwa [exchangeNode_exchangeNode h.mem hy]

/-- The nodes other than the root. -/
theorem IsExchange.mem_tail_iff (h : IsExchange x t t') {z : ℕ × ℕ × ℕ} :
    z ∈ (pieces 0 t').tail ↔ ∃ y ∈ (pieces 0 t).tail, exchangeNode x y = z := by
  simp only [BordismPresentation.GenusZero.mem_tail_iff h.size_eq,
    BordismPresentation.GenusZero.mem_tail_iff rfl, h.mem_iff]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
    exact ⟨y, ⟨hy, size_exchangeNode x y ▸ hlt⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, (size_exchangeNode x y).symm ▸ hlt⟩

/-! ### The exchange in the plane -/

/-- The exchange of the blocks of a node translates the other nodes. -/
theorem blockExchange_node (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) (hne : y ≠ x) {z : ℂ}
    (hz : z ∈ nodeClosure k y) : blockExchange k x.1 x.2.1 x.2.2 z =
      z + (2 * ((exchangeStart x y : ℝ) - y.1) : ℝ) := by
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hx
  obtain ⟨hyp, hyq, -, -⟩ := mem_pieces hy
  have hzy := nodeClosure_subset_closedBall hz
  rcases (pieces_laminar hy hx).resolve_left hne with ⟨h1, h2, h3 | h3⟩ | h | h
  · rw [blockExchange_left hp hq (mem_closedBall_iff_norm.1
      (closedBall_node_subset (by omega) h1 (by omega) hzy)), exchangeStart, if_pos ⟨h1, h3⟩]
    push_cast
    ring
  · rw [blockExchange_right hp hq (mem_closedBall_iff_norm.1
      (closedBall_node_subset (by omega) h3 (by omega) hzy)), exchangeStart, if_neg (by omega),
      if_pos ⟨h3, h2⟩, Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [blockExchange_of_le hp hq (not_lt.1 fun h' => hz.2 ?_), exchangeStart,
      if_neg (by simp only [IsBelow] at h; omega), if_neg (by simp only [IsBelow] at h; omega)]
    · simp
    · exact (h.subset_child (k := k) hp).imp (fun e => e.2 (mem_ball_iff_norm.2 h'))
        fun e => e.2 (mem_ball_iff_norm.2 h')
  · rw [blockExchange_of_le hp hq (not_lt.1 fun h' => disjoint_left.1
      (disjoint_closedBall_node_or (k := k) (by omega) (by omega) (by omega)) hzy
        (mem_closedBall_iff_norm.2 h'.le)), exchangeStart, if_neg (by omega), if_neg (by omega)]
    simp

/-- In the coordinates of the other nodes the exchange is the identity. -/
theorem blockExchange_nodeMap_of_ne (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) (hne : y ≠ x)
    {z : ℂ} (hz : z ∈ Planar.holedDisc 2 Planar.pantsHoles) :
    blockExchange k x.1 x.2.1 x.2.2 (nodeMap k y.1 y.2.1 y.2.2 z) =
      nodeMap k (exchangeNode x y).1 (exchangeNode x y).2.1 (exchangeNode x y).2.2 z := by
  obtain ⟨hyp, hyq, -, -⟩ := mem_pieces hy
  rw [blockExchange_node hx hy hne ((nodeMap_mem_nodeClosure hyp hyq).2 hz), exchangeNode,
    if_neg hne, nodeMap_apply, nodeMap_apply, nodeCentre, nodeCentre]
  push_cast
  ring

/-- The outer circles of all nodes are carried onto each other. -/
theorem blockExchange_nodeMap_outer (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) {z : ℂ}
    (hz : ‖z‖ = 2) : blockExchange k x.1 x.2.1 x.2.2 (nodeMap k y.1 y.2.1 y.2.2 z) =
      nodeMap k (exchangeNode x y).1 (exchangeNode x y).2.1 (exchangeNode x y).2.2 z := by
  rcases eq_or_ne y x with rfl | hne
  · rw [blockExchange_nodeMap, Planar.halfTwist_outer hz.ge, exchangeNode, if_pos rfl]
  obtain ⟨hyp, hyq, -, -⟩ := mem_pieces hy
  exact blockExchange_nodeMap_of_ne hx hy hne ((nodeMap_mem_nodeClosure (k := k) hyp hyq).1
    (nodeCircle_subset_nodeClosure hyp hyq ((image_nodeMap_outerCircle hyp hyq).subset
      (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)))))

/-- The circles of the nodes go to circles of nodes. -/
theorem blockExchange_nodeCircle (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) :
    blockExchange k x.1 x.2.1 x.2.2 '' nodeCircle k y = nodeCircle k (exchangeNode x y) := by
  have h1 := mem_pieces hy
  have h3 := one_le_exchangeNode hx hy
  rw [nodeCircle, nodeCircle, ← image_nodeMap_outerCircle h1.1 h1.2.1,
    ← image_nodeMap_outerCircle h3.1 h3.2, image_image]
  exact image_congr fun z hz =>
    blockExchange_nodeMap_outer hx hy (mem_sphere_zero_iff_norm.1 hz)

/-- The lowest points of the circles of the nodes go to such points. -/
theorem blockExchange_nodePoint (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) :
    blockExchange k x.1 x.2.1 x.2.2 (nodePoint k y) = nodePoint k (exchangeNode x y) := by
  have h1 := mem_pieces hy
  have h3 := one_le_exchangeNode hx hy
  rw [nodePoint, nodePoint, ← nodeMap_outerPoint h1.1 h1.2.1, ← nodeMap_outerPoint h3.1 h3.2]
  exact blockExchange_nodeMap_outer hx hy (by simp [Planar.outerPoint])

/-- The seams of the other nodes are carried onto each other. -/
theorem blockExchange_nodeSeams (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) (hne : y ≠ x) :
    (fun A => blockExchange k x.1 x.2.1 x.2.2 '' A) '' nodeSeams k y =
      nodeSeams k (exchangeNode x y) := by
  rw [nodeSeams, nodeSeams, image_image]
  refine image_congr fun A hA => ?_
  rw [image_image]
  exact image_congr fun z hz => blockExchange_nodeMap_of_ne hx hy hne (PantsModel.carrier_eq ▸
    (PantsModel.seams_subset Planar.isPantsSeams_standardSeams hA).1 hz)

/-- The open node goes to the open node of the exchanged blocks. -/
theorem blockExchange_nodeRegion (hx : x ∈ pieces s t) :
    blockExchange k x.1 x.2.1 x.2.2 '' nodeRegion k x = nodeRegion k (exchangeNode x x) := by
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hx
  rw [← image_nodeMap_open hp hq, exchangeNode, if_pos rfl, ← image_nodeMap_open hq hp]
  conv_rhs => rw [← Planar.halfTwist_image_open]
  rw [image_image, image_image]
  exact image_congr fun z _ => blockExchange_nodeMap _ _ _ _ z

/-- The other open nodes are carried onto each other. -/
theorem blockExchange_nodeRegion_of_ne (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) (hne : y ≠ x) :
    blockExchange k x.1 x.2.1 x.2.2 '' nodeRegion k y = nodeRegion k (exchangeNode x y) := by
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hy
  obtain ⟨hp', hq'⟩ := one_le_exchangeNode hx hy
  rw [← image_nodeMap_open hp hq, ← image_nodeMap_open hp' hq', image_image]
  exact image_congr fun z hz =>
    blockExchange_nodeMap_of_ne hx hy hne (BordismPresentation.openHoledDisc_subset _ _ hz)

/-- Exchanges of blocks at other places are translated. -/
theorem blockExchange_add (k i m a b : ℕ) (z : ℂ) :
    blockExchange k (i + m) a b (z + (2 * m : ℝ)) = blockExchange k i a b z + (2 * m : ℝ) := by
  have h (a b : ℕ) (w : ℂ) : nodeMap k (i + m) a b w = nodeMap k i a b w + (2 * m : ℝ) := by
    rw [nodeMap_apply, nodeMap_apply, nodeCentre, nodeCentre]
    push_cast
    ring
  obtain ⟨w, rfl⟩ := (nodeMap k i a b).surjective z
  rw [← h, blockExchange_nodeMap, blockExchange_nodeMap, h]

/-- An exchange inside the left block is carried along by the exchange of the blocks. -/
theorem blockExchange_mul_left {i p q a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q) (hi : s ≤ i)
    (hi' : i + a + b ≤ s + p) : blockExchange k (i + q) a b * blockExchange k s p q =
      blockExchange k s p q * blockExchange k i a b := by
  have hp : 1 ≤ p := by omega
  have hleft {z : ℂ} (hz : ‖z - nodeCentre k i (a + b)‖ < nodeRadius (a + b)) :
      blockExchange k s p q z = z + (2 * q : ℝ) :=
    blockExchange_left hp hq (mem_closedBall_iff_norm.1 (ball_subset_closedBall
      (ball_node_subset (by omega) hi (by omega) (mem_ball_iff_norm.2 hz))))
  ext z
  show blockExchange k (i + q) a b (blockExchange k s p q z) =
    blockExchange k s p q (blockExchange k i a b z)
  by_cases hz : nodeRadius (a + b) ≤ ‖z - nodeCentre k i (a + b)‖
  · rw [blockExchange_of_le ha hb hz]
    refine blockExchange_of_le ha hb (not_lt.1 fun h => not_lt.2 hz ?_)
    have e : nodeCentre k (i + q) (a + b) = (2 * q : ℝ) + nodeCentre k i (a + b) := by
      simp only [nodeCentre]
      push_cast
      ring
    have h1 : ‖blockExchange k s p q z - (2 * q : ℝ) - nodeCentre k i (a + b)‖ <
        nodeRadius (a + b) := by rwa [sub_sub, ← e]
    have h2 := hleft h1
    rw [sub_add_cancel] at h2
    rwa [(blockExchange k s p q).injective h2] at h1
  · rw [hleft (not_le.1 hz), blockExchange_add, hleft (not_le.1 fun h => hz ?_)]
    rwa [(blockExchange k i a b).injective (blockExchange_of_le ha hb h)] at h

/-! ### The move -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {Φ : ℂ → S} {M M' : Marking X}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The seams which avoid the pair of pants of a node are those of the other nodes. -/
theorem seams_sdiff_seamsIn (hM : IsTreeMarking X Φ t M) (hΦ : IsParam X k Φ) (ht : size t = k)
    (hx : x ∈ pieces 0 t) : M.seams \ seamsIn M.seams (Φ '' nodeRegion k x) =
      {B | ∃ y ∈ pieces 0 t, y ≠ x ∧ ∃ A ∈ nodeSeams k y, Φ '' A = B} := by
  have hxm := (nodeRegion_subset_modelRegion ht hx).trans modelRegion_subset_modelDisc
  ext B
  simp only [seamsIn, hM.seams_eq, treeSeams, ht, Set.mem_sdiff, mem_image, mem_iUnion₂,
    mem_ofPred_eq]
  constructor
  · rintro ⟨⟨A, ⟨y, hy, hA⟩, rfl⟩, hnot⟩
    refine ⟨y, hy, ?_, A, hA, rfl⟩
    rintro rfl
    refine hnot ⟨⟨A, ⟨y, hy, hA⟩, rfl⟩, ?_⟩
    obtain ⟨hp, hq, -, -⟩ := mem_pieces hy
    obtain ⟨σ, hσ, rfl⟩ := hA
    obtain ⟨-, z, hzσ, hz⟩ := PantsModel.seams_subset Planar.isPantsSeams_standardSeams hσ
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hzσ), mem_image_of_mem _
      ((nodeMap_mem_nodeRegion hp hq).2 (PantsModel.inner_eq ▸ hz))⟩
  · rintro ⟨y, hy, hne, A, hA, rfl⟩
    obtain ⟨hp, hq, -, -⟩ := mem_pieces hy
    refine ⟨⟨A, ⟨y, hy, hA⟩, rfl⟩, ?_⟩
    rintro ⟨-, _, ⟨z, hz, rfl⟩, w, hw, e⟩
    have hzy := nodeSeam_subset hp hq hA hz
    exact disjoint_left.1 (disjoint_nodeClosure_nodeRegion hy hx hne) hzy
      (hΦ.injOn (hxm hw) (nodeClosure_subset_modelDisc ht hy hzy) e ▸ hw)

section Move

variable (h : IsExchange x t t') (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k)
  (hM' : IsTreeMarking X (Φ ∘ blockExchange k x.1 x.2.1 x.2.2) t M') (hM : IsTreeMarking X Φ t' M)

include h ht hM' hM

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The curves are the same. -/
theorem IsExchange.curves_eq : M'.curves = M.curves := by
  have ht' : size t' = k := h.size_eq.trans ht
  rw [hM'.curves_eq, hM.curves_eq]
  ext C
  simp only [treeCircles, ht, ht', mem_image, mem_ofPred_eq, exists_exists_and_eq_and,
    h.mem_tail_iff]
  exact exists_congr fun y => and_congr_right fun hy => by
    rw [image_comp, blockExchange_nodeCircle h.mem (List.mem_of_mem_tail hy)]

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The points on the curves are the same. -/
theorem IsExchange.points_eq : M'.points = M.points := by
  have ht' : size t' = k := h.size_eq.trans ht
  rw [hM'.points_eq, hM.points_eq]
  ext C
  simp only [treePoints, ht, ht', mem_image, mem_ofPred_eq, exists_exists_and_eq_and,
    h.mem_tail_iff]
  exact exists_congr fun y => and_congr_right fun hy => by
    rw [Function.comp_apply, blockExchange_nodePoint h.mem (List.mem_of_mem_tail hy)]

omit [FiniteDimensional ℝ E] in
/-- Outside the exchanged node the two markings agree. -/
theorem IsExchange.agreeOutside (hΦ : IsParam X k Φ) (hk : 2 ≤ k) :
    Marking.AgreeOutside (Φ '' nodeRegion k (exchangeNode x x)) M' M := by
  have ht' : size t' = k := h.size_eq.trans ht
  obtain ⟨hp, hq, -, he⟩ := mem_pieces h.mem
  have hx' : exchangeNode x x ∈ pieces 0 t' := (h.mem_iff _).2 ⟨x, h.mem, rfl⟩
  have hg : IsModelHomeo k (blockExchange k x.1 x.2.1 x.2.2) :=
    isModelHomeo_blockExchange hp hq (by omega)
  have hcut : IsCutComponent I M.curves (Φ '' nodeRegion k (exchangeNode x x)) := by
    rw [hM.curves_eq]
    exact hΦ.isCutComponent_node ht' hk hx'
  have hreg : Φ '' nodeRegion k (exchangeNode x x) =
      (Φ ∘ blockExchange k x.1 x.2.1 x.2.2) '' nodeRegion k x := by
    rw [image_comp, blockExchange_nodeRegion h.mem]
  have hc := h.curves_eq ht hM' hM
  refine ⟨⟨_, hc.ge, hcut⟩, ⟨_, subset_rfl, hcut⟩, by rw [hc], by rw [h.points_eq ht hM' hM], ?_⟩
  rw [seams_sdiff_seamsIn hM hΦ ht' hx', hreg,
    seams_sdiff_seamsIn hM' (hΦ.comp_modelHomeo hg) ht h.mem]
  ext B
  constructor
  · rintro ⟨y, hy, hne, A, hA, rfl⟩
    exact ⟨exchangeNode x y, (h.mem_iff _).2 ⟨y, hy, rfl⟩, exchangeNode_ne h.mem hy hne, _,
      blockExchange_nodeSeams h.mem hy hne ▸ mem_image_of_mem _ hA, (image_comp _ _ _).symm⟩
  · rintro ⟨z, hz, hne, A, hA, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (h.mem_iff _).1 hz
    have hyx : y ≠ x := fun e => hne (e ▸ rfl)
    rw [← blockExchange_nodeSeams h.mem hy hyx] at hA
    obtain ⟨A, hA, rfl⟩ := hA
    exact ⟨y, hy, hyx, A, hA, image_comp _ _ _⟩

omit [FiniteDimensional ℝ E] in
/-- **The exchange of the blocks of a node is a braiding move.** -/
theorem IsExchange.isBraidingBy (hΦ : IsParam X k Φ) (hk : 2 ≤ k) :
    IsBraidingBy (Φ ∘ nodeMap k x.1 x.2.2 x.2.1) M' M := by
  have ht' : size t' = k := h.size_eq.trans ht
  obtain ⟨hp, hq, -, he⟩ := mem_pieces h.mem
  have hx' : exchangeNode x x ∈ pieces 0 t' := (h.mem_iff _).2 ⟨x, h.mem, rfl⟩
  have hx0 : exchangeNode x x = (x.1, x.2.2, x.2.1) := if_pos rfl
  have hg : IsModelHomeo k (blockExchange k x.1 x.2.1 x.2.2) :=
    isModelHomeo_blockExchange hp hq (by omega)
  have ha := h.agreeOutside ht hM' hM hΦ hk
  rw [hx0] at hx' ha
  have hφ := hM.isStandardChart_nodeMap hΦ ht' hk hx'
  have hφ' := (hM'.isStandardChart_nodeMap (hΦ.comp_modelHomeo hg) ht hk h.mem).2
  rw [image_comp, image_nodeMap_open hp hq, image_comp, blockExchange_nodeRegion h.mem, hx0] at hφ'
  refine ⟨hφ, h.curves_eq ht hM' hM, h.points_eq ht hM' hM, ?_⟩
  rw [image_comp, image_nodeMap_open hq hp, ← ha.2.2.2.2]
  refine (Set.sdiff_union_of_subset fun A hA => hA.1).symm.trans (congrArg _ (hφ'.trans ?_))
  refine image_congr fun A _ => ?_
  rw [image_image]
  exact image_congr fun z _ => congrArg Φ (blockExchange_nodeMap _ _ _ _ z)

end Move

omit [FiniteDimensional ℝ E] in
/-- Braiding moves at a node come from the bracketing with exchanged blocks. -/
theorem IsExchange.isTreeMarking (h : IsExchange x t t') (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
    (ht : size t = k) (hM : IsTreeMarking X Φ t M)
    (hb : IsBraidingBy (Φ ∘ nodeMap k x.1 x.2.1 x.2.2) M' M) :
    IsTreeMarking X (Φ ∘ blockExchange k x.1 x.2.2 x.2.1) t' M' := by
  have hx0 : exchangeNode x x = (x.1, x.2.2, x.2.1) := if_pos rfl
  have h' := h.symm
  rw [hx0] at h'
  obtain ⟨hp, hq, -, he⟩ := mem_pieces h.mem
  obtain ⟨N, hN, -⟩ := exists_isTreeMarking (hΦ.comp_modelHomeo
    (isModelHomeo_blockExchange (s := x.1) hq hp (by omega))) (h.size_eq.trans ht) hk
  obtain ⟨-, h1, h2, h3⟩ := h'.isBraidingBy (h.size_eq.trans ht) hN hM hΦ hk
  rwa [Marking.ext (hb.2.1.trans h1.symm) (hb.2.2.1.trans h2.symm) (hb.2.2.2.trans h3.symm)]

end AdditionalLemmas.Lego
