import Canon.Lemmas.Cluster.MutationFinite.Block

/-!
# Blocks carried along maps, and local replacement of blocks

The contributions of blocks are kept by maps that are injective on their vertices, they do not
depend on the order of the blocks, and the blocks at a vertex can be replaced after a mutation at
that vertex by blocks with the mutated sum.
-/

namespace Cluster.Quiv

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

namespace Block

omit [DecidableEq V] [DecidableEq W] in
/-- A map injective on the vertices of a block keeps it valid. -/
theorem Valid.map {b : Block V} (hb : b.Valid) {f : V → W}
    (hf : ∀ x ∈ b.vert, ∀ y ∈ b.vert, f x = f y → x = y) : (b.map f).Valid := by
  refine ⟨by simpa [Block.map] using hb.1, ?_⟩
  exact hb.2.map_on hf

omit [DecidableEq V] [DecidableEq W] in
/-- A vertex of a block is found at a label exactly when it is its image. -/
theorem getElem?_map_eq_some_iff {b : Block V} {f : V → W} {i : V}
    (hf : ∀ x ∈ b.vert, f x = f i → x = i) (n : ℕ) :
    (b.vert.map f)[n]? = some (f i) ↔ b.vert[n]? = some i := by
  rw [List.getElem?_map]
  cases h : b.vert[n]? with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨hf x (List.mem_of_getElem? h), congrArg f⟩

/-- The arrows of a block are kept by a map injective at the two ends. -/
theorem arrows_map (b : Block V) {f : V → W} {i j : V} (hi : ∀ x ∈ b.vert, f x = f i → x = i)
    (hj : ∀ x ∈ b.vert, f x = f j → x = j) :
    (b.map f).arrows (f i) (f j) = b.arrows i j := by
  unfold arrows
  refine List.countP_congr fun e _ => ?_
  simp only [Block.map, decide_eq_true_eq, getElem?_map_eq_some_iff hi,
    getElem?_map_eq_some_iff hj]

/-- The contribution of a block is kept by a map injective at the two indices. -/
theorem entry_map (b : Block V) {f : V → W} {i j : V} (hi : ∀ x ∈ b.vert, f x = f i → x = i)
    (hj : ∀ x ∈ b.vert, f x = f j → x = j) : (b.map f).entry (f i) (f j) = b.entry i j := by
  simp [entry, arrows_map b hi hj, arrows_map b hj hi]

/-- The use of a vertex by a block is kept by a map injective at it. -/
theorem slots_map (b : Block V) {f : V → W} {i : V} (hi : ∀ x ∈ b.vert, f x = f i → x = i) :
    (b.map f).slots (f i) = b.slots i := by
  have h : ∀ l : List V, (∀ x ∈ l, x ∈ b.vert) → (f i ∈ l.map f ↔ i ∈ l) := by
    intro l hl
    rw [List.mem_map]
    exact ⟨fun ⟨x, hx, hfx⟩ => hi x (hl x hx) hfx ▸ hx, fun hx => ⟨i, hx, rfl⟩⟩
  unfold slots
  simp only [Block.map, ← List.map_take]
  rw [if_congr (h _ fun x hx => List.mem_of_mem_take hx) rfl rfl]
  simp only [h _ fun x hx => hx]

/-- A block has no arrow at an index outside its vertices. -/
theorem entry_eq_zero_left (b : Block V) {i : V} (hi : i ∉ b.vert) (j : V) : b.entry i j = 0 := by
  have h : ∀ n : ℕ, b.vert[n]? ≠ some i := fun n hn => hi (List.mem_of_getElem? hn)
  simp [entry, arrows, List.countP_eq_zero.2, h]

/-- A block has no arrow at an index outside its vertices. -/
theorem entry_eq_zero_right (b : Block V) {j : V} (hj : j ∉ b.vert) (i : V) : b.entry i j = 0 := by
  rw [b.entry_swap j i, b.entry_eq_zero_left hj, neg_zero]

/-- A block uses no index outside its vertices. -/
theorem slots_eq_zero (b : Block V) {i : V} (hi : i ∉ b.vert) : b.slots i = 0 := by
  simp only [slots, hi, if_false, ite_eq_right_iff]
  exact fun h => absurd (List.mem_of_mem_take h) hi

/-- A block uses each of its vertices. -/
theorem slots_pos (b : Block V) {i : V} (hi : i ∈ b.vert) : 1 ≤ b.slots i := by
  unfold slots
  split_ifs <;> omega

/-- A vertex that a block uses once is one of its outlets. -/
theorem mem_take_of_slots_le_one (b : Block V) {i : V} (hi : i ∈ b.vert) (h : b.slots i ≤ 1) :
    i ∈ b.vert.take b.kind.numOutlets := by
  by_contra hn
  simp [slots, hn, hi] at h

end Block

/-- The sum over a concatenation. -/
theorem blockSum_append (L M : List (Block V)) (i j : V) :
    blockSum (L ++ M) i j = blockSum L i j + blockSum M i j := by
  simp [blockSum]

/-- The use by a concatenation. -/
theorem slotSum_append (L M : List (Block V)) (v : V) :
    slotSum (L ++ M) v = slotSum L v + slotSum M v := by
  simp [slotSum]

/-- The sum does not depend on the order of the blocks. -/
theorem blockSum_perm {L M : List (Block V)} (h : L.Perm M) (i j : V) :
    blockSum L i j = blockSum M i j := (h.map _).sum_eq

/-- The use does not depend on the order of the blocks. -/
theorem slotSum_perm {L M : List (Block V)} (h : L.Perm M) (v : V) :
    slotSum L v = slotSum M v := (h.map _).sum_eq

/-- Blocks that avoid an index contribute nothing there. -/
theorem blockSum_eq_zero_left {L : List (Block V)} {i : V} (h : ∀ b ∈ L, i ∉ b.vert) (j : V) :
    blockSum L i j = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact b.entry_eq_zero_left (h b hb) j

/-- Blocks that avoid an index contribute nothing there. -/
theorem blockSum_eq_zero_right {L : List (Block V)} {j : V} (h : ∀ b ∈ L, j ∉ b.vert) (i : V) :
    blockSum L i j = 0 := by
  rw [blockSum_swap, blockSum_eq_zero_left h, neg_zero]

/-- Blocks that avoid an index do not use it. -/
theorem slotSum_eq_zero {L : List (Block V)} {i : V} (h : ∀ b ∈ L, i ∉ b.vert) :
    slotSum L i = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact b.slots_eq_zero (h b hb)

/-- An index is used by a list at least as often as the blocks of the list contain it. -/
theorem length_filter_le_slotSum (L : List (Block V)) (i : V) :
    (L.filter fun b => decide (i ∈ b.vert)).length ≤ slotSum L i := by
  induction L with
  | nil => simp [slotSum]
  | cons b L ih =>
    rw [List.filter_cons, slotSum, List.map_cons, List.sum_cons, ← slotSum]
    split_ifs with h
    · have := b.slots_pos (of_decide_eq_true h)
      rw [List.length_cons]
      omega
    · omega

/-- The sum of the carried blocks at the images. -/
theorem blockSum_map (L : List (Block V)) {f : V → W} {i j : V}
    (hi : ∀ b ∈ L, ∀ x ∈ b.vert, f x = f i → x = i)
    (hj : ∀ b ∈ L, ∀ x ∈ b.vert, f x = f j → x = j) :
    blockSum (L.map (Block.map f)) (f i) (f j) = blockSum L i j := by
  unfold blockSum
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun b hb => b.entry_map (hi b hb) (hj b hb))

/-- The use of the carried blocks at an image. -/
theorem slotSum_map (L : List (Block V)) {f : V → W} {i : V}
    (hi : ∀ b ∈ L, ∀ x ∈ b.vert, f x = f i → x = i) :
    slotSum (L.map (Block.map f)) (f i) = slotSum L i := by
  unfold slotSum
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun b hb => b.slots_map (hi b hb))

/-- After a mutation at `k`, the blocks at `k` can be replaced by blocks with the mutated sum
that use the other indices no more than before. -/
theorem IsDecomposition.mutate_replace {L old rest new : List (Block V)} {A : Matrix V V ℤ}
    (hL : IsDecomposition L A) {k : V} (hperm : L.Perm (old ++ rest))
    (hrest : ∀ b ∈ rest, k ∉ b.vert) (hvalid : ∀ b ∈ new, b.Valid)
    (hsum : ∀ i j, blockSum new i j = matrixMutation id (Matrix.of (blockSum old)) k i j)
    (hk : slotSum new k ≤ 2) (hslots : ∀ i, i ≠ k → slotSum new i ≤ slotSum old i) :
    IsDecomposition (new ++ rest) (matrixMutation id A k) := by
  refine ⟨fun b hb => ?_, fun v => ?_, fun i j => ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact hvalid b hb
    · exact hL.valid b (hperm.symm.subset (List.mem_append_right _ hb))
  · rw [slotSum_append]
    by_cases hv : v = k
    · subst hv
      rw [slotSum_eq_zero hrest]
      omega
    · have := hL.slots_le v
      rw [slotSum_perm hperm, slotSum_append] at this
      have := hslots v hv
      omega
  · have hA : ∀ a b, A a b = blockSum old a b + blockSum rest a b := fun a b => by
      rw [hL.sum_eq, blockSum_perm hperm, blockSum_append]
    have hl : ∀ b, A k b = blockSum old k b := fun b => by
      rw [hA, blockSum_eq_zero_left hrest, add_zero]
    have hr : ∀ a, A a k = blockSum old a k := fun a => by
      rw [hA, blockSum_eq_zero_right hrest, add_zero]
    rw [blockSum_append, hsum]
    by_cases hij : i = k ∨ j = k
    · rw [matrixMutation_of_eq id A k i j hij, matrixMutation_of_eq id _ k i j hij, hA]
      rcases hij with rfl | rfl
      · simp [blockSum_eq_zero_left hrest]
      · simp [blockSum_eq_zero_right hrest]
    · rw [not_or] at hij
      rw [matrixMutation_of_ne id A k i j hij.1 hij.2,
        matrixMutation_of_ne id _ k i j hij.1 hij.2]
      simp only [id, Matrix.of_apply, hl, hr, hA i j]
      ring

end Cluster.Quiv
