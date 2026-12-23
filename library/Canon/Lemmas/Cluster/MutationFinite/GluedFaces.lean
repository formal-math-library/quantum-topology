import Canon.Lemmas.Cluster.MutationFinite.BlockMutation
import Canon.Lemmas.Surface.IdealRealization.ModelPattern

/-!
# The glued triangles of a block decomposition

Every block of a decomposition is a triangle or a triangle with self-folded triangles inside its
sides; a further triangle closes each vertex that the blocks use once.  No edge of these triangles
is a side three times, and for a connected matrix the glued triangles form a connected space.
-/

noncomputable section

namespace Cluster.Quiv

open ClusterAlgebra (BlockType)

-- the edges of the glued triangles are a nested sum of subtypes
set_option synthInstance.maxSize 512

/-- The triangles of a block, their sides counterclockwise: a label of the block or, for `none`, a
side on the boundary. -/
def blockFaces : BlockType → List (Fin 3 → Option ℕ)
  | .one => [![some 1, some 0, none]]
  | .two => [![some 2, some 1, some 0]]
  | .threeA => [![some 1, some 0, none], ![some 2, some 2, some 1]]
  | .threeB => [![some 0, some 1, none], ![some 2, some 2, some 1]]
  | .four => [![some 2, some 1, some 0], ![some 3, some 3, some 2]]
  | .five => [![some 3, some 1, some 0], ![some 2, some 2, some 1], ![some 4, some 4, some 3]]

/-- The label of the loop around a folded label of a block, and every other label itself. -/
def enclosingLabel : BlockType → ℕ → ℕ
  | .threeA, 2 => 1
  | .threeB, 2 => 1
  | .four, 3 => 2
  | .five, 2 => 1
  | .five, 4 => 3
  | _, i => i

/-- The conditions on the triangles of a block of a kind. -/
def BlockFacesOK (t : BlockType) : Prop :=
  (∀ i < t.card, enclosingLabel t i < t.card ∧
    (enclosingLabel t i = i ∨ (t.numOutlets ≤ i ∧ ∃ f : Fin (blockFaces t).length, ∃ k : Fin 3,
      (blockFaces t).get f k = some i ∧ (blockFaces t).get f (k + 1) = some i ∧
        (blockFaces t).get f (k + 2) = some (enclosingLabel t i)))) ∧
  (∀ f : Fin (blockFaces t).length, ∀ k : Fin 3, ∀ i, i < t.card →
    (blockFaces t).get f k = some i → (blockFaces t).get f (k + 1) = some i →
      enclosingLabel t i ≠ i) ∧
  (∀ f : Fin (blockFaces t).length, ∀ k : Fin 3,
    ((blockFaces t).get f k).elim True fun i => i < t.card) ∧
  (∀ i < t.card, (Finset.univ.filter fun p : Fin (blockFaces t).length × Fin 3 =>
      (blockFaces t).get p.1 p.2 = some i).card = if i < t.numOutlets then 1 else 2) ∧
  (∀ i < t.card, ∀ j < t.card, (singleBlock t).entry i j =
    ∑ f : Fin (blockFaces t).length, -∑ k : Fin 3,
      ((if (blockFaces t).get f k = some (enclosingLabel t i) ∧
          (blockFaces t).get f (k + 1) = some (enclosingLabel t j) then (1 : ℤ) else 0) -
        (if (blockFaces t).get f k = some (enclosingLabel t j) ∧
          (blockFaces t).get f (k + 1) = some (enclosingLabel t i) then 1 else 0))) ∧
  ∀ f : Fin (blockFaces t).length, ∃ g : Fin (blockFaces t).length, (g : ℕ) = 0 ∧
    ∃ k l : Fin 3, (blockFaces t).get f k = (blockFaces t).get g l ∧
      ((blockFaces t).get f k).isSome

instance (t : BlockType) : Decidable (BlockFacesOK t) := by
  unfold BlockFacesOK
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _
      (@Fintype.decidableForallFintype _ _ (fun f => @Fintype.decidableForallFintype _ _
        (fun k => by cases (blockFaces t).get f k <;> simp only [Option.elim] <;> infer_instance) _)
        _)
      (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance))))

/-- Every kind of block has correct triangles. -/
theorem blockFacesOK (t : BlockType) : BlockFacesOK t := by
  cases t <;> decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] (L : List (Block V))

/-- The triangles of a decomposition: those of its blocks, and one closing every index that the
blocks use once. -/
abbrev GluedFace : Type :=
  (Σ i : Fin L.length, Fin (blockFaces (L.get i).kind).length) ⊕ {v : V // slotSum L v = 1}

/-- The index on a side of a triangle of a decomposition, `none` on the boundary. -/
def sideIndex : GluedFace L → Fin 3 → Option V
  | .inl ⟨i, f⟩, k =>
    ((blockFaces (L.get i).kind).get f k).bind fun n => (L.get i).vert[n]?
  | .inr v, k => if k = 0 then some v.1 else none

/-- The edges of the glued triangles: the indices, and one edge for each side on the boundary. -/
abbrev GluedEdge : Type := V ⊕ {p : GluedFace L × Fin 3 // sideIndex L p.1 p.2 = none}

/-- The labelling of the sides of the glued triangles. -/
def gluedSide (f : GluedFace L) (k : Fin 3) : GluedEdge L :=
  if h : sideIndex L f k = none then .inr ⟨(f, k), h⟩
  else .inl ((sideIndex L f k).get (Option.isSome_iff_ne_none.2 h))

omit [Fintype V] in
/-- A side lies on an index exactly when its index is that one. -/
theorem gluedSide_eq_inl_iff {f : GluedFace L} {k : Fin 3} {v : V} :
    gluedSide L f k = .inl v ↔ sideIndex L f k = some v := by
  unfold gluedSide
  split_ifs with h
  · simp [h]
  · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
    simp [hw]

omit [Fintype V] in
/-- A side on the boundary is the only side of its edge. -/
theorem eq_of_gluedSide_eq_of_none {f g : GluedFace L} {k l : Fin 3}
    (h : sideIndex L f k = none) (he : gluedSide L g l = gluedSide L f k) : (g, l) = (f, k) := by
  rw [gluedSide, gluedSide, dif_pos h] at he
  split_ifs at he with h'
  exact congrArg Subtype.val (Sum.inr_injective he)

omit [Fintype V] in
/-- A side carries an index or is on the boundary. -/
theorem gluedSide_cases (f : GluedFace L) (k : Fin 3) :
    (∃ v, gluedSide L f k = .inl v) ∨ sideIndex L f k = none := by
  cases h : sideIndex L f k with
  | none => exact Or.inr rfl
  | some v => exact Or.inl ⟨v, (gluedSide_eq_inl_iff L).2 h⟩

variable {A : Matrix V V ℤ} {L}

omit [Fintype V] in
/-- The label read in a block of a decomposition. -/
theorem sideIndex_inl (i : Fin L.length)
    (f : Fin (blockFaces (L.get i).kind).length) (k : Fin 3) {v : V} :
    sideIndex L (.inl ⟨i, f⟩) k = some v ↔
      ∃ n, (blockFaces (L.get i).kind).get f k = some n ∧ ∃ hn : n < (L.get i).vert.length,
        (L.get i).vert[n] = v := by
  change ((blockFaces (L.get i).kind).get f k).bind (fun n => (L.get i).vert[n]?) = some v ↔ _
  simp only [Option.bind_eq_some_iff, List.getElem?_eq_some_iff]

omit [Fintype V] in
/-- A block has no side on the boundary at a label. -/
theorem sideIndex_inl_eq_none (hL : IsDecomposition L A) (i : Fin L.length)
    (f : Fin (blockFaces (L.get i).kind).length) (k : Fin 3) :
    sideIndex L (.inl ⟨i, f⟩) k = none ↔ (blockFaces (L.get i).kind).get f k = none := by
  change ((blockFaces (L.get i).kind).get f k).bind (fun n => (L.get i).vert[n]?) = none ↔ _
  have hb := hL.valid _ (List.get_mem L i)
  cases h : (blockFaces (L.get i).kind).get f k with
  | none => simp
  | some n =>
    have := (blockFacesOK (L.get i).kind).2.2.1 f k
    rw [h] at this
    simp only [Option.bind_some, List.getElem?_eq_none_iff, reduceCtorEq, iff_false, not_le]
    exact hb.1 ▸ this

/-- The use of an index by a block, at one of its labels. -/
theorem Block.slots_getElem {W : Type*} [DecidableEq W] {b : Block W} (hb : b.Valid) {n : ℕ}
    (hn : n < b.vert.length) :
    b.slots b.vert[n] = if n < b.kind.numOutlets then 1 else 2 := by
  have h : b.vert[n] ∈ b.vert.take b.kind.numOutlets ↔ n < b.kind.numOutlets := by
    constructor
    · intro hm
      obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hm
      rw [List.getElem_take] at hqe
      rw [List.length_take] at hq
      have := hb.2.getElem_inj_iff.1 hqe
      omega
    · intro hlt
      rw [List.mem_take_iff_getElem]
      exact ⟨n, by omega, rfl⟩
  unfold Block.slots
  simp only [h, List.getElem_mem, if_true]

/-- The use of an index is the sum of the uses by the blocks. -/
theorem slotSum_eq_sum_fin {W : Type*} [DecidableEq W] (M : List (Block W)) (v : W) :
    slotSum M v = ∑ i : Fin M.length, (M.get i).slots v := by
  rw [slotSum, ← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun n h1 h2 => by simp)

/-- The sum of the blocks is a sum over their places. -/
theorem blockSum_eq_sum_fin {W : Type*} [DecidableEq W] (M : List (Block W)) (v w : W) :
    blockSum M v w = ∑ i : Fin M.length, (M.get i).entry v w := by
  rw [blockSum, ← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun n h1 h2 => by simp)

/-- A dead end of a block is in no other block. -/
theorem eq_of_dead_end {W : Type*} [DecidableEq W] {M : List (Block W)} {B : Matrix W W ℤ}
    (hM : IsDecomposition M B) {i j : Fin M.length} {n : ℕ} (hn : n < (M.get i).vert.length)
    (hd : (M.get i).kind.numOutlets ≤ n) (hj : (M.get i).vert[n] ∈ (M.get j).vert) : j = i := by
  by_contra hne
  have h2 := hM.slots_le (M.get i).vert[n]
  rw [slotSum_eq_sum_fin] at h2
  have h3 := Finset.sum_le_sum_of_subset (s := {i, j}) (t := Finset.univ)
    (f := fun l => (M.get l).slots (M.get i).vert[n]) (Finset.subset_univ _)
  rw [Finset.sum_pair (Ne.symm hne), Block.slots_getElem (hM.valid _ (List.get_mem M i)) hn,
    if_neg (by omega)] at h3
  have := (M.get j).slots_pos hj
  omega

/-- An index lies on exactly as many sides of the glued triangles as its use, completed to two. -/
theorem card_sides_inl (hL : IsDecomposition L A) (hpos : ∀ v, slotSum L v ≠ 0) (v : V) :
    (Finset.univ.filter fun p : GluedFace L × Fin 3 =>
      gluedSide L p.1 p.2 = Sum.inl v).card = 2 := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hblock : ∀ i : Fin L.length,
      (∑ f : Fin (blockFaces (L.get i).kind).length, ∑ k : Fin 3,
        if gluedSide L (.inl ⟨i, f⟩) k = (Sum.inl v : GluedEdge L) then 1 else 0) =
        (L.get i).slots v := by
    intro i
    have hb := hL.valid _ (List.get_mem L i)
    by_cases hv : v ∈ (L.get i).vert
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
      rw [Block.slots_getElem hb hn, ← (blockFacesOK (L.get i).kind).2.2.2.1 n (hb.1 ▸ hn),
        Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
      rw [gluedSide_eq_inl_iff, sideIndex_inl]
      exact ⟨fun ⟨m, h1, h2, h3⟩ => hb.2.getElem_inj_iff.1 h3 ▸ h1, fun h => ⟨n, h, hn, rfl⟩⟩
    · rw [(L.get i).slots_eq_zero hv]
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun k _ => if_neg fun h => hv ?_
      rw [gluedSide_eq_inl_iff, sideIndex_inl] at h
      obtain ⟨m, -, h2, rfl⟩ := h
      exact List.getElem_mem _
  have hcap : (∑ c : {v : V // slotSum L v = 1}, ∑ k : Fin 3,
      if gluedSide L (.inr c) k = (Sum.inl v : GluedEdge L) then 1 else 0) =
      if slotSum L v = 1 then 1 else 0 := by
    have h1 : ∀ (c : {v : V // slotSum L v = 1}) (k : Fin 3),
        gluedSide L (.inr c) k = Sum.inl v ↔ k = 0 ∧ c.1 = v := fun c k => by
      rw [gluedSide_eq_inl_iff, sideIndex]
      split_ifs with hk <;> simp [hk]
    simp only [h1, Fin.sum_univ_three]
    simp only [true_and, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      false_and, if_false, add_zero]
    by_cases hv : slotSum L v = 1
    · rw [if_pos hv, Finset.sum_eq_single ⟨v, hv⟩]
      · simp
      · exact fun c _ hc => if_neg fun h => hc (Subtype.ext h)
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [if_neg hv]
      exact Finset.sum_eq_zero fun c _ => if_neg fun (h : c.1 = v) => hv (h ▸ c.2)
  rw [Finset.sum_congr rfl fun i _ => hblock i, hcap, ← slotSum_eq_sum_fin]
  have := hL.slots_le v
  have := hpos v
  split_ifs with h <;> omega

/-- No edge of the glued triangles is a side three times. -/
theorem sideLeTwo_gluedSide (hL : IsDecomposition L A) (hpos : ∀ v, slotSum L v ≠ 0) :
    Surface.SideLeTwo (gluedSide L) := by
  classical
  intro p q r hpq hqr
  rcases gluedSide_cases L p.1 p.2 with ⟨v, hv⟩ | hnone
  · by_contra hne
    simp only [not_or] at hne
    have hsub : ({p, q, r} : Finset _) ⊆
        Finset.univ.filter fun p : GluedFace L × Fin 3 => gluedSide L p.1 p.2 = Sum.inl v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exacts [hv, hpq ▸ hv, hqr ▸ hpq ▸ hv]
    have := Finset.card_le_card hsub
    rw [card_sides_inl hL hpos, Finset.card_insert_of_notMem (by simp [hne.1, hne.2.2]),
      Finset.card_pair hne.2.1] at this
    omega
  · exact Or.inl (eq_of_gluedSide_eq_of_none L hnone hpq.symm).symm

/-- An edge is a side exactly once exactly when it is not an index. -/
theorem existsUnique_side_iff (hL : IsDecomposition L A) (hpos : ∀ v, slotSum L v ≠ 0)
    (e : GluedEdge L) :
    (∃! p : GluedFace L × Fin 3, gluedSide L p.1 p.2 = e) ↔ ∀ v, e ≠ .inl v := by
  classical
  rcases e with v | ⟨p, hp⟩
  · refine iff_of_false (fun ⟨p, hp, huniq⟩ => ?_) fun h => h v rfl
    have h : (Finset.univ.filter fun p : GluedFace L × Fin 3 =>
        gluedSide L p.1 p.2 = Sum.inl v).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => (huniq a (Finset.mem_filter.1 ha).2).trans
        (huniq b (Finset.mem_filter.1 hb).2).symm
    rw [card_sides_inl hL hpos] at h
    omega
  · have h : gluedSide L p.1 p.2 = .inr ⟨p, hp⟩ := by rw [gluedSide, dif_pos hp]
    exact iff_of_true ⟨p, h, fun q hq => eq_of_gluedSide_eq_of_none L hp (hq.trans h.symm)⟩
      fun v => Sum.inr_ne_inl

/-- Every edge of the glued triangles is a side. -/
theorem gluedSide_surjective (hL : IsDecomposition L A) (hpos : ∀ v, slotSum L v ≠ 0)
    (e : GluedEdge L) : ∃ f k, gluedSide L f k = e := by
  classical
  rcases e with v | ⟨p, hp⟩
  · obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [card_sides_inl hL hpos v]; omega :
      0 < (Finset.univ.filter fun p : GluedFace L × Fin 3 => gluedSide L p.1 p.2 = Sum.inl v).card)
    exact ⟨p.1, p.2, (Finset.mem_filter.1 hp).2⟩
  · exact ⟨p.1, p.2, by rw [gluedSide, dif_pos hp]⟩

/-- A connected matrix on at least two indices uses every index in its decompositions. -/
theorem slotSum_ne_zero {W : Type*} [DecidableEq W] [Nontrivial W] {M : List (Block W)}
    {B : Matrix W W ℤ} (hM : IsDecomposition M B) (hc : IsConnectedQuiver B) (v : W) : slotSum M v ≠ 0 := by
  intro h0
  have hv : ∀ b ∈ M, v ∉ b.vert := fun b hb hv => by
    have h1 : b.slots v ≤ slotSum M v := List.le_sum_of_mem (List.mem_map_of_mem hb)
    have := b.slots_pos hv
    omega
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hc.preconnected v w
  cases p with
  | nil => exact hw rfl
  | cons hab _ =>
    rw [SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · exact h (by rw [hM.sum_eq, blockSum_eq_zero_left hv])
    · exact h (by rw [hM.sum_eq, blockSum_eq_zero_right hv])

/-- The glued triangles of a connected matrix form a connected space. -/
theorem connectedSpace_gluedSide [Nontrivial V] (hL : IsDecomposition L A) (hc : IsConnectedQuiver A) :
    ConnectedSpace (Surface.IdealRealization (gluedSide L)) := by
  classical
  have hpos := slotSum_ne_zero hL hc
  have hsymm : ∀ {f g : GluedFace L}, Surface.FaceLinked (gluedSide L) f g →
      Surface.FaceLinked (gluedSide L) g f := fun ⟨k, l, h⟩ => ⟨l, k, h.symm⟩
  have hsymm' : ∀ {f g : GluedFace L},
      Relation.ReflTransGen (Surface.FaceLinked (gluedSide L)) f g →
      Relation.ReflTransGen (Surface.FaceLinked (gluedSide L)) g f := by
    intro f g h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (hsymm h)).trans ih
  -- the triangles of one block
  have hblock : ∀ (i : Fin L.length) (f f' : Fin (blockFaces (L.get i).kind).length),
      Relation.ReflTransGen (Surface.FaceLinked (gluedSide L)) (.inl ⟨i, f⟩) (.inl ⟨i, f'⟩) := by
    intro i f f'
    have key : ∀ f : Fin (blockFaces (L.get i).kind).length,
        ∃ g : Fin (blockFaces (L.get i).kind).length, (g : ℕ) = 0 ∧
        Surface.FaceLinked (gluedSide L) (.inl ⟨i, f⟩) (.inl ⟨i, g⟩) := by
      intro f
      obtain ⟨g, hg, k, l, hkl, hsome⟩ := (blockFacesOK (L.get i).kind).2.2.2.2.2 f
      refine ⟨g, hg, k, l, ?_⟩
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hsome
      have hlt : n < (L.get i).vert.length := by
        have := (blockFacesOK (L.get i).kind).2.2.1 f k
        rw [hn] at this
        exact (hL.valid _ (List.get_mem L i)).1 ▸ this
      rw [(gluedSide_eq_inl_iff L).2 ((sideIndex_inl i f k).2 ⟨n, hn, hlt, rfl⟩),
        (gluedSide_eq_inl_iff L).2 ((sideIndex_inl i g l).2 ⟨n, hkl ▸ hn, hlt, rfl⟩)]
    obtain ⟨g, hg, h1⟩ := key f
    obtain ⟨g', hg', h2⟩ := key f'
    obtain rfl : g = g' := Fin.ext (hg.trans hg'.symm)
    exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single (hsymm h2))
  choose rep krep hrep using fun v => gluedSide_surjective hL hpos (.inl v)
  have hface : ∀ f, ∃ v k, gluedSide L f k = .inl v := by
    rintro (⟨i, f⟩ | c)
    · obtain ⟨g, -, k, l, -, hsome⟩ := (blockFacesOK (L.get i).kind).2.2.2.2.2 f
      rcases gluedSide_cases L (.inl ⟨i, f⟩) k with ⟨v, hv⟩ | h
      · exact ⟨v, k, hv⟩
      · rw [sideIndex_inl_eq_none hL] at h
        rw [h] at hsome
        simp at hsome
    · exact ⟨c.1, 0, (gluedSide_eq_inl_iff L).2 (by simp [sideIndex])⟩
  have hjoin : ∀ f k v, gluedSide L f k = .inl v →
      Surface.FaceLinked (gluedSide L) f (rep v) := fun f k v h =>
    ⟨k, krep v, h.trans (hrep v).symm⟩
  have hadj : ∀ v w, A v w ≠ 0 →
      Relation.ReflTransGen (Surface.FaceLinked (gluedSide L)) (rep v) (rep w) := by
    intro v w hvw
    rw [hL.sum_eq, blockSum_eq_sum_fin] at hvw
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvw
    have hmem : ∀ x, x ∈ (L.get i).vert → ∃ f k, gluedSide L (.inl ⟨i, f⟩) k = .inl x := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
      have hcard := (blockFacesOK (L.get i).kind).2.2.2.1 n
        ((hL.valid _ (List.get_mem L i)).1 ▸ hn)
      obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [hcard]; split_ifs <;> omega :
        0 < (Finset.univ.filter fun p : Fin (blockFaces (L.get i).kind).length × Fin 3 =>
          (blockFaces (L.get i).kind).get p.1 p.2 = some n).card)
      exact ⟨p.1, p.2, (gluedSide_eq_inl_iff L).2
        ((sideIndex_inl i p.1 p.2).2 ⟨n, (Finset.mem_filter.1 hp).2, hn, rfl⟩)⟩
    obtain ⟨f, k, hf⟩ := hmem v (by_contra fun h => hi ((L.get i).entry_eq_zero_left h w))
    obtain ⟨g, l, hg⟩ := hmem w (by_contra fun h => hi ((L.get i).entry_eq_zero_right h v))
    exact ((Relation.ReflTransGen.single (hsymm (hjoin _ k v hf))).trans (hblock i f g)).trans
      (Relation.ReflTransGen.single (hjoin _ l w hg))
  have hreach : ∀ v w,
      Relation.ReflTransGen (Surface.FaceLinked (gluedSide L)) (rep v) (rep w) := by
    intro v w
    obtain ⟨p⟩ := hc.preconnected v w
    induction p with
    | nil => exact .refl
    | @cons a b c hab _ ih =>
      rw [SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h
      · exact (hadj a b h).trans ih
      · exact (hsymm' (hadj b a h)).trans ih
  refine Surface.IdealRealization.connectedSpace_of_faceLinked (rep (Classical.arbitrary V))
    fun f => ?_
  obtain ⟨v, k, hv⟩ := hface f
  exact (Relation.ReflTransGen.single (hjoin f k v hv)).trans (hreach v _)

end Cluster.Quiv
