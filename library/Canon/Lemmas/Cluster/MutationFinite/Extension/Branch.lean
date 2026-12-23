import Canon.Lemmas.Cluster.MutationFinite.Extension.State
import Canon.Lemmas.Cluster.MutationFinite.BlockTable
import Mathlib.Data.List.GetD

/-!
# The three ways of growing a window

A window grows by a further neighbour of the vertex, by the alternatives for the next unknown
block at one of its vertices, or by the alternatives for an unknown block at two of its vertices.
When all the windows so obtained are excluded, so is the window.
-/

namespace Cluster.Quiv

universe u

open ClusterAlgebra (BlockType)

/-- The moves of the search. -/
inductive Move
  /-- A further neighbour of the vertex `0`. -/
  | neighbour
  /-- An unknown block at a vertex, or none. -/
  | around (x : ℕ)
  /-- An unknown block through two vertices, or none. -/
  | between (x y : ℕ)

namespace State

/-- The window with a further neighbour of the vertex `0`, joined to it by the entry `c`. -/
def addVertex (S : State) (c : ℤ) : State where
  size := S.size + 1
  arrows i j := cond (Nat.blt i S.size && Nat.blt j S.size) (S.arrows i j)
    (cond (Nat.beq i 0 && Nat.beq j S.size) c.toNat
      (cond (Nat.beq i S.size && Nat.beq j 0) (-c).toNat 0))
  capAt i := cond (Nat.blt i S.size) (S.capAt i) 2
  isApart i j := Nat.blt i S.size && Nat.blt j S.size && S.isApart i j

/-- The window with a vertex declared to lie in no unknown block. -/
def close (S : State) (x : ℕ) : State :=
  { S with capAt := fun i => cond (Nat.beq i x) 0 (S.capAt i) }

/-- The window with two vertices declared to lie in no common unknown block. -/
def separate (S : State) (x y : ℕ) : State :=
  { S with isApart := fun i j =>
      (Nat.beq i x && Nat.beq j y) || (Nat.beq i y && Nat.beq j x) || S.isApart i j }

/-- The window with a further known block, using `fresh` new vertices, the block given by its
packed arrows, outlets and dead ends. -/
def addPacked (S : State) (fresh E O D : ℕ) : State where
  size := S.size + fresh
  arrows i j := Nat.add (cond (Nat.blt i S.size && Nat.blt j S.size) (S.arrows i j) 0)
    (cond (pairIn E i j) 1 0)
  capAt i := Nat.sub (cond (Nat.blt i S.size) (S.capAt i) 2)
    (cond (numIn O i) 1 (cond (numIn D i) 2 0))
  isApart i j := Nat.blt i S.size && Nat.blt j S.size && S.isApart i j

/-- The window with a further known block, using `fresh` new vertices. -/
noncomputable def addBlock (S : State) (t : BlockType) (l : List ℕ) (fresh : ℕ) : State :=
  forceNat (blockPairs t l) fun E => forceNat (blockOutlets t l) fun O =>
    forceNat (blockDeads t l) fun D => S.addPacked fresh E O D

/-- A vertex of the window has room for the label `i` of an unknown block of kind `t`. -/
noncomputable def hasRoom (S : State) (t : BlockType) (i z : ℕ) : Bool :=
  cond (Nat.blt i t.numOutlets) (Nat.ble 1 (S.capAt z))
    (Nat.ble 2 (S.capAt z) && !Nat.beq (S.multiplicity 0 z) 0)

/-- A vertex of the window may stand at the label after `acc` of an unknown block of kind `t`. -/
noncomputable def allowed (S : State) (t : BlockType) (acc : List ℕ) (z : ℕ) : Bool :=
  S.hasRoom t acc.length z &&
    allIn acc (fun a => !Nat.beq a z && !(Nat.blt a S.size && S.isApart a z))

/-- The vertices that may stand at the next label, with the number of new vertices used. -/
noncomputable def choices (S : State) (t : BlockType) (pins : List (ℕ × ℕ)) (acc : List ℕ)
    (fresh : ℕ) : List (ℕ × ℕ) :=
  match pins.find? (fun p => Nat.beq p.1 acc.length) with
  | some p => cond (S.allowed t acc p.2) [(p.2, fresh)] []
  | none =>
    concatLists
      (imageList (filterBelow S.size fun z =>
        S.allowed t acc z && allIn pins fun p => !Nat.beq p.2 z) fun z => (z, fresh))
      (cond (Nat.blt acc.length t.numOutlets) [(S.size + fresh, fresh + 1)] [])

/-- The placements of the remaining labels of a block. -/
noncomputable def placeFrom (S : State) (t : BlockType) (pins : List (ℕ × ℕ)) (r : ℕ) :
    List ℕ → ℕ → List (List ℕ × ℕ) :=
  Nat.rec (fun acc fresh => [(acc, fresh)]) (fun _ go acc fresh =>
    bindList (S.choices t pins acc fresh) fun c =>
      forceNat c.1 fun z => forceNat c.2 fun k => go (concatLists acc [z]) k) r

/-- The placements when no label remains. -/
theorem placeFrom_zero (S : State) (t : BlockType) (pins : List (ℕ × ℕ)) (acc : List ℕ)
    (fresh : ℕ) : S.placeFrom t pins 0 acc fresh = [(acc, fresh)] := rfl

/-- The placements from those with one label less. -/
theorem placeFrom_succ (S : State) (t : BlockType) (pins : List (ℕ × ℕ)) (r : ℕ) (acc : List ℕ)
    (fresh : ℕ) : S.placeFrom t pins (r + 1) acc fresh =
      (S.choices t pins acc fresh).flatMap fun c => S.placeFrom t pins r (acc ++ [c.1]) c.2 := by
  rw [← bindList_eq]
  simp only [← concatLists_eq]
  unfold placeFrom
  simp only [forceNat_eq]

/-- The windows with a further block of the given kind through the pinned vertices; there is
none unless the pinned vertices have room at their labels. -/
noncomputable def withBlock (S : State) (t : BlockType) (pins : List (ℕ × ℕ)) : List State :=
  cond (allIn pins fun p => S.hasRoom t p.1 p.2)
    (imageList (S.placeFrom t pins t.card [] 0) fun c => S.addBlock t c.1 c.2) []

/-- The windows that a move leads to. -/
noncomputable def children (δ : ℕ) (S : State) : Move → List State
  | .neighbour =>
    (([1, -1, 2, -2] : List ℤ).filter fun b => decide (S.rowWeight + b.natAbs ≤ δ)).map
      S.addVertex
  | .around x => S.close x ::
    bindList allKinds fun t => bindList (List.range t.card) fun p => S.withBlock t [(p, x)]
  | .between x y => S.separate x y ::
    bindList allKinds fun t => bindList (List.range t.card) fun p =>
      bindList (filterBelow t.card fun q => !Nat.beq q p) fun q =>
        S.withBlock t [(p, x), (q, y)]

/-- A move is possible in the window. -/
noncomputable def canMove (δ : ℕ) (S : State) : Move → Bool
  | .neighbour => Nat.blt S.rowWeight δ
  | .around x => Nat.ble δ S.rowWeight && Nat.blt x S.size && Nat.ble S.size 26
  | .between x y => Nat.ble δ S.rowWeight && Nat.blt x S.size && Nat.blt y S.size &&
      !Nat.beq x y && Nat.ble S.size 26

/-- The entries after a further neighbour. -/
theorem entry_addVertex (S : State) (c : ℤ) (hpos : 0 < S.size) (i j : ℕ) :
    (S.addVertex c).entry i j = if i < S.size ∧ j < S.size then S.entry i j
      else if i = 0 ∧ j = S.size then c else if i = S.size ∧ j = 0 then -c else 0 := by
  have e : ∀ a b, (S.addVertex c).arrows a b = if a < S.size ∧ b < S.size then S.arrows a b
      else if a = 0 ∧ b = S.size then c.toNat
      else if a = S.size ∧ b = 0 then (-c).toNat else 0 := by
    intro a b
    simp only [addVertex, cond_eq_ite, Bool.and_eq_true, blt_iff, natBeq_iff]
  simp only [entry, e]
  split_ifs <;> omega

end State

/-- The map of a window continued on new vertices. -/
def extendWindow {V : Type u} (φ : ℕ → V) (n : ℕ) (news : List V) (d : V) (i : ℕ) : V :=
  if i < n then φ i else news.getD (i - n) d

section

variable {V : Type u} [DecidableEq V] {δ : ℕ} {S : State} {A : Matrix V V ℤ} {v : V}
  {φ : ℕ → V} {L : List (Block V)}

omit [DecidableEq V] in
/-- The continued map is the old one on the window. -/
theorem extendWindow_old {n i : ℕ} (news : List V) (d : V) (hi : i < n) :
    extendWindow φ n news d i = φ i := if_pos hi

omit [DecidableEq V] in
/-- The continued map lists the new vertices. -/
theorem extendWindow_new {n i : ℕ} (news : List V) (d : V) (hi : n ≤ i)
    (hi' : i < n + news.length) :
    extendWindow φ n news d i = news[i - n]'(by omega) := by
  rw [extendWindow, if_neg (by omega)]
  exact List.getD_eq_getElem _ _ (by omega)

omit [DecidableEq V] in
/-- The continued map is injective. -/
theorem extendWindow_inj {n : ℕ} {news : List V} (d : V)
    (hinj : ∀ i < n, ∀ j < n, φ i = φ j → i = j) (hn : news.Nodup)
    (hout : ∀ y ∈ news, ¬ InWindow φ n y) :
    ∀ i < n + news.length, ∀ j < n + news.length,
      extendWindow φ n news d i = extendWindow φ n news d j → i = j := by
  intro i hi j hj h
  by_cases hi' : i < n <;> by_cases hj' : j < n
  · rw [extendWindow_old news d hi', extendWindow_old news d hj'] at h
    exact hinj i hi' j hj' h
  · rw [extendWindow_old news d hi', extendWindow_new news d (by omega) hj] at h
    exact absurd ⟨i, hi', h⟩ (hout _ (List.getElem_mem _))
  · rw [extendWindow_old news d hj', extendWindow_new news d (by omega) hi] at h
    exact absurd ⟨j, hj', h.symm⟩ (hout _ (List.getElem_mem _))
  · rw [extendWindow_new news d (by omega) hi, extendWindow_new news d (by omega) hj] at h
    have := hn.getElem_inj_iff.1 h
    omega

omit [DecidableEq V] in
/-- The old window lies in the continued one. -/
theorem InWindow.extend {n : ℕ} {news : List V} {d x : V} (h : InWindow φ n x) :
    InWindow (extendWindow φ n news d) (n + news.length) x := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by omega, extendWindow_old news d hi⟩

/-- The use of a block is at most the use by the list. -/
theorem slots_le_slotSum {b : Block V} (hb : b ∈ L) (x : V) : b.slots x ≤ slotSum L x :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : Block V => e.slots x) hb)

/-- A vertex of a block inside the window has room for its label. -/
theorem Fits.hasRoom (h : Fits S A v φ L) {b : Block V} (hb : b ∈ L) {i z : ℕ}
    (hi : i < b.vert.length) (hz : z < S.size) (hzw : φ z = b.vert[i]) :
    S.hasRoom b.kind i z = true := by
  have hzb : φ z ∈ b.vert := hzw ▸ List.getElem_mem _
  have hle := (slots_le_slotSum hb (φ z)).trans (h.slots_window z hz)
  simp only [State.hasRoom]
  by_cases ho : i < b.kind.numOutlets
  · rw [blt_iff.2 ho, cond_true, ble_iff]
    have := b.slots_pos hzb
    omega
  · have hnot : φ z ∉ b.vert.take b.kind.numOutlets := by
      intro hm
      obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hm
      rw [List.getElem_take, hzw] at hqe
      rw [List.length_take] at hq
      have := (h.valid b hb).2.getElem_inj_iff.1 hqe
      omega
    have h2 : b.slots (φ z) = 2 := by
      rw [Block.slots, if_neg hnot, if_pos hzb]
    rw [Bool.eq_false_iff.2 fun hh => ho (blt_iff.1 hh), cond_false, Bool.and_eq_true,
      ble_iff, Bool.not_eq_true', ← Bool.not_eq_true, natBeq_iff, ← S.natAbs_entry,
      Int.natAbs_eq_zero, ← h.row_eq hz]
    exact ⟨by omega, h.deadEnd b hb (φ z) h2⟩

/-- A vertex of a block inside the window passes the test for its label. -/
theorem Fits.allowed (h : Fits S A v φ L) {b : Block V} (hb : b ∈ L) {news : List V}
    {acc : List ℕ} (hacc : acc.map (extendWindow φ S.size news v) = b.vert.take acc.length)
    (hpos : acc.length < b.vert.length) {z : ℕ} (hz : z < S.size)
    (hzw : φ z = b.vert[acc.length]) : S.allowed b.kind acc z = true := by
  have hbv := h.valid b hb
  have hmem : ∀ a ∈ acc, extendWindow φ S.size news v a ∈ b.vert.take acc.length := fun a ha =>
    hacc ▸ List.mem_map_of_mem ha
  have hnot : b.vert[acc.length] ∉ b.vert.take acc.length := by
    intro hm
    obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hm
    rw [List.getElem_take] at hqe
    rw [List.length_take] at hq
    have := hbv.2.getElem_inj_iff.1 hqe
    omega
  have hzb : φ z ∈ b.vert := hzw ▸ List.getElem_mem _
  simp only [State.allowed, allIn_eq, Bool.and_eq_true, List.all_eq_true]
  refine ⟨h.hasRoom hb hpos hz hzw, fun a ha => ⟨?_, ?_⟩⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, natBeq_iff]
    intro haz
    subst haz
    have := hmem a ha
    rw [extendWindow_old news v hz, hzw] at this
    exact hnot this
  · rw [Bool.not_eq_true', ← Bool.not_eq_true]
    intro hap
    rw [Bool.and_eq_true, blt_iff] at hap
    obtain ⟨hp1, hap⟩ := hap
    have := hmem a ha
    have hno := h.apart _ _ hp1 hz hap
    rw [extendWindow_old news v hp1] at this
    exact hno b hb ⟨List.mem_of_mem_take this, hzb⟩

variable [Fintype V]

/-- Every unknown block through the pinned vertices occurs among the placements. -/
theorem Fits.exists_place (h : Fits S A v φ L) (hA : Critical δ A v) (hd : δ ≤ S.rowWeight)
    {b : Block V} (hb : b ∈ L) {pins : List (ℕ × ℕ)}
    (hp : ∀ p ∈ pins, p.2 < S.size ∧ b.vert[p.1]? = some (φ p.2)) :
    ∀ (r : ℕ) (acc : List ℕ) (news : List V), acc.length + r = b.vert.length → news.Nodup →
      (∀ y ∈ news, ¬ InWindow φ S.size y ∧ y ∈ b.vert.take acc.length) →
      (∀ a ∈ acc, a < S.size + news.length) →
      acc.map (extendWindow φ S.size news v) = b.vert.take acc.length →
      ∃ c ∈ S.placeFrom b.kind pins r acc news.length, ∃ news' : List V,
        news'.length = c.2 ∧ news'.Nodup ∧ (∀ y ∈ news', ¬ InWindow φ S.size y ∧ y ∈ b.vert) ∧
          (∀ a ∈ c.1, a < S.size + c.2) ∧ c.1.map (extendWindow φ S.size news' v) = b.vert := by
  intro r
  induction r with
  | zero =>
    intro acc news hlen hn hnews hlt hmap
    refine ⟨(acc, news.length), by simp [State.placeFrom_zero], news, rfl, hn,
      fun y hy => ⟨(hnews y hy).1, List.mem_of_mem_take (hnews y hy).2⟩, hlt, ?_⟩
    rwa [List.take_of_length_le (by omega)] at hmap
  | succ r ih =>
    intro acc news hlen hn hnews hlt hmap
    have hpos : acc.length < b.vert.length := by omega
    have hbv := h.valid b hb
    have htake : b.vert.take (acc.length + 1) = b.vert.take acc.length ++ [b.vert[acc.length]] :=
      (List.take_append_getElem hpos).symm
    -- the step for a label inside the window
    have inside : ∀ z < S.size, φ z = b.vert[acc.length] →
        (z, news.length) ∈ S.choices b.kind pins acc news.length →
        ∃ c ∈ S.placeFrom b.kind pins (r + 1) acc news.length, ∃ news' : List V,
          news'.length = c.2 ∧ news'.Nodup ∧ (∀ y ∈ news', ¬ InWindow φ S.size y ∧ y ∈ b.vert) ∧
            (∀ a ∈ c.1, a < S.size + c.2) ∧
              c.1.map (extendWindow φ S.size news' v) = b.vert := by
      intro z hz hzw hch
      obtain ⟨c, hc, rest⟩ := ih (acc ++ [z]) news (by simp; omega) hn
        (fun y hy => ⟨(hnews y hy).1, by
          rw [List.length_append, List.length_singleton, htake]
          exact List.mem_append_left _ (hnews y hy).2⟩)
        (by
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · exact hlt a ha
          · rw [List.mem_singleton] at ha; omega)
        (by
          rw [List.length_append, List.length_singleton, htake, List.map_append, hmap,
            List.map_singleton, extendWindow_old news v hz, hzw])
      refine ⟨c, ?_, rest⟩
      rw [State.placeFrom_succ, List.mem_flatMap]
      exact ⟨_, hch, hc⟩
    cases hfind : pins.find? (fun p => Nat.beq p.1 acc.length) with
    | some p =>
      have hp1 := List.find?_some hfind
      rw [natBeq_iff] at hp1
      obtain ⟨hz, hzw⟩ := hp p (List.mem_of_find?_eq_some hfind)
      rw [hp1, List.getElem?_eq_getElem hpos, Option.some.injEq] at hzw
      refine inside p.2 hz hzw.symm ?_
      simp [State.choices, hfind, h.allowed hb hmap hpos hz hzw.symm]
    | none =>
      have hnone := List.find?_eq_none.1 hfind
      by_cases hw : InWindow φ S.size b.vert[acc.length]
      · obtain ⟨z, hz, hzw⟩ := hw
        refine inside z hz hzw ?_
        simp only [State.choices, hfind, concatLists_eq, imageList_eq, filterBelow_eq, allIn_eq,
          List.mem_append, List.mem_map, List.mem_filter,
          List.mem_range, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
        refine Or.inl ⟨z, ⟨hz, h.allowed hb hmap hpos hz hzw, fun q hq => ?_⟩, rfl⟩
        rw [← Bool.not_eq_true, natBeq_iff]
        intro hqz
        obtain ⟨-, hqw⟩ := hp q hq
        rw [hqz, hzw] at hqw
        obtain ⟨hq', hqe⟩ := List.getElem?_eq_some_iff.1 hqw
        exact hnone q hq (natBeq_iff.2 (hbv.2.getElem_inj_iff.1 hqe))
      · have hnn : b.vert[acc.length] ∉ b.vert.take acc.length := by
          intro hm
          obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hm
          rw [List.getElem_take] at hqe
          rw [List.length_take] at hq
          have := hbv.2.getElem_inj_iff.1 hqe
          omega
        have ho : acc.length < b.kind.numOutlets := by
          by_contra ho
          refine h.deadEnd b hb b.vert[acc.length] ?_ (h.row_outside hA hd hw)
          rw [Block.slots, if_neg ?_, if_pos (List.getElem_mem _)]
          exact fun hm => hnn ((List.take_subset_take_left _ (by omega)) hm)
        obtain ⟨c, hc, rest⟩ := ih (acc ++ [S.size + news.length]) (news ++ [b.vert[acc.length]])
          (by simp; omega)
          (hn.append (List.nodup_singleton _) (by
            simp only [List.disjoint_singleton]
            exact fun hm => hnn (hnews _ hm).2))
          (by
            intro y hy
            rw [List.length_append, List.length_singleton, htake]
            rcases List.mem_append.1 hy with hy | hy
            · exact ⟨(hnews y hy).1, List.mem_append_left _ (hnews y hy).2⟩
            · rw [List.mem_singleton] at hy
              subst hy
              exact ⟨hw, List.mem_append_right _ (List.mem_singleton_self _)⟩)
          (by
            intro a ha
            rw [List.length_append, List.length_singleton]
            rcases List.mem_append.1 ha with ha | ha
            · have := hlt a ha; omega
            · rw [List.mem_singleton] at ha; omega)
          (by
            rw [List.length_append, List.length_singleton, htake, List.map_append,
              List.map_singleton]
            congr 1
            · rw [← hmap]
              refine List.map_congr_left fun a ha => ?_
              have := hlt a ha
              unfold extendWindow
              split_ifs with hlt'
              · rfl
              · rw [List.getD_append _ _ _ _ (by omega)]
            · rw [extendWindow_new _ v (by omega) (by simp)]
              simp)
        refine ⟨c, ?_, rest⟩
        rw [State.placeFrom_succ, List.mem_flatMap]
        refine ⟨(S.size + news.length, news.length + 1), ?_, by
          simpa using hc⟩
        simp [State.choices, hfind, concatLists_eq, blt_iff.2 ho]

/-- A further block leads to one of the windows with that block. -/
theorem Fits.exists_withBlock (h : Fits S A v φ L) (hA : Critical δ A v) (hd : δ ≤ S.rowWeight)
    {b : Block V} (hb : b ∈ L) {pins : List (ℕ × ℕ)}
    (hp : ∀ p ∈ pins, p.2 < S.size ∧ b.vert[p.1]? = some (φ p.2)) (hn26 : S.size ≤ 26) :
    ∃ S' ∈ S.withBlock b.kind pins, ∃ ψ L', Fits S' A v ψ L' := by
  have hbv := h.valid b hb
  obtain ⟨⟨l, k⟩, hc, news, hlen, hn, hout, hlt, hmap⟩ :=
    h.exists_place hA hd hb hp b.kind.card [] [] (by simpa using hbv.1.symm) List.nodup_nil
      (by simp) (by simp) (by simp)
  simp only at hlen hlt hmap
  have hk : news.length ≤ b.vert.length := (hn.subperm fun y hy => (hout y hy).2).length_le
  have hcard : b.kind.card ≤ 5 := by cases b.kind <;> decide
  have hout : ∀ y ∈ news, ¬ InWindow φ S.size y := fun y hy => (hout y hy).1
  have hroom : (pins.all fun p => S.hasRoom b.kind p.1 p.2) = true :=
    List.all_eq_true.2 fun p hp' => by
      obtain ⟨hz, hzw⟩ := hp p hp'
      obtain ⟨hi, hie⟩ := List.getElem?_eq_some_iff.1 hzw
      exact h.hasRoom hb hi hz hie.symm
  refine ⟨S.addBlock b.kind l k, ?_, ?_⟩
  · rw [State.withBlock, allIn_eq, hroom, cond_true, imageList_eq]
    exact List.mem_map.2 ⟨(l, k), by simpa using hc, rfl⟩
  subst hlen
  set n' := S.size + news.length with hn'
  set ψ := extendWindow φ S.size news v with hψ
  refine ⟨ψ, L.erase b, ?_⟩
  have hinj := extendWindow_inj v h.inj hn hout
  have hbb : b = (⟨b.kind, l⟩ : Block ℕ).map ψ := by
    obtain ⟨t, w⟩ := b
    exact congrArg (Block.mk t) hmap.symm
  have hkey : ∀ i < n', ∀ x ∈ l, ψ x = ψ i → x = i := fun i hi x hx e => hinj x (hlt x hx) i hi e
  have hperm := List.perm_cons_erase hb
  have hsum : ∀ x y, blockSum L x y = b.entry x y + blockSum (L.erase b) x y := fun x y => by
    rw [blockSum_perm hperm]
    simp [blockSum]
  have hslot : ∀ x, slotSum L x = b.slots x + slotSum (L.erase b) x := fun x => by
    rw [slotSum_perm hperm]
    simp [slotSum]
  have hsub : ∀ c ∈ L.erase b, c ∈ L := fun c hc => List.mem_of_mem_erase hc
  have hv0 : (⟨b.kind, l⟩ : Block ℕ).Valid := by
    refine ⟨?_, List.Nodup.of_map ψ (hmap.symm ▸ hbv.2)⟩
    have := congrArg List.length hmap
    simpa [hbv.1] using this
  have hlen32 : n' < 32 := by have := hbv.1; omega
  have hl32 : ∀ x ∈ l, x < 32 := fun x hx => (hlt x hx).trans hlen32
  have hsize : (S.addBlock b.kind l news.length).size = n' := by
    simp [State.addBlock, State.addPacked, forceNat_eq, hn']
  have hzero : ψ 0 = v := (extendWindow_old news v h.pos).trans h.zero
  refine ⟨by rw [hsize]; have := h.pos; omega, hzero, by rw [hsize]; exact hinj,
    fun c hc => h.valid c (hsub c hc), fun c hc => h.avoid c (hsub c hc),
    fun c hc => h.deadEnd c (hsub c hc), fun x => by
      have := h.slots_le x
      have := hslot x
      omega, ?_, ?_, ?_, ?_⟩
  · rw [hsize]
    intro i hi
    have hcap : (S.addBlock b.kind l news.length).capAt i =
        (if i < S.size then S.capAt i else 2) - (⟨b.kind, l⟩ : Block ℕ).slots i := by
      simp only [State.addBlock, State.addPacked, forceNat_eq, Nat.sub_eq, slots_eq_numIn]
      by_cases hi'' : i < S.size
      · simp [blt_iff.2 hi'', hi'']
      · simp [Bool.eq_false_iff.2 fun hh => hi'' (blt_iff.1 hh), hi'']
    have hbs : b.slots (ψ i) = (⟨b.kind, l⟩ : Block ℕ).slots i := by
      conv_lhs => rw [hbb]
      exact Block.slots_map _ (hkey i hi)
    have hsi := hslot (ψ i)
    rw [hcap, ← hbs]
    split_ifs with hi'
    · have hold : ψ i = φ i := extendWindow_old news v hi'
      have := h.slots_window i hi'
      rw [hold] at hsi ⊢
      omega
    · have := h.slots_le (ψ i)
      omega
  · rw [hsize]
    intro i hi j hj
    have hent : (S.addBlock b.kind l news.length).entry i j =
        (if i < S.size ∧ j < S.size then S.entry i j else 0) +
          (⟨b.kind, l⟩ : Block ℕ).entry i j := by
      simp only [State.entry, State.addBlock, State.addPacked, forceNat_eq, Nat.add_eq, Block.entry,
        arrows_eq_pairIn hv0 hl32 i (hj.trans hlen32), arrows_eq_pairIn hv0 hl32 j (hi.trans hlen32)]
      by_cases hij' : i < S.size ∧ j < S.size
      · simp only [blt_iff.2 hij'.1, blt_iff.2 hij'.2, Bool.and_self, cond_true, if_pos hij']
        push_cast
        ring
      · have hf : ∀ a c, ¬ (a < S.size ∧ c < S.size) →
            (Nat.blt a S.size && Nat.blt c S.size) = false := fun a c hac => by
          rw [← Bool.not_eq_true, Bool.and_eq_true, blt_iff, blt_iff]
          exact hac
        simp only [hf i j hij', hf j i fun hh => hij' hh.symm, cond_false, if_neg hij']
        push_cast
        ring
    have hbe : b.entry (ψ i) (ψ j) = (⟨b.kind, l⟩ : Block ℕ).entry i j := by
      conv_lhs => rw [hbb]
      exact Block.entry_map _ (hkey i hi) (hkey j hj)
    rw [hent, ← hbe, add_assoc, ← hsum]
    split_ifs with hij
    · rw [show ψ i = φ i from extendWindow_old news v hij.1,
        show ψ j = φ j from extendWindow_old news v hij.2]
      exact h.inner i hij.1 j hij.2
    · rw [zero_add]
      have hnw : ∀ k < n', ¬ k < S.size → ¬ InWindow φ S.size (ψ k) := fun k hk hk' => by
        rw [hψ, extendWindow_new news v (by omega) hk]
        exact hout _ (List.getElem_mem _)
      have hnot : ¬ (InWindow φ S.size (ψ i) ∧ InWindow φ S.size (ψ j)) := by
        intro hh
        by_cases hi' : i < S.size
        · exact hnw j hj (fun hj' => hij ⟨hi', hj'⟩) hh.2
        · exact hnw i hi hi' hh.1
      have hv0 : InWindow φ S.size v := ⟨0, h.pos, h.zero⟩
      by_cases hiv : ψ i = v
      · rw [hiv, h.row_outside hA hd fun hh => hnot ⟨hiv ▸ hv0, hh⟩,
          blockSum_eq_zero_left h.avoid]
      · by_cases hjv : ψ j = v
        · rw [hjv, hA.skew v (ψ i), h.row_outside hA hd fun hh => hnot ⟨hh, hjv ▸ hv0⟩,
            blockSum_eq_zero_right h.avoid, neg_zero]
        · exact h.outer _ _ hiv hjv hnot
  · rw [hsize]
    intro x y hx hy hxy
    rw [h.outer x y hx hy fun hh => hxy ⟨hh.1.extend, hh.2.extend⟩, hsum, add_eq_right]
    have hvert : ∀ z ∈ b.vert, InWindow ψ n' z := fun z hz => by
      rw [← hmap] at hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact ⟨a, hlt a ha, rfl⟩
    by_cases hxw : InWindow ψ n' x
    · exact b.entry_eq_zero_right (fun hm => hxy ⟨hxw, hvert y hm⟩) _
    · exact b.entry_eq_zero_left (fun hm => hxw (hvert x hm)) _
  · intro p q _ _ hp
    simp only [State.addBlock, State.addPacked, forceNat_eq, Bool.and_eq_true, blt_iff] at hp
    obtain ⟨⟨h1, h2⟩, hp⟩ := hp
    have h3 := h.apart p q h1 h2 hp
    intro c hc
    rw [show ψ p = φ p from extendWindow_old news v h1,
      show ψ q = φ q from extendWindow_old news v h2]
    exact h3 c (hsub c hc)

/-- A window all whose successors under a move are excluded is excluded. -/
theorem excluded_of_children {m : Move} (hm : S.canMove δ m = true)
    (hc : ∀ S' ∈ S.children δ m, Excluded.{u} δ S') : Excluded.{u} δ S := by
  intro V _ _ A v φ L hA h
  cases m with
  | neighbour =>
    simp only [State.canMove, blt_iff] at hm
    obtain ⟨y, hy, hy0⟩ := h.exists_outside hA hm
    have hb2 := hA.bounded A (Reach.refl A) v y
    have hw := h.rowWeight_add_le hy
    rw [hA.weight_eq] at hw
    have hmem : S.addVertex (A v y) ∈ S.children δ .neighbour := by
      refine List.mem_map.2 ⟨A v y, List.mem_filter.2 ⟨?_, by simpa using hw⟩, rfl⟩
      rw [abs_le] at hb2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    refine hc _ hmem V A v (extendWindow φ S.size [y] v) L hA ?_
    have hout : ∀ z ∈ [y], ¬ InWindow φ S.size z := by simpa using hy
    have hinj := extendWindow_inj v h.inj (List.nodup_singleton y) hout
    have hyv : y ≠ v := fun e => hy ⟨0, h.pos, h.zero.trans e.symm⟩
    have hsize : (S.addVertex (A v y)).size = S.size + [y].length := by
      simp [State.addVertex]
    have hlast : extendWindow φ S.size [y] v S.size = y := by simp [extendWindow]
    refine ⟨by rw [hsize]; simp, (extendWindow_old _ v h.pos).trans h.zero,
      by rw [hsize]; exact hinj, h.valid, h.avoid, h.deadEnd, h.slots_le, ?_, ?_, ?_, ?_⟩
    · rw [hsize]
      intro i hi
      simp only [List.length_singleton] at hi
      rw [show (S.addVertex (A v y)).capAt i = if i < S.size then S.capAt i else 2 by
        by_cases hi' : i < S.size
        · simp [State.addVertex, blt_iff.2 hi', hi']
        · simp [State.addVertex, Bool.eq_false_iff.2 fun hh => hi' (blt_iff.1 hh), hi']]
      split_ifs with hi'
      · rw [extendWindow_old _ v hi']
        exact h.slots_window i hi'
      · exact h.slots_le _
    · rw [hsize]
      intro i hi j hj
      simp only [List.length_singleton] at hi hj
      rw [show (S.addVertex (A v y)).entry i j = if i < S.size ∧ j < S.size then S.entry i j
          else if i = 0 ∧ j = S.size then A v y
          else if i = S.size ∧ j = 0 then -A v y else 0 by
        exact S.entry_addVertex (A v y) h.pos i j]
      split_ifs with h1 h2 h3
      · rw [extendWindow_old _ v h1.1, extendWindow_old _ v h1.2]
        exact h.inner i h1.1 j h1.2
      · obtain ⟨rfl, rfl⟩ := h2
        rw [hlast, extendWindow_old _ v h.pos, h.zero, blockSum_eq_zero_left h.avoid, add_zero]
      · obtain ⟨rfl, rfl⟩ := h3
        rw [hlast, extendWindow_old _ v h.pos, h.zero, blockSum_eq_zero_right h.avoid,
          hA.skew v y, add_zero]
      · rw [zero_add]
        have hne : ∀ k < S.size + 1, k ≠ 0 → extendWindow φ S.size [y] v k ≠ v := by
          intro k hk hk0 e
          exact hk0 (hinj k (by simpa using hk) 0 (by simp)
            (e.trans ((extendWindow_old [y] v h.pos).trans h.zero).symm))
        have := h.pos
        refine h.outer _ _ (hne i hi (by omega)) (hne j hj (by omega)) fun hh => ?_
        by_cases hi' : i < S.size
        · have : j = S.size := by omega
          rw [this, hlast] at hh
          exact hy hh.2
        · have : i = S.size := by omega
          rw [this, hlast] at hh
          exact hy hh.1
    · rw [hsize]
      exact fun x z hx hz hxz => h.outer x z hx hz fun hh => hxz ⟨hh.1.extend, hh.2.extend⟩
    · intro p q _ _ hp
      simp only [State.addVertex, Bool.and_eq_true, blt_iff] at hp
      obtain ⟨⟨h1, h2⟩, hp⟩ := hp
      rw [extendWindow_old _ v h1, extendWindow_old _ v h2]
      exact h.apart p q h1 h2 hp
  | around x =>
    simp only [State.canMove, Bool.and_eq_true, blt_iff, ble_iff] at hm
    obtain ⟨⟨hd, hx⟩, h26⟩ := hm
    by_cases hex : ∃ b ∈ L, φ x ∈ b.vert
    · obtain ⟨b, hb, hbx⟩ := hex
      obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem hbx
      obtain ⟨S', hS', ψ, L', hF⟩ := h.exists_withBlock hA hd hb (pins := [(p, x)])
        (by simp [hx, hp, hpx]) h26
      refine hc S' ?_ V A v ψ L' hA hF
      refine List.mem_cons_of_mem _ ?_
      simp only [bindList_eq, List.mem_flatMap, List.mem_range]
      exact ⟨b.kind, mem_allKinds _, p, (h.valid b hb).1 ▸ hp, hS'⟩
    · refine hc (S.close x) (List.mem_cons_self ..) V A v φ L hA ?_
      refine ⟨h.pos, h.zero, h.inj, h.valid, h.avoid, h.deadEnd, h.slots_le, ?_,
        h.inner, h.outer, h.apart⟩
      intro i hi
      rw [show (S.close x).capAt i = if i = x then 0 else S.capAt i by
        by_cases hix : i = x
        · simp [State.close, hix]
        · simp [State.close, Bool.eq_false_iff.2 fun hh => hix (natBeq_iff.1 hh), hix]]
      split_ifs with hix
      · subst hix
        rw [slotSum_eq_zero fun b hb hm => hex ⟨b, hb, hm⟩]
      · exact h.slots_window i hi
  | between x y =>
    simp only [State.canMove, Bool.and_eq_true, blt_iff, ble_iff, Bool.not_eq_true',
      ← Bool.not_eq_true, natBeq_iff] at hm
    obtain ⟨⟨⟨⟨hd, hx⟩, hy⟩, hxy⟩, h26⟩ := hm
    by_cases hex : ∃ b ∈ L, φ x ∈ b.vert ∧ φ y ∈ b.vert
    · obtain ⟨b, hb, hbx, hby⟩ := hex
      obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem hbx
      obtain ⟨q, hq, hqy⟩ := List.getElem_of_mem hby
      have hqp : q ≠ p := by
        intro e
        subst e
        exact hxy (h.inj x hx y hy (hpx.symm.trans hqy))
      obtain ⟨S', hS', ψ, L', hF⟩ := h.exists_withBlock hA hd hb (pins := [(p, x), (q, y)])
        (by simp [hx, hy, hp, hq, hpx, hqy]) h26
      refine hc S' ?_ V A v ψ L' hA hF
      refine List.mem_cons_of_mem _ ?_
      simp only [bindList_eq, filterBelow_eq, List.mem_flatMap, List.mem_range, List.mem_filter]
      exact ⟨b.kind, mem_allKinds _, p, (h.valid b hb).1 ▸ hp, q,
        ⟨(h.valid b hb).1 ▸ hq,
          by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact fun hh => hqp (natBeq_iff.1 hh)⟩, hS'⟩
    · refine hc (S.separate x y) (List.mem_cons_self ..) V A v φ L hA ?_
      refine ⟨h.pos, h.zero, h.inj, h.valid, h.avoid, h.deadEnd, h.slots_le, h.slots_window,
        h.inner, h.outer, fun p q hp' hq' hpq => ?_⟩
      simp only [State.separate, Bool.or_eq_true, Bool.and_eq_true, natBeq_iff] at hpq
      rcases hpq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hpq
      · exact fun b hb hh => hex ⟨b, hb, hh⟩
      · exact fun b hb hh => hex ⟨b, hb, hh.2, hh.1⟩
      · exact h.apart p q hp' hq' hpq

end

end Cluster.Quiv
