/-
A degeneration of a disc is a join of two smaller discs.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.ChainRules
import Canon.Lemmas.ChainFactorization.CellularUnion.Coherence
import Canon.Lemmas.ChainFactorization.ClosedSector.WordValues
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutGraft
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.JoinCell
import Canon.Lemmas.ChainFactorization.CalabiYau.ArcsLength

/-!
# Degenerations of a disc as joins

When a block of `s` incoming intervals at position `r` leaves the disc of an operation, the cell
is, up to sign, that of the operation on the block feeding the outer operation.

* `relationHom`: that composite on intervals.
* `relationHom_hom`: it is the degeneration with the sign `(-1)^(r + s t)`.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory CellList

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The operation on a block feeding the outer operation, between the sequences of the path. -/
def relationHom (M : List L) (hM : M ≠ []) (r s : ℕ) (h : r + s < M.length) (hs : 2 ≤ s)
    (hs' : s + 2 ≤ M.length) :
    (openObject (arcs M) : Open K d L) ⟶ openObject [span M hM] :=
  permHom (IntervalPerm.ofEq (arcs_eq_block M r s h)) ≫
    joinHom (.mult (block M r s) (length_block M r s h hs))
      (.mult (outer M r s) (length_outer M r s h hs')) (arcs (M.take (r + 1)))
      (arcs (M.drop (r + s))) (arcs_outer M r s h) ≫
      permHom (IntervalPerm.ofEq (span_outer M r s h
        (List.ne_nil_of_length_pos (by have := length_outer M r s h hs'; omega)) hM))

/-- The slots of a disc with the brane after each, moved up by two. -/
def shiftedWord (M : List L) : List (ℕ × Option L) :=
  (M.rotate 1).zipIdx.map fun p => (p.2 + 2, some p.1)

/-- The shifted word has a slot for each brane. -/
theorem length_shiftedWord (M : List L) : (shiftedWord M).length = M.length := by
  simp [shiftedWord]

/-- The successor modulo `n` of a number below `n`. -/
theorem succ_mod_eq {i n : ℕ} (h : i < n) : (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [show i + 1 = n by omega, Nat.mod_self]

/-- The slots and branes of the shifted word. -/
theorem getElem_shiftedWord (M : List L) (i : ℕ) (h : i < (shiftedWord M).length) :
    (shiftedWord M)[i] = (i + 2, some (M[if i + 1 < M.length then i + 1 else 0]'(by
      rw [length_shiftedWord] at h; split_ifs <;> omega))) := by
  rw [length_shiftedWord] at h
  simp [shiftedWord, List.getElem_rotate, succ_mod_eq h]

/-- The branes of the disc on a block. -/
theorem getElem_rotate_block (M : List L) (r s : ℕ) (h : r + s < M.length) (i : ℕ)
    (hi : i < ((block M r s).rotate 1).length) :
    ((block M r s).rotate 1)[i] = M[if i < s then r + i + 1 else r]'(by split_ifs <;> omega) := by
  have hl : (block M r s).length = s + 1 := by
    rw [block, List.length_take, List.length_drop]; omega
  rw [List.length_rotate, hl] at hi
  simp only [List.getElem_rotate, hl, succ_mod_eq hi]
  simp [block, add_assoc]
  grind

/-- The branes of the outer disc. -/
theorem getElem_rotate_outer (M : List L) (r s : ℕ) (h : r + s < M.length) (i : ℕ)
    (hi : i < ((outer M r s).rotate 1).length) :
    ((outer M r s).rotate 1)[i] = M[if i < r then i + 1 else if i < M.length - s then i + s
      else 0]'(by split_ifs <;> omega) := by
  have hl : (outer M r s).length = M.length - s + 1 := by
    rw [outer, List.length_append, List.length_take, List.length_drop]; omega
  rw [List.length_rotate, hl] at hi
  simp only [List.getElem_rotate, hl, succ_mod_eq hi]
  simp [outer, List.getElem_append]
  grind

/-- The position at which the block that leaves begins, the block containing the last slot
standing for its complement. -/
def cutAt (r s : ℕ) : ℕ := if r = 0 then s else r

/-- The length of the block that leaves. -/
def cutLength (n r s : ℕ) : ℕ := if r = 0 then n - s else s

/-- The slots of the join of the slots of a degeneration. -/
def splitSlot (r s : ℕ) : ℕ → ℕ
  | 0 => if r = 0 then 4 * s + 2 else 2 * r + 1
  | 1 => if r = 0 then 1 else 4 * s + 2
  | i + 2 => if i < r then 2 * i + 1 else if i < r + s then 4 * (i - r) + 2 else 2 * (i - s + 1) + 1

/-- The renumbering of slots is injective. -/
theorem splitSlot_injective (r s : ℕ) : Function.Injective (splitSlot r s) := by
  intro a b h
  match a, b with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 0, 1 => simp only [splitSlot] at h; grind
  | 1, 0 => simp only [splitSlot] at h; grind
  | 0, i + 2 => simp only [splitSlot] at h; grind
  | i + 2, 0 => simp only [splitSlot] at h; grind
  | 1, i + 2 => simp only [splitSlot] at h; grind
  | i + 2, 1 => simp only [splitSlot] at h; grind
  | i + 2, j + 2 => simp only [splitSlot] at h; grind

/-- The items into which a cut breaks the disc of a path, with the other items of its cell. -/
def splitCell (M : List L) (hM : M ≠ []) (i j : ℕ) :
    CellList (openBoundary (arcs M)) (openBoundary [span M hM]) :=
  [CellItem.disc (CellItem.splitWord ((shiftedWord M).take i) (((shiftedWord M).drop i).take j)
      ((shiftedWord M).drop (i + j))).1,
    CellItem.disc (CellItem.splitWord ((shiftedWord M).take i) (((shiftedWord M).drop i).take j)
      ((shiftedWord M).drop (i + j))).2, CellItem.edge 0 1,
    CellItem.openOut ⟨0, Nat.one_pos⟩ ((arcs M).length + 2)] ++
      (List.finRange (openBoundary (arcs M)).numOpen).map fun k => CellItem.openIn k (k.val + 2)

/-- Renaming all slots by an injective map keeps the chain of any list. -/
theorem chainClass_map_mapSlots_injective {α β : OpenClosedBoundary L} (l : CellList α β)
    {g : ℕ → ℕ} (hg : Function.Injective g) :
    chainClass K d (l.map (CellItem.mapSlots g)) = chainClass K d l := by
  obtain ⟨τ, hτ⟩ := exists_perm_eqOn
    ((l.flatMap fun x => x.word.map Prod.fst ++ x.ends).finite_toSet) hg.injOn
  refine Eq.trans (congrArg _ (List.map_congr_left fun x hx => ?_)) (chainClass_map_mapSlots τ l)
  exact CellItem.mapSlots_congr x
    (fun a ha => (hτ a (List.mem_flatMap.2 ⟨x, hx, List.mem_append_left _ ha⟩)).symm)
    fun a ha => (hτ a (List.mem_flatMap.2 ⟨x, hx, List.mem_append_right _ ha⟩)).symm

/-- The last brane of a stretch of the shifted word. -/
theorem lastBrane_take_drop (M : List L) (i j : ℕ) (hj : j ≠ 0) (hij : i + j ≤ M.length) :
    lastBrane (((shiftedWord M).drop i).take j) =
      some (M[if i + j < M.length then i + j else 0]'(by split_ifs <;> omega)) := by
  rw [lastBrane, List.getLast?_eq_getElem?, List.length_take, List.length_drop, length_shiftedWord,
    List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    List.getElem?_eq_getElem (by rw [length_shiftedWord]; omega), getElem_shiftedWord]
  simp only [Option.bind_some, show i + (min j (M.length - i) - 1) + 1 = i + j by omega]

/-- The last brane of a prefix of the shifted word. -/
theorem lastBrane_take (M : List L) (i : ℕ) (hi : i ≠ 0) (hij : i ≤ M.length) :
    lastBrane ((shiftedWord M).take i) = some (M[if i < M.length then i else 0]'(by
      split_ifs <;> omega)) := by
  simpa using lastBrane_take_drop M 0 i hi (by omega)

/-- The disc that keeps the first slot, renamed, when the block holds no last slot. -/
theorem splitWord_outer (M : List L) (r s : ℕ) (h : r + s < M.length) (hs : 2 ≤ s) 
    (hs' : s + 2 ≤ M.length) (hr : r ≠ 0) :
    ((shiftedWord M).take r ++ (0, lastBrane (((shiftedWord M).drop r).take s)) ::
        (shiftedWord M).drop (r + s)).map (Prod.map (splitSlot r s) id) =
      ((outer M r s).rotate 1).zipIdx.map fun p => (2 * p.2 + 1, some p.1) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp [length_shiftedWord, outer]
    omega
  · simp [lastBrane_take_drop M r s (by omega) (by omega), List.getElem_append,
      List.getElem_cons, getElem_shiftedWord, getElem_rotate_outer M r s h, length_shiftedWord,
      splitSlot]
    grind

/-- The new disc, renamed, when the block holds no last slot. -/
theorem splitWord_block (M : List L) (r s : ℕ) (h : r + s < M.length) (hs : 2 ≤ s) 
    (hr : r ≠ 0) :
    (((shiftedWord M).drop r).take s ++ [(1, lastBrane ((shiftedWord M).take r))]).map
        (Prod.map (splitSlot r s) id) =
      ((block M r s).rotate 1).zipIdx.map fun p => (4 * p.2 + 2, some p.1) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp [length_shiftedWord, block]
    omega
  · simp [lastBrane_take M r hr (by omega), List.getElem_append, getElem_shiftedWord,
      getElem_rotate_block M r s h, length_shiftedWord, splitSlot]
    grind

/-- The disc that keeps the first slot, renamed, when the block holds the last slot. -/
theorem splitWord_block_zero (M : List L) (s : ℕ) (hs' : s + 2 ≤ M.length) :
    ((shiftedWord M).take s ++ (0, lastBrane (((shiftedWord M).drop s).take (M.length - s))) ::
        (shiftedWord M).drop (s + (M.length - s))).map (Prod.map (splitSlot 0 s) id) =
      ((block M 0 s).rotate 1).zipIdx.map fun p => (4 * p.2 + 2, some p.1) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp [length_shiftedWord, block]
    omega
  · have hi : i < min (s + 1) M.length := by simpa [block] using h₂
    simp [lastBrane_take_drop M s (M.length - s) (by omega) (by omega), List.getElem_append,
      List.getElem_cons, getElem_shiftedWord, getElem_rotate_block M 0 s (by omega),
      length_shiftedWord, splitSlot]
    grind

/-- The new disc, renamed, when the block holds the last slot. -/
theorem splitWord_outer_zero (M : List L) (s : ℕ) (hs : 2 ≤ s) (hs' : s + 2 ≤ M.length) :
    (((shiftedWord M).drop s).take (M.length - s) ++ [(1, lastBrane ((shiftedWord M).take s))]).map
        (Prod.map (splitSlot 0 s) id) =
      (((outer M 0 s).rotate 1).zipIdx.map fun p => (2 * p.2 + 1, some p.1)).rotate 1 := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp [length_shiftedWord, outer]
    omega
  · have hl : (outer M 0 s).length = M.length - s + 1 := by simp [outer]; omega
    have hi : i < M.length - s + 1 := by simpa [hl] using h₂
    simp only [List.getElem_rotate, List.length_map, List.length_zipIdx, List.length_rotate, hl,
      succ_mod_eq hi]
    simp [lastBrane_take M s (by omega) (by omega), List.getElem_append, getElem_shiftedWord,
      getElem_rotate_outer M 0 s (by omega), length_shiftedWord, splitSlot]
    grind

/-- **A degeneration of a disc is a join.** -/
theorem relationHom_hom (M : List L) (hM : 3 ≤ M.length) (r s : ℕ)
    (h : r + s < M.length) (hs : 2 ≤ s) (hs' : s + 2 ≤ M.length) :
    ((((cutAt r s : ℤ) + cutLength M.length r s *
        ((M.length - (cutAt r s + cutLength M.length r s) : ℕ) + 1) +
          d * cutLength M.length r s).negOnePow : ℤ) : K) •
      chainClass K d (splitCell M (List.ne_nil_of_length_pos (by omega)) (cutAt r s)
        (cutLength M.length r s)) =
      ((((r : ℤ) + s * ((M.length : ℤ) - 1 - r - s)).negOnePow : ℤ) : K) •
        ((relationHom M (List.ne_nil_of_length_pos (by omega)) r s h hs hs' :
          (openObject (arcs M) : Open K d L) ⟶ _).hom :
            SurfaceChains K d (openBoundary (arcs M))
              (openBoundary [span M (List.ne_nil_of_length_pos (by omega))])) := by
  have hne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
  set g := Disc.mult (block M r s) (length_block M r s h hs)
  set g' := Disc.mult (outer M r s) (length_outer M r s h hs')
  set P := arcs (M.take (r + 1))
  set R := arcs (M.drop (r + s))
  let e : BoundaryIso (openBoundary (arcs M)) (openBoundary ((P ++ g.source) ++ R)) :=
    (IntervalPerm.ofEq (arcs_eq_block M r s h)).boundaryIso
  let f : BoundaryIso (openBoundary g'.target) (openBoundary [span M hne]) :=
    (IntervalPerm.ofEq (span_outer M r s h
      (List.ne_nil_of_length_pos (by have := length_outer M r s h hs'; omega)) hne)).boundaryIso
  obtain ⟨hj, hjs⟩ := joinHom_hom (K := K) (d := d) g g' P R (arcs_outer M r s h)
  have hrel : (relationHom M hne r s h hs hs' : (openObject (arcs M) : Open K d L) ⟶ _).hom =
      chainClass K d ((joinCell g g' P R).reindex e.symm f) := by
    show glueChain K d (openBoundary (arcs M)) (openBoundary ((P ++ g.source) ++ R))
      (openBoundary [span M hne]) (surfaceRelabel K d e) (glueChain K d
      (openBoundary ((P ++ g.source) ++ R))
      (openBoundary g'.target) (openBoundary [span M hne]) (joinHom g g' P R (arcs_outer M r s h) :
        (openObject ((P ++ g.source) ++ R) : Open K d L) ⟶ _).hom (surfaceRelabel K d f)) = _
    rw [hj]
    simp only [surfaceRelabel]
    rw [glueChain_chainClass hjs
        (isNodal_relabelling_iso f), glueSum_relabelling_iso_right _ hjs,
      glueChain_chainClass (isNodal_relabelling_iso e) (hjs.reindex _ _),
      glueSum_relabelling_iso_left _ (hjs.reindex _ _), reindex_reindex, BoundaryIso.refl_trans,
      BoundaryIso.trans_refl]
  have hlb : (block M r s).length = s + 1 := by
    rw [block, List.length_take, List.length_drop]; omega
  have hlo : (outer M r s).length = M.length - s + 1 := by
    rw [outer, List.length_append, List.length_take, List.length_drop]; omega
  have hP : P.length = r := by simp [P, length_arcs]; omega
  have hgs : g.source.length = s := by simp [g, Disc.source, length_arcs, hlb]
  have hgs' : g'.source.length = M.length - s := by
    simp [g', Disc.source, length_arcs, hlo]
  set H : CellItem L (Fin (openBoundary [span M hne]).numClosed)
      (Fin (openBoundary (arcs M)).numClosed) (Fin (openBoundary (arcs M)).numOpen)
      (Fin (openBoundary [span M hne]).numOpen) :=
    .disc (g'.branes.zipIdx.map fun p => (2 * p.2 + 1, some p.1)) with hH
  set H' : CellItem L (Fin (openBoundary [span M hne]).numClosed)
      (Fin (openBoundary (arcs M)).numClosed) (Fin (openBoundary (arcs M)).numOpen)
      (Fin (openBoundary [span M hne]).numOpen) :=
    .disc ((g'.branes.zipIdx.map fun p => (2 * p.2 + 1, some p.1)).rotate 1) with hH'
  set G : CellItem L (Fin (openBoundary [span M hne]).numClosed)
      (Fin (openBoundary (arcs M)).numClosed) (Fin (openBoundary (arcs M)).numOpen)
      (Fin (openBoundary [span M hne]).numOpen) :=
    .disc (g.branes.zipIdx.map fun p => (4 * p.2 + 2, some p.1)) with hG
  set O : CellItem L (Fin (openBoundary [span M hne]).numClosed)
      (Fin (openBoundary (arcs M)).numClosed) (Fin (openBoundary (arcs M)).numOpen)
      (Fin (openBoundary [span M hne]).numOpen) :=
    .openOut ⟨0, Nat.one_pos⟩ (2 * (M.length - s) + 1) with hO
  set I : CellList (openBoundary (arcs M)) (openBoundary [span M hne]) :=
    (List.finRange (openBoundary (arcs M)).numOpen).map fun k =>
      .openIn k (splitSlot r s (k.val + 2)) with hI
  have hlist : (joinCell g g' P R).reindex e.symm f =
      H :: O :: G :: CellItem.edge (2 * r + 1) (4 * s + 2) :: I := by
    rw [joinCell, joinFront,
      show List.finRange (openBoundary g'.target).numOpen = [⟨0, Nat.one_pos⟩] from rfl,
      show List.finRange (openBoundary g.target).numOpen = [⟨0, Nat.one_pos⟩] from rfl]
    simp only [CellList.reindex, List.map_cons, List.map_nil, List.map_map,
      List.cons_append, List.nil_append]
    refine congrArg₂ List.cons (by simp [CellItem.transport, H])
      (congrArg₂ List.cons ?_ (congrArg₂ List.cons (by simp [CellItem.transport, G])
        (congrArg₂ List.cons (by simp [CellItem.transport, hP, hgs]) ?_)))
    · simp only [CellItem.transport, hgs', O, add_zero, id]
      rfl
    refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
    · simp only [I, List.length_map, List.length_finRange]
      exact congrArg List.length (arcs_eq_block M r s h).symm
    · simp only [I, List.getElem_map, List.getElem_finRange, Function.comp_apply,
        CellItem.transport, id, CellItem.openIn.injEq]
      refine ⟨Fin.ext rfl, ?_⟩
      simp only [Fin.val_cast, joinSlot, splitSlot, hP, hgs]
      rw [show g.target.length = 1 from rfl]
  have hsplit : (splitCell M hne (cutAt r s) (cutLength M.length r s)).map
      (CellItem.mapSlots (splitSlot r s)) =
      (if r = 0 then [G, H', CellItem.edge (4 * s + 2) 1]
        else [H, G, CellItem.edge (2 * r + 1) (4 * s + 2)]) ++ O :: I := by
    simp only [splitCell, List.map_append, List.map_cons, List.map_nil, List.map_map]
    rw [show ∀ (a b c o : CellItem L _ _ _ _) J, [a, b, c, o] ++ J = [a, b, c] ++ o :: J from
      fun _ _ _ _ _ => rfl]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ List.cons ?_ ?_)
    · split_ifs with hr
      · subst hr
        simp only [cutAt, cutLength, if_true, CellItem.mapSlots, CellItem.splitWord, H', G, g, g',
          Disc.branes, List.cons.injEq, CellItem.disc.injEq, and_true]
        exact ⟨splitWord_block_zero M s hs', splitWord_outer_zero M s hs hs',
          by simp [splitSlot]⟩
      · simp only [cutAt, cutLength, if_neg hr, CellItem.mapSlots, CellItem.splitWord, H, G, g, g',
          Disc.branes, List.cons.injEq, CellItem.disc.injEq, and_true]
        exact ⟨splitWord_outer M r s h hs hs' hr, splitWord_block M r s h hs hr,
          by simp [splitSlot, hr]⟩
    · simp only [CellItem.mapSlots, length_arcs, O, CellItem.openOut.injEq, true_and, splitSlot]
      grind
    · exact List.map_congr_left fun k _ => rfl
  have hdH : H.degree d = (M.length - s + 1 - 3 : ℕ) + d := by
    simp [hH, CellItem.degree, CellItem.cellDim, CellItem.detCount, g', Disc.branes, hlo]
  have hdG : G.degree d = (s + 1 - 3 : ℕ) + d := by
    simp [hG, CellItem.degree, CellItem.cellDim, CellItem.detCount, g, Disc.branes, hlb]
  -- the outgoing interval is moved to the end
  have hmove : chainClass K d (H :: O :: G :: CellItem.edge (2 * r + 1) (4 * s + 2) :: I) =
      (((-d * ((s + 1 - 3 : ℕ) : ℤ)).negOnePow : ℤ) : K) •
        chainClass K d ([H, G, CellItem.edge (2 * r + 1) (4 * s + 2)] ++ O :: I) := by
    refine (chainClass_move_item (K := K) (d := d) O [H]
      [G, CellItem.edge (2 * r + 1) (4 * s + 2)] I).trans ?_
    have hn : ∀ B : CellList (openBoundary (arcs M)) (openBoundary [span M hne]),
        B = [G, CellItem.edge (2 * r + 1) (4 * s + 2)] →
          O.degree d * B.degree d = -d * ((s + 1 - 3 : ℕ) : ℤ) := fun B hB => by
      subst hB
      simp only [CellList.degree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hdG]
      simp [hO, CellItem.degree, CellItem.cellDim, CellItem.detCount]
    rw [hn _ rfl]
    rfl
  rw [hrel, hlist, hmove]
  refine Eq.trans ?_ (chains_smul_smul (K := K) _ _ _).symm
  rw [← chainClass_map_mapSlots_injective (splitCell M hne _ _) (splitSlot_injective r s), hsplit]
  split_ifs with hr
  · subst hr
    have hrot : chainClass K d ([H, G, CellItem.edge (4 * s + 2) 1] ++ O :: I) =
        ((((M.length - s + 1 - 3 : ℕ) : ℤ).negOnePow : ℤ) : K) •
          chainClass K d ([H', G, CellItem.edge (4 * s + 2) 1] ++ O :: I) := by
      obtain ⟨q, t, hqt⟩ := List.exists_cons_of_ne_nil (l := g'.branes.zipIdx.map fun p =>
        ((2 * p.2 + 1, some p.1) : ℕ × Option L))
        (List.ne_nil_of_length_pos (by simp [g', Disc.branes, hlo]))
      have hlen : (q :: t).length = M.length - s + 1 := by
        rw [← hqt]; simp [g', Disc.branes, hlo]
      rw [hH, hH', hqt, List.rotate_cons_succ, List.rotate_zero]
      refine (chainClass_rotate (K := K) (d := d) [] _ q t).trans ?_
      rw [CellItem.rotationSign, hlen]
      rfl
    have hrev : chainClass K d ([H, G, CellItem.edge (2 * 0 + 1) (4 * s + 2)] ++ O :: I) =
        ((d.negOnePow : ℤ) : K) •
          chainClass K d ([H, G, CellItem.edge (4 * s + 2) 1] ++ O :: I) :=
      chainClass_reverse (K := K) (d := d) [H, G] (O :: I) 1 (4 * s + 2)
    have hex : chainClass K d ([H', G, CellItem.edge (4 * s + 2) 1] ++ O :: I) =
      ((((((M.length - s + 1 - 3 : ℕ) : ℤ) + d) * (((s + 1 - 3 : ℕ) : ℤ) + d)).negOnePow : ℤ) : K) •
          chainClass K d ([G, H', CellItem.edge (4 * s + 2) 1] ++ O :: I) := by
      refine (chainClass_exchange (K := K) (d := d) [] (CellItem.edge (4 * s + 2) 1 :: O :: I)
        H' G).trans ?_
      rw [hdG, show H'.degree d = (M.length - s + 1 - 3 : ℕ) + d by
        simp [hH', CellItem.degree, CellItem.cellDim, CellItem.detCount, g', Disc.branes, hlo]]
      rfl
    rw [hrev, chains_smul_smul, hrot, chains_smul_smul, hex, chains_smul_smul]
    refine congrArg (· • _) ?_
    obtain ⟨t, ht⟩ : ∃ t, M.length = s + t + 2 := ⟨M.length - s - 2, by omega⟩
    simp only [cutAt, cutLength, if_true, ← Int.cast_mul, ← Units.val_mul,
      ← Int.negOnePow_add]
    refine congrArg Int.cast (congrArg Units.val (Int.negOnePow_eq_iff _ _ |>.2 ?_))
    rw [ht, show s + t + 2 - s = t + 2 by omega, show s + t + 2 - (s + (t + 2)) = 0 by omega,
      show t + 2 + 1 - 3 = t by omega, show s + 1 - 3 = s - 2 by omega, Nat.cast_sub hs]
    push_cast
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self d
    exact ⟨1 + d - (s : ℤ) * t + t - m, by linear_combination -hm⟩
  · refine congrArg (· • _) ?_
    obtain ⟨t, ht⟩ : ∃ t, M.length = r + s + t + 1 := ⟨M.length - r - s - 1, by omega⟩
    simp only [cutAt, cutLength, if_neg hr, ← Int.cast_mul, ← Units.val_mul,
      ← Int.negOnePow_add]
    refine congrArg Int.cast (congrArg Units.val (Int.negOnePow_eq_iff _ _ |>.2 ?_))
    rw [ht, show r + s + t + 1 - (r + s) = t + 1 by omega, show s + 1 - 3 = s - 2 by omega,
      Nat.cast_sub hs]
    push_cast
    exact ⟨(s : ℤ) + d * s - d, by ring⟩

end ChainFactorization.TheoryCalabiYau
