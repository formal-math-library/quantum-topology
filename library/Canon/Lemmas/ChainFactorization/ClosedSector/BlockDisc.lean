/-
Discs beside intervals as block cells.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.BlockCell
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscCells

/-!
# A disc beside intervals is a block cell

After relabelling the intervals, a disc with one outgoing interval beside further intervals is the
disc of a block beside strips.

* `ChainFactorization.ClosedSector.chainClass_cellBeside`: the equation of chains.
-/

universe w u

namespace ChainFactorization.ClosedSector

open CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- Turning strips back does not change the chain. -/
theorem chainClass_unturn_strips (S : List (Strip α β)) : ∀ pre : CellList α β,
    CellList.IsNodal (pre ++ S.flatMap turnedStrip) →
      chainClass K d (pre ++ S.flatMap turnedStrip) =
          chainClass K d (pre ++ S.flatMap stripItems) ∧
        CellList.IsNodal (pre ++ S.flatMap stripItems) := by
  induction S with
  | nil => exact fun pre h => ⟨rfl, h⟩
  | cons z S ih =>
    obtain ⟨i, o, p, q⟩ := z
    intro pre h
    obtain ⟨e₁, h₁⟩ := chainClass_turn_strip (K := K) (d := d) pre
      ([.openOut o p, .openIn i q] ++ S.flatMap turnedStrip) q p (some (β.tgt o))
      (some (β.src o))
      (by simpa [turnedStrip] using h)
    obtain ⟨e₂, h₂⟩ := ih (pre ++ stripItems (i, o, p, q)) (by simpa [stripItems] using h₁)
    simp only [List.flatMap_cons, List.append_assoc, stripItems, turnedStrip, List.cons_append,
      List.nil_append] at e₁ e₂ h₂ ⊢
    exact ⟨e₁.trans e₂, h₂⟩

/-- A disc at odd slots beside strips at the multiples of four. -/
def oddBlock {s n : ℕ} (o₀ : Fin β.numOpen) (eR : Fin s → Fin α.numOpen)
    (b : Fin n → Fin α.numOpen × Fin β.numOpen) : CellList α β :=
  ((List.finRange n).map fun i =>
      ((b i).1, (b i).2, 8 * i.val + 4, 8 * i.val)).flatMap turnedStrip ++
    ([.disc ((List.finRange s).map (fun k => (2 * k.val + 1, some (α.tgt (eR k)))) ++
        [(2 * s + 1, some (β.src o₀))]), .openOut o₀ (2 * s + 1)] ++
      (List.finRange s).map fun k => .openIn (eR k) (2 * k.val + 1))

/-- The slots of a block cell for those of `oddBlock`. -/
private def blockRename {s n : ℕ} (eR : Fin s → ℕ) (b : Fin n → ℕ) (a : ℕ) : ℕ :=
  if a % 2 = 1 then if h : a / 2 < s then 2 * eR ⟨a / 2, h⟩ + 4 else 2
  else if h : a / 8 < n then 2 * b ⟨a / 8, h⟩ + if a % 8 = 0 then 4 else 5 else 0

private theorem blockRename_odd {s n : ℕ} (eR : Fin s → ℕ) (b : Fin n → ℕ) :
    (∀ k : Fin s, blockRename eR b (2 * k.val + 1) = 2 * eR k + 4) ∧
      blockRename eR b (2 * s + 1) = 2 ∧
      (∀ i : Fin n, blockRename eR b (8 * i.val) = 2 * b i + 4) ∧
      ∀ i : Fin n, blockRename eR b (8 * i.val + 4) = 2 * b i + 5 := by
  refine ⟨fun k => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · simp [blockRename, show (2 * k.val + 1) / 2 = k.val by omega]
  · simp [blockRename, show (2 * s + 1) / 2 = s by omega]
  · simp [blockRename, show 8 * i.val % 2 = 0 by omega]
  · simp [blockRename, show (8 * i.val + 4) % 2 = 0 by omega,
      show (8 * i.val + 4) / 8 = i.val by omega]

/-- Renaming the slots of a disc beside strips gives a block cell. -/
theorem chainClass_oddBlock {s n : ℕ} (o₀ : Fin β.numOpen) (eR : Fin s → Fin α.numOpen)
    (b : Fin n → Fin α.numOpen × Fin β.numOpen) (hR : Function.Injective eR)
    (hL : Function.Injective fun i => (b i).1) (hRL : ∀ k i, eR k ≠ (b i).1)
    (rest : List (Fin α.numOpen × Fin β.numOpen)) (hrest : rest.Perm ((List.finRange n).map b))
    (hl : (oddBlock o₀ eR b).IsNodal) :
    chainClass K d (oddBlock o₀ eR b) =
        chainClass K d (blockCell o₀ ((List.finRange s).map eR) rest) ∧
      (blockCell o₀ ((List.finRange s).map eR) rest).IsNodal := by
  set T : Fin n → Strip α β := fun i => ((b i).1, (b i).2, 8 * i.val + 4, 8 * i.val) with hT
  set X : CellList α β :=
    [.disc ((List.finRange s).map (fun k => (2 * k.val + 1, some (α.tgt (eR k)))) ++
      [(2 * s + 1, some (β.src o₀))]), .openOut o₀ (2 * s + 1)] ++
        (List.finRange s).map fun k => .openIn (eR k) (2 * k.val + 1) with hX
  have hdeg : CellList.degree (((List.finRange n).map T).flatMap turnedStrip) d = 0 := by
    simp [CellList.degree, turnedStrip, List.flatMap_def, List.sum_flatten, CellItem.degree,
      CellItem.cellDim, CellItem.detCount, Function.comp_def]
  have e₁ := chainClass_move_block (K := K) (d := d) []
    (((List.finRange n).map T).flatMap turnedStrip) X [] hdeg
  simp only [List.nil_append, List.append_nil] at e₁
  have h₂ : CellList.IsNodal (X ++ ((List.finRange n).map T).flatMap turnedStrip) :=
    hl.of_perm List.perm_append_comm
  obtain ⟨rR, r₀, rq, rp⟩ := blockRename_odd (fun k => (eR k).val) fun i => (b i).1.val
  set r := blockRename (fun k => (eR k).val) fun i => (b i).1.val
  have hmem : ∀ a ∈ CellList.slots (X ++ ((List.finRange n).map T).flatMap turnedStrip),
      (∃ k : Fin s, a = 2 * k.val + 1) ∨ a = 2 * s + 1 ∨
        ∃ i : Fin n, a = 8 * i.val ∨ a = 8 * i.val + 4 := fun a ha => by
    simp [CellList.slots, hX, hT, turnedStrip, List.flatMap_map, List.map_flatMap,
      CellItem.word] at ha
    rcases ha with ⟨k, rfl⟩ | rfl | ⟨y, ⟨i, rfl | rfl | rfl⟩, z, hz⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · simp at hz
      exact Or.inr (Or.inr ⟨i, hz.imp (·.1) (·.1)⟩)
    · simp at hz
    · simp at hz
  have hne : ∀ k i, (eR k).val ≠ (b i).1.val := fun k i h => hRL k i (Fin.ext h)
  have hR' : ∀ k k', (eR k).val = (eR k').val → k.val = k'.val := fun k k' h =>
    congrArg Fin.val (hR (Fin.ext h))
  have hL' : ∀ i i', (b i).1.val = (b i').1.val → i.val = i'.val := fun i i' h =>
    congrArg Fin.val (hL (Fin.ext h))
  obtain ⟨τ, hτ⟩ := exists_perm_of_injOn
    (CellList.slots (X ++ ((List.finRange n).map T).flatMap turnedStrip)) (f := r)
    fun a ha a' ha' he => by
      rcases hmem a ha with ⟨k, rfl⟩ | rfl | ⟨i, rfl | rfl⟩ <;>
        rcases hmem a' ha' with ⟨k', rfl⟩ | rfl | ⟨i', rfl | rfl⟩ <;>
        simp only [rR, r₀, rq, rp] at he <;>
        first
        | rfl
        | omega
        | (have := hR' k k' (by omega); omega)
        | (have := hL' i i' (by omega); omega)
        | exact absurd (by omega) (hne k i')
        | exact absurd (by omega) (hne k' i)
  set T' : Fin α.numOpen × Fin β.numOpen → Strip α β := fun z =>
    (z.1, z.2, 2 * z.1.val + 5, 2 * z.1.val + 4) with hT'
  set X' : CellList α β := [.disc (((List.finRange s).map eR).map (blockSlot α) ++
      [(2, some (β.src o₀))]), .openOut o₀ 2] ++
    ((List.finRange s).map eR).map fun k => .openIn k (2 * k.val + 4) with hX'
  have hren : (X ++ ((List.finRange n).map T).flatMap turnedStrip).map (CellItem.mapSlots τ) =
      X' ++ (((List.finRange n).map b).map T').flatMap turnedStrip := by
    refine (List.map_congr_left (g := CellItem.mapSlots r) fun x hx =>
      CellItem.mapSlots_congr x
        (fun a ha => hτ a (CellList.mem_slots.2 ⟨x, hx, ha⟩))
        fun a ha => hτ a (h₂.end_mem_slots hx ha)).trans ?_
    simp [hX, hX', hT, hT', turnedStrip, blockSlot, CellItem.mapSlots, List.flatMap_map,
      List.map_flatMap, Function.comp_def, rR, r₀, rq, rp]
  have e₂ := chainClass_map_mapSlots (K := K) (d := d) τ
    (X ++ ((List.finRange n).map T).flatMap turnedStrip)
  rw [hren] at e₂
  obtain ⟨e₄, h₄⟩ := chainClass_unturn_strips (K := K) (d := d) _ X' (hren ▸ h₂.map_slots τ)
  have e₅ := chainClass_perm_blocks (K := K) (d := d) X'
    (hrest.map (stripItems ∘ T')) fun B hB => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hB
      simp [hT', stripItems, CellList.degree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount]
  rw [← List.map_map, ← List.map_map, ← List.flatMap_def, ← List.flatMap_def] at e₅
  refine ⟨?_, ?_⟩
  · exact (e₁.trans (e₂.symm.trans (e₄.trans e₅.symm))).trans rfl
  · exact h₄.of_perm ((List.Perm.append_left _ ((hrest.map T').flatMap_right _)).symm)

variable {P : List (L × L)} {g : Disc L}
  (e : BoundaryIso (openBoundary (P ++ g.source)) α)
  (f : BoundaryIso (openBoundary (P ++ g.target)) β)

/-- An incoming interval of the disc. -/
abbrev discIn (k : Fin g.source.length) : Fin α.numOpen :=
  e.intervals ((appendIso P g.source).intervals (Fin.natAdd _ k))

/-- The outgoing interval of a disc with only one. -/
abbrev discOut (h₁ : g.target.length = 1) : Fin β.numOpen :=
  f.intervals ((appendIso P g.target).intervals
    (Fin.natAdd _ (⟨0, h₁ ▸ Nat.one_pos⟩ : Fin g.target.length)))

/-- An interval beside the disc, at the two ends. -/
abbrev besideIn (i : Fin P.length) : Fin α.numOpen × Fin β.numOpen :=
  (e.intervals ((appendIso P g.source).intervals (Fin.castAdd _ i)),
    f.intervals ((appendIso P g.target).intervals (Fin.castAdd _ i)))

/-- A relabelled disc beside intervals, item by item. -/
theorem reindex_cellBeside (h₁ : g.target.length = 1) :
    (g.cellBeside P).reindex e f = oddBlock (discOut f h₁) (discIn e) (besideIn e f) := by
  have hout : β.src (discOut f h₁) = (g.target[0]'(h₁ ▸ Nat.one_pos)).1 :=
    ((f.src_eq _).trans ((appendIso P g.target).src_eq _)).trans (Fin.append_right _ _ _)
  have hin : ∀ k, α.tgt (discIn e k) = (g.source.get k).2 := fun k =>
    ((e.tgt_eq _).trans ((appendIso P g.source).tgt_eq _)).trans (Fin.append_right _ _ k)
  have hlen : g.branes.length = g.source.length + 1 := by rw [g.length_branes, h₁]
  rw [oddBlock, Disc.cellBeside, disjointUnion_eq, reindex, reindex, List.map_append,
    List.map_append]
  congr 1
  · simp only [relabelling, List.map_append, List.map_flatMap, List.flatMap_map]
    rw [show List.finRange (openBoundary P).numClosed = [] from rfl]
    simp only [List.append_nil, List.flatMap_nil]
    refine List.flatMap_congr fun i _ => ?_
    simp [turnedStrip, leftItem, CellItem.transport, Nat.mul_add, ← Nat.mul_assoc]
    exact ⟨(((f.tgt_eq _).trans ((appendIso P g.target).tgt_eq _)).trans
        (Fin.append_left _ _ i)).symm,
      (((f.src_eq _).trans ((appendIso P g.target).src_eq _)).trans
        (Fin.append_left _ _ i)).symm⟩
  · have hbr : (g.branes.zipIdx.map fun p => ((p.2 : ℕ), some p.1)).map
        (Prod.map (2 * · + 1) id) =
        (List.finRange g.source.length).map (fun k : Fin g.source.length =>
            (2 * k.val + 1, some (α.tgt (discIn e k)))) ++
          [(2 * g.source.length + 1, some (β.src (discOut f h₁)))] := by
      refine List.ext_getElem (by simp [hlen]) fun i h h' => ?_
      simp at h
      by_cases hi : i < g.source.length
      · rw [List.getElem_append_left (by simpa using hi)]
        simp [hin, g.source_getElem i hi]
      · obtain rfl : i = g.source.length := by omega
        rw [List.getElem_append_right (by simp)]
        simp [hout, g.target_getElem 0 (h₁ ▸ Nat.one_pos)]
    have hone : List.finRange (openBoundary g.target).numOpen =
        [⟨0, by simp [openBoundary, h₁]⟩] :=
      List.ext_getElem (by simp [openBoundary, h₁]) fun i hi _ => by
        simp [openBoundary, h₁] at hi ⊢
        omega
    simp only [Disc.cell, hone, ← hbr]
    simp [rightItem, CellItem.transport, Function.comp_def]
    exact ⟨congrArg _ (Fin.ext rfl), rfl⟩

/-- **A disc beside intervals is the disc of a block beside strips.** -/
theorem chainClass_cellBeside (h₁ : g.target.length = 1)
    (rest : List (Fin α.numOpen × Fin β.numOpen))
    (hrest : rest.Perm ((List.finRange P.length).map (besideIn e f))) :
    chainClass K d ((g.cellBeside P).reindex e f) = chainClass K d (blockCell (discOut f h₁)
        ((List.finRange g.source.length).map (discIn e)) rest) ∧
      (blockCell (discOut f h₁)
        ((List.finRange g.source.length).map (discIn e)) rest).IsNodal := by
  rw [reindex_cellBeside e f h₁]
  refine chainClass_oddBlock _ _ _ (fun k k' h => ?_) (fun i i' h => ?_) (fun k i h => ?_) rest
    hrest (reindex_cellBeside e f h₁ ▸ (g.isNodal_cellBeside P).reindex e f)
  · exact Fin.natAdd_injective _ _ ((appendIso P g.source).intervals.injective
      (e.intervals.injective h))
  · exact Fin.castAdd_injective _ _ ((appendIso P g.source).intervals.injective
      (e.intervals.injective h))
  · have := congrArg Fin.val ((appendIso P g.source).intervals.injective
      (e.intervals.injective h))
    have hi : i.val < (openBoundary P).numOpen := i.isLt
    change (openBoundary P).numOpen + k.val = i.val at this
    omega

end ChainFactorization.ClosedSector
