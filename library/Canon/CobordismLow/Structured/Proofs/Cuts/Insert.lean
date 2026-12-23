import Canon.CobordismLow.Structured.Proofs.Cuts.Chain
import Canon.CobordismLow.Structured.Proofs.Cuts.Placed
import Mathlib.Data.Finset.Sort

/-!
# Cuts inserted among the intervals of one direction

The cuts of a placed chain which lie after the first interval and before the last are inserted
among the intervals.  The order of intervals and cuts is constant in the parameter, so the union
is a family of intervals, from which the first one is got back by deleting the cuts.  Pullbacks of
families and forgetting cuts give maps of the inserted families, functorially.

## Main definitions

* `CobordismLow.Cuts.Slot I S`, `slotKey`: intervals and inserted cuts, with their order.
* `CobordismLow.Cuts.insertedFamily`, `insertDelete`, `insertMap`.
-/

open Set Canon.Bordism

namespace CobordismLow.Cuts

variable {k k' k'' l l' l'' : ℕ} {I : IntervalFamily k l} {S : CutChain}

/-- All cuts of a chain are placed. -/
def IsPlacedChain (I : IntervalFamily k l) (S : CutChain) : Prop :=
  ∀ c ∈ S.cuts, IsPlaced I c

/-- The cuts to insert: after the first interval, before the last. -/
noncomputable def insideCuts (I : IntervalFamily k l) (S : CutChain) : Finset (ℚ × ℚ) :=
  open Classical in S.cuts.filter fun c => ¬First I c 0 ∧ First I c (Fin.last k)

/-- Membership in the cuts to insert. -/
theorem mem_insideCuts {c : ℚ × ℚ} :
    c ∈ insideCuts I S ↔ c ∈ S.cuts ∧ ¬First I c 0 ∧ First I c (Fin.last k) :=
  open Classical in Finset.mem_filter

variable (I S) in
/-- The intervals of a family and the cuts to insert. -/
abbrev Slot : Type := Fin (k + 1) ⊕ ↥(insideCuts I S)

/-- The left end point of a slot. -/
def slotLo : Slot I S → Canon.TopologicalSimplex l → ℝ
  | .inl j => I.lo j
  | .inr c => fun _ => (c.1.1 : ℝ)

/-- The right end point of a slot. -/
def slotHi : Slot I S → Canon.TopologicalSimplex l → ℝ
  | .inl j => I.hi j
  | .inr c => fun _ => (c.1.2 : ℝ)

/-- The place of a slot: the intervals keep their order, a cut stands before the first interval
before which it comes, and cuts in one place keep the lexicographic order. -/
noncomputable def slotKey : Slot I S → ℕ ×ₗ (ℚ ×ₗ ℚ)
  | .inl j => toLex (2 * (j : ℕ) + 1, toLex (0, 0))
  | .inr c => toLex (2 * position I c.1, toLex c.1)

/-- Intervals compare as their indices do. -/
theorem slotKey_inl_le {j j' : Fin (k + 1)} :
    slotKey (Sum.inl j : Slot I S) ≤ slotKey (Sum.inl j' : Slot I S) ↔ j ≤ j' := by
  rw [slotKey, slotKey, Prod.Lex.toLex_le_toLex, Fin.le_def]
  constructor
  · rintro (h | ⟨h, -⟩) <;> omega
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, le_rfl⟩

/-- A cut stands before an interval exactly when it comes first. -/
theorem slotKey_inr_le_inl {c : ↥(insideCuts I S)} {j : Fin (k + 1)} :
    slotKey (Sum.inr c : Slot I S) ≤ slotKey (Sum.inl j : Slot I S) ↔ First I c.1 j := by
  rw [slotKey, slotKey, Prod.Lex.toLex_le_toLex, ← position_le_iff]
  constructor
  · rintro (h | ⟨h, -⟩) <;> omega
  · intro h
    exact Or.inl (by omega)

/-- An interval stands before a cut exactly when the cut does not come first. -/
theorem slotKey_inl_le_inr {c : ↥(insideCuts I S)} {j : Fin (k + 1)} :
    slotKey (Sum.inl j : Slot I S) ≤ slotKey (Sum.inr c) ↔ ¬First I c.1 j := by
  rw [slotKey, slotKey, Prod.Lex.toLex_le_toLex, ← position_le_iff]
  constructor
  · rintro (h | ⟨h, -⟩) <;> omega
  · intro h
    exact Or.inl (by omega)

/-- Two cuts stand as they are in the chain. -/
theorem slotKey_inr_le_inr {c d : ↥(insideCuts I S)} :
    slotKey (Sum.inr c : Slot I S) ≤ slotKey (Sum.inr d) ↔ c.1 ≤ d.1 := by
  rw [slotKey, slotKey, Prod.Lex.toLex_le_toLex]
  have hpos : ∀ {x y : ℚ × ℚ}, x ≤ y → position I x ≤ position I y := position_mono
  constructor
  · intro h
    rcases eq_or_ne c.1 d.1 with e | e
    · exact e.le
    refine (S.chain (mem_insideCuts.1 c.2).1 (mem_insideCuts.1 d.2).1 e).resolve_right fun hdc => ?_
    rcases h with h | ⟨-, h⟩
    · have := hpos hdc
      omega
    · exact e (toLex_inj.1 (le_antisymm h (Prod.Lex.toLex_mono hdc)))
  · intro h
    rcases (hpos h).lt_or_eq with h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by rw [h'], Prod.Lex.toLex_mono h⟩

/-- The slots have different places. -/
theorem injective_slotKey : Function.Injective (slotKey : Slot I S → _) := by
  intro e e' h
  rcases e with j | c <;> rcases e' with j' | c'
  · exact congrArg Sum.inl (le_antisymm (slotKey_inl_le.1 h.le) (slotKey_inl_le.1 h.ge))
  · exact absurd (slotKey_inr_le_inl.1 h.ge) (slotKey_inl_le_inr.1 h.le)
  · exact absurd (slotKey_inr_le_inl.1 h.le) (slotKey_inl_le_inr.1 h.ge)
  · exact congrArg Sum.inr (Subtype.ext
      (le_antisymm (slotKey_inr_le_inr.1 h.le) (slotKey_inr_le_inr.1 h.ge)))

/-- The first interval is the first slot. -/
theorem slotKey_inl_zero_le (e : Slot I S) : slotKey (Sum.inl 0 : Slot I S) ≤ slotKey e := by
  rcases e with j | c
  · exact slotKey_inl_le.2 (Fin.zero_le _)
  · exact slotKey_inl_le_inr.2 (mem_insideCuts.1 c.2).2.1

/-- The last interval is the last slot. -/
theorem slotKey_le_inl_last (e : Slot I S) :
    slotKey e ≤ slotKey (Sum.inl (Fin.last k) : Slot I S) := by
  rcases e with j | c
  · exact slotKey_inl_le.2 (Fin.le_last _)
  · exact slotKey_inr_le_inl.2 (mem_insideCuts.1 c.2).2.2

/-- Each slot has an interior. -/
theorem slotLo_lt_slotHi (e : Slot I S) (s : Canon.TopologicalSimplex l) :
    slotLo e s < slotHi e s := by
  rcases e with j | c
  · exact I.lo_lt_hi j s
  · exact Rat.cast_lt.2 (S.lt _ (mem_insideCuts.1 c.2).1)

/-- Along the places both ends increase, at every parameter. -/
theorem IsPlacedChain.slot_le (h : IsPlacedChain I S) {e e' : Slot I S}
    (he : slotKey e ≤ slotKey e') (s : Canon.TopologicalSimplex l) :
    slotLo e s ≤ slotLo e' s ∧ slotHi e s ≤ slotHi e' s := by
  rcases e with j | c <;> rcases e' with j' | c'
  · exact ⟨I.monotone_lo s (slotKey_inl_le.1 he), I.monotone_hi s (slotKey_inl_le.1 he)⟩
  · have hc := (mem_insideCuts.1 c'.2).1
    exact (h _ hc).le_of_not_first (slotKey_inl_le_inr.1 he) s
  · exact slotKey_inr_le_inl.1 he s
  · exact ⟨Rat.cast_le.2 (slotKey_inr_le_inr.1 he).1, Rat.cast_le.2 (slotKey_inr_le_inr.1 he).2⟩

/-- The number of intervals after insertion, minus one. -/
noncomputable abbrev insertCount (I : IntervalFamily k l) (S : CutChain) : ℕ :=
  k + (insideCuts I S).card

variable (I S) in
/-- The places of all slots. -/
noncomputable def placeSet : Finset (ℕ ×ₗ (ℚ ×ₗ ℚ)) :=
  Finset.univ.map ⟨(slotKey : Slot I S → _), injective_slotKey⟩

/-- There are as many places as intervals and inserted cuts. -/
theorem card_placeSet : (placeSet I S).card = insertCount I S + 1 := by
  simp [placeSet, insertCount, Nat.add_right_comm]

variable (I S) in
/-- Slots are their places. -/
noncomputable def placeEquiv : Slot I S ≃ ↥(placeSet I S) :=
  Equiv.ofBijective (fun e => ⟨slotKey e, Finset.mem_map_of_mem _ (Finset.mem_univ e)⟩)
    ⟨fun _ _ he => injective_slotKey (congrArg Subtype.val he), fun p => by
      obtain ⟨e, -, he⟩ := Finset.mem_map.1 p.2
      exact ⟨e, Subtype.ext he⟩⟩

variable (I S) in
/-- The slots numbered in the order of their places. -/
noncomputable def insertEnum : Fin (insertCount I S + 1) ≃ Slot I S :=
  ((placeSet I S).orderIsoOfFin card_placeSet).toEquiv.trans (placeEquiv I S).symm

/-- The numbering is the order of places. -/
theorem slotKey_insertEnum_le {i i' : Fin (insertCount I S + 1)} :
    slotKey (insertEnum I S i) ≤ slotKey (insertEnum I S i') ↔ i ≤ i' := by
  have key : ∀ i, slotKey (insertEnum I S i) =
      ((placeSet I S).orderIsoOfFin card_placeSet i : ℕ ×ₗ (ℚ ×ₗ ℚ)) := fun i =>
    congrArg Subtype.val ((placeEquiv I S).apply_symm_apply _)
  rw [key, key, Subtype.coe_le_coe, OrderIso.le_iff_le]

/-- The places of slots compare as their numbers do. -/
theorem insertEnum_symm_le {e e' : Slot I S} :
    (insertEnum I S).symm e ≤ (insertEnum I S).symm e' ↔ slotKey e ≤ slotKey e' := by
  rw [← slotKey_insertEnum_le, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The family with the cuts inserted as intervals. -/
noncomputable def insertedFamily (h : IsPlacedChain I S) :
    IntervalFamily (insertCount I S) l where
  lo i := slotLo (insertEnum I S i)
  hi i := slotHi (insertEnum I S i)
  continuous_lo i := by
    rcases insertEnum I S i with j | c
    · exact I.continuous_lo j
    · exact continuous_const
  continuous_hi i := by
    rcases insertEnum I S i with j | c
    · exact I.continuous_hi j
    · exact continuous_const
  lo_lt_hi _ s := slotLo_lt_slotHi _ s
  monotone_lo s _ _ hi := (h.slot_le (slotKey_insertEnum_le.2 hi) s).1
  monotone_hi s _ _ hi := (h.slot_le (slotKey_insertEnum_le.2 hi) s).2

variable (I S) in
/-- Deleting the inserted cuts: each interval goes to its place. -/
noncomputable def insertDelete : Fin (k + 1) →o Fin (insertCount I S + 1) where
  toFun j := (insertEnum I S).symm (.inl j)
  monotone' _ _ hj := insertEnum_symm_le.2 (slotKey_inl_le.2 hj)

/-- The first interval is the first after insertion. -/
theorem insertDelete_zero : insertDelete I S 0 = 0 := by
  refine le_antisymm ?_ (Fin.zero_le _)
  rw [← (insertEnum I S).symm_apply_apply 0]
  exact insertEnum_symm_le.2 (slotKey_inl_zero_le _)

/-- The last interval is the last after insertion. -/
theorem insertDelete_last : insertDelete I S (Fin.last k) = Fin.last _ := by
  refine le_antisymm (Fin.le_last _) ?_
  rw [← (insertEnum I S).symm_apply_apply (Fin.last _)]
  exact insertEnum_symm_le.2 (slotKey_le_inl_last _)

/-- The first family is the pullback of the inserted one along the deletion. -/
theorem isPullback_insertDelete (h : IsPlacedChain I S) :
    IsPullback (insertedFamily h) I id (insertDelete I S) := fun j s => by
  have e : insertEnum I S (insertDelete I S j) = .inl j := (insertEnum I S).apply_symm_apply _
  exact ⟨(congrFun (congrArg slotLo e) s).symm, (congrFun (congrArg slotHi e) s).symm⟩

/-- The cuts stay placed after insertion. -/
theorem IsPlacedChain.insertedFamily (h : IsPlacedChain I S) :
    IsPlacedChain (Cuts.insertedFamily h) S := by
  intro c hc i
  show First (Cuts.insertedFamily h) c i ∨ After (Cuts.insertedFamily h) c i
  have hlo : (Cuts.insertedFamily h).lo i = slotLo (insertEnum I S i) := rfl
  have hhi : (Cuts.insertedFamily h).hi i = slotHi (insertEnum I S i) := rfl
  rcases he : insertEnum I S i with j | d <;> rw [he] at hlo hhi
  · refine (h c hc j).imp (fun hf s => ?_) (fun ha => ha.imp (fun ha s => ?_) ?_)
    · rw [hlo, hhi]
      exact hf s
    · rw [hlo, hhi]
      exact ha s
    · rintro ⟨e, he', hle, hne⟩
      exact ⟨e, fun s => by rw [hlo, hhi]; exact he' s, hle, hne⟩
  · by_cases hcd : c ≤ d.1
    · exact Or.inl fun s => by
        rw [hlo, hhi]
        exact ⟨Rat.cast_le.2 hcd.1, Rat.cast_le.2 hcd.2⟩
    · refine Or.inr (Or.inr ⟨d.1, fun s => ?_, ?_, fun e => hcd e.ge⟩)
      · rw [hlo, hhi]
        exact ⟨rfl, rfl⟩
      · rcases eq_or_ne d.1 c with e | e
        · exact e.le
        · exact (S.chain (mem_insideCuts.1 d.2).1 hc e).resolve_right hcd

/-- Each interval after insertion is an interval or an inserted cut. -/
theorem insertedFamily_cases (h : IsPlacedChain I S) (i : Fin (insertCount I S + 1)) :
    (∃ j, (insertedFamily h).lo i = I.lo j ∧ (insertedFamily h).hi i = I.hi j) ∨
      ∃ c ∈ insideCuts I S, ∀ s, (insertedFamily h).lo i s = (c.1 : ℝ) ∧
        (insertedFamily h).hi i s = (c.2 : ℝ) := by
  change (∃ j, slotLo (insertEnum I S i) = _ ∧ slotHi (insertEnum I S i) = _) ∨
    ∃ c ∈ insideCuts I S, ∀ s, slotLo (insertEnum I S i) s = _ ∧ slotHi (insertEnum I S i) s = _
  rcases insertEnum I S i with j | c
  · exact Or.inl ⟨j, rfl, rfl⟩
  · exact Or.inr ⟨c.1, c.2, fun _ => ⟨rfl, rfl⟩⟩

section Map

variable {I' : IntervalFamily k' l'} {S' : CutChain}
  {u : Canon.TopologicalSimplex l' → Canon.TopologicalSimplex l}
  {θ : Fin (k' + 1) →o Fin (k + 1)}

/-- A cut to insert in a pullback is one to insert in the family. -/
theorem IsPullback.mem_insideCuts (hI : IsPullback I I' u θ) (h : IsPlacedChain I S)
    (hS : S'.cuts ⊆ S.cuts) {c : ℚ × ℚ} (hc : c ∈ insideCuts I' S') : c ∈ insideCuts I S := by
  obtain ⟨hcS, h0, hl⟩ := Cuts.mem_insideCuts.1 hc
  have hp := h c (hS hcS)
  rw [hI.first_iff hp] at h0 hl
  exact Cuts.mem_insideCuts.2 ⟨hS hcS, fun h' => h0 (h'.mono (Fin.zero_le _)),
    hl.mono (Fin.le_last _)⟩

/-- The map of slots over a pullback that forgets cuts. -/
def slotMap (hI : IsPullback I I' u θ) (h : IsPlacedChain I S) (hS : S'.cuts ⊆ S.cuts) :
    Slot I' S' → Slot I S :=
  Sum.map θ fun c => ⟨c.1, hI.mem_insideCuts h hS c.2⟩

/-- The end points are kept by the map of slots. -/
theorem slotLo_slotMap (hI : IsPullback I I' u θ) (h : IsPlacedChain I S)
    (hS : S'.cuts ⊆ S.cuts) (e : Slot I' S') (s : Canon.TopologicalSimplex l') :
    slotLo (slotMap hI h hS e) (u s) = slotLo e s ∧
      slotHi (slotMap hI h hS e) (u s) = slotHi e s := by
  rcases e with j | c
  · exact ⟨(hI j s).1.symm, (hI j s).2.symm⟩
  · exact ⟨rfl, rfl⟩

/-- The map of slots keeps the order of places. -/
theorem slotKey_slotMap_le (hI : IsPullback I I' u θ) (h : IsPlacedChain I S)
    (hS : S'.cuts ⊆ S.cuts) {e e' : Slot I' S'} (he : slotKey e ≤ slotKey e') :
    slotKey (slotMap hI h hS e) ≤ slotKey (slotMap hI h hS e') := by
  have hf : ∀ (c : ↥(insideCuts I' S')) (j : Fin (k' + 1)),
      First I' c.1 j ↔ First I c.1 (θ j) := fun c j =>
    hI.first_iff (h _ (hS (Cuts.mem_insideCuts.1 c.2).1))
  rcases e with j | c <;> rcases e' with j' | c'
  · exact slotKey_inl_le.2 (θ.monotone (slotKey_inl_le.1 he))
  · exact slotKey_inl_le_inr.2 fun h' => slotKey_inl_le_inr.1 he ((hf c' j).2 h')
  · exact slotKey_inr_le_inl.2 ((hf c j').1 (slotKey_inr_le_inl.1 he))
  · exact slotKey_inr_le_inr.2 (show c.1 ≤ c'.1 from slotKey_inr_le_inr.1 he)

/-- The map of indices between inserted families. -/
noncomputable def insertMap (hI : IsPullback I I' u θ) (h : IsPlacedChain I S)
    (hS : S'.cuts ⊆ S.cuts) : Fin (insertCount I' S' + 1) →o Fin (insertCount I S + 1) where
  toFun i := (insertEnum I S).symm (slotMap hI h hS (insertEnum I' S' i))
  monotone' _ _ hi := insertEnum_symm_le.2
    (slotKey_slotMap_le hI h hS (slotKey_insertEnum_le.2 hi))

variable (hI : IsPullback I I' u θ) (h : IsPlacedChain I S) (h' : IsPlacedChain I' S')
  (hS : S'.cuts ⊆ S.cuts)

/-- The inserted family of a pullback is a pullback of the inserted family. -/
theorem isPullback_insertMap :
    IsPullback (insertedFamily h) (insertedFamily h') u (insertMap hI h hS) := fun i s => by
  have e : insertEnum I S (insertMap hI h hS i) = slotMap hI h hS (insertEnum I' S' i) :=
    (insertEnum I S).apply_symm_apply _
  refine ⟨?_, ?_⟩
  · change slotLo (insertEnum I' S' i) s = slotLo (insertEnum I S _) (u s)
    rw [e, (slotLo_slotMap hI h hS _ s).1]
  · change slotHi (insertEnum I' S' i) s = slotHi (insertEnum I S _) (u s)
    rw [e, (slotLo_slotMap hI h hS _ s).2]

/-- Deleting the cuts is natural. -/
theorem insertMap_comp_insertDelete :
    (insertMap hI h hS).comp (insertDelete I' S') = (insertDelete I S).comp θ := by
  refine OrderHom.ext _ _ (funext fun j => ?_)
  exact congrArg (insertEnum I S).symm
    (congrArg (slotMap hI h hS) ((insertEnum I' S').apply_symm_apply (.inl j)))

/-- The identity induces the identity. -/
theorem insertMap_id {u : Canon.TopologicalSimplex l → Canon.TopologicalSimplex l}
    (hI : IsPullback I I u OrderHom.id) :
    insertMap hI h (Finset.Subset.refl S.cuts) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  have : slotMap hI h (Finset.Subset.refl S.cuts) (insertEnum I S i) = insertEnum I S i := by
    rcases insertEnum I S i with j | c <;> rfl
  exact (congrArg (insertEnum I S).symm this).trans ((insertEnum I S).symm_apply_apply i)

/-- Composites induce composites. -/
theorem insertMap_comp {I'' : IntervalFamily k'' l''} {S'' : CutChain}
    {u' : Canon.TopologicalSimplex l'' → Canon.TopologicalSimplex l'}
    {θ' : Fin (k'' + 1) →o Fin (k' + 1)} (hI' : IsPullback I' I'' u' θ')
    (hS' : S''.cuts ⊆ S'.cuts) {u'' : Canon.TopologicalSimplex l'' → Canon.TopologicalSimplex l}
    (hI'' : IsPullback I I'' u'' (θ.comp θ')) :
    (insertMap hI h hS).comp (insertMap hI' h' hS') = insertMap hI'' h (hS'.trans hS) := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  have : slotMap hI h hS (slotMap hI' h' hS' (insertEnum I'' S'' i)) =
      slotMap hI'' h (hS'.trans hS) (insertEnum I'' S'' i) := by
    rcases insertEnum I'' S'' i with j | c <;> rfl
  exact congrArg (insertEnum I S).symm
    ((congrArg (slotMap hI h hS) ((insertEnum I' S').apply_symm_apply _)).trans this)

end Map

end CobordismLow.Cuts
