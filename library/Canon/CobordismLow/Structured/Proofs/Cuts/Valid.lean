import Canon.CobordismLow.Structured.Proofs.Cuts.Insert
import Canon.CobordismLow.Structured.Proofs.Cuts.Contractible

/-!
# Valid cut chains in one direction

A chain is valid on a family of intervals when its cuts are placed and regular, and is fine for a
condition on spans: the span from the left end of a slot to the right end of another one satisfies
it whenever no inserted cut stands strictly between them.  For a regularity kept by subintervals
and a condition on spans kept by smaller spans, a chain of regular placed cuts that has a cut
inside each cut of a fine one is fine.  So validity is shrinkable and the valid chains, if there
is one, have a contractible nerve; pullbacks keep chains valid.

## Main results

* `CobordismLow.Cuts.IsValid.of_refines`, `isShrinkable_isValid`,
  `isContractible_nerve_valid`, `IsPullback.isFine`.
-/

open Set Canon.Bordism

namespace CobordismLow.Cuts

variable {k k' l l' : ℕ} {I : IntervalFamily k l} {S T : CutChain}

/-- A condition on spans: functions of the parameter giving the two ends. -/
abbrev SpanCondition (l : ℕ) : Type :=
  (Canon.TopologicalSimplex l → ℝ) → (Canon.TopologicalSimplex l → ℝ) → Prop

/-- A condition on spans kept by smaller spans. -/
def IsSpanMonotone (P : SpanCondition l) : Prop :=
  ∀ ⦃lo lo' hi hi' : Canon.TopologicalSimplex l → ℝ⦄, (∀ s, lo s ≤ lo' s) →
    (∀ s, lo' s < hi' s) → (∀ s, hi' s ≤ hi s) → P lo hi → P lo' hi'

/-- Every span between two slots with no inserted cut strictly between satisfies the condition. -/
def IsFine (P : SpanCondition l) (I : IntervalFamily k l) (S : CutChain) : Prop :=
  ∀ u v : Slot I S, slotKey u ≤ slotKey v →
    (∀ c : ↥(insideCuts I S), ¬(slotKey u < slotKey (Sum.inr c : Slot I S) ∧
      slotKey (Sum.inr c : Slot I S) < slotKey v)) →
    P (slotLo u) (slotHi v)

/-- A valid chain: placed, regular and fine. -/
structure IsValid (Reg : ℚ × ℚ → Prop) (P : SpanCondition l) (I : IntervalFamily k l)
    (S : CutChain) : Prop where
  /-- The cuts are placed. -/
  placed : IsPlacedChain I S
  /-- The cuts are regular. -/
  regular : ∀ c ∈ S.cuts, Reg c
  /-- The chain is fine. -/
  fine : IsFine P I S

/-- A placed chain with a cut inside each cut of a fine one is fine. -/
theorem IsFine.of_refines {P : SpanCondition l} (hP : IsSpanMonotone P) (hS : IsPlacedChain I S)
    (hT : IsPlacedChain I T) (hf : IsFine P I S)
    (href : ∀ c ∈ S.cuts, ∃ d ∈ T.cuts, c.1 ≤ d.1 ∧ d.2 ≤ c.2) : IsFine P I T := by
  classical
  intro u' v' huv hbetween
  choose! d hd hdlo hdhi using href
  -- each inserted cut of `S` contains a slot of `T`, which is the first, the last or a cut
  have hrep : ∀ c : ↥(insideCuts I S), ∃ e : Slot I T,
      ((∀ e' : Slot I T, slotKey e ≤ slotKey e') ∨ (∀ e' : Slot I T, slotKey e' ≤ slotKey e) ∨
        ∃ x, e = Sum.inr x) ∧
      ∀ s, (c.1.1 : ℝ) ≤ slotLo e s ∧ slotHi e s ≤ (c.1.2 : ℝ) := by
    intro c
    obtain ⟨hc, h0, hl⟩ := mem_insideCuts.1 c.2
    have hlo : (c.1.1 : ℝ) ≤ ((d c.1).1 : ℝ) := Rat.cast_le.2 (hdlo _ hc)
    have hhi : ((d c.1).2 : ℝ) ≤ (c.1.2 : ℝ) := Rat.cast_le.2 (hdhi _ hc)
    by_cases h0' : First I (d c.1) 0
    · refine ⟨.inl 0, Or.inl slotKey_inl_zero_le, fun s => ⟨hlo.trans (h0' s).1, ?_⟩⟩
      exact ((hS _ hc).le_of_not_first h0 s).2
    by_cases hl' : First I (d c.1) (Fin.last k)
    · exact ⟨.inr ⟨d c.1, mem_insideCuts.2 ⟨hd _ hc, h0', hl'⟩⟩, Or.inr (Or.inr ⟨_, rfl⟩),
        fun s => ⟨hlo, hhi⟩⟩
    · refine ⟨.inl (Fin.last k), Or.inr (Or.inl slotKey_le_inl_last),
        fun s => ⟨(hl s).1, le_trans ?_ hhi⟩⟩
      exact ((hT _ (hd _ hc)).le_of_not_first hl' s).2
  choose rep hrep hspan using hrep
  let key : ↥(insideCuts I S) → ℕ ×ₗ (ℚ ×ₗ ℚ) := fun c => slotKey (rep c)
  obtain ⟨u, hu_lo, hu_max⟩ : ∃ u : Slot I S, (∀ s, slotLo u s ≤ slotLo u' s) ∧
      ∀ c, key c ≤ slotKey u' → slotKey (Sum.inr c : Slot I S) ≤ slotKey u := by
    let L := Finset.univ.filter fun c => key c ≤ slotKey u'
    rcases L.eq_empty_or_nonempty with he | hne
    · refine ⟨.inl 0, fun s => (hT.slot_le (e := Sum.inl 0) (slotKey_inl_zero_le u') s).1,
        fun c hc => ?_⟩
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩) (he ▸ Finset.notMem_empty c)
    · obtain ⟨c₁, hc₁, hmax⟩ :=
        Finset.exists_max_image L (fun c => slotKey (Sum.inr c : Slot I S)) hne
      refine ⟨.inr c₁, fun s => ?_, fun c hc => hmax c
          (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩)⟩
      exact le_trans (hspan c₁ s).1 (hT.slot_le (Finset.mem_filter.1 hc₁).2 s).1
  obtain ⟨v, huv', hv_hi, hv_min⟩ : ∃ v : Slot I S, slotKey u ≤ slotKey v ∧
      (∀ s, slotHi v' s ≤ slotHi v s) ∧
      ∀ c, slotKey u ≤ slotKey (Sum.inr c : Slot I S) → slotKey v' ≤ key c →
        slotKey v ≤ slotKey (Sum.inr c : Slot I S) := by
    let R := Finset.univ.filter fun c =>
      slotKey u ≤ slotKey (Sum.inr c : Slot I S) ∧ slotKey v' ≤ key c
    rcases R.eq_empty_or_nonempty with he | hne
    · refine ⟨.inl (Fin.last k), slotKey_le_inl_last u,
        fun s => (hT.slot_le (e' := Sum.inl (Fin.last k)) (slotKey_le_inl_last v') s).2,
        fun c hc hc' => ?_⟩
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc, hc'⟩)
        (he ▸ Finset.notMem_empty c)
    · obtain ⟨c₂, hc₂, hmin⟩ :=
        Finset.exists_min_image R (fun c => slotKey (Sum.inr c : Slot I S)) hne
      obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hc₂
      refine ⟨.inr c₂, h₁, fun s => ?_,
        fun c hc hc' => hmin c (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc, hc'⟩)⟩
      exact (hT.slot_le h₂ s).2.trans (hspan c₂ s).2
  refine hP hu_lo (fun s => (hT.slot_le huv s).1.trans_lt (slotLo_lt_slotHi v' s)) hv_hi
    (hf u v huv' fun c hc => ?_)
  have h₁ : slotKey u' < key c := lt_of_not_ge fun h => absurd (hu_max c h) (not_le.2 hc.1)
  have h₂ : key c < slotKey v' :=
    lt_of_not_ge fun h => absurd (hv_min c hc.1.le h) (not_le.2 hc.2)
  rcases hrep c with h | h | ⟨x, hx⟩
  · exact absurd (h u') (not_le.2 h₁)
  · exact absurd (h v') (not_le.2 h₂)
  · exact hbetween x (hx ▸ ⟨h₁, h₂⟩)

variable {Reg : ℚ × ℚ → Prop} {P : SpanCondition l}

/-- A placed regular chain with a cut inside each cut of a valid one is valid. -/
theorem IsValid.of_refines (hP : IsSpanMonotone P) (hS : IsValid Reg P I S)
    (hT : IsPlacedChain I T) (hreg : ∀ c ∈ T.cuts, Reg c)
    (href : ∀ c ∈ S.cuts, ∃ d ∈ T.cuts, c.1 ≤ d.1 ∧ d.2 ≤ c.2) : IsValid Reg P I T :=
  ⟨hT, hreg, hS.fine.of_refines hP hS.placed hT href⟩

/-- Validity is shrinkable, the placed cuts being allowed. -/
theorem isShrinkable_isValid (hR : ∀ ⦃c⦄, Reg c → ∀ q, c.1 < q → q ≤ c.2 → Reg (c.1, q))
    (hP : IsSpanMonotone P) : IsShrinkable {S | IsValid Reg P I S} (IsPlaced I) := by
  have step : ∀ S : CutChain, IsValid Reg P I S → ∀ c ∈ S.cuts, ∀ q : ℚ, c.1 < q → q < c.2 →
      IsPlaced I (c.1, q) →
      ∀ T : CutChain, (∀ e ∈ T.cuts, e = (c.1, q) ∨ e ∈ S.cuts) → (c.1, q) ∈ T.cuts →
      (∀ e ∈ S.cuts, e ≠ c → e ∈ T.cuts) → IsValid Reg P I T := by
    intro S hS c hc q hcq hqc hok T hsub hmem hkeep
    refine hS.of_refines hP (fun e he => ?_) (fun e he => ?_) fun e he => ?_
    · rcases hsub e he with rfl | he
      · exact hok
      · exact hS.placed e he
    · rcases hsub e he with rfl | he
      · exact hR (hS.regular c hc) q hcq hqc.le
      · exact hS.regular e he
    · rcases eq_or_ne e c with rfl | hne
      · exact ⟨_, hmem, le_rfl, hqc.le⟩
      · exact ⟨e, hkeep e he hne, le_rfl, le_rfl⟩
  refine ⟨fun S hS => hS.placed, fun c d hc hd _ _ hcd => hc.cutOff hd hcd,
    fun S hS c hc q h₁ h₂ hok T hT => ?_, fun S hS c hc q h₁ h₂ hok T hT => ?_,
    fun S hS S' hS' T hT => ?_⟩
  · refine step S hS c hc q h₁ h₂ hok T (fun e he => ?_) (hT ▸ Finset.mem_insert_self _ _)
      fun e he _ => hT ▸ Finset.mem_insert_of_mem he
    rw [hT] at he
    exact Finset.mem_insert.1 he
  · refine step S hS c hc q h₁ h₂ hok T (fun e he => ?_) (hT ▸ Finset.mem_insert_self _ _)
      fun e he hne => hT ▸ Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, he⟩)
    rw [hT] at he
    exact (Finset.mem_insert.1 he).imp id Finset.mem_of_mem_erase
  · refine hS.of_refines hP (fun e he => ?_) (fun e he => ?_) fun e he =>
      ⟨e, hT ▸ Finset.mem_union_left _ he, le_rfl, le_rfl⟩
    · exact (Finset.mem_union.1 (hT ▸ he)).elim (hS.placed e) (hS'.placed e)
    · exact (Finset.mem_union.1 (hT ▸ he)).elim (hS.regular e) (hS'.regular e)

/-- The valid chains, if there is one, have a contractible nerve. -/
theorem isContractible_nerve_valid (hR : ∀ ⦃c⦄, Reg c → ∀ q, c.1 < q → q ≤ c.2 → Reg (c.1, q))
    (hP : IsSpanMonotone P) (hne : ∃ S, IsValid Reg P I S) :
    Canon.IsContractibleSSet (CategoryTheory.nerve {S : CutChain | IsValid Reg P I S}) :=
  isContractible_nerve (isShrinkable_isValid hR hP) hne

variable {I' : IntervalFamily k' l'}
  {u : Canon.TopologicalSimplex l' → Canon.TopologicalSimplex l}
  {θ : Fin (k' + 1) →o Fin (k + 1)}

/-- A fine placed chain is fine on a pullback, for the condition pulled back. -/
theorem IsPullback.isFine (hI : IsPullback I I' u θ) {P' : SpanCondition l'}
    (hPP' : ∀ ⦃lo hi⦄, P lo hi → P' (lo ∘ u) (hi ∘ u)) (h : IsPlacedChain I S)
    (hf : IsFine P I S) : IsFine P' I' S := by
  intro a b hab hbetween
  have hS := Finset.Subset.refl S.cuts
  have ha : slotLo a = slotLo (slotMap hI h hS a) ∘ u :=
    funext fun s => (slotLo_slotMap hI h hS a s).1.symm
  have hb : slotHi b = slotHi (slotMap hI h hS b) ∘ u :=
    funext fun s => (slotLo_slotMap hI h hS b s).2.symm
  rw [ha, hb]
  refine hPP' (hf _ _ (slotKey_slotMap_le hI h hS hab) fun c hc => ?_)
  obtain ⟨hcS, -, -⟩ := Cuts.mem_insideCuts.1 c.2
  have hin : c.1 ∈ insideCuts I' S := by
    refine Cuts.mem_insideCuts.2 ⟨hcS, fun h0 => ?_, ?_⟩
    · have h1 := slotKey_slotMap_le hI h hS (slotKey_inl_zero_le a)
      exact absurd (slotKey_inr_le_inl.2 ((hI.first_iff (h _ hcS)).1 h0))
        (not_le.2 (h1.trans_lt hc.1))
    · rw [hI.first_iff (h _ hcS)]
      have h1 := slotKey_slotMap_le hI h hS (slotKey_le_inl_last b)
      exact slotKey_inr_le_inl.1 (hc.2.le.trans h1)
  refine hbetween ⟨c.1, hin⟩ ⟨lt_of_not_ge fun h' => ?_, lt_of_not_ge fun h' => ?_⟩
  · exact absurd (slotKey_slotMap_le hI h hS h') (not_le.2 hc.1)
  · exact absurd (slotKey_slotMap_le hI h hS h') (not_le.2 hc.2)

/-- A valid chain is valid on a pullback, for the conditions pulled back. -/
theorem IsValid.pullback (hS : IsValid Reg P I S) (hI : IsPullback I I' u θ)
    {Reg' : ℚ × ℚ → Prop} {P' : SpanCondition l'} (hR : ∀ ⦃c⦄, Reg c → Reg' c)
    (hPP' : ∀ ⦃lo hi⦄, P lo hi → P' (lo ∘ u) (hi ∘ u)) : IsValid Reg' P' I' S :=
  ⟨fun c hc => hI.isPlaced (hS.placed c hc), fun c hc => hR (hS.regular c hc),
    hI.isFine hPP' hS.placed hS.fine⟩

/-- A fine chain is fine after its cuts are inserted. -/
theorem IsFine.insertedFamily {P : SpanCondition l} (h : IsPlacedChain I S) (hf : IsFine P I S) :
    IsFine P (Cuts.insertedFamily h) S := by
  have h' := h.insertedFamily
  have hI := isPullback_insertDelete h
  have hiff : ∀ {c}, c ∈ S.cuts → ∀ j,
      (First I c j ↔ First (Cuts.insertedFamily h) c (insertDelete I S j)) :=
    fun hc j => hI.first_iff (h' _ hc)
  have hmem : ∀ {c}, c ∈ insideCuts (Cuts.insertedFamily h) S ↔ c ∈ insideCuts I S := by
    intro c
    rw [Cuts.mem_insideCuts, Cuts.mem_insideCuts]
    refine and_congr_right fun hc => ?_
    rw [hiff hc, hiff hc, insertDelete_zero, insertDelete_last]
  let φ : Slot (Cuts.insertedFamily h) S → Slot I S :=
    Sum.elim (insertEnum I S) fun c => .inr ⟨c.1, hmem.1 c.2⟩
  have hfirst : ∀ (c : ↥(insideCuts (Cuts.insertedFamily h) S)) (i : Fin (insertCount I S + 1)),
      First (Cuts.insertedFamily h) c.1 i ↔
        slotKey (φ (.inr c)) ≤ slotKey (insertEnum I S i) := by
    intro c i
    refine ⟨fun hfi => ?_, fun hle s => h.slot_le hle s⟩
    have hend : ∀ e : Slot I S, insertEnum I S i = e → ∀ s,
        (c.1.1 : ℝ) ≤ slotLo e s ∧ (c.1.2 : ℝ) ≤ slotHi e s := fun e he s => he ▸ hfi s
    rcases he : insertEnum I S i with j | x
    · exact slotKey_inr_le_inl.2 (hend _ he)
    · exact slotKey_inr_le_inr.2
        ⟨Rat.cast_le.1 (hend _ he (stdSimplex.vertex 0)).1,
          Rat.cast_le.1 (hend _ he (stdSimplex.vertex 0)).2⟩
  have hmono : ∀ {e e'}, slotKey e ≤ slotKey e' → slotKey (φ e) ≤ slotKey (φ e') := by
    intro e e' he
    rcases e with i | c <;> rcases e' with i' | c'
    · exact slotKey_insertEnum_le.2 (slotKey_inl_le.1 he)
    · exact le_of_not_ge fun hge => slotKey_inl_le_inr.1 he ((hfirst c' i).2 hge)
    · exact (hfirst c i').1 (slotKey_inr_le_inl.1 he)
    · exact slotKey_inr_le_inr.2 (show c.1 ≤ c'.1 from slotKey_inr_le_inr.1 he)
  have hlo : ∀ e, slotLo e = slotLo (φ e) := by rintro (i | c) <;> rfl
  have hhi : ∀ e, slotHi e = slotHi (φ e) := by rintro (i | c) <;> rfl
  intro u v huv hbetween
  rw [hlo u, hhi v]
  refine hf _ _ (hmono huv) fun c hc => hbetween ⟨c.1, hmem.2 c.2⟩ ⟨?_, ?_⟩
  · exact lt_of_not_ge fun hge => absurd (hmono hge) (not_le.2 hc.1)
  · exact lt_of_not_ge fun hge => absurd (hmono hge) (not_le.2 hc.2)

/-- A valid chain is valid after its cuts are inserted. -/
theorem IsValid.insertedFamily (hS : IsValid Reg P I S) :
    IsValid Reg P (Cuts.insertedFamily hS.placed) S :=
  ⟨hS.placed.insertedFamily, hS.regular, hS.fine.insertedFamily hS.placed⟩

end CobordismLow.Cuts
