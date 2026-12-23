import Canon.CobordismLow.Structured.Proofs.Cuts.Valid
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cuts inside the cuts of a chain for narrower intervals

Let intervals be shrunk so much that both ends move strictly inwards and two shrunk intervals
have either all ends equal or both ends in strict order.  Then inside each cut of a placed chain
there is a shorter one which lies strictly before or strictly after each shrunk interval, so it
stays so for all nearby parameters, and the slabs of the new chain lie strictly inside slabs of
the old one.

## Main definitions

* `CobordismLow.Cuts.IsStrictlyBefore`, `IsStrictlyAfter`: the strict positions of a cut.

## Main results

* `CobordismLow.Cuts.exists_strict_refinement`, `exists_slots_of_refines`.
-/

open Set Canon.Bordism

namespace CobordismLow.Cuts

variable {k k' l l' : ℕ}

/-- Both ends of the interval lie strictly above those of the cut. -/
def IsStrictlyBefore (I : IntervalFamily k l) (c : ℚ × ℚ) (j : Fin (k + 1))
    (s : Canon.TopologicalSimplex l) : Prop :=
  (c.1 : ℝ) < I.lo j s ∧ (c.2 : ℝ) < I.hi j s

/-- Both ends of the interval lie strictly below those of the cut. -/
def IsStrictlyAfter (I : IntervalFamily k l) (c : ℚ × ℚ) (j : Fin (k + 1))
    (s : Canon.TopologicalSimplex l) : Prop :=
  I.lo j s < c.1 ∧ I.hi j s < c.2

/-- Inside the cuts of a placed chain are cuts strictly placed among strictly shrunk intervals
which are equal or strictly ordered at both ends. -/
theorem exists_strict_refinement {I I' : IntervalFamily k l} {S : CutChain}
    {s₀ : Canon.TopologicalSimplex l} (hS : IsPlacedChain I S)
    (hlo : ∀ j, I.lo j s₀ < I'.lo j s₀) (hhi : ∀ j, I'.hi j s₀ < I.hi j s₀)
    (hstrict : ∀ i j, I'.lo i s₀ < I'.lo j s₀ → I'.hi i s₀ < I'.hi j s₀) :
    ∃ T : CutChain, (∀ q ∈ T.cuts, ∃ c ∈ S.cuts, c.1 < q.1 ∧ q.2 < c.2) ∧
      (∀ c ∈ S.cuts, ∃ q ∈ T.cuts, c.1 < q.1 ∧ q.2 < c.2) ∧
      ∀ q ∈ T.cuts, ∀ j, IsStrictlyBefore I' q j s₀ ∨ IsStrictlyAfter I' q j s₀ := by
  classical
  let B : ℚ → Finset (Fin (k + 1)) := fun a => Finset.univ.filter fun j => I'.lo j s₀ ≤ a
  have hB : ∀ a j, j ∈ B a ↔ I'.lo j s₀ ≤ a := fun a j => by simp [B]
  -- the largest right end of the intervals which begin before a time
  let M : ℚ → ℝ := fun a =>
    (insert (a : ℝ) ((B a).image fun j => I'.hi j s₀)).max' (Finset.insert_nonempty _ _)
  have hM₀ : ∀ a : ℚ, (a : ℝ) ≤ M a := fun a => Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hM₁ : ∀ a : ℚ, ∀ j ∈ B a, I'.hi j s₀ ≤ M a := fun a j hj =>
    Finset.le_max' (insert (a : ℝ) ((B a).image fun j => I'.hi j s₀)) _
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, hj, rfl⟩))
  have hM₂ : ∀ (a : ℚ) (x : ℝ), (a : ℝ) < x → (∀ j ∈ B a, I'.hi j s₀ < x) →
      M a < x := fun a x ha h => by
    refine (Finset.max'_lt_iff _ _).2 fun y hy => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ha
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      exact h j hj
  have hMmono : ∀ {a b : ℚ}, a ≤ b → M a ≤ M b := fun {a b} hab => by
    refine Finset.max'_le _ _ _ fun y hy => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (Rat.cast_le.2 hab).trans (hM₀ b)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      exact hM₁ b j ((hB b j).2 (((hB a j).1 hj).trans (Rat.cast_le.2 hab)))
  -- the bounds for the new cut inside an old one
  have hc₂ : ∀ c ∈ S.cuts, M c.1 < c.2 := fun c hc =>
    hM₂ _ _ (Rat.cast_lt.2 (S.lt c hc)) fun j hj => (hhi j).trans_le
      ((hS c hc).le_of_not_first
        (fun hf => ((hf s₀).1.trans_lt (hlo j)).not_ge ((hB _ j).1 hj)) s₀).2
  have hout : ∀ (a : ℚ) (j), j ∉ B a → (a : ℝ) < I'.lo j s₀ ∧ M a < I'.hi j s₀ := fun a j hj => by
    have ha : (a : ℝ) < I'.lo j s₀ := not_le.1 fun h => hj ((hB a j).2 h)
    exact ⟨ha, hM₂ a _ (ha.trans (I'.lo_lt_hi j s₀)) fun i hi =>
      hstrict i j (((hB a i).1 hi).trans_lt ha)⟩
  have small : ∀ {x y : ℝ}, x < y → ∀ᶠ N : ℕ in Filter.atTop, x + 2 / (N : ℝ) < y :=
    fun {x y} h => ((tendsto_const_div_atTop_nhds_zero_nat 2).eventually
      (gt_mem_nhds (sub_pos.2 h))).mono fun N hN => lt_sub_iff_add_lt'.1 hN
  obtain ⟨N, hN, hN₀⟩ := (((S.cuts.finite_toSet.eventually_all).2 fun c hc =>
    (small (hc₂ c hc)).and (Filter.eventually_all.2 fun j =>
      show ∀ᶠ N : ℕ in Filter.atTop, j ∈ B c.1 ∨
        (c.1 : ℝ) + 2 / N < I'.lo j s₀ ∧ M c.1 + 2 / N < I'.hi j s₀ from
      if hj : j ∈ B c.1 then Filter.Eventually.of_forall fun _ => Or.inl hj
      else ((small (hout _ j hj).1).and (small (hout _ j hj).2)).mono fun _ => Or.inr)).and
    (Filter.eventually_gt_atTop 0)).exists
  have hpos : (0 : ℝ) < N := Nat.cast_pos.2 hN₀
  have h1N : (1 : ℝ) / N < 2 / N := div_lt_div_of_pos_right one_lt_two hpos
  let g : ℚ × ℚ → ℚ × ℚ := fun c =>
    (c.1 + 1 / N, ((⌊M c.1 * N⌋ : ℚ) + 2) / N)
  have hg₂ : ∀ c, M c.1 + 1 / N < ((g c).2 : ℝ) ∧ ((g c).2 : ℝ) ≤ M c.1 + 2 / N := fun c => by
    have e : ((g c).2 : ℝ) = ((⌊M c.1 * N⌋ : ℝ) + 2) / N := by simp [g]
    rw [e, add_div']
    · refine ⟨(div_lt_div_iff_of_pos_right hpos).2 ?_, ?_⟩
      · linarith [Int.lt_floor_add_one (M c.1 * N)]
      · rw [add_div' _ _ _ hpos.ne']
        refine (div_le_div_iff_of_pos_right hpos).2 ?_
        linarith [Int.floor_le (M c.1 * N)]
    · exact hpos.ne'
  have hg₁ : ∀ c, ((g c).1 : ℝ) = c.1 + 1 / N := fun c => by simp [g]
  have hlt : ∀ c, (g c).1 < (g c).2 := fun c => (Rat.cast_lt (K := ℝ)).1 <| by
    rw [hg₁]
    linarith [(hg₂ c).1, hM₀ c.1]
  have hin : ∀ c ∈ S.cuts, c.1 < (g c).1 ∧ (g c).2 < c.2 := fun c hc =>
    ⟨lt_add_of_pos_right _ (by positivity),
      (Rat.cast_lt (K := ℝ)).1 ((hg₂ c).2.trans_lt (hN c hc).1)⟩
  have hmono : ∀ {c d : ℚ × ℚ}, c ≤ d → g c ≤ g d := fun {c d} h => by
    refine ⟨add_le_add_left h.1 _ , ?_⟩
    refine (div_le_div_iff_of_pos_right (Nat.cast_pos.2 hN₀)).2 (add_le_add_left ?_ _)
    exact Int.cast_le.2 (Int.floor_mono (mul_le_mul_of_nonneg_right (hMmono h.1) hpos.le))
  let T : CutChain :=
    { cuts := S.cuts.image g
      lt := fun q hq => by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hq
        exact hlt c
      chain := by
        intro q hq q' hq' hne
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hq'
        exact (S.chain hc hd fun e => hne (by rw [e])).imp hmono hmono }
  refine ⟨T, fun q hq => ?_, fun c hc => ⟨g c, Finset.mem_image_of_mem g hc, hin c hc⟩,
    fun q hq j => ?_⟩ <;> obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq
  · exact ⟨c, hc, hin c hc⟩
  have h₁ := hg₁ c
  obtain ⟨h₂, h₂'⟩ := hg₂ c
  rcases (hN c hc).2 j with hj | ⟨hj, hj'⟩
  · refine Or.inr ⟨?_, ?_⟩
    · linarith [(hB _ j).1 hj, div_pos one_pos hpos]
    · linarith [hM₁ _ j hj, div_pos one_pos hpos]
  · exact Or.inl ⟨by linarith, by linarith⟩

/-- A cut of a chain lying strictly inside one of a fine chain separates strictly narrower
intervals: every span without a new cut lies strictly inside one without an old cut. -/
theorem exists_slots_of_refines {I I' : IntervalFamily k l} {S T : CutChain}
    {s₀ : Canon.TopologicalSimplex l} (hS : IsPlacedChain I S) (hT : IsPlacedChain I' T)
    (hlo : ∀ j, I.lo j s₀ < I'.lo j s₀) (hhi : ∀ j, I'.hi j s₀ < I.hi j s₀)
    (href : ∀ c ∈ S.cuts, ∃ q ∈ T.cuts, c.1 < q.1 ∧ q.2 < c.2) {u' v' : Slot I' T}
    (hbetween : ∀ q : ↥(insideCuts I' T), ¬(slotKey u' < slotKey (Sum.inr q : Slot I' T) ∧
      slotKey (Sum.inr q : Slot I' T) < slotKey v')) :
    ∃ u v : Slot I S, slotKey u ≤ slotKey v ∧
      (∀ c : ↥(insideCuts I S), ¬(slotKey u < slotKey (Sum.inr c : Slot I S) ∧
        slotKey (Sum.inr c : Slot I S) < slotKey v)) ∧
      slotLo u s₀ < slotLo u' s₀ ∧ slotHi v' s₀ < slotHi v s₀ := by
  classical
  choose! d hd hdlo hdhi using href
  -- each inserted cut of `S` strictly contains a slot of `T`: the first, the last or a cut
  have hrep : ∀ c : ↥(insideCuts I S), ∃ e : Slot I' T,
      ((∀ e' : Slot I' T, slotKey e ≤ slotKey e') ∨ (∀ e' : Slot I' T, slotKey e' ≤ slotKey e) ∨
        ∃ x, e = Sum.inr x) ∧
      (c.1.1 : ℝ) < slotLo e s₀ ∧ slotHi e s₀ < (c.1.2 : ℝ) := by
    intro c
    obtain ⟨hc, h0, hl⟩ := mem_insideCuts.1 c.2
    have hlo' : (c.1.1 : ℝ) < ((d c.1).1 : ℝ) := Rat.cast_lt.2 (hdlo _ hc)
    have hhi' : ((d c.1).2 : ℝ) < (c.1.2 : ℝ) := Rat.cast_lt.2 (hdhi _ hc)
    by_cases h0' : First I' (d c.1) 0
    · exact ⟨.inl 0, Or.inl slotKey_inl_zero_le, hlo'.trans_le (h0' s₀).1,
        (hhi 0).trans_le ((hS _ hc).le_of_not_first h0 s₀).2⟩
    by_cases hl' : First I' (d c.1) (Fin.last k)
    · exact ⟨.inr ⟨d c.1, mem_insideCuts.2 ⟨hd _ hc, h0', hl'⟩⟩, Or.inr (Or.inr ⟨_, rfl⟩),
        hlo', hhi'⟩
    · exact ⟨.inl (Fin.last k), Or.inr (Or.inl slotKey_le_inl_last),
        (hl s₀).1.trans_lt (hlo _),
        ((hT _ (hd _ hc)).le_of_not_first hl' s₀).2.trans_lt hhi'⟩
  choose rep hrep hspan using hrep
  let key : ↥(insideCuts I S) → ℕ ×ₗ (ℚ ×ₗ ℚ) := fun c => slotKey (rep c)
  obtain ⟨u, hu_lo, hu_max⟩ : ∃ u : Slot I S, slotLo u s₀ < slotLo u' s₀ ∧
      ∀ c, key c ≤ slotKey u' → slotKey (Sum.inr c : Slot I S) ≤ slotKey u := by
    let L := Finset.univ.filter fun c => key c ≤ slotKey u'
    rcases L.eq_empty_or_nonempty with he | hne
    · refine ⟨.inl 0, (hlo 0).trans_le (hT.slot_le (e := .inl 0) (slotKey_inl_zero_le u') s₀).1,
        fun c hc => ?_⟩
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩) (he ▸ Finset.notMem_empty c)
    · obtain ⟨c₁, hc₁, hmax⟩ :=
        Finset.exists_max_image L (fun c => slotKey (Sum.inr c : Slot I S)) hne
      exact ⟨.inr c₁, (hspan c₁).1.trans_le (hT.slot_le (Finset.mem_filter.1 hc₁).2 s₀).1,
        fun c hc => hmax c (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩)⟩
  obtain ⟨v, huv', hv_hi, hv_min⟩ : ∃ v : Slot I S, slotKey u ≤ slotKey v ∧
      slotHi v' s₀ < slotHi v s₀ ∧
      ∀ c, slotKey u ≤ slotKey (Sum.inr c : Slot I S) → slotKey v' ≤ key c →
        slotKey v ≤ slotKey (Sum.inr c : Slot I S) := by
    let R := Finset.univ.filter fun c =>
      slotKey u ≤ slotKey (Sum.inr c : Slot I S) ∧ slotKey v' ≤ key c
    rcases R.eq_empty_or_nonempty with he | hne
    · refine ⟨.inl (Fin.last k), slotKey_le_inl_last u,
        (hT.slot_le (e' := .inl (Fin.last k)) (slotKey_le_inl_last v') s₀).2.trans_lt (hhi _),
        fun c hc hc' => ?_⟩
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc, hc'⟩)
        (he ▸ Finset.notMem_empty c)
    · obtain ⟨c₂, hc₂, hmin⟩ :=
        Finset.exists_min_image R (fun c => slotKey (Sum.inr c : Slot I S)) hne
      obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hc₂
      exact ⟨.inr c₂, h₁, (hT.slot_le h₂ s₀).2.trans_lt (hspan c₂).2,
        fun c hc hc' => hmin c (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc, hc'⟩)⟩
  refine ⟨u, v, huv', fun c hc => ?_, hu_lo, hv_hi⟩
  have h₁ : slotKey u' < key c := lt_of_not_ge fun h => absurd (hu_max c h) (not_le.2 hc.1)
  have h₂ : key c < slotKey v' :=
    lt_of_not_ge fun h => absurd (hv_min c hc.1.le h) (not_le.2 hc.2)
  rcases hrep c with h | h | ⟨x, hx⟩
  · exact absurd (h u') (not_le.2 h₁)
  · exact absurd (h v') (not_le.2 h₂)
  · exact hbetween x (hx ▸ ⟨h₁, h₂⟩)

end CobordismLow.Cuts
