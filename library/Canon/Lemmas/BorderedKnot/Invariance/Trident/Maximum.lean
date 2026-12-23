/-
A maximum seen in a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.PointLetters
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Values
import Canon.Lemmas.BorderedKnot.MaximumBimodule

/-!
# A maximum in a window of three points

The window has the maximum at its first two or last two points, and the strand beside it at the
remaining one.  The generators of the maximum are the states whose bits in the window are allowed,
the state above is read off the bits, and the operations of the maximum on nothing and on a letter
of the strand are the values of the lists of the window.

## Main results

* `BorderedKnot.TridentWindow.allowed_bitsAt_iff`: the generators.
* `BorderedKnot.TridentWindow.maximum_op_nil_eq`: the differential.
* `BorderedKnot.TridentWindow.extend_maximum_point`: a letter of the strand pushed through.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra

variable {m k o c c' : ℕ} {low low' : Bool} {S : Finset ℕ} {u : Bool}

/-- Membership in the window, read from the bits. -/
theorem bit_bitsAt_of_le (o : ℕ) {w a : ℕ} (v : Finset ℕ) (ha : a ≤ w) :
    bit (bitsAt o w v) a = decide (o + a ∈ v) := by
  simp [bit_bitsAt, ha]

/-- Allowed states below a maximum are those whose bits are allowed. -/
theorem allowed_bitsAt_iff (hc : c = o + maxPos low) (hcm : c ≤ m + 1) (v : Finset ℕ) :
    allowed low (bitsAt o 3 v) = true ↔ IsAllowedBelowMax m c v := by
  simp only [IsAllowedBelowMax, show 1 ≤ c by cases low <;> simp [hc, maxPos], hcm, and_self,
    true_and]
  cases low <;> simp only [maxPos, if_true, if_false, Bool.false_eq_true] at hc <;> subst hc <;>
    simp [allowed, maxPos, bit_bitsAt_of_le, Nat.add_assoc, imp_iff_not_or]

/-- The bits of a generator of the maximum are allowed. -/
theorem mem_midStates (hc : c = o + maxPos low) (y : MaxGen m k c) :
    bitsAt o 3 y.1.1 ∈ midStates low := by
  refine List.mem_filter.2 ⟨?_, (allowed_bitsAt_iff hc y.2.1.2 _).2 y.2⟩
  have h : ∀ b₀ b₁ b₂ b₃ : Bool, [b₀, b₁, b₂, b₃] ∈ allBits 4 := by decide
  exact h _ _ _ _

/-- The bits above the maximum. -/
theorem bitsAt_aboveMaximum (hc : c = o + maxPos low) (y : MaxGen m k c) :
    bitsAt o 1 (aboveMaximum y.1 y.2).1 = aboveBits low (bitsAt o 3 y.1.1) := by
  obtain ⟨-, -, hlow, hmid, hhigh⟩ := maxPair_aboveMaximum y.1 y.2
  cases low <;> simp only [maxPos, if_true, if_false, Bool.false_eq_true] at hc <;> subst hc
  · have h0 := hlow o (by omega)
    rw [show o + 2 - 1 = o + 1 by omega] at hmid
    simp [aboveBits, bit, bitsAt, List.range_succ, h0, hmid, Nat.add_assoc]
  · have h1 := hhigh (o + 1) le_rfl
    rw [show o + 1 - 1 = o by omega] at hmid
    simp [aboveBits, bit, bitsAt, List.range_succ, h1, hmid, Nat.add_assoc]

/-- Generators agree beside the window exactly when their states above do. -/
theorem sameOutside_above_iff (hc : c = o + maxPos low) (hc' : c' = o + maxPos low')
    (y : MaxGen m k c) (z : MaxGen m k c') :
    SameOutside o 1 (aboveMaximum y.1 y.2).1 (aboveMaximum z.1 z.2).1 ↔
      SameOutside o 3 y.1.1 z.1.1 := by
  obtain ⟨-, -, hl, -, hh⟩ := maxPair_aboveMaximum y.1 y.2
  obtain ⟨-, -, hl', -, hh'⟩ := maxPair_aboveMaximum z.1 z.2
  have hcb : o + 1 ≤ c ∧ c ≤ o + 2 := by subst hc; cases low <;> simp [maxPos]
  have hcb' : o + 1 ≤ c' ∧ c' ≤ o + 2 := by subst hc'; cases low' <;> simp [maxPos]
  constructor
  · intro h a ha
    rcases ha with ha | ha
    · rw [← hl a (by omega), ← hl' a (by omega)]
      exact h a (Or.inl ha)
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
      rw [← hh b (by omega), ← hh' b (by omega)]
      exact h b (Or.inr (by omega))
  · intro h a ha
    rcases ha with ha | ha
    · rw [hl a (by omega), hl' a (by omega)]
      exact h a (Or.inl ha)
    · rw [hh a (by omega), hh' a (by omega)]
      exact h (a + 2) (Or.inr (by omega))

/-- Equal states above, read from the bits. -/
theorem aboveMaximum_eq_iff (hc : c = o + maxPos low) (hc' : c' = o + maxPos low')
    (y : MaxGen m k c) (z : MaxGen m k c') :
    aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2 ↔
      SameOutside o 3 y.1.1 z.1.1 ∧
        aboveBits low (bitsAt o 3 y.1.1) = aboveBits low' (bitsAt o 3 z.1.1) := by
  rw [← sameOutside_above_iff hc hc', ← bitsAt_aboveMaximum hc, ← bitsAt_aboveMaximum hc']
  exact ⟨fun h => by simp [h, SameOutside],
    fun h => Subtype.ext (eq_of_bitsAt h.1 h.2)⟩

/-- The upward points below the maximum in the window. -/
theorem upAt_maximumPoints (hc : c = o + maxPos low) :
    upAt o 3 (maximumPoints c u S) = upMid low u (decide (o + 1 ∈ S)) := by
  have hs : ∀ t : ℕ, t ∈ maximumPoints c u S ↔ t = (if u then c else c + 1) ∨
      (t < c ∧ t ∈ S) ∨ (c + 1 < t ∧ t - 2 ∈ S) := fun t => by
    simp only [maximumPoints, Finset.mem_insert, Finset.mem_image, shiftUp]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      split_ifs with h
      exacts [Or.inl ⟨h, hs⟩, Or.inr ⟨by omega, hs⟩]
    · rintro (⟨h, hs⟩ | ⟨h, hs⟩)
      exacts [⟨t, hs, if_pos h⟩, ⟨t - 2, hs, by rw [if_neg (by omega)]; omega⟩]
  cases low <;> cases u <;>
    simp only [maxPos, if_true, if_false, Bool.false_eq_true] at hc <;> subst hc <;>
    simp [upAt, upMid, hs, List.range_succ, Nat.add_assoc]

/-- Weights of a single point in the window. -/
theorem spreadWt_pair (hc : c = o + maxPos low) (e e' : ℕ) (t : ℕ) :
    spreadWt o 3 ((List.range 3).map fun r =>
        if r + 1 = maxPos low ∨ r + 1 = maxPos low + 1 then
          (if r + 1 = maxPos low then e else e') else 0) t =
      if t = c then e else if t = c + 1 then e' else 0 := by
  subst hc
  by_cases h : o < t ∧ t ≤ o + 3
  · rw [spreadWt, if_pos h, wtAt_map_range _ (by omega) (by omega)]
    cases low <;> simp only [maxPos] <;> split_ifs <;> omega
  · rw [spreadWt, if_neg h]
    cases low <;> simp only [maxPos] <;> split_ifs <;> omega

/-- The values of the turns between two generators. -/
theorem maximum_op_nil_eq (hc : c = o + maxPos low) (hom : o + 3 ≤ m + 2)
    (y z : MaxGen m k c) (hyz : SameOutside o 3 y.1.1 z.1.1) :
    (maximum m k S c u).op y [] z =
      outValue (o := o) (w := 3) y.1 z.1 (maximumPoints c u S)
        (turn low u (decide (o + 1 ∈ S)) (bitsAt o 3 y.1.1) (bitsAt o 3 z.1.1)) := by
  rw [turn, pureTerms, ← upAt_maximumPoints hc, outValue_filter, maximum_op_nil, turned]
  have hT : ∀ (v : ℕ) (t : ℕ), spreadWt o 3 ((List.range 3).map fun r =>
      if r + 1 = maxPos low ∨ r + 1 = maxPos low + 1 then v else 0) t =
      if t = c ∨ t = c + 1 then v else 0 := fun v t => by
    have := spreadWt_pair (low := low) hc v v t
    simp only [ite_self] at this
    rw [this]
    split_ifs <;> simp_all
  by_cases hb : bitsAt o 3 y.1.1 = bitsAt o 3 z.1.1
  · obtain rfl : y = z := Subtype.ext (Subtype.ext (eq_of_bitsAt hyz hb))
    have hJ : spreadGens o 3 ((List.range 3).map fun r =>
        decide (r + 1 = maxPos low + if u then 0 else 1)) = {(maxEnds c u).1} := by
      ext t
      simp only [mem_spreadGens, Finset.mem_singleton]
      cases low <;> cases u <;>
        simp only [maxPos, if_true, if_false, Bool.false_eq_true] at hc <;> subst hc <;>
        (simp only [maxPos, maxEnds, if_true, if_false, Bool.false_eq_true]
         constructor
         · rintro ⟨h1, h2, h3⟩
           rw [genAt_map_range _ (by omega) (by omega), decide_eq_true_eq] at h3
           omega
         · rintro rfl
           refine ⟨by omega, by omega, ?_⟩
           rw [genAt_map_range _ (by omega) (by omega), decide_eq_true_eq]
           omega)
    rw [if_pos rfl, if_pos rfl, outValue_singleton _ _ hyz hom, place, elemOf, hJ]
    · congr 2
      funext t
      rw [hT]
      cases u <;> simp [SlicePure.raise, maxEnds] <;> split_ifs <;> omega
    · intro t
      rw [hJ, hT]
      cases u <;> simp [maxEnds] <;> split_ifs <;> omega
  · rw [if_neg fun e => hb (by rw [e]), if_neg hb]
    have hno : spreadGens o 3 (noGens 3) = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
      have := (mem_spreadGens.1 ht).2.2
      simp [genAt, noGens, List.getD_eq_getElem?_getD] at this
      obtain ⟨-, h⟩ := this
      rcases hn : t - o - 1 with _ | _ | _ | n <;> simp [hn] at h
    by_cases ha : aboveBits low (bitsAt o 3 y.1.1) = aboveBits low (bitsAt o 3 z.1.1)
    · rw [if_pos ha, if_pos ((aboveMaximum_eq_iff hc hc y z).2 ⟨hyz, ha⟩),
        outValue_singleton _ _ hyz hom, place, elemOf, hno]
      · congr 2
        funext t
        rw [hT]
        simp
      · simp [hno]
    · rw [if_neg ha, if_neg fun e => ha ((aboveMaximum_eq_iff hc hc y z).1 e).2]
      simp [outValue_nil, ofOption]

/-- Data pushed through a maximum between generators with equal counts at it. -/
theorem extend_maximum_ofData (y z : MaxGen m k c) (x x' : IdemState m k) (W : ℕ → ℕ)
    (J : Finset ℕ) :
    extend (fun a => (maximum m k S c u).op y [a] z) (ofOption (PureElement.ofData x x' W J)) =
      if aboveMaximum y.1 y.2 = x ∧ aboveMaximum z.1 z.2 = x' then
        ofOption (PureElement.ofData y.1 z.1 (spreadAt c W) (J.image (shiftUp c))) else 0 := by
  classical
  obtain ⟨⟨hc, hcm⟩, -⟩ := y.2
  by_cases hal : PureElement.IsAllowed m S x.1 x'.1 W J
  · rw [show PureElement.ofData (S := S) x x' W J =
      some ⟨x, x', W, J, hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2⟩ from dif_pos hal,
      ofOption, extend_basisElem, maximum_op_single, pushed]
    by_cases he : aboveMaximum y.1 y.2 = x ∧ aboveMaximum z.1 z.2 = x'
    · rw [if_pos he]
      by_cases hn : countFrom y.1.1 c = countFrom z.1.1 c
      · rw [if_pos ⟨hn, he.1.symm, he.2.symm⟩]
      · rw [if_neg fun h => hn h.1,
          show PureElement.ofData (S := maximumPoints c u S) y.1 z.1 (spreadAt c W)
            (J.image (shiftUp c)) = none from dif_neg fun h => hn ?_]
        have := h.1 c
        simp only [spreadAt, lt_irrefl, if_false, Nat.le_succ, if_true, Nat.cast_zero,
          abs_nonpos_iff, sub_eq_zero] at this
        exact this
    · rw [if_neg he, if_neg fun h => he ⟨h.2.1.symm, h.2.2.symm⟩]
      rfl
  · rw [show PureElement.ofData (S := S) x x' W J = none from dif_neg hal]
    simp only [ofOption, map_zero]
    split_ifs with he
    · rw [show PureElement.ofData (S := maximumPoints c u S) y.1 z.1 (spreadAt c W)
        (J.image (shiftUp c)) = none from dif_neg fun h => hal ?_]
      obtain ⟨rfl, rfl⟩ := he
      have hy := maxPair_aboveMaximum y.1 y.2
      have hz := maxPair_aboveMaximum z.1 z.2
      have hn : countFrom y.1.1 c = countFrom z.1.1 c := by
        have := h.1 c
        simpa [spreadAt, sub_eq_zero] using this
      have hgap : ∀ t, countFrom y.1.1 (shiftUp c t) - countFrom z.1.1 (shiftUp c t) =
          countFrom (aboveMaximum y.1 y.2).1 t - countFrom (aboveMaximum z.1 z.2).1 t ∧
          spreadAt c W (shiftUp c t) = W t := fun t => by
        by_cases ht : t < c
        · simp [shiftUp, spreadAt, ht, hy.countFrom_low ht, hz.countFrom_low ht]
        · simp only [shiftUp, spreadAt, ht, if_false, show ¬ (t + 2 < c) by omega,
            show ¬ (t + 2 ≤ c + 1) by omega, Nat.add_sub_cancel, and_true]
          rw [hy.countFrom_high (not_lt.1 ht), hz.countFrom_high (not_lt.1 ht)]
      refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun hv => ?_⟩
      · have := h.1 (shiftUp c t)
        rwa [(hgap t).1, (hgap t).2] at this
      · have := h.2.1 (shiftUp c t)
        rwa [(hgap t).1, (hgap t).2] at this
      · rw [← (hgap t).2]
        refine h.2.2.1 _ ?_
        simp only [shiftUp]
        split_ifs <;> omega
      · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 (h.2.2.2.1 (Finset.mem_image_of_mem _ ht))
        simp only [maximumPoints, Finset.mem_insert, (shiftUp_injective c).mem_finset_image,
          Finset.mem_Icc] at h1 h2
        simp only [shiftUp] at h2
        refine Finset.mem_inter.2 ⟨h1.resolve_left fun e => ?_, Finset.mem_Icc.2 ?_⟩
        · cases u <;> simp [shiftUp] at e <;> split_ifs at e <;> omega
        · split_ifs at h2 <;> omega
      · exact h.2.2.2.2 (hy.vanishes hc hcm hz hn hv)
    · rfl

/-- A letter of the strand pushed through the maximum, read in the window. -/
theorem extend_maximum_point (hc : c = o + maxPos low) (hom : o + 3 ≤ m + 2)
    (y z : MaxGen m k c) (hyz : SameOutside o 3 y.1.1 z.1.1) (x x' : IdemState m k) {v : ℕ}
    {b : Bool} (hv : v = 1 ∧ b = false ∨ v = 2) (hx : SameOutside o 1 x.1 (aboveMaximum y.1 y.2).1)
    (hx' : SameOutside o 1 x'.1 (aboveMaximum z.1 z.2).1) :
    extend (fun a => (maximum m k S c u).op y [a] z)
        (place o 1 x x' [v] [b] : SliceAlgebra m k S) =
      outValue (o := o) (w := 3) y.1 z.1 (maximumPoints c u S)
        (push low u (decide (o + 1 ∈ S)) v b (bitsAt o 1 x.1) (bitsAt o 1 x'.1)
          (bitsAt o 3 y.1.1) (bitsAt o 3 z.1.1)) := by
  have hstrand : o + strandPos low = shiftUp c (o + 1) := by
    subst hc
    cases low <;> simp [strandPos, maxPos, shiftUp]
  have hs : 1 ≤ strandPos low ∧ strandPos low ≤ 3 := by cases low <;> simp [strandPos]
  rw [push, pureTerms, ← upAt_maximumPoints hc, outValue_filter, place, elemOf,
    extend_maximum_ofData]
  have hiff : aboveMaximum y.1 y.2 = x ∧ aboveMaximum z.1 z.2 = x' ↔
      aboveBits low (bitsAt o 3 y.1.1) = bitsAt o 1 x.1 ∧
        aboveBits low (bitsAt o 3 z.1.1) = bitsAt o 1 x'.1 := by
    rw [← bitsAt_aboveMaximum hc, ← bitsAt_aboveMaximum hc]
    refine and_congr ⟨fun e => by rw [e], fun e => ?_⟩ ⟨fun e => by rw [e], fun e => ?_⟩
    · exact Subtype.ext (eq_of_bitsAt hx e.symm).symm
    · exact Subtype.ext (eq_of_bitsAt hx' e.symm).symm
  rw [if_congr hiff rfl rfl]
  split_ifs with he
  swap
  · simp [outValue_nil]
  have hg : ∀ t, (t ∈ spreadGens o 1 [b] ↔ b = true ∧ t = o + 1) ∧
      (t ∈ spreadGens o 3 ((List.range 3).map fun r => b && decide (r + 1 = strandPos low)) ↔
        b = true ∧ t = shiftUp c (o + 1)) := fun t => by
    simp only [mem_spreadGens, ← hstrand]
    constructor <;> constructor
    · rintro ⟨h1, h2, h3⟩
      rw [show t - o = 1 by omega] at h3
      exact ⟨by simpa [genAt] using h3, by omega⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, le_rfl, by simp [genAt, show o + 1 - o = 1 by omega]⟩
    · rintro ⟨h1, h2, h3⟩
      rw [genAt_map_range _ (by omega) (by omega), Bool.and_eq_true, decide_eq_true_eq] at h3
      exact ⟨h3.1, by omega⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨by omega, by omega, ?_⟩
      rw [genAt_map_range _ (by omega) (by omega), Bool.true_and, decide_eq_true_eq]
      omega
  have hJ : spreadGens o 3 ((List.range 3).map fun r => b && decide (r + 1 = strandPos low)) =
      (spreadGens o 1 [b]).image (shiftUp c) := by
    ext t
    simp only [Finset.mem_image, (hg _).1, (hg t).2]
    exact ⟨fun h => ⟨o + 1, ⟨h.1, rfl⟩, h.2.symm⟩, fun ⟨a, ⟨h1, h2⟩, h⟩ => ⟨h1, h ▸ h2 ▸ rfl⟩⟩
  have hw : ∀ t, spreadWt o 3 (single 3 (strandPos low) v) t =
      if t = shiftUp c (o + 1) then v else 0 := fun t => by
    rw [← hstrand, spreadWt, single]
    by_cases e : o < t ∧ t ≤ o + 3
    · rw [if_pos e, wtAt_map_range _ (by omega) (by omega)]
      split_ifs <;> omega
    · rw [if_neg e, if_neg (by omega)]
  rw [outValue_singleton _ _ hyz hom, place, elemOf, hJ]
  · congr 2
    funext t
    rw [hw, ← hJ, if_congr (hg t).2 rfl rfl]
    have h1 : ∀ a, spreadWt o 1 [v] a = if a = o + 1 then v else 0 := fun a => by
      unfold spreadWt
      split_ifs with e1 e2 e2 <;> try omega
      rw [show a - o = 1 by omega]
      rfl
    simp only [spreadAt, h1, (hg _).1, shiftUp]
    rcases hv with ⟨rfl, rfl⟩ | rfl <;> (try cases b) <;> simp <;> split_ifs <;> omega
  · intro t
    rw [hw, if_congr (hg t).2 rfl rfl]
    rcases hv with ⟨rfl, rfl⟩ | rfl <;> (try cases b) <;> simp

end BorderedKnot.TridentWindow
