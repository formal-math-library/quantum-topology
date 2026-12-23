/-
The correction of a trident and a letter elsewhere.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Tables
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Point

/-!
# The correction passes letters elsewhere

A letter away from the strand of a trident before the correction and after it gives the same
element, the one with both data; where one of the two orders has no state in the middle, the
element vanishes, as its states are not close.

## Main results

* `BorderedKnot.TridentWindow.letter_perturbation_comm`: the two orders.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m k o : ℕ} {S T : Finset ℕ}

/-- A point above the rows, seen between them and below. -/
def liftPoint (o t : ℕ) : ℕ := if t ≤ o then t else t + 2

/-- A point below the rows, seen above them. -/
def dropPoint (o q : ℕ) : ℕ := if q ≤ o then q else if q ≤ o + 3 then o + 1 else q - 2

namespace TridentGen

variable {g g' : TridentGen m k o false}

/-- The counts beside the window below a trident. -/
theorem countFrom_below_outside (g : TridentGen m k o false) :
    (∀ q ≤ o, countFrom g.below.1 q = countFrom g.above.1 q + 1) ∧
      ∀ q, o + 4 ≤ q → countFrom g.below.1 q = countFrom g.above.1 (q - 2) := by
  have hp := maxPair_aboveMaximum g.1.2.1 g.1.2.2
  constructor
  · intro q hq
    rw [g.sameOutside_below.countFrom_below hq]
    exact hp.countFrom_low (by simp [maxPos]; omega)
  · intro q hq
    rw [g.sameOutside_below.countFrom_above (by omega : o + 3 < q)]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
    rw [Nat.add_sub_cancel]
    exact hp.countFrom_high (by simp [maxPos]; omega)

/-- Between equal corners the gaps below are those above. -/
theorem gap_below (hq : g.1.1.corner = g'.1.1.corner) (q : ℕ) :
    countFrom g.below.1 q - countFrom g'.below.1 q =
      countFrom g.above.1 (dropPoint o q) - countFrom g'.above.1 (dropPoint o q) := by
  unfold dropPoint
  split_ifs with h1 h2
  · rw [g.countFrom_below_outside.1 q h1, g'.countFrom_below_outside.1 q h1]
    ring
  · obtain ⟨r, rfl⟩ : ∃ r, q = o + r := ⟨q - o, by omega⟩
    have hr : r ∈ [1, 2, 3] := by simp; omega
    have ht := count_bottom g.code g.code_mem g'.code g'.code_mem hq r hr
    rw [g.bottom_code, g'.bottom_code, ← g.bitsAt_above, ← g'.bitsAt_above] at ht
    rw [countFrom_add g.below.1 (by omega : r ≤ 3 + 1),
      countFrom_add g'.below.1 (by omega : r ≤ 3 + 1),
      countFrom_add g.above.1 (by omega : 1 ≤ 1 + 1),
      countFrom_add g'.above.1 (by omega : 1 ≤ 1 + 1),
      g.countFrom_below_outside.2 (o + 3 + 1) (by omega),
      g'.countFrom_below_outside.2 (o + 3 + 1) (by omega), show o + 3 + 1 - 2 = o + 1 + 1 by omega]
    have hz : (count 3 (bitsAt o 3 g.below.1) r : ℤ) + count 1 (bitsAt o 1 g'.above.1) 1 =
        count 3 (bitsAt o 3 g'.below.1) r + count 1 (bitsAt o 1 g.above.1) 1 := by exact_mod_cast ht
    linarith
  · rw [g.countFrom_below_outside.2 q (by omega), g'.countFrom_below_outside.2 q (by omega)]

/-- Generators with one corner and one state above are equal. -/
theorem eq_of_corner (hq : g.1.1.corner = g'.1.1.corner) (ha : g.above = g'.above) : g = g' :=
  TridentGen.ext ((aboveMaximum_eq_iff rfl rfl _ _).1 ha).1
    (eq_of_corner_of_above _ g.code_mem _ g'.code_mem hq
      (by rw [← g.bitsAt_above, ← g'.bitsAt_above, ha]))

end TridentGen

variable {p u : Bool} {hom : o + 3 ≤ m + 2}

/-- A state above has every corner it allows. -/
theorem exists_corner (hom : o + 3 ≤ m + 2) (g₀ : TridentGen m k o false) (q : Corner)
    (h1 : q = .north → o + 1 ∈ g₀.above.1) (h0 : q = .west → o ∈ g₀.above.1) :
    ∃ g : TridentGen m k o false, g.above = g₀.above ∧ g.1.1.corner = q := by
  obtain ⟨d, hd, hdq, hda⟩ := exists_code (bitsAt o 1 g₀.above.1)
    ((by decide : ∀ a b : Bool, [a, b] ∈ allBits 2) _ _) q (by cases q <;> simp)
    (fun e => by simpa [bit_bitsAt] using h1 e) (fun e => by simpa [bit_bitsAt] using h0 e)
  obtain ⟨g, hg, hgc⟩ := exists_of_code hom g₀.mid hd (by
    rw [count_above d hd, hda]
    show count 3 g₀.code.2 0 = _
    rw [count_above g₀.code g₀.code_mem, g₀.bitsAt_above])
  refine ⟨g, Subtype.ext (eq_of_bitsAt
    ((sameOutside_above_iff rfl rfl g.1.2 g₀.1.2).2 fun a ha => (hg a ha).symm) ?_), ?_⟩
  · rw [g.bitsAt_above, hgc, hda]
  · rw [← hdq, ← hgc]
    rfl

variable {x y : IdemState m k} {t v : ℕ} {b : Bool}
  {g g' : TridentGen m k o false}

/-- A letter with data above has data below, between equal corners. -/
theorem isData_letter (hmem : t ∈ S → liftPoint o t ∈ T) (ht : 1 ≤ t) (htm : t ≤ m)
    (hto : t ≠ o + 1)
    (hd : IsData S g.above g'.above (spreadWt (t - 1) 1 [v]) (spreadGens (t - 1) 1 [b]))
    (hq : g.1.1.corner = g'.1.1.corner) :
    IsData T g.below g'.below (spreadWt (liftPoint o t - 1) 1 [v])
      (spreadGens (liftPoint o t - 1) 1 [b]) := by
  have ht' : 1 ≤ liftPoint o t ∧ liftPoint o t ≤ m + 2 := by unfold liftPoint; split_ifs <;> omega
  have hiff : ∀ q, q = liftPoint o t ↔ dropPoint o q = t := fun q => by
    unfold liftPoint dropPoint
    split_ifs <;> omega
  refine ⟨fun q => ?_, fun q => ?_, fun q hq' => ?_, fun q hq' => ?_⟩
  · have h := hd.min_le (dropPoint o q)
    rw [spreadWt_letter ht, if_congr (mem_spreadGens_letter ht b _) rfl rfl] at h
    rw [TridentGen.gap_below hq, spreadWt_letter ht'.1,
      if_congr (mem_spreadGens_letter ht'.1 b _) rfl rfl]
    simpa [hiff] using h
  · have h := hd.parity (dropPoint o q)
    rw [spreadWt_letter ht] at h
    rw [TridentGen.gap_below hq, spreadWt_letter ht'.1]
    simpa [hiff] using h
  · rw [spreadWt_letter ht'.1, if_neg (by omega)]
  · obtain ⟨hb, rfl⟩ := (mem_spreadGens_letter ht'.1 b q).1 hq'
    have := Finset.mem_inter.1 (hd.gens_subset ((mem_spreadGens_letter ht b t).2 ⟨hb, rfl⟩))
    exact Finset.mem_inter.2 ⟨hmem this.1, Finset.mem_Icc.2 ht'⟩

/-- The data of the correction. -/
theorem isData_perturb (hT : upAt o 3 T = upOut u (decide (o + 1 ∈ S))) (hom : o + 3 ≤ m + 2)
    (h1 : g.1.1.corner = sourceCorner p u) (h2 : g'.1.1.corner = targetCorner p u)
    (ha : g.above = g'.above) :
    IsData T g.below g'.below (spreadWt o 3 (hWeights u)) (spreadGens o 3 (hGens u)) := by
  have hmid : SameOutside o 3 g.mid.1 g'.mid.1 :=
    ((aboveMaximum_eq_iff rfl rfl _ _).1 ha).1
  have hb : SameOutside o 3 g.below.1 g'.below.1 := fun a e =>
    (g.sameOutside_below a e).trans ((hmid a e).trans (g'.sameOutside_below a e).symm)
  rw [hb.isData_iff hom, hT, ← g.bottom_code, ← g'.bottom_code]
  exact fitsData_perturb p u _ _ g.code_mem _ g'.code_mem h1 h2
    (by rw [← g.bitsAt_above, ← g'.bitsAt_above, ha])

/-- A state between for an element with both data. -/
theorem close_of_elemOf_ne_zero {n l : ℕ} {R : Finset ℕ} {a a' : IdemState n l} {W : ℕ → ℕ}
    {J : Finset ℕ} (h : (elemOf a a' W J : SliceAlgebra n l R) ≠ 0) : Close a.1 a'.1 := by
  by_contra hn
  refine h ?_
  rw [elemOf, PureElement.ofData, dif_neg]
  · rfl
  intro hal
  exact hal.2.2.2.2 (vanishes_iff_generating.2 (Or.inl hn))

/-- An element with both data has both states between. -/
theorem exists_between (hom : o + 3 ≤ m + 2) (ht : 1 ≤ t) (hto : t ≠ o + 1)
    (hd : IsData S g.above g'.above (spreadWt (t - 1) 1 [v]) (spreadGens (t - 1) 1 [b]))
    (h1 : g.1.1.corner = sourceCorner p u) (h2 : g'.1.1.corner = targetCorner p u)
    (hc : Close g.below.1 g'.below.1) :
    (∃ z : TridentGen m k o false, z.above = g'.above ∧ z.1.1.corner = sourceCorner p u) ∧
      ∃ z : TridentGen m k o false, z.above = g.above ∧ z.1.1.corner = targetCorner p u := by
  have hA : countFrom g.above.1 (o + 1) = countFrom g'.above.1 (o + 1) := by
    have h := hd.min_le (o + 1)
    rw [spreadWt_letter ht, if_neg (Ne.symm hto)] at h
    have := abs_nonneg (countFrom g.above.1 (o + 1) - countFrom g'.above.1 (o + 1))
    split_ifs at h
    · omega
    · simpa [sub_eq_zero] using h
  have hA0 := countFrom_eq_succ_add_ind g.above.1 o
  have hA0' := countFrom_eq_succ_add_ind g'.above.1 o
  have hA1 := countFrom_eq_succ_add_ind g.above.1 (o + 1)
  have hA1' := countFrom_eq_succ_add_ind g'.above.1 (o + 1)
  have hb : ∀ (h : TridentGen m k o false) a, a ≤ 1 →
      bit (aboveBits false h.code.2) a = decide (o + a ∈ h.above.1) := fun h a ha => by
    rw [← h.bitsAt_above, bit_bitsAt_of_le o _ ha]
  have hc1 : ∀ h : TridentGen m k o false, (h.1.1.corner = .north → o + 1 ∈ h.above.1) ∧
      (h.1.1.corner = .west → o ∈ h.above.1) := fun h => by
    obtain ⟨e1, e0⟩ := corner_bits h.code h.code_mem
    rw [hb h 1 le_rfl] at e1
    rw [hb h 0 (Nat.zero_le _)] at e0
    exact ⟨fun e => by simpa using e1 e, fun e => by simpa using e0 e⟩
  have hbot : ∀ h : TridentGen m k o false,
      ((h.1.1.corner = .north ∨ h.1.1.corner = .east ∧ o + 1 ∉ h.above.1) → o + 3 ∉ h.below.1) ∧
      ((h.1.1.corner = .west ∨ h.1.1.corner = .south ∧ o ∉ h.above.1) → o ∉ h.below.1) :=
    fun h => by
    obtain ⟨e3, e0⟩ := bit_bottom h.code h.code_mem
    rw [hb h 1 le_rfl, h.bottom_code, bit_bitsAt_of_le o _ le_rfl] at e3
    rw [hb h 0 (Nat.zero_le _), h.bottom_code, bit_bitsAt_of_le o _ (Nat.zero_le _)] at e0
    exact ⟨fun e => by simpa using e3 (e.imp_right fun e' => ⟨e'.1, by simpa using e'.2⟩),
      fun e => by simpa using e0 (e.imp_right fun e' => ⟨e'.1, by simpa using e'.2⟩)⟩
  have habove : countFrom g.below.1 (o + 4) - countFrom g'.below.1 (o + 4) =
      ind g'.above.1 (o + 1) - ind g.above.1 (o + 1) := by
    rw [g.countFrom_below_outside.2 _ le_rfl, g'.countFrom_below_outside.2 _ le_rfl,
      show o + 4 - 2 = o + 1 + 1 by omega]
    linarith
  have hbelow : countFrom g.below.1 o - countFrom g'.below.1 o =
      ind g.above.1 o - ind g'.above.1 o := by
    rw [g.countFrom_below_outside.1 _ le_rfl, g'.countFrom_below_outside.1 _ le_rfl]
    linarith
  have hind : ∀ (s : Finset ℕ) a, (a ∈ s → ind s a = 1) ∧ (a ∉ s → ind s a = 0) := fun s a =>
    ⟨fun h => by simp [ind, h], fun h => by simp [ind, h]⟩
  -- north and east move the upper end, west and south the lower one
  have hE1 : g.1.1.corner = .north → g'.1.1.corner = .east → o + 1 ∈ g'.above.1 := fun e e' => by
    by_contra hn
    rw [(hind _ _).2 hn, (hind _ _).1 ((hc1 g).1 e), show o + 4 = o + 3 + 1 from rfl] at habove
    exact (hbot g).1 (Or.inl e) (gap_neg_imp hc (t := o + 3) (by omega)).1
  have hE2 : g.1.1.corner = .east → g'.1.1.corner = .north → o + 1 ∈ g.above.1 := fun e e' => by
    by_contra hn
    rw [(hind _ _).2 hn, (hind _ _).1 ((hc1 g').1 e'), show o + 4 = o + 3 + 1 from rfl] at habove
    have h3 := countFrom_eq_succ_add_ind g.below.1 (o + 3)
    have h3' := countFrom_eq_succ_add_ind g'.below.1 (o + 3)
    rw [(hind _ _).2 ((hbot g).1 (Or.inr ⟨e, hn⟩))] at h3
    rw [(hind _ _).2 ((hbot g').1 (Or.inl e'))] at h3'
    exact (hbot g).1 (Or.inr ⟨e, hn⟩) (gap_pos_imp hc (t := o + 3) (by omega)).1
  have hW1 : g.1.1.corner = .west → g'.1.1.corner = .south → o ∈ g'.above.1 := fun e e' => by
    by_contra hn
    rw [(hind _ _).2 hn, (hind _ _).1 ((hc1 g).2 e)] at hbelow
    exact (hbot g).2 (Or.inl e) (gap_pos_imp hc (t := o) (by omega)).1
  have hW2 : g.1.1.corner = .south → g'.1.1.corner = .west → o ∈ g.above.1 := fun e e' => by
    by_contra hn
    rw [(hind _ _).2 hn, (hind _ _).1 ((hc1 g').2 e')] at hbelow
    have h0 := countFrom_eq_succ_add_ind g.below.1 o
    have h0' := countFrom_eq_succ_add_ind g'.below.1 o
    rw [(hind _ _).2 ((hbot g).2 (Or.inr ⟨e, hn⟩))] at h0
    rw [(hind _ _).2 ((hbot g').2 (Or.inl e'))] at h0'
    exact (hbot g).2 (Or.inr ⟨e, hn⟩) (gap_neg_imp hc (t := o) (by omega)).1
  have hpair := correction_corners p u
  rw [← h1, ← h2] at hpair ⊢
  constructor
  · refine exists_corner hom g' _ (fun e => ?_) (fun e => ?_)
    all_goals cases u <;> simp only [Bool.false_eq_true, if_true, if_false] at hpair <;>
      rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
    all_goals first
      | exact hE1 e1 e2
      | exact hW1 e1 e2
      | simp [e1] at e
  · refine exists_corner hom g _ (fun e => ?_) (fun e => ?_)
    all_goals cases u <;> simp only [Bool.false_eq_true, if_true, if_false] at hpair <;>
      rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
    all_goals first
      | exact hE2 e1 e2
      | exact hW2 e1 e2
      | simp [e2] at e

/-- A letter before the correction and after it. -/
theorem letter_perturbation_comm (hT : upAt o 3 T = upOut u (decide (o + 1 ∈ S)))
    (hmem : t ∈ S → liftPoint o t ∈ T) (hom : o + 3 ≤ m + 2) (ht : 1 ≤ t) (htm : t ≤ m)
    (hto : t ≠ o + 1) (hd : IsData S x y (spreadWt (t - 1) 1 [v]) (spreadGens (t - 1) 1 [b]))
    (g g' : TridentGen m k o false) :
    (∑ z : TridentGen m k o false,
        (if g.above = x ∧ z.above = y ∧ g.1.1.corner = z.1.1.corner then
          place (liftPoint o t - 1) 1 g.below z.below [v] [b] else 0) * perturbation T p u z g') +
      ∑ z : TridentGen m k o false, perturbation T p u g z *
        (if z.above = x ∧ g'.above = y ∧ z.1.1.corner = g'.1.1.corner then
          place (liftPoint o t - 1) 1 z.below g'.below [v] [b] else 0) = 0 := by
  by_cases hC : g.above = x ∧ g'.above = y ∧ g.1.1.corner = sourceCorner p u ∧
      g'.1.1.corner = targetCorner p u
  swap
  · rw [Finset.sum_eq_zero fun z _ => ?_, Finset.sum_eq_zero fun z _ => ?_, add_zero]
    · unfold perturbation
      split_ifs with e1 e2
      · exact absurd ⟨e1.2.2.trans e2.1, e2.2.1, e1.1, e2.2.2.symm.trans e1.2.1⟩ hC
      all_goals simp
    · unfold perturbation
      split_ifs with e1 e2
      · exact absurd ⟨e1.1, e2.2.2.symm.trans e1.2.1, e1.2.2.trans e2.1, e2.2.1⟩ hC
      all_goals simp
  obtain ⟨rfl, rfl, hg, hg'⟩ := hC
  set W := fun a => spreadWt (liftPoint o t - 1) 1 [v] a + spreadWt o 3 (hWeights u) a
  set V : SliceAlgebra (m + 2) (k + 1) T := elemOf g.below g'.below W
    (spreadGens (liftPoint o t - 1) 1 [b] ∪ spreadGens o 3 (hGens u))
  have hdis : Disjoint (spreadGens (liftPoint o t - 1) 1 [b]) (spreadGens o 3 (hGens u)) := by
    rw [Finset.disjoint_left]
    intro a h h'
    obtain ⟨-, rfl⟩ := (mem_spreadGens_letter (by unfold liftPoint; split_ifs <;> omega) b a).1 h
    obtain ⟨h1, h2, -⟩ := mem_spreadGens.1 h'
    unfold liftPoint at h1 h2
    split_ifs at h1 h2 <;> omega
  have hroute1 : ∀ z : TridentGen m k o false, z.above = g'.above →
      z.1.1.corner = sourceCorner p u →
        place (liftPoint o t - 1) 1 g.below z.below [v] [b] * perturbation T p u z g' = V := by
    intro z hz hzc
    rw [perturbation, if_pos ⟨hzc, hg', hz⟩, place, place,
      (isData_letter hmem ht htm hto (hz.symm ▸ hd) (hg.trans hzc.symm)).elemOf_mul
        (isData_perturb hT hom hzc hg' hz), if_pos hdis]
  have hroute2 : ∀ z : TridentGen m k o false, z.above = g.above →
      z.1.1.corner = targetCorner p u →
        perturbation T p u g z * place (liftPoint o t - 1) 1 z.below g'.below [v] [b] = V := by
    intro z hz hzc
    rw [perturbation, if_pos ⟨hg, hzc, hz.symm⟩, place, place,
      (isData_perturb hT hom hg hzc hz.symm).elemOf_mul
        (isData_letter hmem ht htm hto (hz.symm ▸ hd) (hzc.trans hg'.symm)),
      if_pos hdis.symm, Finset.union_comm]
    simp only [V, W, Nat.add_comm]
  have hsum : ∀ (a : Corner) (s : IdemState m k)
      (F : TridentGen m k o false → SliceAlgebra (m + 2) (k + 1) T),
      (∀ z, F z ≠ 0 → z.above = s ∧ z.1.1.corner = a) →
      (∀ z : TridentGen m k o false, z.above = s → z.1.1.corner = a → F z = V) →
      (V ≠ 0 → ∃ z : TridentGen m k o false, z.above = s ∧ z.1.1.corner = a) → ∑ z, F z = V := by
    intro a s F hF hV hex
    by_cases he : ∃ z : TridentGen m k o false, z.above = s ∧ z.1.1.corner = a
    · obtain ⟨z, hz, hza⟩ := he
      rw [Finset.sum_eq_single z (fun z' _ hne => ?_) (by simp), hV z hz hza]
      by_contra h
      obtain ⟨h1, h2⟩ := hF z' h
      exact hne (TridentGen.eq_of_corner (h2.trans hza.symm) (h1.trans hz.symm))
    · rw [show V = 0 from by_contra fun e => he (hex e)]
      exact Finset.sum_eq_zero fun z _ => by_contra fun e => he ⟨z, hF z e⟩
  have hclose : V ≠ 0 → Close g.below.1 g'.below.1 := fun h => close_of_elemOf_ne_zero h
  rw [hsum (sourceCorner p u) g'.above _ (fun z hz => ?_) (fun z hz hza => ?_)
      fun h => (exists_between hom ht hto hd hg hg' (hclose h)).1,
    hsum (targetCorner p u) g.above _ (fun z hz => ?_) (fun z hz hza => ?_)
      fun h => (exists_between hom ht hto hd hg hg' (hclose h)).2, ZModModule.add_self]
  · unfold perturbation at hz
    split_ifs at hz with e1 e2 e2
    · exact ⟨e2.1, e1.2.1⟩
    all_goals simp at hz
  · rw [if_pos ⟨hz, rfl, hza.trans hg'.symm⟩]
    exact hroute2 z hz hza
  · unfold perturbation at hz
    split_ifs at hz with e1 e2 e2
    · exact ⟨e1.2.1, e2.1⟩
    all_goals simp at hz
  · rw [if_pos ⟨rfl, hz, hg.trans hza.symm⟩]
    exact hroute1 z hz hza

end BorderedKnot.TridentWindow
