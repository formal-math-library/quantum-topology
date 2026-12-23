/-
Realisable terms of matrices of a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.Realise
import Canon.Lemmas.BorderedKnot.Duality.Isomorphism
import Canon.Lemmas.BorderedKnot.Duality.Realisable

/-!
# Realisable terms in a window

Whether a term of a matrix of a window has a stuck point in the algebra of the complementary
states is computed in the window.  A matrix without such a term is supported on the realisable
dual basis in every slice.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.Frame.isSupportedBlock_real`: support of a matrix of a window.
-/

open scoped TensorProduct

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra DD Duality

/-- Whether the interval `a` is reached from the point `t` through monomial weights two or
more. -/
def isReached (w : ℕ) (T : List ℕ) (J : List Bool) (t a : ℕ) : Bool :=
  (List.range (w + 1)).all fun u =>
    !((decide (t < u) && decide (u ≤ a)) || (decide (a < u) && decide (u < t))) ||
      decide (2 ≤ monomial T J u)

/-- Whether the point `t` is stuck in the data of an element between two states. -/
def isStuckAt (w : ℕ) (up x y : List Bool) (T : List ℕ) (J : List Bool) (t : ℕ) : Bool :=
  genAt up t && decide (2 ≤ wtAt T t) && decide (count w x t = count w y t) &&
    (List.range (w + 1)).all fun a => !isReached w T J t a || (bit x a && bit y a)

/-- Whether no term of a matrix has a stuck point in the complementary algebra. -/
def isFreeTab (w : ℕ) (upB : List Bool) (G H : List Gen) (X : Tab) : Bool :=
  (List.range G.length).all fun i => (rowAt X i).all fun t => (List.range w).all fun s =>
    !isStuckAt w upB (complBits w (genNum G i).top) (complBits w (genNum H t.1).top) t.2.wt'
      t.2.gens' (s + 1)

namespace Frame

variable {m k o w : ℕ} {S S₂ : Finset ℕ} {upA upB : List Bool} {G H : List Gen}

/-- A term without stuck points in the window has none in the slice. -/
theorem not_isStuck_of_place (hle : o + w ≤ m) {x y : IdemState m k}
    (hxy : SameOutside o w x.1 y.1) {T : List ℕ} {J : List Bool}
    (hd : IsData (Finset.Icc 1 m \ S) x.compl y.compl (spreadWt o w T) (spreadGens o w J))
    (hfree : ∀ s < w, isStuckAt w (upAt o w (Finset.Icc 1 m \ S)) (complBits w (bitsAt o w x.1))
      (complBits w (bitsAt o w y.1)) T J (s + 1) = false)
    {p : DualElement m k S}
    (hp : coeff (place o w x.compl y.compl T J : DualAlgebra m k S) p ≠ 0) :
    p.left = x.compl ∧ p.right = y.compl ∧ ∀ t, ¬ IsStuck p t := by
  obtain ⟨hl, hr, hW, hJ⟩ := PureElement.data_of_ofData (coeff_ofOption_eq_one hp).2
  have hT : ∀ t, p.totalWeight t = spreadWt o w T t := fun t => by
    have h1 := hd.min_le t
    have := abs_nonneg (countFrom x.compl.1 t - countFrom y.compl.1 t)
    simp only [PureElement.totalWeight, hW, hJ]
    split_ifs at h1 ⊢ <;> omega
  refine ⟨hl, hr, fun t hs => ?_⟩
  have h2 := hs.two_le
  rw [hT, spreadWt] at h2
  split_ifs at h2 with ht
  swap
  · omega
  obtain ⟨s, rfl⟩ : ∃ s, t = o + (s + 1) := ⟨t - o - 1, by omega⟩
  rw [Nat.add_sub_cancel_left] at h2
  have hsame : SameOutside o w x.compl.1 y.compl.1 := sameOutside_compl hxy
  refine Bool.eq_false_iff.1 (hfree s (by omega)) ?_
  rw [← bitsAt_compl hle, ← bitsAt_compl hle]
  simp only [isStuckAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', bit_bitsAt]
  refine ⟨⟨⟨?_, h2⟩, ?_⟩, fun a ha => ?_⟩
  · rw [genAt_upAt (by omega) (by omega)]
    exact decide_eq_true hs.mem
  · have hg := hsame.gap_eq (show s + 1 ≤ w + 1 by omega)
    have := hs.gap
    rw [hl, hr] at this
    show count w (bitsAt o w x.compl.1) (s + 1) = count w (bitsAt o w y.compl.1) (s + 1)
    omega
  · by_cases hreach : isReached w T J (s + 1) a = true
    swap
    · exact Or.inl (Bool.eq_false_iff.2 hreach)
    simp only [isReached, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq,
      decide_eq_false_iff_not] at hreach
    have hmono : ∀ u, 1 ≤ u → u ≤ w → 2 ≤ monomial T J u → 2 ≤ p.weight (o + u) :=
      fun u h1 h2 h3 => by
      simp only [monomial] at h3
      simp only [hW, spreadWt, show o < o + u ∧ o + u ≤ o + w by omega, and_self, if_true,
        Nat.add_sub_cancel_left, mem_spreadGens]
      by_cases hg : genAt J u = true <;> simp [hg] at h3 ⊢ <;> omega
    have hc : Connected m p.weight (o + (s + 1)) (o + a) := by
      refine ⟨by omega, fun u h1 h2 => ?_, fun u h1 h2 => ?_⟩
      · obtain ⟨v, rfl⟩ : ∃ v, u = o + v := ⟨u - o, by omega⟩
        rcases hreach v (by omega) with h | h
        · exact absurd (show v ≤ a by omega) (h.1 (by omega))
        · exact hmono v (by omega) (by omega) h
      · obtain ⟨v, rfl⟩ : ∃ v, u = o + v := ⟨u - o, by omega⟩
        rcases hreach v (by omega) with h | h
        · exact absurd (show v < s + 1 by omega) (h.2 (by omega))
        · exact hmono v (by omega) (by omega) h
    obtain ⟨e1, e2⟩ := hs.occupied (o + a) hc
    rw [hl] at e1
    rw [hr] at e2
    refine Or.inr ⟨⟨by omega, ?_⟩, by omega, ?_⟩
    · by_contra h
      have : ind x.compl.1 (o + a) = 0 := if_neg h
      omega
    · by_contra h
      have : ind y.compl.1 (o + a) = 0 := if_neg h
      omega

variable {P Q : DAOperations m k S₂ m k S} {R : Retraction m k S (DualBasis m k S)}

/-- A matrix of a window without stuck terms is supported. -/
theorem isSupportedBlock_real (hstart : R.start = DualBasis.start)
    (hstop : R.stop = DualBasis.stop) (FP : Frame m k o w G P.Gen) (FQ : Frame m k o w H Q.Gen)
    (hP : ∀ z, FP.top z = P.right z) (hQ : ∀ z, FQ.top z = Q.right z)
    (hs : Sees o w S₂ m S upA upB) {X : Tab} (hX : isTab w upA upB G H X = true)
    (hfree : isFreeTab w upB G H X = true) :
    IsSupportedBlock R (FP.real FQ X : TensorBlock P Q) := by
  classical
  intro g h p hne
  simp only [Frame.real] at hne
  split_ifs at hne with hgh
  swap
  · exact absurd (map_zero _) hne
  rw [map_list_sum, List.map_map] at hne
  obtain ⟨t, ht, htne⟩ : ∃ t ∈ rowAt X (FP.num g),
      sliceTensor p (FP.termValue FQ g h t : Coef m k S₂ S) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (List.sum_eq_zero fun v hv => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
      exact hall t ht)
  obtain ⟨-, hsurv⟩ := of_isTab hX g t ht
  simp only [termValue] at htne
  split_ifs at htne with hh
  swap
  · exact absurd (map_zero _) htne
  rw [sliceTensor_tmul] at htne
  rw [← hh] at hsurv
  obtain ⟨-, dB⟩ := isData_of_survives hs hgh hsurv
  have hfree' : ∀ s < w, isStuckAt w (upAt o w (Finset.Icc 1 m \ S))
      (complBits w (bitsAt o w (FP.top g).1)) (complBits w (bitsAt o w (FQ.top h).1)) t.2.wt'
        t.2.gens' (s + 1) = false := fun s hsw => by
    simp only [isFreeTab, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hfree
    have := hfree _ (FP.num_lt g) t ht s hsw
    rwa [← hh, genNum_num, genNum_num, hs.compl] at this
  obtain ⟨hl, hr, hns⟩ := not_isStuck_of_place hs.le hgh dB hfree' (left_ne_zero_of_smul htne)
  exact ⟨⟨FP.top g, FQ.top h, p, hl, hr, exists_word_of_not_isStuck hl hr hns⟩, rfl,
    by rw [hstart]; exact hP g, by rw [hstop]; exact hQ h⟩

end Frame

end BorderedKnot.DDWindow
