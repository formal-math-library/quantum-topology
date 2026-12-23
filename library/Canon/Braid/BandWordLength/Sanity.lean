import Canon.Braid.BandWordLength
import Canon.Braid.BandWord
import Canon.Lemmas.Braid.Band
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the word length and the identity word

The length of the identity word, of one-letter words, of concatenations and of inverse words;
the identity word as the only word of length zero; the words of the defining relations on three
strands, which have equal lengths and equal braids; two freely reduced words of lengths three and
one with the same braid; the number of words of length two on three strands; words that are not
freely reduced and the comparison with the norm of the free group; a freely reduced word of
length four with trivial braid.
-/

namespace Braid

namespace BandWordLengthSanity

/-- The braid represented by a word in the band generators and their inverses: the product of
its letters, through `Braid.bandMk`. -/
def braidOf {n : ℕ} (W : List (BandIndex n × Bool)) : BraidGroup n :=
  bandMk n (FreeGroup.mk (W.map fun l => (l.1.val, l.2)))

theorem braidOf_append {n : ℕ} (W V : List (BandIndex n × Bool)) :
    braidOf (W ++ V) = braidOf W * braidOf V := by
  simp [braidOf, ← FreeGroup.mul_mk]

theorem braidOf_pos {n : ℕ} (a : BandIndex n) : braidOf [(a, true)] = band a.val.1 a.val.2 :=
  FreeGroup.lift_apply_of

theorem braidOf_neg {n : ℕ} (a : BandIndex n) :
    braidOf [(a, false)] = (band a.val.1 a.val.2)⁻¹ := by
  have h : FreeGroup.mk [(a.val, false)] = (FreeGroup.of a.val)⁻¹ := rfl
  change bandMk n (FreeGroup.mk [(a.val, false)]) = _
  rw [h, map_inv]
  exact congrArg _ FreeGroup.lift_apply_of

/-- The letter `a_{21}` on three strands (strands numbered from 0). -/
def a21 : BandIndex 3 := ⟨(1, 0), by decide⟩

/-- The letter `a_{31}` on three strands. -/
def a31 : BandIndex 3 := ⟨(2, 0), by decide⟩

/-- The letter `a_{32}` on three strands. -/
def a32 : BandIndex 3 := ⟨(2, 1), by decide⟩

/-- The letter `a_{21}` on four strands. -/
def b21 : BandIndex 4 := ⟨(1, 0), by decide⟩

/-- The letter `a_{43}` on four strands. -/
def b43 : BandIndex 4 := ⟨(3, 2), by decide⟩

section Values

/-- Value. The identity word has word length zero. -/
theorem bandWordLength_identityBandWord (n : ℕ) : bandWordLength (identityBandWord n) = 0 :=
  rfl

/-- Property. The identity word is the only word of length zero. -/
theorem bandWordLength_eq_zero_iff {n : ℕ} (W : List (BandIndex n × Bool)) :
    bandWordLength W = 0 ↔ W = identityBandWord n :=
  List.length_eq_zero_iff

/-- Value. A word with one letter, a band generator or the inverse of one, has length one. -/
theorem bandWordLength_singleton {n : ℕ} (l : BandIndex n × Bool) : bandWordLength [l] = 1 :=
  rfl

/-- Property. Each further letter adds one to the word length. -/
theorem bandWordLength_cons {n : ℕ} (l : BandIndex n × Bool) (W : List (BandIndex n × Bool)) :
    bandWordLength (l :: W) = bandWordLength W + 1 :=
  rfl

/-- Property. The word length of a concatenation is the sum of the word lengths. -/
theorem bandWordLength_append {n : ℕ} (W V : List (BandIndex n × Bool)) :
    bandWordLength (W ++ V) = bandWordLength W + bandWordLength V :=
  List.length_append

/-- Property. The inverse word, with the letters in the opposite order and each one inverted,
has the same word length. -/
theorem bandWordLength_invRev {n : ℕ} (W : List (BandIndex n × Bool)) :
    bandWordLength (FreeGroup.invRev W) = bandWordLength W :=
  FreeGroup.invRev_length

/-- Value. On three strands there are three band generators, hence six letters and thirty-six
words of length two. -/
theorem card_bandWordLength_eq_two :
    Nat.card {W : List (BandIndex 3 × Bool) // bandWordLength W = 2} = 36 := by
  have h : Fintype.card (BandIndex 3) = 3 := by decide
  change Nat.card (List.Vector (BandIndex 3 × Bool) 2) = 36
  rw [Nat.card_eq_fintype_card, card_vector, Fintype.card_prod, h, Fintype.card_bool]
  rfl

end Values

section Braids

/-- Example. The identity word is freely reduced and represents the trivial braid. -/
theorem identityBandWord_isReduced_and_braidOf (n : ℕ) :
    FreeGroup.IsReduced (identityBandWord n) ∧ braidOf (identityBandWord n) = 1 :=
  ⟨FreeGroup.IsReduced.nil, map_one _⟩

/-- Example. The three words `a_{32} a_{21}`, `a_{31} a_{32}` and `a_{21} a_{31}` of the second
defining relation on three strands have word length two, and they represent the same braid. -/
theorem bandWordLength_relation_words :
    bandWordLength [(a32, true), (a21, true)] = 2 ∧
      bandWordLength [(a31, true), (a32, true)] = 2 ∧
      bandWordLength [(a21, true), (a31, true)] = 2 ∧
      braidOf [(a32, true), (a21, true)] = braidOf [(a31, true), (a32, true)] ∧
      braidOf [(a31, true), (a32, true)] = braidOf [(a21, true), (a31, true)] := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · have h := band_mul_band (n := 3) (t := 2) (s := 1) (r := 0) (by decide) (by decide)
    rw [show [(a32, true), (a21, true)] = [(a32, true)] ++ [(a21, true)] from rfl,
      show [(a31, true), (a32, true)] = [(a31, true)] ++ [(a32, true)] from rfl,
      braidOf_append, braidOf_append, braidOf_pos, braidOf_pos, braidOf_pos]
    exact h
  · have h := band_mul_band' (n := 3) (t := 2) (s := 1) (r := 0) (by decide) (by decide)
    rw [show [(a31, true), (a32, true)] = [(a31, true)] ++ [(a32, true)] from rfl,
      show [(a21, true), (a31, true)] = [(a21, true)] ++ [(a31, true)] from rfl,
      braidOf_append, braidOf_append, braidOf_pos, braidOf_pos, braidOf_pos]
    exact h

/-- Example. The word length belongs to the word and not to its braid: on three strands the
freely reduced words `a_{32} a_{21} a_{32}⁻¹`, of length three, and `a_{31}`, of length one,
represent the same braid. -/
theorem bandWordLength_ne_of_braidOf_eq :
    FreeGroup.IsReduced [(a32, true), (a21, true), (a32, false)] ∧
      bandWordLength [(a32, true), (a21, true), (a32, false)] = 3 ∧
      bandWordLength [(a31, true)] = 1 ∧
      braidOf [(a32, true), (a21, true), (a32, false)] = braidOf [(a31, true)] := by
  refine ⟨FreeGroup.isReduced_iff_reduce_eq.2 (by decide), rfl, rfl, ?_⟩
  have h := band_mul_band (n := 3) (t := 2) (s := 1) (r := 0) (by decide) (by decide)
  rw [show [(a32, true), (a21, true), (a32, false)] =
      [(a32, true)] ++ ([(a21, true)] ++ [(a32, false)]) from rfl,
    braidOf_append, braidOf_append, braidOf_pos, braidOf_pos, braidOf_pos, braidOf_neg]
  change band 2 1 * (band 1 0 * (band 2 1)⁻¹) = band 2 0
  rw [← mul_assoc, h, mul_inv_cancel_right]

/-- Example. The identity word is not the only freely reduced word with trivial braid: on four
strands the commutator word `a_{43} a_{21} a_{43}⁻¹ a_{21}⁻¹` is freely reduced of length four,
and its braid is trivial by the first defining relation. -/
theorem bandWordLength_commutator_word :
    FreeGroup.IsReduced [(b43, true), (b21, true), (b43, false), (b21, false)] ∧
      bandWordLength [(b43, true), (b21, true), (b43, false), (b21, false)] = 4 ∧
      braidOf [(b43, true), (b21, true), (b43, false), (b21, false)] = 1 := by
  refine ⟨FreeGroup.isReduced_iff_reduce_eq.2 (by decide), rfl, ?_⟩
  have h : Commute (band (n := 4) 3 2) (band 1 0) :=
    band_commute (by decide) (by decide) (by decide)
  rw [show [(b43, true), (b21, true), (b43, false), (b21, false)] =
      [(b43, true)] ++ ([(b21, true)] ++ ([(b43, false)] ++ [(b21, false)])) from rfl,
    braidOf_append, braidOf_append, braidOf_append, braidOf_pos, braidOf_pos, braidOf_neg,
    braidOf_neg]
  change band 3 2 * (band 1 0 * ((band 3 2)⁻¹ * (band 1 0)⁻¹)) = 1
  rw [← mul_assoc, h.eq, mul_assoc, ← mul_assoc (band 3 2), mul_inv_cancel, one_mul,
    mul_inv_cancel]

end Braids

section Reduction

/-- Convention. Every letter is counted, also in a word that is not freely reduced: the word
`a_{21} a_{21}⁻¹` is not freely reduced and has two letters, while its free reduction is the
identity word. -/
theorem bandWordLength_not_reduced :
    ¬ FreeGroup.IsReduced [(a21, true), (a21, false)] ∧
      bandWordLength [(a21, true), (a21, false)] = 2 ∧
      FreeGroup.reduce [(a21, true), (a21, false)] = identityBandWord 3 := by
  refine ⟨fun h => ?_, rfl, by decide⟩
  exact absurd (FreeGroup.isReduced_iff_reduce_eq.1 h) (by decide)

/-- Property. Free reduction does not lengthen a word. -/
theorem bandWordLength_reduce_le {n : ℕ} (W : List (BandIndex n × Bool)) :
    bandWordLength (FreeGroup.reduce W) ≤ bandWordLength W :=
  FreeGroup.reduce.red.length_le

/-- Property. For a freely reduced word, the case of the source, the word length is the norm of
the element of the free group on the band generators that the word represents. -/
theorem bandWordLength_eq_norm {n : ℕ} (W : List (BandIndex n × Bool))
    (h : FreeGroup.IsReduced W) : bandWordLength W = (FreeGroup.mk W).norm := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, h.reduce_eq]
  rfl

end Reduction

end BandWordLengthSanity

end Braid
