import Canon.Complexity.Encoding
import Canon.Lemmas.Complexity.Words

/-!
# The word of a list of natural numbers determines the list

The binary numerals `Complexity.binaryNat` of two natural numbers agree only if the numbers do,
and so do the words `Complexity.natListCode` of two lists of natural numbers, in which every
numeral is followed by a comma.

## Main results

* `Complexity.binaryNat_inj`: the numeral determines the number;
* `Complexity.natListCode_inj`: the word determines the list.
-/

namespace Complexity

open Computability

/-- The binary numerals of two natural numbers agree only if the numbers do. -/
theorem binaryNat_inj {m n : ℕ} : binaryNat m = binaryNat n ↔ m = n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have bits : ∀ {a b : ℕ}, a.bits = b.bits → a = b := fun {a b} hab => by
    rw [← decode_encodeNat a, ← decode_encodeNat b, encodeNat_eq_bits, encodeNat_eq_bits, hab]
  have key : ∀ k : ℕ, k.bits.map Γ'.bit ≠ [Γ'.bit false] := by
    intro k h
    have h1 : k.bits = [false] := by
      have := congrArg (List.filterMap fun c => match c with
        | Γ'.bit b => some b
        | _ => none) h
      simpa [List.filterMap_map] using this
    have h2 : k = 2 := by
      rw [← decode_encodeNat k, encodeNat_eq_bits, h1]
      decide
    rw [h2, Nat.bit0_bits 1 one_ne_zero] at h1
    simp at h1
  unfold binaryNat at h
  split_ifs at h with hm hn hn
  · rw [hm, hn]
  · exact absurd (by simpa using congrArg List.reverse h.symm) (key n)
  · exact absurd (by simpa using congrArg List.reverse h) (key m)
  · exact bits ((List.map_injective_iff.2 fun a b hab => by injection hab)
      (List.reverse_injective h))

/-- The words of two lists of natural numbers agree only if the lists do. -/
theorem natListCode_inj {l l' : List ℕ} : natListCode l = natListCode l' ↔ l = l' :=
  (List.flatMap_append_singleton_injective binaryNat Γ'.comma (fun _ _ h => binaryNat_inj.1 h)
    fun n => by unfold binaryNat; split_ifs <;> simp).eq_iff

end Complexity
