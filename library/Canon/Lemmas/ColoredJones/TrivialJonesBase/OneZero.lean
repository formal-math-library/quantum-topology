/-
The coloured Jones polynomial for the colour `2` of the braid word `P σ₄ σ₅⁻¹ S` on eight strands.
-/
import Canon.Lemmas.Braid.TrivialJonesWords
import Canon.Lemmas.LinkPoly.JonesBraidChunks

/-!
# A base value for the braid words with the Jones polynomial of an unlink

The coloured Jones polynomial for the colour `2` of the word `P σ₄ σ₅⁻¹ S` on eight strands, one
of the four words `Braid.TrivialJones.coreWord a b` with `a, b ∈ {0, 1}`, is `T² + T⁻²`.  The
value is found by the evaluation of the broken trace on lists of integers
(`Braid.normalized_two_eq`): the kernel computes the list of coefficients of the word, in eight
partial sums (`Braid.JonesEval.coeffs_eight_eq`).  Each of the four words has a file of its own,
and each partial sum a step of its own, to bound the time and the memory of one file.
-/

open LaurentPolynomial

namespace Braid

namespace TrivialJones

open JonesEval

/-- The coloured Jones polynomial for the colour `2` of the word `P σ₄ σ₅⁻¹ S` is `T² + T⁻²`. -/
theorem normalized_two_coreWord_one_zero :
    ColoredJones.normalized 2 8 (coreWord 1 0) = T 2 + T (-2) := by
  have h₀ : chunk 8 (letters (coreWord 1 0)) [false, false, false, false] 4 =
      List.replicate 38 0 ++ [-1, 0, 2, 0, -1, 0, 0, 0, 2, 0, -1, 0, 1, 0, 0, 0, 0] := by
    decide +kernel
  have h₁ : chunk 8 (letters (coreWord 1 0)) [false, false, false, true] 4 =
      List.replicate 38 0 ++ [1, 0, -2, 0, 1, 0, 1, 0, -3, 0, 2, 0, 0, 0, -1, 0, 1, 0, 0] := by
    decide +kernel
  have h₂ : chunk 8 (letters (coreWord 1 0)) [false, false, true, false] 4 =
      List.replicate 40 0 ++ [-1, 0, 3, 0, -3, 0, 1, 0, 2, 0, -3, 0, 2, 0, -1, 0, 0] := by
    decide +kernel
  have h₃ : chunk 8 (letters (coreWord 1 0)) [false, false, true, true] 4 =
      List.replicate 40 0 ++ [1, 0, -2, 0, 2, 0, 0, 0, -2, 0, 2, 0, -1, 0, 0, 0, 0] := by
    decide +kernel
  have h₄ : chunk 8 (letters (coreWord 1 0)) [false, true, false, false] 4 =
      List.replicate 40 0 ++ [-1, 0, 2, 0, -3, 0, 1, 0, 2, 0, -2, 0, 2, 0, -1, 0, 0, 0, 0] := by
    decide +kernel
  have h₅ : chunk 8 (letters (coreWord 1 0)) [false, true, false, true] 4 =
      List.replicate 40 0 ++ [1, 0, -3, 0, 3, 0, 1, 0, -5, 0, 4, 0, -1, 0, -1, 0, 2, 0, -1, 0,
        0] := by
    decide +kernel
  have h₆ : chunk 8 (letters (coreWord 1 0)) [false, true, true, false] 4 =
      List.replicate 42 0 ++ [-1, 0, 3, 0, -5, 0, 4, 0, 1, 0, -4, 0, 4, 0, -3, 0, 1, 0, 0] := by
    decide +kernel
  have h₇ : chunk 8 (letters (coreWord 1 0)) [false, true, true, true] 4 =
      List.replicate 42 0 ++ [1, 0, -3, 0, 3, 0, -1, 0, -2, 0, 3, 0, -2, 0, 1, 0, 0, 0, 0] := by
    decide +kernel
  have hc : coeffs (7 + 1) (letters (coreWord 1 0)) =
      List.replicate 48 0 ++ [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    rw [show (7 + 1 : ℕ) = 8 from rfl, coeffs_eight_eq, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
    decide +kernel
  have hs : degShift 7 (letters (coreWord 1 0)) = -49 := by
    decide +kernel
  refine (normalized_two_eq 7 (coreWord 1 0)).trans ?_
  rw [hc, hs, T_mul_interp_replicate_append]
  simp only [T_mul_interp_cons, T_mul_interp_nil, map_zero, zero_mul, zero_add, add_zero,
    map_one, one_mul]
  simp only [Nat.cast_ofNat, Int.reduceAdd, Int.reduceMul, Int.reduceNeg]
  exact add_comm _ _

end TrivialJones

end Braid
