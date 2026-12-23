/-
The framings, the corners and the signature of a chain give a Dedekind sum.
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.ChainSign
import Canon.Lemmas.NumberTheory.DedekindReciprocity

/-!
# The phase of a chain

For a list of framings with no vanishing continuant, first column `(P, Q)` and corner `R`, the sum
of the framings plus `(Q - R) / P` less three times the signature is twelve times the Dedekind sum
of `sgn P * Q` and `|P|`.  So the phase `R / P - ∑ a + 3 σ` left by a chain and its framing
correction is `Q / P - 12 s(Q, P)`.

## Main results

* `ChernSimons.chain_framing_phase`
-/

noncomputable section

open Canon Matrix
open WRT (chainSign chainMatrix_cons det_chainMatrix_eq_one)

namespace ChernSimons

/-- **The phase of a chain is a Dedekind sum.** -/
theorem chain_framing_phase : ∀ {cs : List ℤ}, (∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0) →
    (cs.sum : ℚ) + ((chainMatrix cs 1 0 : ℚ) - chainMatrix cs 0 1) / chainMatrix cs 0 0 -
        3 * (chainSign cs : ℚ) =
      12 * dedekindSum (Int.sign (chainMatrix cs 0 0) * chainMatrix cs 1 0)
        (chainMatrix cs 0 0).natAbs
  | [], _ => by simp [show chainMatrix ([] : List ℤ) = 1 from rfl, chainSign, dedekindSum]
  | c :: cs, h => by
    obtain ⟨h₁, h₂, h₃, -⟩ := chainMatrix_cons c cs
    have ih := chain_framing_phase (cs := cs) fun t ht => h t (ht.trans (List.suffix_cons c cs))
    have hP'0 := h _ (List.suffix_refl _)
    have hP0 := h cs (List.suffix_cons c cs)
    have hdet := det_chainMatrix_eq_one cs
    rw [det_fin_two] at hdet
    rw [chainSign, h₁, h₂, h₃]
    rw [h₁] at hP'0
    set P := chainMatrix cs 0 0
    set Q := chainMatrix cs 1 0
    set R := chainMatrix cs 0 1
    set S := chainMatrix cs 1 1
    have hcop : IsCoprime (c * P - Q) P := ⟨R, S - c * R, by linear_combination hdet⟩
    have hrec := dedekindSum_sign_reciprocity hP'0 hP0 hcop
    have hflip : dedekindSum (Int.sign P * (c * P - Q)) P.natAbs =
        -dedekindSum (Int.sign P * Q) P.natAbs := by
      rw [← dedekindSum_neg, show Int.sign P * (c * P - Q) =
        -(Int.sign P * Q) + c * (P.natAbs : ℤ) from by
          rw [Int.natCast_natAbs, ← Int.sign_mul_self_eq_abs]; ring, dedekindSum_add_intCast_mul]
    rw [hflip] at hrec
    have hP'q : ((c : ℚ) * P - Q) ≠ 0 := by exact_mod_cast hP'0
    have hPq : (P : ℚ) ≠ 0 := Int.cast_ne_zero.2 hP0
    have hdq : (P : ℚ) * S - R * Q = 1 := by exact_mod_cast hdet
    have key : (c : ℚ) + ((P : ℚ) - ((c : ℚ) * R - S)) / (c * P - Q) - ((Q : ℚ) - R) / P =
        ((c : ℚ) * P - Q) / P + (P : ℚ) / (c * P - Q) + 1 / (((c : ℚ) * P - Q) * P) := by
      have : (P : ℚ) * c - Q ≠ 0 := by rwa [mul_comm]
      field_simp
      linear_combination hdq
    rw [List.sum_cons]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul] at hrec ⊢
    linear_combination key + ih + (1 : ℚ) * hrec.symm

end ChernSimons

end
