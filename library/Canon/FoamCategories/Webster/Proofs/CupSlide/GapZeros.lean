import Canon.FoamCategories.Webster.Proofs.CupSlide.GapValues
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepMaps

/-!
# Crossings that vanish below the middle arrangements at a gap

A crossing away from the gap of two red strands, or of a position with none after it, vanishes
below the middle arrangements at the gap, as it does below the arrangement itself.

## Main statements

* `FloerLinks.Webster.RedStrip.crossPos_mul_gapIdem_eq_zero`: the crossing vanishes.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.RedStrip

open KLR KLR.StendhalTriple
open scoped Classical

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam : Fin l → I → ℕ} {ν g : Multiset I} {W : List (Option I)} {P p : ℕ}

/-- **A crossing away from the gap that has no two strands that may cross there** vanishes below
the middle arrangements at the gap. -/
theorem crossPos_mul_gapIdem_eq_zero (hP : P ≤ W.length) (hp : p + 1 ≠ P)
    (h : W.length ≤ p + 1 ∨ W[p]? = some none ∧ W[p + 1]? = some none) :
    crossPos (ν := ν) Q lam (boxShiftPos P (Multiset.card g) p) * gapIdem Q lam g W P = 0 := by
  simp only [gapIdem_eq_sum]
  refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun L _ => ?_)
  by_cases hs : ∃ s : StendhalTriple lam ν, s.word = insertWord W P (boxWord (List.ofFn L.1))
  · obtain ⟨s, hs⟩ := hs
    have hX : (boxWord (List.ofFn L.1)).length = Multiset.card g + 2 := by simp
    have hb : boxShiftPos P (Multiset.card g) (p + 1) =
        boxShiftPos P (Multiset.card g) p + 1 := by
      simp only [boxShiftPos]
      split_ifs <;> omega
    rw [← hs, idemWord_word]
    refine crossPos_mul_idem_eq_zero s (h.imp (fun h => ?_) fun h => ?_)
    · rw [hs, insertWord]
      simp only [List.length_append, List.length_take, List.length_drop, hX, boxShiftPos]
      split_ifs <;> omega
    · rw [hs, ← hb, getElem?_insertWord hP hX, getElem?_insertWord hP hX]
      exact h
  · rw [idemWord_eq_zero (not_exists.1 hs), mul_zero]

end FloerLinks.Webster.RedStrip

end
