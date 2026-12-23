/-
Reversing the orientations of a stratified complex twice.
-/
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# Reversing twice

## Main result

* `DefectTQFT.reverse_reverse_eq`: reversing twice gives the complex back.
-/

universe u

namespace DefectTQFT

open StratifiedComplex

/-- Reversing twice gives the complex back. -/
theorem reverse_reverse_eq {n c : ℕ} {L : Fin (n + 1) → Type u}
    (K : StratifiedComplex L c) : K.reverse.reverse = K := by
  refine StratifiedComplex.ext rfl (funext fun s => ?_)
  by_cases h : K.IsTop s
  · rw [orient_reverse (isTop_reverse.2 h), orient_reverse h, neg_neg]
  · exact ((K.reverse.reverse.orient_eq_one s fun x hx hc => h ⟨x, hx, hc⟩).trans
      (K.orient_eq_one s fun x hx hc => h ⟨x, hx, hc⟩).symm)

end DefectTQFT
