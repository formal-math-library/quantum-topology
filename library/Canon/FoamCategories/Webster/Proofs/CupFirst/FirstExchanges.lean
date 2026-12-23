/-
A crossing passes a cup or a cap on the first two ends.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.CapExchange
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossingExchange

/-!
# A crossing passes a cup or a cap on the first two ends

Along a reduced word of the longest element a crossing that avoids a cup or a cap at the left end
of a row passes it, given upper resolutions for all blocks (Webster, proof of Theorem 8.6).

## Main statements

* `FloerLinks.Webster.hasFirstCrossingCup`
* `FloerLinks.Webster.hasFirstCrossingCap`
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

/-- **A crossing passes a distant cup on the first two ends.** -/
theorem hasFirstCrossingCup (hw : C.IsLongestWord w)
    (hres : ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν) :
    HasFirstCrossingCup C k Q w D :=
  hasFirstCrossingCup_of_exchange hres hw fun lam j i i' ν hj hi hd e eν =>
    CupFirst.productsAgree_crossing_cup_front C Q D w hw lam j i i' ν hj hi hd e eν

/-- **A crossing passes a distant cap on the first two ends.** -/
theorem hasFirstCrossingCap (hw : C.IsLongestWord w)
    (hres : ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν) :
    HasFirstCrossingCap C k Q w D :=
  hasFirstCrossingCap_of_cupExchange hw hres fun lam j i i' ν hj hi hd e eν =>
    CupFirst.productsAgree_crossing_cup_front C Q D w hw lam j i i' ν hj hi hd e eν

end FloerLinks.Webster

end
