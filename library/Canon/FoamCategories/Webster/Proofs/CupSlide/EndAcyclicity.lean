/-
A cup at an end of a row against permutations that keep the order of its pair.
-/
import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.FoamCategories.Webster.Proofs.CupFirst.InducedBridge
import Canon.FoamCategories.Webster.Proofs.CupLast.EndAcyclic
import Canon.FoamCategories.Webster.Proofs.CupLast.InducedBridge
import Canon.Lemmas.FloerLinks.Webster.Moves.SlideFrames

/-!
# The cups at the two ends have no higher `Tor` against orders that keep their pair

A cup at the first or at the last place is induced from its box, so it has no higher `Tor` against
the bimodule of a permutation that keeps the order of its pair.

## Main statements

* `FloerLinks.Webster.hasEndAcyclicity`: the vanishing at the two ends.
-/

noncomputable section

universe u v

open scoped Classical

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (finP)
open FloerLinks.Webster.RedKLR

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
  tensorLeftModule tensorRightModule

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

/-- **The cups at the two ends have no higher `Tor` against orders that keep their pair.** -/
theorem hasEndAcyclicity (hw : C.IsLongestWord w) : HasEndAcyclicity C Q w D := by
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable _ := Subsingleton.elim _ _
  intro l lam j π hj hπ hdual ν
  have hQ : IsParameterPolynomials C Q := Fact.out
  have hν : Finsupp.toMultiset ν.toFinsupp = ν := Multiset.toFinsupp_toMultiset _
  rcases hj with hj | hj
  · obtain rfl : j = (0 : Fin (l + 1)) := Fin.ext hj
    have hg : Finsupp.toMultiset (capContent C w lam (0 : Fin (l + 1))).toFinsupp =
        capContent C w lam (0 : Fin (l + 1)) := Multiset.toFinsupp_toMultiset _
    obtain ⟨κ, hκ, -⟩ := CupFirst.exists_inducedBridge hQ lam hg
      (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl hν (CupFirst.size_wholeWeight _ _)
      (hasCapModules_of_isLongestWord C Q D w lam _ hw hdual ν)
    exact CupFirst.isTorAcyclic_cup_braiding_front_of_bridge hQ lam hν hg hπ κ
      fun t a x h => hκ t a x h
  · obtain rfl : j = Fin.last l := Fin.ext hj
    have hg : Finsupp.toMultiset (capContent C w lam (Fin.last l)).toFinsupp =
        capContent C w lam (Fin.last l) := Multiset.toFinsupp_toMultiset _
    obtain ⟨κ, hκ⟩ := CupLast.exists_inducedBridge
      (hf := CupLast.isIdempotentElem_pairIdem hQ lam _ _) hQ lam hν hg
      (hasCapModules_of_isLongestWord C Q D w lam _ hw hdual ν)
    exact CupLast.isTorAcyclic_cup_braiding_back_of_bridge hQ lam
      (toMultiset_add_capContent C w lam (Fin.last l) hν hg) hπ RedCut.cutMap_smul
      (fun t => RedCut.pull_cutStrip _ (List.nodup_append.1 CupLast.nodup_wholeOrder).1 {t}
        (isIdempotentElem_E t) (cornerIdem_singleton t).symm) κ fun t a h x => hκ t a h x

end FloerLinks.Webster

end
