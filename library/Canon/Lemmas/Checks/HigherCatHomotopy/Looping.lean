/-
Looping a higher Segal space commutes with completing it.
-/
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.LoopingHybrid

/-!
# Looping commutes with completion

Calaque and Scheimbauer loop a k-hybrid n-fold Segal space `k` times at an object, and show that
this commutes with its k-hybrid completion, up to levelwise weak equivalence (Lemma 2.22): a
Dwyer–Kan equivalence `i : X ⟶ Y` to a k-hybrid space exhibits the `k`-fold looping of `Y` as the
completion of the `k`-fold looping of `X`. The same holds for a complete space `Y`.

## Main statements

* `Checks.IteratedLooping.isCompletion_iteratedLoopingMap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace Checks.IteratedLooping

/-- **Lemma 2.22.** Let `i : X ⟶ Y` be a Dwyer–Kan equivalence from an (n+k)-fold Segal space to an
m-hybrid one, with `m ≤ k`. Then the map on `k`-fold loopings is a completion. -/
theorem isCompletion_iteratedLoopingMap : ∀ {k m n : ℕ} (_ : m ≤ k)
    {X Y : NUpleSimplicialSpace.{u} (n + k)} {i : X ⟶ Y} (_ : IsNFoldSegal X) (_ : IsHybrid m Y)
    (_ : IsDwyerKanEquivalence i) {x : X.Obj} {y : Y.Obj} (h : objMap i x = y),
    IsCompletion (iteratedLoopingMap k i h)
  | 0, m, _, hm, _, _, _, hX, hY, hi, _, _, _ =>
    ⟨hX, ⟨hY.1, hY.2.1, fun j => hY.2.2.1 j (hm.trans (Nat.zero_le _))⟩, hi⟩
  | k + 1, m, _, hm, _, _, i, hX, hY, hi, x, _, h => by
    subst h
    exact isCompletion_iteratedLoopingMap (k := k) (m := m - 1) (by omega) (hX.homSpace x x)
      (hY.homSpace _ _) (hi.2 x x) (objMap_homSpaceMapOfEq_idHom i rfl)

end Checks.IteratedLooping
