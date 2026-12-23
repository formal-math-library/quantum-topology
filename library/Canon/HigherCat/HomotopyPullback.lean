import Canon.HigherCat.WeakEquivalence
import Canon.HigherCat.HomotopyFiberProduct

/-!
# Homotopy pullback squares of simplicial sets

A commuting square of simplicial sets is a homotopy pullback square when its corner maps by a
weak homotopy equivalence to the homotopy fibre product of the two sides into the base. The
path-space model `HigherCat.hoPullback` computes that homotopy fibre product only for Kan
complexes, so the two sides into the base are first replaced by a weakly equivalent pair of maps
of Kan complexes; the comparison map of the square into the homotopy fibre product of the
replacement, by constant paths, is then required to be a weak homotopy equivalence.

## Main definitions

* `HigherCat.IsHomotopyPullback a b f g`.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

variable {W X Y Z : SSet.{u}}

/-- A square of simplicial sets with sides `a : W ⟶ X`, `b : W ⟶ Y`, `f : X ⟶ Z`, `g : Y ⟶ Z`
is a homotopy pullback square when it commutes and, for some Kan complexes `X'`, `Y'`, `Z'`
with maps `f' : X' ⟶ Z'`, `g' : Y' ⟶ Z'` and weak homotopy equivalences `α : X ⟶ X'`,
`β : Y ⟶ Y'`, `γ : Z ⟶ Z'` such that `f ≫ γ = α ≫ f'` and `g ≫ γ = β ≫ g'`, the comparison
map from `W` into the homotopy fibre product of `f'` and `g'`, which sends `w` to `α (a w)`,
`β (b w)` and the constant path, is a weak homotopy equivalence.

See more: lurie-classification-tft-cobordism-hypothesis p.28
See more: calaque-scheimbauer-infinity-n-cobordisms p.4
Convention: spaces are simplicial sets, and the homotopy fibre product of `f` and `g` is the path-space model `hoPullback` of a weakly equivalent pair of maps of Kan complexes; when `X`, `Y`, `Z` are Kan complexes they serve as their own replacement, and in general the condition does not depend on the replacement chosen. -/
def IsHomotopyPullback (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  a ≫ f = b ≫ g ∧
    ∃ (X' Y' Z' : SSet.{u}) (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') (f' : X' ⟶ Z')
      (g' : Y' ⟶ Z') (w : (a ≫ α) ≫ f' = (b ≫ β) ≫ g'),
      SSet.KanComplex X' ∧ SSet.KanComplex Y' ∧ SSet.KanComplex Z' ∧
        IsWeakEquivalence α ∧ IsWeakEquivalence β ∧ IsWeakEquivalence γ ∧
        f ≫ γ = α ≫ f' ∧ g ≫ γ = β ≫ g' ∧ IsWeakEquivalence (hoPullback.lift w)

end HigherCat
