/-
The suspension functors between the categories of connected homotopy types.
-/
import Canon.AlgebraicTopology.HomotopyHypothesis.Basic
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.Suspension

/-!
# Suspension of connected homotopy types

The suspension of a `(k - 1)`-connected `(n + k)`-type is `k`-connected, but as a rule it has
homotopy groups in all high degrees.  Without those above the degree `n + k + 1` it is a
`k`-connected `(n + k + 1)`-type.

## Main definitions

* `PointedTopCat.ConnectedNType.suspensionFunctor`: the functor `nHot_k ⥤ nHot_{k + 1}`, `k ≥ 1`.
* `TopCat.NType.suspensionFunctor`: the functor `nHot_0 ⥤ nHot_1`.
-/

universe u

open CategoryTheory ComplementaryLemmas

noncomputable section

/-- The reduced suspension of a pointed space without its homotopy groups above the degree `m`.
Before it is suspended the space is replaced by the CW complex `|Sing X|`. -/
abbrev ComplementaryLemmas.truncatedSuspension (m : ℕ) : PointedTopCat.{u} ⥤ PointedTopCat.{u} :=
  singularRealization ⋙ PointedTopCat.suspension ⋙ postnikovTruncation m

namespace PointedTopCat

/-- **The suspension functor** `S̃ : nHot_k → nHot_{k+1}` for `k ≥ 1`, here with `k + 1` in place of
`k`: the reduced suspension, without its homotopy groups above the degree `n + k + 2`.

The source says only that one takes the reduced suspension.  For the circle this is the 2-sphere,
whose third homotopy group is not trivial, so it is no 2-type.  The removal of the groups in high
degrees makes the suspension an object of the target.  The space is first replaced by the CW complex
`|Sing X|`, since the reduced suspension of a space with a bad basepoint need not be simply
connected.

See more: baez-dolan-higher-dimensional-algebra-tqft p.22
Convention: `k + 1` in place of `k`; a functor on spaces and based continuous maps, which preserves weak homotopy equivalences, not on their homotopy types. -/
def ConnectedNType.suspensionFunctor (n k : ℕ) :
    ConnectedNType.{u} n (k + 1) ⥤ ConnectedNType.{u} n (k + 2) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ truncatedSuspension (n + (k + 2))) fun X => by
    let Y := suspension.obj (singularRealization.obj X.obj)
    have : PathConnectedSpace Y.right := pathConnectedSpace_right_suspension _
    have := X.property.1.2
    exact ⟨⟨Nat.succ_pos _, pathConnectedSpace_postnikovTruncation _ Y⟩,
      fun i _ hi => subsingleton_pi_postnikovTruncation _ i Y
        (subsingleton_pi_suspension_singularRealization X.obj
          (fun i h₀ hi => X.property.2.1 i h₀ (Nat.lt_succ_of_le hi)) (Nat.le_of_lt_succ hi)),
      isNType_postnikovTruncation _ _⟩

end PointedTopCat

/-- **The suspension functor** `S̃ : nHot_0 → nHot_1`, from homotopy `n`-types to pointed connected
`(n + 1)`-types: a basepoint is adjoined, and the reduced suspension is taken without its homotopy
groups above the degree `n + 1`.  As for `PointedTopCat.ConnectedNType.suspensionFunctor`, the
source does not say that these groups are removed.

See more: baez-dolan-higher-dimensional-algebra-tqft p.22
Convention: a functor on spaces and continuous maps, which preserves weak homotopy equivalences, not on their homotopy types. -/
def TopCat.NType.suspensionFunctor (n : ℕ) :
    TopCat.NType.{u} n ⥤ PointedTopCat.ConnectedNType.{u} n 1 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ PointedTopCat.addBasepoint ⋙
    truncatedSuspension (n + 1)) fun X => by
    let Y := PointedTopCat.suspension.obj
      (singularRealization.obj (PointedTopCat.addBasepoint.obj X.obj))
    have : PathConnectedSpace Y.right := PointedTopCat.pathConnectedSpace_right_suspension _
    exact ⟨⟨Nat.one_pos, pathConnectedSpace_postnikovTruncation _ Y⟩,
      fun i h₀ hi => absurd h₀ (Nat.not_lt_of_le (Nat.le_of_lt_succ hi)),
      isNType_postnikovTruncation _ _⟩
