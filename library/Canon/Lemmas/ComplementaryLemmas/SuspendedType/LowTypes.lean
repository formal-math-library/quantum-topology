/-
The point and the circle as homotopy types.
-/
import Canon.AlgebraicTopology.HomotopyHypothesis.Basic
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.HomotopyGroup.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The point and the circle as homotopy types

* `ComplementaryLemmas.pointType`: the point, an `n`-type for every `n`.
* `ComplementaryLemmas.circleType`: the pointed circle, a connected 1-type, since it is covered by a line.
-/

noncomputable section

universe u

open scoped Topology Topology.Homotopy

namespace ComplementaryLemmas

/-- **The point** as an `n`-type. -/
def pointType (n : ℕ) : TopCat.NType.{u} n :=
  ⟨TopCat.of PUnit, fun k hk x => by
    have : NeZero k := ⟨by rintro rfl; exact not_lt_bot hk⟩
    exact HomotopyGroup.subsingleton_of_contractibleSpace (N := Fin k) x⟩

/-- The homotopy groups of the circle vanish in all degrees above one. -/
theorem isNType_circle : TopCat.IsNType 1 (TopCat.of Circle) := fun k hk x => by
  have hk : 1 < k := by exact_mod_cast hk
  obtain ⟨e, rfl⟩ := Circle.exp_surjective x
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have : NeZero k := ⟨by omega⟩
  exact Circle.isCoveringMap_exp.subsingleton_homotopyGroup_base e
    (HomotopyGroup.subsingleton_of_contractibleSpace e)

/-- **The circle** as a connected 1-type. -/
def circleType : PointedTopCat.ConnectedNType.{0} 0 1 :=
  ⟨PointedTopCat.of Circle 1, ⟨Nat.one_pos, inferInstanceAs (PathConnectedSpace Circle)⟩,
    fun _ h₀ h₁ => absurd h₀ (Nat.not_lt_of_le (Nat.le_of_lt_succ h₁)), isNType_circle⟩

end ComplementaryLemmas

end
