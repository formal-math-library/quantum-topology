import Canon.EulerStructure.Combinatorial
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The free action of first homology on Euler structures

The first homology of a path-connected finite cell complex acts freely on its Euler structures.
-/

universe u

open CategoryTheory

namespace Export

/-- Let `X` be a path-connected finite CW complex and `x` a point of it.  The abelianised
fundamental group at `x` is the first integral homology of `X`, and this group acts freely on the
Euler structures of `X`: for every Euler structure `e` the map `h ↦ h +ᵥ e` is injective, and
`h +ᵥ e = e` only for `h = 0`.

Catalogue: qt-thm-w-export-smul-left-injective
Convention: the homology group is written additively and the cell complex is finite, as Euler structures require. -/
theorem eulerStructure_vadd_left_injective {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.CWComplex.Finite (Set.univ : Set X)] (x : X) :
    Nonempty (Additive (Abelianization (FundamentalGroup X x)) ≃+
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) ∧
    ∀ e : Topology.CWComplex.EulerStructure X,
      Function.Injective (fun h : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ)
        1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) => h +ᵥ e) ∧
      ∀ h : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)), h +ᵥ e = e → h = 0 :=
  sorry

end Export
