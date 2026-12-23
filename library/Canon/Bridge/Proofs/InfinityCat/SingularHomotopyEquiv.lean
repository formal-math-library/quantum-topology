import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Homotopy equivalences of spaces on singular simplicial sets

A homotopy equivalence of topological spaces gives a weak equivalence of singular simplicial
sets.

## Main results

* `Canon.IsWeakEquivalence.toSSet_map`
-/

open CategoryTheory

namespace Canon

/-- A homotopy equivalence of spaces is a weak equivalence of singular simplicial sets. -/
theorem IsWeakEquivalence.toSSet_map {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y) :
    IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom e.toFun)) := by
  refine IsWeakEquivalence.of_isHomotopic (g := TopCat.toSSet.map (TopCat.ofHom e.invFun)) ?_ ?_
  · let h : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 X) :=
      e.left_inv.some
    rw [← Functor.map_comp, ← TopCat.toSSet.map_id X]
    exact .of_homotopy h.toSSet.h h.toSSet.h₀ h.toSSet.h₁
  · let h : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Y) :=
      e.right_inv.some
    rw [← Functor.map_comp, ← TopCat.toSSet.map_id Y]
    exact .of_homotopy h.toSSet.h h.toSSet.h₀ h.toSSet.h₁

end Canon
