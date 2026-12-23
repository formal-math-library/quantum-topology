import Canon.HigherCat.HomotopyClass
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Homotopic maps on singular simplicial sets

Homotopic continuous maps give maps of singular simplicial sets with one homotopy class.

## Main results

* `CobordismProgram.mk_toSSet_eq_of_homotopic`: homotopic maps have homotopic singular maps.
-/

open CategoryTheory

universe u

namespace CobordismProgram

open HigherCat

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic continuous maps induce maps of singular simplicial sets with the same homotopy
class. -/
theorem mk_toSSet_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) :
    HomotopyClass.mk (TopCat.toSSet.map (TopCat.ofHom f)) =
      HomotopyClass.mk (TopCat.toSSet.map (TopCat.ofHom g)) := by
  obtain ⟨H⟩ := h
  let H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  exact Quot.sound ⟨H'.toSSet⟩

end CobordismProgram
