import Canon.Lemmas.CobordismLurie.AdjointCells.MonoidExample
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.OrderArrows

/-!
# Sources and targets of 1-morphisms in two examples

In the bisimplicial space of 1- and 2-morphisms the face `1` of the first direction takes a
1-morphism to its source and the face `0` to its target. Along the order `0 < 1` the 1-morphisms
are exactly the pairs `x ≤ y`, with source `x` and target `y`. In the double nerve of a preordered
monoid both ends of every 1-morphism are the one object.

## Main results

* `CobordismLurie.existsUnique_orderTwo_oneMorphism`: the 1-morphism of each pair `x ≤ y`.
* `CobordismLurie.orderTwo_source_le_target`: there are no others.
* `CobordismLurie.MonoidExample.subsingleton_object`, `source_eq_target`: the one object.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie

/-- The element of an object of the order `0 < 1` read in the bisimplicial space of cells. -/
abbrev orderTwoVertex (x : ((orderTwo.cells 1 _⦋0⦌) _⦋0⦌) _⦋0⦌) : Fin 2 :=
  nerveEquiv (show nerve (Fin 2) _⦋0⦌ from x)

/-- The source of a 1-morphism of the order `0 < 1` is at most its target. -/
theorem orderTwo_source_le_target (f : ((orderTwo.cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    orderTwoVertex ((((orderTwo.cells 1).δ (1 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f) ≤
      orderTwoVertex ((((orderTwo.cells 1).δ (0 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f) :=
  leOfHom ((show ComposableArrows (Fin 2) 1 from f).map' 0 1)

/-- For `x ≤ y` in the order `0 < 1` exactly one 1-morphism has source `x` and target `y`. -/
theorem existsUnique_orderTwo_oneMorphism {x y : Fin 2} (h : x ≤ y) :
    ∃! f : ((orderTwo.cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌,
      orderTwoVertex ((((orderTwo.cells 1).δ (1 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f) = x ∧
        orderTwoVertex ((((orderTwo.cells 1).δ (0 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f) = y := by
  refine ⟨ComposableArrows.mk₁ (homOfLE h), ⟨rfl, rfl⟩, fun f ⟨hs, ht⟩ => ?_⟩
  exact ComposableArrows.ext₁ (F := (show ComposableArrows (Fin 2) 1 from f))
    (G := ComposableArrows.mk₁ (homOfLE h)) hs ht (Subsingleton.elim _ _)

namespace MonoidExample

variable (M : Type u) [Monoid M] [Preorder M]

/-- The double nerve of a preordered monoid has one object. -/
theorem subsingleton_object :
    Subsingleton ((((space M).cells 1 _⦋0⦌) _⦋0⦌) _⦋0⦌) := by
  refine ⟨fun a b => ?_⟩
  have hinj : Function.Injective ((((cellsIso M).hom.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    Function.LeftInverse.injective fun a => congrArg
      (fun t : (space M).cells 1 ⟶ (space M).cells 1 =>
        ((t.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) a) (cellsIso M).hom_inv_id
  refine hinj (monoidNerve.chain_injective (Subtype.ext (funext fun i => funext fun j => ?_)))
  rw [(monoidNerve.chain _).2.1 i j (Subsingleton.elim (α := Fin 1) i j ▸ le_rfl),
    (monoidNerve.chain _).2.1 i j (Subsingleton.elim (α := Fin 1) i j ▸ le_rfl)]

/-- Both ends of every 1-morphism of the double nerve of a monoid are the one object. -/
theorem source_eq_target (f : (((space M).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ((((space M).cells 1).δ (1 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f =
      ((((space M).cells 1).δ (0 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f :=
  (subsingleton_object M).elim _ _

end MonoidExample

end CobordismLurie
