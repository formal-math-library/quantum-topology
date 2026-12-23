/-
The weight system of a Vassiliev invariant with values in a commutative ring.
-/
import Canon.Vassiliev.Symbol
import Canon.ChordDiagram.WeightSystem

/-!
# The weight system of a Vassiliev invariant

The elementary half of the fundamental theorem on Vassiliev invariants, which needs no assumption
on the ring of coefficients: the values of a knot invariant of type `m` on the singular knots with
`m` double points are those of a weight system of degree `m`.
-/

namespace FurtherTheorems.VassilievSymbol

open Vassiliev ChordDiagram

/-- **Symbols are weight systems** (Vassiliev; the first part of Bar-Natan's Theorem 1). Let `F` be
a field or, more generally, a commutative ring, and `m` a natural number. There is a linear map
`W` from the `F`-valued Vassiliev invariants of type `m` of knots in `ℝ³` to the `F`-valued
unframed weight systems of degree `m`, the functions on the chord diagrams with `m` chords that
satisfy the four-term relations and vanish on the diagrams with an isolated chord, such that for
every invariant `V` the function `W V` sends a chord diagram `D` to the value of `V` on any
singular knot with chord diagram `D`: it is the one function with this property.

Catalogue: qt-thm-w-part-vassiliev-birman-lin-1 -/
theorem exists_linearMap_unframedWeightSystem_isSymbol (F : Type*) [CommRing F] (m : ℕ) :
    ∃ W : ↥(invariantsOfOrderLE F 1 m) →ₗ[F] ↥(unframedWeightSystem F m),
      ∀ (V : ↥(invariantsOfOrderLE F 1 m)) (f : {D : OnCircles 1 // D.order = m} → F),
        IsSymbol m V.1 f ↔ f = (W V).1 := sorry

end FurtherTheorems.VassilievSymbol
