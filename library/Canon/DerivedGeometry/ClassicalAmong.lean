import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.DerivedStack

/-!
# Classical stacks

A derived stack is classical when it is freely generated, among derived stacks, by its points over
ordinary algebras: when it is the stackified left Kan extension of its restriction to them.

## Main definitions

* `DerivedGeometry.IsClassicalAmong IsDerivedStack Y`: `Y` is a classical stack, a derived stack
  for which the inclusion of its points over discrete algebras is universal among maps to derived
  stacks.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- `IsClassicalAmong` is for derived stacks. -/
instance fact_isDerivedStack_eq :
    Fact ((IsDerivedStack : ObjectProperty (Over (animatedAlgebras k))) = IsDerivedStack) :=
  ⟨rfl⟩

/-- Let `P` be the class of derived stacks.  An object `Y` of `P` is *classical among* them, or a
*classical stack*, if it is recovered from its points over ordinary algebras, as the universal
object of `P` under them: the map to `Y` from the stackified left Kan extension of its restriction
to ordinary algebras is an equivalence.

See more: gaitsgory-rozenblyum-vol1 p.153
Convention: P is the source's Stk, the class of derived stacks; it is an argument, but has no other value. Y belongs to it, as the target of a universal map to stacks. -/
def IsClassicalAmong (P : ObjectProperty (Over (animatedAlgebras k))) [Fact (P = IsDerivedStack)]
    (Y : Over (animatedAlgebras k)) : Prop :=
  SSet.IsUniversalMapTo P (classicalPointsInclusion Y)

end DerivedGeometry
