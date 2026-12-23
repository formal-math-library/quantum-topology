import Canon.Lemmas.DerivedGeometry.DGModule.SemifreePairs

/-!
# Diagrams of modules over varying algebras

A functor to semifree modules over semifree algebras, with the semilinear maps between them, gives
a diagram in the infinity-category of modules over varying algebras.

## Main definitions

* `LanglandsStatement.semifreeDiagram P`: the diagram of a functor `P`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]

/-- A functor `P` to semifree modules over semifree algebras, with the semilinear maps between
them, as a diagram in the infinity-category of modules over varying algebras.

See more: standard textbooks
Convention: the simplices of that infinity-category hold polynomial forms, and each map of `P` is extended to them in the only way that keeps the constants. -/
noncomputable def semifreeDiagram (P : C ⥤ SemifreePair k) : nerve C ⟶ moduleFamily k :=
  nerveMap (P ⋙ SemifreePair.toTuples k ⋙ tupleConstantForms k) ≫
    CoherentNerve.ofNerve (moduleTuples k).Obj

end LanglandsStatement
