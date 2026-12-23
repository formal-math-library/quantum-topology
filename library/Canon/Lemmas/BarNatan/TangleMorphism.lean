/-
Morphisms from the planar algebra of oriented tangles and the operations on tangles.
-/
import Canon.BarNatan.PlanarMorphism
import Canon.Lemmas.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.WiringAlgebra

/-!
# Morphisms from the oriented tangles to a planar algebra

A family of maps from the sets of oriented tangles to the sets of a planar algebra is a morphism of
oriented planar algebras exactly when it takes the tangle that arises by placing tangles into the
holes of a planar arc diagram to the value of the diagram at the images of the tangles.

## Main results

* `BarNatan.PlanarAlgebraB.isTangleMorphism_iff`: the morphisms are the maps that commute with all
  planar arc diagrams.
-/

namespace BarNatan

universe u

variable {P : ℕ → Type u} {B : PlanarAlgebraB P} {Φ : ∀ s, OrientedTangle s → P s.length}

/-- **Morphisms commute with every planar arc diagram**: the value at the tangle that arises by
placing tangles into the holes of the diagram is the operation of the diagram at their values. -/
theorem PlanarAlgebraB.isTangleMorphism_iff :
    B.IsTangleMorphism Φ ↔ ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcDiagram (Fin d) ss s) (T : ∀ i, OrientedTangle (ss i)),
        Φ s (OrientedTangle.place D T) = B.op D.toPlanarArcDiagram fun i => Φ (ss i) (T i) := by
  constructor
  · rintro ⟨C, B', hC, hB, h⟩ d ss s D T
    exact (congrArg (Φ s) (OrientedTangle.isPlanarAlgebra_planarAlgebra.op_eq hC D T)).trans
      ((h D T).trans (hB D _))
  · exact fun h => ⟨OrientedTangle.planarAlgebra, B.toOriented,
      OrientedTangle.isPlanarAlgebra_planarAlgebra, B.isOrientedForm_toOriented, h⟩

end BarNatan
