/-
Unknotted link diagrams: diagrams of polygonal links that an ambient isotopy moves onto a link
with the trivial diagram.
-/
import Canon.Diagram.Polygonal
import Canon.Knot.Ambient

/-!
# Unknotted diagrams

A link diagram is unknotted when it is the diagram of a knot that is equivalent, under an ambient
isotopy of space, to a knot with the trivial diagram.

## Main definitions

* `Diagram.PD.IsUnknotted D`: some polygonal link with diagram `D` can be moved by an ambient
  isotopy onto one whose diagram is a single loop without crossings.
-/

namespace Diagram

/-- A link diagram `D` is unknotted if some polygonal link with diagram `D` is ambient isotopic
to a polygonal link whose diagram is trivial: a single loop without crossings. The links are
given by their vertex lists and compared as subsets of `ℝ³`.

See more: hass-lagarias-pippenger-complexity p.8
Convention: knots are polygonal, as in the source, and the ambient isotopy is a continuous family of homeomorphisms of 3-space starting at the identity; a diagram of a link with several components is never unknotted. -/
def PD.IsUnknotted (D : PD) : Prop :=
  ∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (k' : ℕ) (m' : Fin k' → ℕ) (v' : (j : Fin k') → Fin (m' j + 1) → EuclideanSpace ℝ (Fin 3))
    (D' : PD),
    D.IsDiagramOfPolygons v ∧ D'.numCrossings = 0 ∧ D'.loops = 1 ∧ D'.IsDiagramOfPolygons v' ∧
      Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier v')

end Diagram
