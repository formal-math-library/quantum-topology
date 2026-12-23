/-
Knots detected by Khovanov homology: statements.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Khovanov homology detects the trefoils and the figure-eight knot

The Khovanov homology of a knot over the field of two elements is `KhovanovB.homology (ZMod 2)`
of a diagram of the knot.  The statements are made for all diagrams of the two knots compared;
ambient isotopy of smooth knots in the sphere is `Knot.Link.IsotopicB`.

## Main statements

* `KhovanovB.isotopic_rightTrefoil_of_homology`: detection of the right-handed trefoil.
* `KhovanovB.isotopic_leftTrefoil_of_homology`: detection of the left-handed trefoil.
* `KhovanovB.isotopic_figureEight_of_homology`: detection of the figure-eight knot.
-/

open scoped Manifold
open Metric

namespace KhovanovB

open Diagram

/-- **Khovanov homology detects the right-handed trefoil.** Let `K` be a knot in the 3-sphere and
`T` the right-handed trefoil.  Both have diagrams, and if, for diagrams of `K` and `T`, the
Khovanov homologies over the field of two elements are isomorphic in every bidegree `(i, j)`,
then `K` is isotopic to `T`.

Catalogue: qt-thm-w-khovanov-homology-detects-the-right-handed-trefo
First proved or stated (we believe): Baldwin, Sivek (2018), Khovanov homology detects the trefoils. -/
theorem isotopic_rightTrefoil_of_homology
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
      (∃ (D' : PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' Knot.rightTrefoil.toSphere) ∧
      ∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' Knot.rightTrefoil.toSphere →
        (∀ i j : ℤ, Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) →
        K.IsotopicB Knot.rightTrefoil.toSphere :=
  sorry

/-- **Khovanov homology detects the left-handed trefoil.** Over the field of two elements the
Khovanov homology of the left-handed trefoil `T` is one-dimensional in the six bidegrees
`(0, -1)`, `(0, -3)`, `(-2, -5)`, `(-2, -7)`, `(-3, -7)`, `(-3, -9)` and zero in the others, and
a knot `K` in the 3-sphere whose Khovanov homology agrees with it in every bidegree is isotopic
to `T`; every knot, and `T` in particular, has a diagram.

Catalogue: qt-thm-w-khovanov-homology-detects-the-left-handed-trefoi
First proved or stated (we believe): Baldwin, Sivek (2018), Khovanov homology detects the trefoils; Khovanov (1999), A categorification of the Jones polynomial. -/
theorem isotopic_leftTrefoil_of_homology :
    (∃ (D' : PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere) ∧
    (∀ (D' : PD) (o' : D'.Orientation),
      D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere → ∀ i j : ℤ,
        Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j) =
          if (i, j) ∈ ({(0, -1), (0, -3), (-2, -5), (-2, -7), (-3, -7), (-3, -9)} :
            Finset (ℤ × ℤ)) then 1 else 0) ∧
      ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧ ∀
        (D D' : PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere →
        (∀ i j : ℤ,
          Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) →
        K.IsotopicB Knot.leftTrefoil.toSphere :=
  sorry

/-- **Khovanov homology detects the figure-eight knot.** Let `K` be a knot in the 3-sphere.  It
and the figure-eight knot have diagrams, and if, for diagrams of `K` and of the figure-eight knot, the Khovanov homologies over the field of two
elements have equal dimensions in every bidegree `(i, j)`, then `K` is isotopic to the
figure-eight knot.

Catalogue: qt-thm-w-khovanov-homology-detects-the-figure-eight-knot
First proved or stated (we believe): Baldwin, Dowlin, Levine, Lidman, Sazdanovic (2020), Khovanov homology detects the figure-eight knot. -/
theorem isotopic_figureEight_of_homology
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
      (∃ (D' : PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' Knot.figureEight.toSphere) ∧
      ∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' Knot.figureEight.toSphere →
        (∀ i j : ℤ, Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
          Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j)) →
        K.IsotopicB Knot.figureEight.toSphere :=
  sorry

end KhovanovB
