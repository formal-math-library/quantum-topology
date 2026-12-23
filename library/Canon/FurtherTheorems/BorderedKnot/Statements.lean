/-
Invariance of the hat version of the Kauffman-state knot homology: statement.
-/
import Canon.BorderedKnot.Complex

/-!
# The hat version of the Kauffman-state knot homology

With its variables set to zero, the Kauffman-state complex of a marked sliced diagram is a
finite-dimensional bigraded complex over the field with two elements.

* `FurtherTheorems.nonempty_hatHomology_equiv_of_isDiagramOf`: the homology of that complex is an
  invariant of the oriented knot.
-/

open scoped Manifold

namespace FurtherTheorems

open BorderedKnot

/-- **Invariance of the hat homology.** Let `D` and `D'` be marked sliced diagrams of the same
oriented knot `K` of the 3-sphere.  The Kauffman-state complex of `D`, extended to
`F[U, V] / (U V)`, is a bigraded complex; with `U = V = 0` its differential is that of the tensor
product of the bimodules of the slabs with the terminal module at `v = 0`.  The homology of this
complex over `F` is, in every Maslov grading `d` and Alexander grading `s`, isomorphic to that of
`D'`.

Catalogue: qt-thm-w-part-kauffman-states-bordered-hfk-1 -/
theorem nonempty_hatHomology_equiv_of_isDiagramOf
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D D' : MarkedSlicedDiagram) (hD : D.IsDiagramOf K) (hD' : D'.IsDiagramOf K) :
    (D.complex.extendScalars.IsComplex ∧
      ∀ g h, D.complex.extendScalars.hatDifferential (Finsupp.single g 1) h =
        (D.vComplex.coefficient g h).eval 0) ∧
      ∀ (d : ℤ) (s : ℚ), Nonempty (D.complex.extendScalars.hatHomology d s ≃ₗ[ZMod 2]
        D'.complex.extendScalars.hatHomology d s) :=
  sorry

end FurtherTheorems
