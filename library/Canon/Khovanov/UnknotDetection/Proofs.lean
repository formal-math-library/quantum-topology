/-
Reduced Khovanov cohomology detects the unknot: proof.
-/
import Canon.Khovanov.UnknotDetection.Statements
import Canon.Khovanov.UnknotDetection.Proofs.TildeBound
import Canon.Khovanov.UnknotDetection.Proofs.Reduction

/-!
# Khovanov cohomology detects the unknot

Reduced Khovanov cohomology over two elements bounds the hat grid homology over two elements of a
knot, which is non-zero in the grading of the genus and symmetric under mirroring.  So a knot
whose reduced Khovanov cohomology is infinite cyclic has genus zero and is the unknot.

## Main results

* `KhovanovB.isotopic_unknot_iff_reducedHomology_addEquiv_int_proved`.
-/

open scoped Manifold

namespace KhovanovB

/-- **Reduced Khovanov cohomology detects the unknot.**

Route: the published proof rests on a spectral sequence from reduced Khovanov cohomology to
singular instanton knot homology, on the isomorphism of the latter with sutured instanton knot
homology, and on the detection of the genus by that group.  A departure: no instanton homology is
used; all three steps are replaced by counterparts for grid homology over two elements.  In place
of the spectral sequence, the isomorphism and the inequality of ranks that follows from them, the
grid diagram of a braid word carries a skein cone at every crossing, and the resulting cube bounds
tilde grid homology by `2 ^ (n - 1)` times reduced Khovanov cohomology
(`FarTopology.KH.exists_tilde_bound`).  In place of the genus detection of instanton knot
homology, hat grid homology is non-zero in the Alexander grading of the genus
(`FloerAnalysis.Grid.nontrivial_gridHomology_genus`), which with mirroring gives
`FarTopology.KH.isotopicB_unknot_of_finrank_hatHomology_le_one`; a knot of genus zero is the
unknot (`FarTopology.KH.isotopicB_unknot_of_genus_eq_zero`).  The change of coefficients to two
elements is `FarTopology.KH.finrank_reducedHomology_eq_one_of_addEquiv_int`, the passage from
tilde to hat homology `FarTopology.KH.finrank_hatHomology_le_of_tilde`, the invariance among
diagrams and arcs `KhovanovB.nonempty_reducedHomology_equiv_of_isDiagramOfSphere`, and the value
at the unknot
`KhovanovB.nonempty_directSum_reducedHomology_addEquiv_of_isotopic_unknot`. -/
theorem isotopic_unknot_iff_reducedHomology_addEquiv_int_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K → ∀ p : P.Edge,
        (K.IsotopicB Knot.unknot.toSphere ↔
          Nonempty ((DirectSum (ℤ × ℤ) fun ij => reducedHomology ℤ P o p ij.1 ij.2) ≃+ ℤ)) :=
  FarTopology.KH.isotopic_unknot_iff_of_tilde_bound FarTopology.KH.exists_tilde_bound K

end KhovanovB
