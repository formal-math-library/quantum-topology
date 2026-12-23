/-
The Khovanov stable homotopy type of Lipshitz and Sarkar: statements.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Khovanov.Spectrum
import Canon.Knot.Torus
import Canon.StatementNotions.FlowSpectrum
import Canon.Topology.MooreSpace
import Canon.Topology.StableSteenrod

/-!
# The Khovanov stable homotopy type

Lipshitz and Sarkar refine Khovanov homology to a family of spectra: an oriented link diagram
has, for every quantum grading `j`, a spectrum whose reduced cohomology is the Khovanov
homology of the diagram in the quantum grading `j`, and whose stable homotopy type is an
invariant of the link. The Steenrod squares of the spectrum are then link invariants as well,
and the second one is not zero for the torus knot `T(3, 4)`.

A diagram is an oriented planar code `(D, o)`.  In the first theorem the spectra are those of the
source, `StatementNotions.IsFlowSpectrum`: realisations of the framed Khovanov flow category of the
diagram.  In the second one they are taken in the model `KhovanovB.IsSpectrum`, built from the
Khovanov functor to the Burnside category by little boxes.  In both a spectrum is a pointed space
with a formal desuspension.
-/

open scoped Manifold

open CategoryTheory

namespace KhovanovB

/-- **The Khovanov stable homotopy type.**  Let `(D, o)` be an oriented link diagram and `j` a
quantum grading.  The diagram has Khovanov spectra in the quantum grading `j`, and Khovanov
spectra in the quantum grading `j` made with the ladybug matching of the left pair.  Up to stable
equivalence they are the framed realisations of the flow category that Lipshitz and Sarkar make
from their moduli spaces of resolution configurations
(`StatementNotions.exists_isFlowSpectrum_iff_moduli`; for the left pair,
`StatementNotions.exists_isFlowSpectrumLeft_iff_moduli`).  For every Khovanov spectrum `X` of `(D, o)`
in the quantum grading `j`:

* the reduced cohomology of `X` with integer coefficients in every degree `i` is isomorphic to
  the Khovanov homology of `(D, o)` in the bidegree `(i, j)`;
* `X` is stably homotopy equivalent to every other Khovanov spectrum of `(D, o)` in the quantum
  grading `j`, whatever framings, perturbations, embeddings and sizes of the boxes were chosen for
  the two;
* `X` is stably homotopy equivalent to every Khovanov spectrum of `(D, o)` in the quantum
  grading `j` made with the ladybug matching of the left pair;
* every oriented diagram of a link isotopic, as an oriented link, to a link of which `(D, o)`
  is a diagram has Khovanov spectra in the quantum grading `j`, and `X` is stably homotopy
  equivalent to every one of them.

Catalogue: qt-thm-lipshitz-sarkar-khovanov-stable-homotopy-type
Convention: the Khovanov flow category is taken in the model of Lawson, Lipshitz and Sarkar, as the flow category of the Khovanov functor to the Burnside category; its choices are the functor, framing, perturbation and embedding; the two ladybug matchings are those of the right and of the left pair.
First proved or stated (we believe): Lipshitz, Sarkar (2011), A Khovanov stable homotopy type. -/
theorem isSpectrum_reducedCohomology_and_stablyEquivalent (D : Diagram.PD) (o : D.Orientation)
    (j : ℤ) :
    (∃ X, StatementNotions.IsFlowSpectrum D o {j} X) ∧
      (∃ X, StatementNotions.IsFlowSpectrumLeft D o {j} X) ∧
      ∀ X, StatementNotions.IsFlowSpectrum D o {j} X →
        (∀ i : ℤ, Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ] homology ℤ D o i j)) ∧
        (∀ X', StatementNotions.IsFlowSpectrum D o {j} X' → X.StablyEquivalent X') ∧
        (∀ X', StatementNotions.IsFlowSpectrumLeft D o {j} X' → X.StablyEquivalent X') ∧
        ∀ {k : ℕ} (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
          K.Equivalent K' → D.IsDiagramOf o K →
            ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' K' →
              (∃ X', StatementNotions.IsFlowSpectrum D' o' {j} X') ∧
                ∀ X', StatementNotions.IsFlowSpectrum D' o' {j} X' → X.StablyEquivalent X' :=
  sorry

/-- **The second Steenrod square of the torus knot `T(3, 4)`.**  The Khovanov spectra are those made
by little boxes.  They are stably equivalent to the realisations of the framed Khovanov flow
category (`KhovanovB.IsSpectrum.stablyEquivalent_of_isFlowSpectrum`), for which the theorem holds as
well (`KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four_of_isFlowSpectrum`).  For every link the
Steenrod squares on them are invariants of the link
(`KhovanovB.IsSpectrum.exists_linearEquiv_sq_of_isDiagramOfSphere`).  The wedges of Moore spectra,
which may have summands of different degrees, are the formal suspensions of wedges of Moore spaces
(`FurtherTheorems.MooreWedge.isWedgeOfMooreSpectra_iff_exists_isMooreSpace`).

The torus knot `T(3, 4)` has an oriented diagram. There is an integer `i` such that every oriented
diagram `(D, o)` of `T(3, 4)` has a Khovanov spectrum in the quantum grading `11`, and for every
such spectrum `X` the reduced cohomology of `X` with coefficients in the field with two elements in
the degrees `i` and `i + 2` is isomorphic to the Khovanov homology of `(D, o)` over that field in
the bidegrees `(i, 11)` and `(i + 2, 11)`, and the Steenrod square `Sq²` from the degree `i` to the
degree `i + 2` is not zero. And no Khovanov spectrum in the quantum grading `11` of an oriented
diagram of `T(3, 4)` is stably homotopy equivalent to a formal suspension of a wedge of Moore
spaces: the wedge is a coproduct of a family of pointed spaces, each of them a Moore space.

Catalogue: qt-thm-sq2-is-nontrivial-on-the-khovanov-homology-of-t-3-4
Convention: `T(3, 4)` is the positive torus knot and gradings are Bar-Natan's, so the grading is the source's `11`; the square on Khovanov homology is that of the spectrum, carried over by the two isomorphisms; a wedge of Moore spectra is a formal suspension, by any integer, of a wedge of Moore spaces.
First proved or stated (we believe): Lipshitz–Sarkar (2012), A Steenrod square on Khovanov homology. -/
theorem exists_sq_two_ne_zero_torusKnot_three_four :
    (∃ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide))) ∧
    (∃ i : ℤ, ∀ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide)) →
        (∃ X, IsSpectrum D o {11} X) ∧
        ∀ X, IsSpectrum D o {11} X →
          Nonempty (X.reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
            homology (ZMod 2) D o i 11) ∧
          Nonempty (X.reducedCohomology (ZMod 2) (ZMod 2) (i + 2) ≃ₗ[ZMod 2]
            homology (ZMod 2) D o (i + 2) 11) ∧
          Topology.FormalSuspension.sq 2 X i ≠ 0) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide)) →
        ∀ X, IsSpectrum D o {11} X →
          ¬ ∃ (ι : Type) (M : ι → PointedTopCat.{0}) (c : Limits.Cofan M)
            (_ : Limits.IsColimit c) (d : ℤ),
            (∀ a, ∃ (G : Type) (_ : AddCommGroup G) (n : ℕ),
              Topology.IsMooreSpace G n (M a).right) ∧
            X.StablyEquivalent ⟨c.pt, d⟩ :=
  sorry

end KhovanovB
