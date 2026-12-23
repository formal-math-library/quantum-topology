/-
Reduced Khovanov homology and knot Floer homology with rational coefficients: Dowlin's spectral
sequence and the rank inequality.
-/
import Canon.Algebra.Homology.SpectralSequence.Basic
import Canon.Diagram.Presents
import Canon.Khovanov.Reduced
import Canon.Knot.SphereMirror
import Canon.FurtherNotions.KnotFloer.HatHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# From reduced Khovanov homology to knot Floer homology

For a knot `K` in the 3-sphere, the reduced Khovanov homology `Khr(K; ℚ)` is computed from a
diagram `(D, o)` of `K` with a marked arc `p`: its part of homological grading `h` and quantum
grading `q` is `KhovanovB.reducedHomology ℚ D o p h q`.  The hat knot Floer homology of a knot over
`ℚ` is that of Ozsváth, Szabó and Rasmussen, computed from a Heegaard diagram with two basepoints
by counting holomorphic disks with coherent orientations: `FurtherNotions.KnotFloer.IsHatHomology ℚ K H`
says that the bigraded vector space `H` is `HFK-hat(K; ℚ)`, its part of Maslov grading `M` and
Alexander grading `A` being `H M A`.  The `δ`-gradings are `q - 2 h` and `2 M - 2 A`.

A spectral sequence of graded vector spaces is Mathlib's `CategoryTheory.SpectralSequence` with
pages indexed by one integer, the differential of the page `r` being homogeneous of a degree
`k r`.

## Main statements

* `KnotFloer.exists_spectralSequence_reducedKhovanov_hatHomology_mirror`: Dowlin's spectral
  sequence.
* `KnotFloer.finrank_hatHomology_le_finrank_reducedKhovanov`: the rank inequality.
-/

open scoped Manifold DirectSum

open FurtherNotions.KnotFloer (IsHatHomology)

namespace KnotFloer

/-- **Dowlin's spectral sequence.**  Every knot `K` in the 3-sphere has a diagram, and reduced
Khovanov homology over `ℚ` of `K` does not depend, up to isomorphism in every bidegree, on the
diagram or on the marked arc.  The mirror image `m(K)` has a hat knot Floer homology over `ℚ`, which
is unique up to isomorphism in every bidegree.

Let `Khr(K; ℚ)` be computed from any diagram `(D, o)` of `K` and any marked arc `p`, and let `H` be
the hat knot Floer homology `HFK-hat(m(K); ℚ)`.  Both are finite-dimensional, and there are integers
`k r` and a spectral sequence `E_r`, `r ≥ 2`, of `ℤ`-graded rational vector spaces, the differential
of `E_r` being homogeneous of degree `k r`, with the following properties.  Every page is
finite-dimensional.  The part of `E_2` of grading `δ` is isomorphic to the sum of the groups of
`Khr(K; ℚ)` with `q - 2 h = δ`.  There are an integer `s` and a page at which the sequence
collapses, and from which on the part of grading `δ` is isomorphic to the sum of the groups of
`HFK-hat(m(K); ℚ)` with `2 M - 2 A = δ + s`.

Catalogue: qt-thm-w-dowlin-s-spectral-sequence-from-reduced-khovanov
Convention: the mirror image is by one reflection of the 3-sphere; the claim is made for every diagram, every marked arc and every bigraded space that is the hat knot Floer homology of the mirror image.
First proved or stated (we believe): Dowlin (2018), A spectral sequence from Khovanov homology to knot Floer homology. -/
theorem exists_spectralSequence_reducedKhovanov_hatHomology_mirror
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : Diagram.PD) (o : D.Orientation) (_ : D.Edge), D.IsDiagramOfSphere o K) ∧
      (∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' K → ∀ (p : D.Edge) (p' : D'.Edge)
          (h q : ℤ), Nonempty (KhovanovB.reducedHomology ℚ D o p h q ≃ₗ[ℚ]
            KhovanovB.reducedHomology ℚ D' o' p' h q)) ∧
      (∃ H, IsHatHomology ℚ K.sphereMirror H) ∧
      (∀ H H', IsHatHomology ℚ K.sphereMirror H → IsHatHomology ℚ K.sphereMirror H' →
        ∀ M A : ℤ, Nonempty (H M A ≃ₗ[ℚ] H' M A)) ∧
      ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ (p : D.Edge)
        (H : ℤ → ℤ → ModuleCat.{0} ℚ), IsHatHomology ℚ K.sphereMirror H →
          Module.Finite ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) ∧
          Module.Finite ℚ (⨁ MA : ℤ × ℤ, H MA.1 MA.2) ∧
          ∃ (k : ℤ → ℤ)
            (E : CategoryTheory.SpectralSequence (ModuleCat.{0} ℚ)
              (fun r => ComplexShape.up' (k r)) 2),
            (∀ (r : ℤ) (hr : 2 ≤ r), Module.Finite ℚ (⨁ δ : ℤ, (E.page r hr).X δ)) ∧
            (∀ δ : ℤ, Nonempty ((E.page 2).X δ ≃ₗ[ℚ]
              ⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
                KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2)) ∧
            ∃ s N : ℤ, E.CollapsesAt N ∧ ∀ (r : ℤ) (hr : 2 ≤ r), N ≤ r →
              ∀ δ : ℤ, Nonempty ((E.page r hr).X δ ≃ₗ[ℚ]
                ⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s}, H MA.1.1 MA.1.2) :=
  sorry

/-- **Rasmussen's rank inequality.**  Every knot `K` in the 3-sphere has a diagram, and any two
diagrams of `K`, with any marked arcs, have isomorphic reduced Khovanov homology over `ℚ` in every
bidegree.  The knot has a hat knot Floer homology over `ℚ`, which is unique up to isomorphism in
every bidegree.  For every diagram `(D, o)` of `K` and every marked arc `p`, the reduced Khovanov
homology and the hat knot Floer homology `H` of `K` with rational coefficients are
finite-dimensional, and the total dimension of the first, over all bigradings, is at least that of
the second.

Catalogue: qt-thm-w-rasmussen-s-rank-inequality-reduced-khovanov-ver
Convention: the claim is made for every diagram, every marked arc and every bigraded space that is the hat knot Floer homology of the knot.
First proved or stated (we believe): Dowlin (2018), A spectral sequence from Khovanov homology to knot Floer homology. -/
theorem finrank_hatHomology_le_finrank_reducedKhovanov
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : Diagram.PD) (o : D.Orientation) (_ : D.Edge), D.IsDiagramOfSphere o K) ∧
      (∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' K → ∀ (p : D.Edge) (p' : D'.Edge)
          (h q : ℤ), Nonempty (KhovanovB.reducedHomology ℚ D o p h q ≃ₗ[ℚ]
            KhovanovB.reducedHomology ℚ D' o' p' h q)) ∧
      (∃ H, IsHatHomology ℚ K H) ∧
      (∀ H H', IsHatHomology ℚ K H → IsHatHomology ℚ K H' →
        ∀ M A : ℤ, Nonempty (H M A ≃ₗ[ℚ] H' M A)) ∧
      ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ (p : D.Edge)
        (H : ℤ → ℤ → ModuleCat.{0} ℚ), IsHatHomology ℚ K H →
          Module.Finite ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) ∧
          Module.Finite ℚ (⨁ MA : ℤ × ℤ, H MA.1 MA.2) ∧
          Module.finrank ℚ (⨁ MA : ℤ × ℤ, H MA.1 MA.2) ≤
            Module.finrank ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) :=
  sorry

end KnotFloer
