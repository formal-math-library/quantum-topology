/-
The spectral sequence of Ozsváth and Szabó from reduced Khovanov homology to the hat Heegaard
Floer homology of the branched double cover: statements.
-/
import Canon.Diagram.Presents
import Canon.HeegaardFloer.Hat
import Canon.Homology.FilteredComplex
import Canon.Homology.SpectralSequence
import Canon.Khovanov.Reduced
import Canon.Khovanov.ReducedComplex
import Canon.Knot.Determinant
import Canon.Manifold3.BranchedCover
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Heegaard Floer homology of branched double covers and Khovanov homology

Ozsváth and Szabó's spectral sequence starts at the reduced Khovanov homology of the mirror of a
link in the 3-sphere and converges to the hat Heegaard Floer homology of the double cover of the
sphere branched along the link, all with coefficients in the field with two elements.  As a
consequence the determinant of the link is at most the dimension of that Floer homology, which
is at most the dimension of the reduced Khovanov homology.

A diagram of the link is an oriented code `(D, o)`, the marked point lies on an arc of the
diagram, the branched double cover is any map `π : Y → S³` with
`Manifold3.IsDoubleBranchedCover π L.carrier`, and the hat Heegaard Floer homology is taken in
the model of nice Heegaard diagrams, as the relation `HeegaardFloer.IsHatHomology`.
-/

open scoped Manifold

namespace HeegaardFloer

/-- **The spectral sequence of Ozsváth and Szabó.**  Let `L` be a link in the 3-sphere, `(D, o)`
a diagram of `L`, `o'` an orientation of the mirror image `D.mirror` and `p` a marked arc of
`D.mirror`, which has the same arcs as `D`.  Then there is a filtered differential space `C` over
the field with two elements, of finite length, with the following properties; it is a filtered
complex with one term: a vector space with an endomorphism `d` of square zero and a decreasing
filtration by subspaces preserved by `d`.  The first page of the spectral sequence of `C` is the
reduced Khovanov complex of `D.mirror` marked at `p`: there are isomorphisms of the terms `E_1^q`
onto the chain groups of height `q` that carry the differential `d_1` to the Khovanov differential.
The second page is the reduced Khovanov homology of `D.mirror` with the orientation `o'`, marked at
`p`: every term `E_2^q` is isomorphic to the sum over `j` of its groups of homological degree
`q - n₋` and quantum degree `j`, where `n₋` is the number of negative crossings.  The spectral
sequence converges to the homology `ker d / im d`.  The sphere has a double cover branched along
`L`, and this homology is the hat Heegaard Floer homology of every double cover `Y` of the sphere
branched along `L`.  The filtration can also be numbered so that `E_1` in degree `i` is the part of
homological degree `i`: `HeegaardFloer.exists_spectralSequence_homologicalDegree`.

Catalogue: qt-thm-ozsvath-szabo-spectral-sequence-branched-double-cover
Convention: the filtration is written decreasing, step `q` being step `-q` of an increasing one, so `E_r^q` is its term of index `p = -q`, next to the chains of height `q`; the height is not shifted, as a shift only renumbers the filtration: `E_2^q` has homological degree `q - n₋` for `n₋` negative crossings.
First proved or stated (we believe): Ozsváth, Szabó (2003), On the Heegaard Floer homology of branched double-covers. -/
theorem exists_spectral_sequence_reducedChains_isHatHomology {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o L)
    (o' : D.mirror.Orientation) (p : D.mirror.Edge) :
    ∃ C : FilteredComplex.OfModules.{0, 0} (ZMod 2) (ComplexShape.refl Unit),
      C.HasFiniteLength ∧
      (∃ e : ∀ q, FilteredComplex.page C.differential C.differential
            (C.piece ()) (C.piece ()) (C.piece ()) 1 q ≃ₗ[ZMod 2]
          KhovanovB.reducedChains (ZMod 2) D.mirror p q,
        ∀ q, (e (q + 1)).toLinearMap ∘ₗ
            FilteredComplex.pageDifferential C.differential C.differential C.differential
              (C.piece ()) (C.piece ()) (C.piece ()) (C.piece ())
              C.differential_comp_self C.differential_comp_self 1 q =
          KhovanovB.reducedChainDifferential (ZMod 2) D.mirror p q ∘ₗ (e q).toLinearMap) ∧
      (∀ q, Nonempty (FilteredComplex.page C.differential C.differential
          (C.piece ()) (C.piece ()) (C.piece ()) 2 q ≃ₗ[ZMod 2]
        DirectSum ℤ fun j => KhovanovB.reducedHomology (ZMod 2) D.mirror o' p
          (q - (Finset.univ.filter fun c : Fin D.mirror.numCrossings =>
            D.mirror.sign o' c = -1).card) j)) ∧
      FilteredComplex.Converges C.differential C.differential
        (C.piece ()) (C.piece ()) (C.piece ()) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover π L.carrier) ∧
      ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
        (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover π L.carrier →
          IsHatHomology Y (↥(LinearMap.ker C.differential) ⧸
            (LinearMap.range C.differential).submoduleOf (LinearMap.ker C.differential)) :=
  sorry

/-- Let `L` be an oriented link in `ℝ³` with at least one component, regarded as a link in the
3-sphere, let `(D, o)` be a diagram of `L` and `p` a marked arc of `D`.  Then `L` has a
determinant, the sphere has a double cover branched along `L`, and every double cover
`π : Y → S³` branched along `L` has a hat Heegaard Floer homology with coefficients in the field
with two elements.  For every determinant `n` of `L`, every such cover `Y` and every hat
Heegaard Floer homology `V` of `Y`, the number `n` is at most the dimension of `V`, which is at
most the dimension of the sum, over all bidegrees, of the reduced Khovanov homology groups of
`(D, o)` marked at `p` over the field with two elements.  Every link in the 3-sphere is isotopic to
one that comes from `ℝ³`, and this one is unique up to isotopy: `Knot.Link.exists_isotopic_toSphere`
and `Knot.Link.isotopic_toSphere_iff`.

Catalogue: qt-cor-determinant-heegaard-floer-reduced-khovanov-rank-bounds
First proved or stated (we believe): Ozsváth, Szabó (2003), On the Heegaard Floer homology of branched double-covers. -/
theorem determinant_le_finrank_isHatHomology_le_finrank_reducedHomology {k : ℕ} (hk : 1 ≤ k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L) (p : D.Edge) :
    (∃ n, Knot.IsDeterminant L n) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover π L.toSphere.carrier) ∧
      ∀ (Y : Type*) [TopologicalSpace Y] [T2Space Y]
        (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover π L.toSphere.carrier →
          (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology Y V) ∧
          ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod 2) V],
            Knot.IsDeterminant L n → IsHatHomology Y V →
              n ≤ Module.finrank (ZMod 2) V ∧
              Module.finrank (ZMod 2) V ≤
                Module.finrank (ZMod 2)
                  (DirectSum (ℤ × ℤ) fun ij =>
                    KhovanovB.reducedHomology (ZMod 2) D o p ij.1 ij.2) :=
  sorry

end HeegaardFloer
