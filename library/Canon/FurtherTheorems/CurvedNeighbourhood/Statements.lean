/-
Regular neighbourhoods of curved complexes: the statement.
-/
import Canon.Knot.Stereographic
import Canon.Manifold3.WaldhausenSphere
import Canon.FurtherTheorems.CurvedNeighbourhood
import Canon.FurtherTheorems.SmoothNeighbourhood
import Canon.Published3.Topology.CompactIsotopy

/-!
# Regular neighbourhoods of curved complexes: the statement

* `Supplements.isotopic_curvedNeighbourhood`: the smooth regular neighbourhoods and the derived
  neighbourhoods of a subcomplex of a triangulation of three-space or of the 3-sphere agree up to
  ambient isotopy, and planar wedges of round circles are such subcomplexes.
-/

open Metric Published3 Set

universe u

namespace Supplements

/-- **Regular neighbourhoods of curved complexes.**  Let `M` be `ℝ³` or the unit sphere of `ℝ⁴`.

1. Let `X` be a finite subcomplex of a triangulation `T` of `M`, which need not be piecewise linear
   in the coordinates of `M`.  Every smooth regular neighbourhood `N` of `X` is carried onto every
   derived neighbourhood `D` of `X` for `T` by an ambient isotopy of `M` with compact support.
2. Every wedge `Γ` of `g` round circles in the plane `z = 0` of `ℝ³` is a finite subcomplex of a
   triangulation of `ℝ³`, and its image under inverse stereographic projection is one of a
   triangulation of the sphere.

Catalogue: qt-thm-w-std-bridge4-1-38-curved-regular-neighbourhoods
First proved or stated (we believe): This library. -/
theorem isotopic_curvedNeighbourhood :
    ((∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {X N D : Set (EuclideanSpace ℝ (Fin 3))} (T : SubcomplexTriangulation X E),
        Manifold3.IsSmoothRegularNeighbourhood X N → T.IsDerivedNeighbourhood D →
          ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' N = D) ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {X N D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (T : SubcomplexTriangulation X E),
        IsSmoothRegularNeighbourhood 3 X N → T.IsDerivedNeighbourhood D →
          ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' N = D) ∧
    ∀ (g : ℕ) (Γ : Set (EuclideanSpace ℝ (Fin 3))), Manifold3.IsPlanarCircleWedge g Γ →
      (∃ n : ℕ, Nonempty (SubcomplexTriangulation Γ (EuclideanSpace ℝ (Fin n)))) ∧
        ∃ n : ℕ, Nonempty (SubcomplexTriangulation (Knot.stereoInv '' Γ)
          (EuclideanSpace ℝ (Fin n))) :=
  sorry

end Supplements
