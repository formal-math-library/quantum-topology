/-
Stated links with a returning arc.
-/
import Canon.Export.Skein.MarkedSurfaceLink
import Canon.Export.Skein.ReturningArc
import Canon.Skein.MarkedSurface
import Canon.Skein.StatedAlgebra

/-!
# Stated links with a returning arc vanish

A link of a marked surface that has a returning arc is zero in the stated skein module of the
punctured surface.
-/

open scoped Manifold ContDiff

universe u v

namespace Export

/-- Let `MS` be a marked surface, `U` the punctured surface, that is, the complement of the marked
points, with the induced orientation, and `T` a stated tangle of `U` which is a link of the
marked surface.  If `T` has a returning arc then its class in the stated skein module of `U` at
any unit `r`, in the role of `q ^ (1/2)`, is zero.

Convention: a returning arc is an arc component that turns back to its boundary edge and can be moved into it, ends fixed, past nothing else of the diagram; for other arcs with both ends in one edge the class need not vanish.

Catalogue: qt-thm-w-export-hasreturningarc-stated-mk-eq-zero -/
theorem statedSkein_mk_eq_zero_of_hasReturningArc {S : Type u} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (U : TopologicalSpace.Opens S) (MS : Skein.MarkedSurface S (U : Set S)ᶜ)
    (oU : Manifold.Orientation (𝓡∂ 2) U) (hoU : oU.Preserves MS.orientation Subtype.val)
    {R : Type v} [CommRing R] (r : Rˣ) (T : Skein.StatedSurfaceTangle (𝓡∂ 2) U)
    (hlink : IsMarkedSurfaceLink T) (harc : HasReturningArc (𝓡∂ 2) T) :
    Skein.StatedSkein.mk oU R r T = 0 :=
  sorry

end Export
