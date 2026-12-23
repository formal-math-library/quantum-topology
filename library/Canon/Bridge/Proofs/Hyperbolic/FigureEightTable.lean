/-
The complement of the standard figure eight as two glued tetrahedra.
-/
import Canon.Other.Proofs.Knot.Families.FigureEight
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.Drilled
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.DrilledPath
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.DrilledTableData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.Subdivided
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.SphereTriangulation
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.OfFacets
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FacetTableKernel
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableKernel

/-!
# The complement of the figure-eight knot as two glued tetrahedra

The certificate of `Canon.UpperHalfSpace3.FigureEight` leads from the coned-off figure eight to a
table of two ideal tetrahedra.  The facet table and the table moves are checked on packed numbers:
the kernel then takes a small part of the time that the checks on lists take.  No group is
involved, so the certificates of the small knots apply to the table.

## Main definitions

* `Hyperbolic.figureEightTable`: the table of the two tetrahedra.

## Main results

* `Hyperbolic.nonempty_eightKnot_compl_homeomorph_space`
-/

noncomputable section

namespace Hyperbolic

open Canon Canon.UpperHalfSpace3.FigureEight Canon.UpperHalfSpace3.FigureEight.Certificate
open Canon.FacetComplex Canon.GluedTetrahedra VolumeConjecture.Expansion

/-- The table of the two ideal tetrahedra of the figure-eight knot. -/
def figureEightTable : Canon.GluedTetrahedra.Table :=
  [⟨397, 472, 436, 286, 15⟩, ⟨75, 114, 216, 180, 15⟩]

/-- The complement of the standard figure eight is the space of the table. -/
theorem nonempty_eightKnot_compl_homeomorph_space :
    Nonempty (↥(KnotExample.eightKnot.sphereImage)ᶜ ≃ₜ
      Canon.GluedTetrahedra.Space figureEightTable) := by
  obtain ⟨a⟩ := nonempty_homeomorph_eightKnot_compl
  obtain ⟨b⟩ :=
    (isPairHomeomorphic_subdivided.trans isPairHomeomorphic_core).nonempty_homeomorph_diff
  obtain ⟨c⟩ := nonempty_homeomorph_coneOff canConeOff_knot
  obtain ⟨d⟩ := isPairHomeomorphic_drilledPath.nonempty_homeomorph_diff
  obtain ⟨s⟩ := nonempty_homeomorph_of_checkFacets
    (show checkFacets 192 63 drilledPathFacets drilledVertices drilledTable = true from
      FacetKernel.checkFacets_of_packed (by decide +kernel))
  obtain ⟨m⟩ := nonempty_homeomorph_of_checkMoves
    (show checkMoves drilledTableMoves drilledTable figureEightTable = true from
      TableKernel.checkMoves_of_check (by decide +kernel))
  have hcone := Set.Subset.antisymm
    (realization_subset_of_coversFaces (N := 192) coversFaces_drilledFacets.2)
    (realization_subset_of_coversFaces coversFaces_drilledFacets.1)
  rw [hcone] at c
  exact ⟨((((a.symm.trans b.symm).trans c.symm).trans d.symm).trans s).trans m⟩

end Hyperbolic

end
