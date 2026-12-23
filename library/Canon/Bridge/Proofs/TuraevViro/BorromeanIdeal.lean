/-
An ideal triangulation of the exterior of the Borromean rings.
-/
import Canon.Bridge.Proofs.Knot.TubeFamilyExterior
import Canon.Bridge.Proofs.TuraevViro.BorromeanExterior
import Canon.Bridge.Proofs.TuraevViro.BorromeanTubes
import Canon.Knot.CompactComplement
import Canon.Lemmas.Knot.Longitude

/-!
# An ideal triangulation of the exterior of the Borromean rings

The sphere without the neighbourhoods of the skew edges in the eight octants is glued from eight
tetrahedra with all vertices ideal, and it is the exterior of three topological tubes about the
components, hence of every tube of every copy of the rings.

## Main results

* `Knot.Tube.exists_ideal_gluedTetrahedra_borromeanRings`
* `Knot.Link.IsBorromeanRings.exists_isCompactComplement_ideal`
-/

noncomputable section

open Set Metric TuraevViro Knot.BorromeanIdeal
open scoped Manifold

namespace Knot

variable {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}

/-- Every exterior of a copy of the Borromean rings has an ideal triangulation. -/
theorem Tube.exists_ideal_gluedTetrahedra_borromeanRings (hL : L.IsBorromeanRings) (T : Tube L) :
    ∃ G : GluedTetrahedra T.exterior, ∀ t a, G.ideal t a := by
  obtain ⟨T₀, -, -, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    borromeanRings isOpen_univ (Set.subset_univ _)
  obtain ⟨G, hG⟩ := exists_ideal_gluedTetrahedra
  obtain ⟨e⟩ := T₀.nonempty_homeomorph_exterior_of_isOpenEmbedding isOpenEmbedding_coreTube
    (fun i j h => disjoint_range_coreTube h) range_coreTube_core
  obtain ⟨e'⟩ := T.nonempty_homeomorph_exterior_borromeanRings hL T₀
  let h := G.homeo.trans ((Homeomorph.setCongr borromeanCore_eq).trans (e.trans e'.symm))
  exact ⟨{ G with homeo := h }, hG⟩

/-- A copy of the Borromean rings has a compact complement with an ideal triangulation. -/
theorem Link.IsBorromeanRings.exists_isCompactComplement_ideal (hL : L.IsBorromeanRings) :
    ∃ X, L.IsCompactComplement X ∧
      ∃ G : GluedTetrahedra ↥X, ∀ (t : G.Tet) (a : Fin 4), G.ideal t a := by
  obtain ⟨T, -, -, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    L isOpen_univ (Set.subset_univ _)
  exact ⟨T.exterior, ⟨T, rfl⟩, T.exists_ideal_gluedTetrahedra_borromeanRings hL⟩

end Knot

end
