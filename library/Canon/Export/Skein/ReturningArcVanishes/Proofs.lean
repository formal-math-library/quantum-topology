/-
Stated links with a returning arc: the proof.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Vanishing
import Canon.Export.Skein.ReturningArcVanishes.Statements

/-!
# Stated links with a returning arc vanish

Proof that a link of a marked surface with a returning arc has class zero in the stated skein
module of the punctured surface.
-/

open scoped Manifold ContDiff

universe u v

namespace Export

/-- A link of a marked surface with a returning arc is zero in the stated skein module of the
punctured surface.

Route: `Export.mk_eq_zero_of_returningArc`.  An edge of the punctured surface next to a marked
point is a line (`exists_boundaryLine`, `not_isCompact_edge`), so a half-disc lies under the arc
(`exists_halfDisc_of_isTrivialArcOf`) and the arc is moved over a half-plane through its ends
(`exists_isotopicB_intoHalfPlane`).  With straight ends (`exists_isPrepared`) the ends of heights
between those of the arc are exchanged with its higher end (`mk_eq_zero_of_exchange`, from
`Skein.StatedSkein.exists_endStrands_of_endStrandsNeg`), until the arc can be inserted from the
half-plane (`mk_eq_zero_of_alone`), where it is zero for degree reasons
(`mk_halfPlane_eq_zero`). -/
theorem statedSkein_mk_eq_zero_of_hasReturningArc_proved {S : Type u} [TopologicalSpace S]
    [T2Space S] [SecondCountableTopology S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S]
    (U : TopologicalSpace.Opens S) (MS : Skein.MarkedSurface S (U : Set S)ᶜ)
    (oU : Manifold.Orientation (𝓡∂ 2) U) (hoU : oU.Preserves MS.orientation Subtype.val)
    {R : Type v} [CommRing R] (r : Rˣ) (T : Skein.StatedSurfaceTangle (𝓡∂ 2) U)
    (hlink : IsMarkedSurfaceLink T) (harc : HasReturningArc (𝓡∂ 2) T) :
    Skein.StatedSkein.mk oU R r T = 0 := by
  obtain ⟨hT, γ, hγ, h0, h1, hcomp, htriv⟩ := harc
  refine mk_eq_zero_of_returningArc r (fun p hp hpb => ?_) hlink.1 hT hγ h0 h1 hcomp htriv
  have hmem : p ∈ {q | ∃ l, q ∈ T.1.2 l} := by
    rw [T.iUnion_ends_eq_inter_boundary]
    exact ⟨hp, Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb⟩
  obtain ⟨l, hl⟩ := hmem
  rcases Int.units_eq_one_or l with rfl | rfl
  · exact exists_boundaryLine oU hpb (not_isCompact_edge oU hpb (hlink.2 p hl))
  · exact absurd hl (by rw [show T.1.2 (-1) = ∅ from hlink.1]; exact Set.notMem_empty p)

end Export
