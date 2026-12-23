/-
The knot complement theorem of Gordon and Luecke: proof.
-/
import Canon.Knot.GordonLuecke.Complement.Statements
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Other.Proofs.Knot.GordonLuecke.Proofs

/-!
# Proof of the knot complement theorem
-/

open Metric

namespace Knot

/-- Tame knots in the 3-sphere with homeomorphic complements are coarsely equivalent.

Route: a tube of a tame knot is thinned so that it extends to an open embedding of `S¹ × ℂ`, by
`Knot.isTame_iff_isTameKnot`; then the theorem for such knots is
`Canon.areHomeoEquivalent_of_homeomorph_compl_proved`.  As in the paper of Gordon and Luecke it is
reduced to the surgery theorem, by
`Canon.GordonLuecke.areHomeoEquivalent_of_homeomorph_compl_of_surgery`; Alexander's theorem on tori
in the sphere is in `Canon.GordonLuecke.isUnknotInSphere_or_exists_homeomorph_knotExterior`.  The
surgery theorem is `Canon.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved`.
In its proof Gabai's thin position is `Canon.GordonLuecke.SurgeryPair.exists_isThin_moved`, his
lemma on levels without trivial arcs is `Canon.GordonLuecke.SurgeryPair.exists_goodLevels`, Parry's
theorem on graphs with faces of all types is
`Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_periodic_type_not_uniform_region`, the
existence of a Scharlemann cycle is
`Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_scharlemannCycle`, and its torsion, which
excludes it, is in `Canon.GordonLuecke.SurgeryPair.isEmpty_scharlemannCycle`.
Departures: the cyclic surgery theorem is not used, as the slopes `1 / n` are treated for every
`n ≠ 0`; topological tame knots stand for smooth ones, and their tubes are smoothed first. -/
theorem coarseEquivalent_of_homeomorph_compl_proved
    (K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h₁ : IsTame K₁) (h₂ : IsTame K₂) (h : Nonempty (↥K₁ᶜ ≃ₜ ↥K₂ᶜ)) :
    CoarseEquivalent K₁ K₂ :=
  h.elim fun e => Canon.areHomeoEquivalent_of_homeomorph_compl_proved
    (isTame_iff_isTameKnot.1 h₁) (isTame_iff_isTameKnot.1 h₂) e

end Knot
