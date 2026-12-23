/-
The sweep-around property of Khovanov–Rozansky homology, proved.
-/
import Canon.FoamCategories.Ball.Proofs.MovieMaps
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.Assembly
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.MoveEvents
import Canon.FoamCategories.SweepAround.Statements

/-!
# The sweep-around property: proof

* `FoamCat.sweepAround_isKhRMap_id_proved`: sweep-around loops give the identity on `gl_N`
  Khovanov–Rozansky homology over the integers.
-/

noncomputable section

open scoped Manifold ContDiff

namespace FoamCat

attribute [local instance 10] TopCat.of.chartedSpace

/-- **The sweep-around property**, proved.

Route: that link cobordisms in space have one map each, which the published proof cites from
Ehrig–Tubbenhauer–Wedrich, is `FloerLinks.TwoColours.hasOneMovieMap`, proved from local maps
of events told by their degree and root value, flat events being split into Morse pieces
(`FloerLinks.EventValues.hasMorseDecomposition`). The chain maps of third moves, cited from
Elias–Krasner and written in the Soergel calculus of Elias–Khovanov, are found for three positive
crossings by matching the two cubes of foams (`FloerLinks.StagedLoops.exists_isThirdMove`); a
negative crossing is passed by a positive third move between two second moves. The arc of a
sweep-around loop is made plane by a motion of space and seen inverted
(`FloerLinks.SphereLoops.MovesOuterArc.map_eq_id`), so loops of plane arcs in a ball and of
turned arcs are left (`FloerLinks.SweepAssembly.sweepAround_isKhRMap_id_of_loops`), and a
turned arc is moved, by Alexander's theorem (`Knot.Link.exists_isotopy_closedBraid_slot_zero`),
to the outermost strand of a closed braid
(`FloerLinks.SphereLoops.hasTurnedModels_of_closureModels`). Departure: in place of equal
front and back sweep maps, the staged loop of that strand keeps the filtration by the crossings
of the braid and carries dots along the arcs (`FloerLinks.Sweep.hasStagedLoops`), so it is
diagonal on coloured resolutions and its root value makes it the identity
(`FloerLinks.Sweep.map_eq_id_of_isCarriedIsotopy`). With one colour the homology has rank one
and every cobordism is told by a sign (`FloerLinks.OnePigment.hasEventValues`). -/
theorem sweepAround_isKhRMap_id_proved {N : ℕ} (hN : 1 ≤ N) {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (f : Knot.Link.Isotopy L L) (hf : IsSweepAround c R f) :
    Nonempty (LinkPicture L) ∧
    (∀ P : LinkPicture L, Function.Bijective (LinkKhR.eval (N := N) (k := ℤ) P)) ∧
    (∃ S : Knot.LinkCobordism L L, S.IsTrackOf f) ∧
    ∀ S : Knot.LinkCobordism L L, S.IsTrackOf f →
      IsKhRMap N ℤ S (LinearMap.id : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L) ∧
        ∀ g : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L, IsKhRMap N ℤ S g → g = LinearMap.id :=
  if h : 2 ≤ N then
    FloerLinks.TopInputs.sweepAround_map_id (FloerLinks.TwoColours.hasOneMovieMap h)
      (FloerLinks.TwoColours.hasBallLoops h) (FloerLinks.TwoColours.hasTurnedArcs h)
      L c R f hf
  else by
    obtain rfl : N = 1 := by omega
    exact FloerLinks.OnePigment.sweepAround_isKhRMap_id_of_values
      (FloerLinks.ThirdMove.exists_triangleModel_of_localMaps
        (FloerLinks.ThirdMove.hasLocalMaps_side 1).1)
      FloerLinks.OnePigment.hasEventValues L c R f hf

end FoamCat
