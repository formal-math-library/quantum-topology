/-
The sweep-around property with one pigment, from the third move and the values of events.
-/
import Canon.FoamCategories.Ball.Proofs.MovieCoreAssembly
import Canon.FoamCategories.SweepAround.Proofs.Assembly
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.Loops
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.SaddleEvent
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.Steps
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Assembly
import Canon.Lemmas.FloerLinks.MoveStep.Proofs.ReidemeisterStep
import Canon.Lemmas.FloerLinks.Reidemeister.StandardMoves
import Canon.Lemmas.FloerLinks.SameLink.Proofs.Assembly

/-!
# Sweep-around loops with one pigment

With one pigment every cobordism between drawn links has a movie, given a model of one third move,
and once events have their values it has one map; so every loop of links, a sweep-around loop
among them, acts as the identity.

## Main results

* `FloerLinks.OnePigment.sweepAround_isKhRMap_id_of_values`: the whole statement.
-/

noncomputable section

open FoamCat Knot CategoryTheory
open scoped Manifold ContDiff

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [CommRing k]
variable (htri : ∃ S S' c r, MovePlacement.IsMoveModel 1 S S' c r ∧
    IsMoveShape S (roundDisc c r) 0 3 3 ∧
    MovePlacement.HasTriangleType S (roundDisc c r) 0 true true true)

include htri in
/-- With one pigment every cobordism between drawn links has a map of a movie. -/
theorem hasMovieMaps : MovieExist.HasMovieMaps 1 k := by
  have hcyl : MovieExist.HasSameLinkMaps 1 k := SameLink.hasSameLinkMaps 1 k
  refine MovieCoreAssembly.hasMovieMaps hcyl fun K hK => ?_
  cases K
  case isotopy => exact absurd rfl hK
  case reidemeister =>
    exact MoveStep.hasStepMaps_reidemeister hcyl (MovePlacement.hasMoveMaps_of_models
      (MovePlacement.hasMoveModels_of_triangle Nat.one_pos htri))
  case birth => exact MorseFlat.hasStepMaps_birth
  case death => exact MorseFlat.hasStepMaps_death
  case saddle => exact MorseFlat.hasStepMaps_saddle hcyl

include htri in
/-- **The whole statement with one pigment**, from the values of events. -/
theorem sweepAround_isKhRMap_id_of_values (hev : HasEventValues ℤ) {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (f : Link.Isotopy L L) (hf : IsSweepAround c R f) :
    Nonempty (LinkPicture L) ∧
    (∀ P : LinkPicture L, Function.Bijective (LinkKhR.eval (N := 1) (k := ℤ) P)) ∧
    (∃ S : LinkCobordism L L, S.IsTrackOf f) ∧
    ∀ S : LinkCobordism L L, S.IsTrackOf f →
      IsKhRMap 1 ℤ S (LinearMap.id : LinkKhR 1 ℤ L →ₗ[ℤ] LinkKhR 1 ℤ L) ∧
        ∀ g : LinkKhR 1 ℤ L →ₗ[ℤ] LinkKhR 1 ℤ L, IsKhRMap 1 ℤ S g → g = LinearMap.id := by
  have hM : Ball.HasOneMovieMap 1 ℤ := hasOneMovieMap hev fun X Y S => hasMovieMaps htri X Y S
  refine SweepAssembly.sweepAround_isKhRMap_id_of_inputs hM
    (fun hL m L' _ _ φ _ => ?_) L c R f hf
  have hS := φ.isTrackOf_track (Equiv.refl _) fun _ _ => rfl
  exact ModuleCat.hom_ext ((hL.existsUnique _).unique (Ball.isKhRMap_linkFunctor_map hL φ hS)
    (isKhRMap_id hev hM hS))

end FloerLinks.OnePigment

end
