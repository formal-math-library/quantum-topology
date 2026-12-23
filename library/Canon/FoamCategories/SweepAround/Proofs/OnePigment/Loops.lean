/-
Tracks of loops of links have the identity with one pigment.
-/
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.Values
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra

/-!
# Loops with one pigment

A cobordism from a link to itself that is the track of an isotopy has Euler characteristic zero
between any two pictures, as has the cobordism that compares the two pictures.  So once events
have their values, and every cobordism a movie, each loop of links acts as the identity.

## Main results

* `FloerLinks.OnePigment.hasOneMovieMap`: one map for every cobordism.
* `FloerLinks.OnePigment.isKhRMap_id`: tracks of loops have the identity.
-/

noncomputable section

open FoamCat Knot AlgebraicTopology FurtherNotions.CobordismSign
open scoped Manifold ContDiff

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [CommRing k]

/-- One map for every cobordism, from existence and the values of events. -/
theorem hasOneMovieMap (hev : HasEventValues k)
    (hex : ∀ (X Y : DrawnLink) (S : LinkCobordism X.link Y.link), ∃ f, IsMovieMap 1 k X Y S f) :
    Ball.HasOneMovieMap 1 k := fun X Y S =>
  let ⟨f, hf⟩ := hex X Y S
  ⟨f, hf, fun _ hg => eq_of_isMovieMap hev hg hf⟩

/-- **The track of a loop has the identity.** -/
theorem isKhRMap_id (hev : HasEventValues k) (hM : Ball.HasOneMovieMap 1 k) {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {φ : Link.Isotopy L L}
    {S : LinkCobordism L L} (hS : S.IsTrackOf φ) :
    IsKhRMap 1 k S (LinearMap.id : LinkKhR 1 k L →ₗ[k] LinkKhR 1 k L) := by
  intro x P Q S₁ f hf h
  obtain ⟨g, hg, -⟩ := hM P.target Q.target (Ball.between P Q)
  rw [LinearMap.id_apply, ← LinkKhR.map_eval_eq x hg (Ball.isotopicB_stack_between P Q)]
  have h₁ : eulerCharacteristic S₁.surface = 0 := by
    rw [LinkCobordism.eulerCharacteristic_congr (Ball.cancel_picture_track P
        (isotopicB_trans h (Ball.isotopicB_stack_conj P S Q).symm)),
      Ball.eulerCharacteristic_conj, Lasagna.GlTwo.eulerCharacteristic_track hS]
  obtain ⟨_, _, _, hP⟩ := P.isTrack
  have hs : sign S₁ = sign (Ball.between P Q) := by
    obtain ⟨_, _, _, hQ⟩ := Q.isTrack
    have h₂ := sign_congr h
    have h₃ := sign_congr (Ball.isotopicB_stack_between P Q)
    rw [sign_stack, sign_of_isTrackOf hP, mul_one] at h₂ h₃
    rw [h₂, h₃, sign_stack, sign_of_isTrackOf hS, mul_one]
  have e := hasSphereValue_of_isMovieMap hev hg
  have e₁ := hasSphereValue_of_isMovieMap hev hf
  rw [Ball.eulerCharacteristic_between] at e
  rw [h₁, hs] at e₁
  rw [smul_left_cancel _ (e₁.unique e)]

end FloerLinks.OnePigment

end
