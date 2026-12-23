/-
Whether a map of pieces has a power fixed by its degree depends on the pieces alone.
-/
import Canon.FoamCategories.Ball.Proofs.FlatWindowValues
import Canon.FoamCategories.Ball.Proofs.PowerLocality
import Canon.Lemmas.FloerLinks.Locality.EntryTransfer
import Canon.Lemmas.FloerLinks.Monochrome.Survivors

/-!
# The sided powers of pieces

Away from the steps the functional and the cycle see a map by its entries at the coloured
resolutions that keep the pigments at every crossing.  Those into and out of the oriented
resolution of one pigment vanish in one completion of the pieces when they vanish in another, and
the entry between the oriented ones is the root value.  So the sided power passes on.

## Main results

* `FloerLinks.LocalMaps.isPieceLocal_sidedNormal`: **the sided powers are those of the pieces.**
* `FloerLinks.LocalMaps.hasFlatPowerLocality`: also with no crossing inside.
* `FloerLinks.LocalMaps.hasPowerLocality`: so is the power with both sides in degree zero.
-/

noncomputable section

open FoamCat GlFoam

namespace FloerLinks.LocalMaps

open Monochrome Sweep RootValue Locality

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- **The sided powers are those of the pieces.** -/
theorem isPieceLocal_sidedNormal (hN : 0 < N) (side : Bool) :
    IsPieceLocal (sidedNormal N side) := by
  intro D D' E E' U m m' d e tf f F _ _ _ _ hA hA' hs hs' hf hF hP
  obtain ⟨-, -, -, hD, hD', -⟩ := id hA
  obtain ⟨-, -, -, hE, hE', -⟩ := id hA'
  obtain ⟨p, hp, hn⟩ := IsSidedNormal.exists_isRootNormal hD hD' hP
  obtain ⟨q, hq, hqn⟩ := exists_power_of_sameInside hN hA hA' hs hs' hf hF hp hn
  obtain ⟨r, -, h⟩ := hP
  refine ⟨q, hq, fun _ _ a => ?_⟩
  have hrule := h hD hD' a
  cases side <;> simp only [Bool.false_eq_true, if_true, if_false] at hrule ⊢
  · rw [carriesVector_iff hD hD'] at hrule
    have key : CarriesVector (monochromeCycle hE a) (monochromeCycle hE' a) (F.toFun 0)
        (componentEntries F (orientedColoured hE a) (orientedColoured hE' a)) := by
      refine (carriesVector_iff hE hE' a).2 fun y hy => ?_
      split_ifs with hy₀
      · rw [hy₀]
      by_contra hne
      obtain ⟨y₀, hy₀', hne₀, hback⟩ := exists_entry_transfer' hA hA' hs hs' hf hF hy hne
      rw [hrule y₀ hy₀', if_neg fun h₀ => hy₀ (hback h₀)] at hne₀
      exact hne₀ rfl
    rwa [← hqn hE a, monochromeValue, key.value (monochromeFunctional_differential hE' a),
      monochromeFunctional_monochromeCycle, mul_one]
  · rw [carriesFunctional_iff hD hD'] at hrule
    have key : CarriesFunctional (monochromeFunctional E a) (monochromeFunctional E' a) (F.toFun 0)
        (componentEntries F (orientedColoured hE a) (orientedColoured hE' a)) := by
      refine (carriesFunctional_iff hE hE' a).2 fun x hx => ?_
      split_ifs with hx₀
      · rw [hx₀]
      by_contra hne
      obtain ⟨x₀, hx₀', hne₀, hback⟩ := exists_entry_transfer hA hA' hs hs' hf hF hx hne
      rw [hrule x₀ hx₀', if_neg fun h₀ => hx₀ (hback h₀)] at hne₀
      exact hne₀ rfl
    rwa [← hqn hE a, monochromeValue, key.value (extendedDifferential_monochromeCycle hE a),
      monochromeFunctional_monochromeCycle, mul_one]

/-- **Between diagrams without crossings inside the sided powers are those of the pieces.** -/
theorem hasFlatPowerLocality (hN : 0 < N) : HasFlatPowerLocality N :=
  fun side _ _ _ _ _ _ _ _ _ _ _ _ t₁ t₂ t₃ t₄ hA hA' hs hs' hf hF hP =>
    ⟨numCrossings_eq hs hP.1, numCrossings_eq hs' hP.2.1,
      isPieceLocal_sidedNormal hN side t₁ t₂ t₃ t₄ hA hA' hs hs' hf hF hP.2.2⟩

/-- **The power that a degree fixes is that of the pieces.** -/
theorem hasPowerLocality (hN : 0 < N) : HasPowerLocality N := by
  intro D D' E E' U m m' d e tf f F t₁ t₂ t₃ t₄ hA hA' hs hs' hf hF ⟨p, hp, hn, hb⟩
  obtain ⟨q, hq, hqn⟩ := exists_power_of_sameInside hN hA hA' hs hs' hf hF hp hn
  refine ⟨q, hq, hqn, fun he hE hE' a => ?_⟩
  have side : ∀ b, IsSidedNormal b e F := fun b =>
    isPieceLocal_sidedNormal hN b t₁ t₂ t₃ t₄ hA hA' hs hs' hf hF ⟨p, hp, fun hD hD' a => by
      cases b <;> simp only [Bool.false_eq_true, if_true, if_false]
      exacts [(hb he hD hD' a).2, (hb he hD hD' a).1]⟩
  obtain ⟨q₁, h₁, hF₁⟩ := side true
  obtain ⟨q₂, h₂, hF₂⟩ := side false
  obtain rfl : q₁ = q := by omega
  obtain rfl : q₂ = q₁ := by omega
  exact ⟨by simpa using hF₁ hE hE' a, by simpa using hF₂ hE hE' a⟩

end FloerLinks.LocalMaps

end
