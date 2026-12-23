/-
Witten's invariant of a manifold presented by the model link of a Seifert manifold.
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.LevelColour
import Canon.Bridge.Proofs.WRT.WittenValueUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ModelLinkValue

/-!
# Witten's invariant through a presentation in the colour of the level

The value of `WRT.IsWittenValue (k + 2)` on a manifold presented by a framed link `L` of at least
two components is `𝒟 ^ (-1 - ν)` times the value of `L` in the colour of the level `k` of `SU(2)`
divided by those of the curls, `𝒟⁻¹ = √(2/r) sin(π/r)` and `ν` the nullity of the linking matrix.
For the model link of a Seifert manifold the value of `L` is `Canon.CartanDatum.suModelValue`.

## Main results

* `WRT.IsWittenValue.eq_wittenSUFactor_mul`: the value from a presentation.
* `WRT.IsWittenValue.eq_suModelValue`: the value from the model link.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Metric Module

namespace WRT

open Canon Canon.CartanDatum

/-- Witten's root of level `k + 2` is minus the root of the level `k` of `SU(2)`. -/
theorem wittenRoot_eq_neg_suLevelRoot (k : ℕ) : wittenRoot (k + 2) = -suLevelRoot 2 k := by
  refine Units.ext ?_
  rw [Units.val_neg, coe_suLevelRoot_two]
  rfl

/-- The root of the level `k` of `SU(2)` is a primitive root of unity of order `4 (k + 2)`. -/
theorem isPrimitiveRoot_suLevelRoot_two (k : ℕ) :
    IsPrimitiveRoot ((suLevelRoot 2 k : ℂˣ) : ℂ) (4 * (k + 2)) := by
  rw [coe_suLevelRoot_two]
  convert Complex.isPrimitiveRoot_exp (4 * (k + 2)) (by omega) using 2
  push_cast
  field_simp
  ring

variable {k : ℕ} {L : SpatialFramedLink}

/-- A presented closed oriented 3-manifold in the lowest universe. -/
theorem IsWittenValue.eq_wittenSUFactor_mul_of_closedOrientedManifold
    {M : BordismB.ClosedOrientedManifold 3} {z : ℂ}
    (h : IsWittenValue (k + 2) M.carrier M.orientation z) (hL : M.toOther.IsPresentedBy L)
    (hn : 2 ≤ L.numComponents) {y : ℂ}
    (hy : (typeA 1).IsLinkColourValue (suLevelRoot 2 k) L (fun _ => levelColour 2 k) y) :
    z = L.wittenSUFactor 2 k * (y /
      ((∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^
          L.sigmaPos *
        (∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (-1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^
          L.sigmaNeg)) := by
  obtain ⟨t, ht, rfl⟩ := h.exists_eq_mul
  obtain ⟨s, hs, rfl⟩ := ht.exists_isValue
  rw [wittenRoot_eq_neg_suLevelRoot] at hs
  have hs' := hs.isWRTInvariant (by omega) (isPrimitiveRoot_suLevelRoot_two k)
  obtain ⟨D, hD⟩ := L.exists_representsFramed
  have hw : s = D.wrtValue (k + 2) (suLevelRoot 2 k) := hs'.unique
    ⟨⟨by omega, isPrimitiveRoot_suLevelRoot_two k⟩, L, hL, by
      rw [if_neg (by omega)]
      exact (hD.isWRTValue_iff _ _ _).2 rfl⟩
  obtain ⟨N, hN, g, -⟩ := hL
  have hb : (bettiNumber ℚ 1 M.carrier).toNat + (L.sigmaPos + L.sigmaNeg) = L.numComponents := by
    have h := hN.toNat_bettiNumber_add_sigma
    rwa [Canon.bettiNumber_congr ℚ g.toHomotopyEquiv 1] at h
  obtain ⟨hp, hq⟩ := hD.indices_eq_inertia
  rw [SpatialFramedLink.wittenSUFactor, levelScale_two_eq, ← hb, Nat.add_sub_cancel, pow_add,
    pow_one, hw, LinkDiagram.wrtValue, if_neg (by omega), hp, hq,
    hy.eq_bracketEval_kirbyJones hn hD, (sum_twist_mul_dimension_sq_eq_bracketEval_curl k).1,
    (sum_twist_mul_dimension_sq_eq_bracketEval_curl k).2, mul_assoc]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {T : Canon.ClosedOrientedManifold 3} {Φ : M ≃ₘ^∞⟮I, 𝓡 3⟯ T.carrier} {z : ℂ}

/-- **Witten's invariant from a presentation**: the value in the colour of the level, normalised
by the curls and the scale. -/
theorem IsWittenValue.eq_wittenSUFactor_mul (h : IsWittenValue (k + 2) M o z)
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ)
    (hL : T.IsPresentedBy L) (hn : 2 ≤ L.numComponents) {y : ℂ}
    (hy : (typeA 1).IsLinkColourValue (suLevelRoot 2 k) L (fun _ => levelColour 2 k) y) :
    z = L.wittenSUFactor 2 k * (y /
      ((∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^
          L.sigmaPos *
        (∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (-1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^
          L.sigmaNeg)) := by
  obtain ⟨t, t₀, ht, h₀, ht₀, rfl⟩ := h
  exact IsWittenValue.eq_wittenSUFactor_mul_of_closedOrientedManifold
    (M := BordismB.ClosedOrientedManifold.ofOther T)
    ⟨t, t₀, ht.of_diffeomorphic ⟨Φ, hΦ⟩, h₀, ht₀, rfl⟩ hL hn hy

/-- **Witten's invariant from the model link of a Seifert manifold.** -/
theorem IsWittenValue.eq_suModelValue (h : IsWittenValue (k + 2) M o z)
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ)
    (hL : T.IsPresentedBy L) {cs : List (List ℤ)} {g : ℕ}
    {e : Fin (seifertStrands cs g) ≃ Fin L.numComponents} (he : L.IsSeifertModel cs g e)
    (hn : 2 ≤ seifertStrands cs g) :
    z = L.wittenSUFactor 2 k * (suModelValue 2 k cs g /
      ((∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^
          L.sigmaPos *
        (∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (-1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^
          L.sigmaNeg)) :=
  h.eq_wittenSUFactor_mul hΦ hL (hn.trans_eq (by simpa using Fintype.card_congr e))
    (isLinkColourValue_suModelValue le_rfl he)

end WRT

end
