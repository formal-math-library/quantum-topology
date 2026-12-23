/-
The pair of generators of the group of a knot of bridge number two, at a meridian.
-/
import Canon.Bridge.Proofs.Knot.CodeMeridian
import Canon.Bridge.Proofs.Knot.TwoBridgeRational
import Canon.Lemmas.APolynomial.Knot
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Pair
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Knot

/-!
# The two-bridge pair of a knot of bridge number two

A knot of the 3-sphere isotopic to a knot of bridge number two is drawn by the closure of a
rational tangle with odd denominator. Its group has the pair of generators of the tangle, and
the first of them is conjugate to the meridian of any peripheral pair or to its inverse, as all
generators of Wirtinger are.

## Main results

* `Knot.exists_isTwoBridgePair_of_bridgeNumber_eq_two`
-/

noncomputable section

open scoped Manifold
open Metric Canon Canon.CharacterVariety Canon.UnorientedVirtualTangleDiagram

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The group of a knot isotopic to one of bridge number two has a two-bridge pair whose first
element is conjugate to a given meridian or to its inverse. -/
theorem exists_isTwoBridgePair_of_bridgeNumber_eq_two (hK : K.IsotopicB K₀.toSphere)
    (hb : bridgeNumber K₀ = 2) {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (hp : IsPeripheralPair K μ ℓ) :
    ∃ (l : List ℤ) (a b : FundamentalGroup K.complement x), IsTwoBridgePair l a b ∧
      Odd (Canon.continuedFractionPair l).2 ∧ (IsConj a μ ∨ IsConj a μ⁻¹) := by
  obtain ⟨p, m, hp1, hpodd, l, hrep, hpair⟩ := exists_isTwoBridgeOfType_of_bridgeNumber_eq_two hb
  have habs : (Canon.continuedFractionPair l).2.natAbs = p := by
    rcases hpair with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hd : Odd (Canon.continuedFractionPair l).2 := Int.natAbs_odd.1 (habs ▸ hpodd)
  have hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings := by
    show 0 < (rationalTangleAux true l).numCrossings
    rw [numCrossings_rationalTangleAux, Nat.pos_iff_ne_zero]
    intro h0
    have := (natAbs_continuedFractionPair_le_one l h0).2
    omega
  obtain ⟨P, o, hD, hiso⟩ := UnorientedDiagram.Represents.exists_isDiagramOf hrep
  let D := P.toLinkDiagram o
  have x₀ : Fin D.numCrossings × Fin 4 := (hiso.2.choose.symm ⟨0, hc⟩, 0)
  obtain ⟨a, b, hrel, hconj, huniq, hexists⟩ := LinkDiagram.exists_pair_of_denominatorClosure
    ((Diagram.PD.isDiagramOf_iff_represents.1 hD).isKnotDiagram_iff.2 K₀.toPeriodOneKnot.2) x₀ hiso
  have hinv : ∀ {G : Type} [Group G] {g g' : G}, IsConj g g' → IsConj g⁻¹ g'⁻¹ := fun h => by
    simpa using h.zpow_right (-1)
  have hP : IsTwoBridgePair l a b := by
    refine ⟨closure_pair_eq_top hrel huniq hexists, hrel, ?_, hexists⟩
    rcases hconj a (.inl rfl) with ha | ha <;> rcases hconj b (.inr rfl) with hb | hb
    · exact .inl (hb.trans ha.symm)
    · exact .inr (hb.trans (hinv ha.symm))
    · exact .inr (hb.trans (by simpa using hinv ha.symm))
    · exact .inl (hb.trans ha.symm)
  -- to the given knot
  obtain ⟨x₁, μ₁, ℓ₁, hp₁⟩ := exists_basePoint_isPeripheralPair K₀.toSphere
  obtain ⟨E, rfl, -⟩ := hK.symm.exists_mulEquiv_of_isPeripheralPair hp₁ hp
  obtain ⟨F, hF⟩ := exists_mulEquiv_wirtingerGroup_of_isPeripheralPair hD hp₁
  refine ⟨l, E (F a), E (F b), hP.map (F.trans E), hd, ?_⟩
  have key : IsConj (F a) μ₁ ∨ IsConj (F a) μ₁⁻¹ := by
    rcases hconj a (.inl rfl) with h | h <;> replace h := F.toMonoidHom.map_isConj h
    · exact (hF x₀).imp h.trans h.trans
    · rw [map_inv] at h
      exact (hF x₀).symm.imp (fun h' => h.trans (by simpa using hinv h'))
        fun h' => h.trans (hinv h')
  exact key.imp E.toMonoidHom.map_isConj fun h => by simpa using E.toMonoidHom.map_isConj h

end Knot

end
