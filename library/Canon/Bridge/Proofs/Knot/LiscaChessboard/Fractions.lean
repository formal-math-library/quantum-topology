/-
The two-bridge knot of a continued fraction lies on the edge of a swept surface.
-/
import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkSmoothEquivalence
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Plat
import Canon.Bridge.Proofs.Knot.TwoBridgeSufficiency
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Chain
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlat

/-!
# Continued fractions and swept surfaces

For weights `a₁, …, aₙ` with value `p / q` the half turns `± aₙ, …, ± a₁` give a word with the
fraction `p / ± q`.  So the knot `b(p, m)` with `m ≡ ± q` modulo `p` is, forgetting orientations,
a knot on the edge of the swept surface of these half turns.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.exists_unorientedEquivalent_carrier_eq_edge`
-/

open scoped Manifold
open Metric Set Canon Canon.PlatModel

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

open UnorientedVirtualTangleDiagram (rationalTangleAux numCrossings_rationalTangleAux
  natAbs_continuedFractionPair_le_one)

/-- The half turns of the swept surface of a chain with the sign `s`: the weights in opposite
order, times `s`. -/
def chainTurns (s : ℤˣ) (a : List ℤ) (i : Fin a.length) : ℤ := s * a.get i.rev

/-- Weights with alternating signs have the fraction of the chain, up to a sign. -/
theorem continuedFractionPair_alternate (a : List ℤ) : ∀ s : ℤˣ, ∃ σ : ℤˣ,
    continuedFractionPair
      ((List.range a.length).map fun j => (s : ℤ) * (-1) ^ j * a.getD j 0) =
        ((σ : ℤ) * (ncfPair a).1, (σ : ℤ) * s * (ncfPair a).2) := by
  induction a with
  | nil => exact fun s => ⟨1, by simp [continuedFractionPair]⟩
  | cons x l ih =>
    intro s
    obtain ⟨σ, hσ⟩ := ih (-s)
    refine ⟨σ * s, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      continuedFractionPair]
    rw [show ((fun j => (s : ℤ) * (-1) ^ j * (x :: l).getD j 0) ∘ Nat.succ) =
      fun j => ((-s : ℤˣ) : ℤ) * (-1) ^ j * l.getD j 0 from funext fun j => by
        simp [pow_succ]]
    rw [hσ, ncfPair_cons]
    have hs : (s : ℤ) * s = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    simp only [List.getD_cons_zero, pow_zero, mul_one, Units.val_mul, Units.val_neg]
    ext
    · ring
    · linear_combination -((σ : ℤ) * (ncfPair l).1) * hs

/-- The word of the swept surface of a chain has the fraction `± q / p`. -/
theorem continuedFractionPair_surfaceWord (s : ℤˣ) (a : List ℤ) : ∃ σ : ℤˣ,
    continuedFractionPair (surfaceWord a.length (chainTurns s a)) =
      ((σ : ℤ) * s * (ncfPair a).2, (σ : ℤ) * (ncfPair a).1) := by
  obtain ⟨σ, hσ⟩ := continuedFractionPair_alternate a s
  refine ⟨σ, ?_⟩
  have hw : ∀ j ∈ List.range a.length, bandPower (decide (Even (j + 1)))
      (turns (chainTurns s a) (a.length - 1 - j)) = (s : ℤ) * (-1) ^ j * a.getD j 0 := by
    intro j hj
    rw [List.mem_range] at hj
    have ht : turns (chainTurns s a) (a.length - 1 - j) = (s : ℤ) * a.getD j 0 := by
      rw [turns, dif_pos (by omega), chainTurns, List.getD_eq_getElem _ _ hj]
      simp only [List.get_eq_getElem, Fin.val_rev]
      congr 2
      omega
    rw [ht]
    rcases Nat.even_or_odd j with he | he
    · simp [bandPower, he.neg_one_pow, Nat.not_even_iff_odd.2 he.add_one]
    · simp [bandPower, he.neg_one_pow, he.add_one]
  rw [surfaceWord, List.map_congr_left hw, continuedFractionPair, hσ]
  simp

/-- A knot `b(p, m)` is, forgetting orientations, a knot on the edge of the swept surface of a
chain with value `p / q`, `q ≡ ± m` modulo `p`. -/
theorem exists_unorientedEquivalent_carrier_eq_edge
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ} {m : ℤ} (hp : 1 < p)
    (hK : K.toPeriodOneKnot.1.IsTwoBridgeOfType p m) (a : List ℤ) (h1 : (ncfPair a).1 = p)
    (h2 : (ncfPair a).2 ≡ m [ZMOD p] ∨ (ncfPair a).2 ≡ -m [ZMOD p]) :
    ∃ (s : ℤˣ) (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      K.UnorientedEquivalent K' ∧ K'.carrier = edge a.length (chainTurns s a) := by
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, (s : ℤ) * (ncfPair a).2 ≡ m [ZMOD p] := by
    rcases h2 with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h.neg⟩
  obtain ⟨l, hrep, hpair⟩ := hK
  obtain ⟨K₁, hK₁, himg⟩ := PlatModel.exists_knot_image_platSet_twistWord hrep (by
    change 0 < (rationalTangleAux true l).numCrossings
    rw [numCrossings_rationalTangleAux, Nat.pos_iff_ne_zero]
    intro h0
    have := (natAbs_continuedFractionPair_le_one l h0).2
    have hd : (continuedFractionPair l).2.natAbs = p := by
      rcases hpair with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    omega)
  obtain ⟨e, hKA⟩ := Link.exists_isotopicB_ofPeriodOne hK₁
  set A := Link.ofPeriodOne K₁.1 e
  set w := surfaceWord a.length (chainTurns s a)
  -- the plats of the two words
  obtain ⟨τ, hτ, hτm⟩ : ∃ τ : ℤˣ, (continuedFractionPair l).2 = (τ : ℤ) * p ∧
      ((p : ℤ) ∣ m - τ * (continuedFractionPair l).1 ∨
        (p : ℤ) ∣ m * (τ * (continuedFractionPair l).1) - 1) := by
    rcases hpair with ⟨h, hm⟩ | ⟨h, hm⟩
    · exact ⟨1, by simp [h], by simpa using hm⟩
    · refine ⟨-1, by simp [h], hm.imp (fun h => by simpa using h) fun h => ?_⟩
      have := h.neg_right
      simpa [neg_add, sub_eq_add_neg, add_comm] using this
  obtain ⟨σ, hσ⟩ := continuedFractionPair_surfaceWord s a
  have hττ : (τ : ℤ) * τ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hσσ : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  obtain ⟨g, hg, hgi⟩ := TwoBridgeCover.exists_isotopicB_refl_image_platSet l w (σ * τ) (by
      rw [hσ, hτ, h1, Units.val_mul]
      linear_combination -((σ : ℤ) * p) * hττ) (by
      obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.1 hs
      rw [hσ, hτ, Units.val_mul]
      rcases hτm with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact Or.inl ⟨v - u, by
          linear_combination (τ : ℤ) * s * (ncfPair a).2 * hσσ - (τ : ℤ) * hu +
            (τ : ℤ) * hv + (continuedFractionPair l).1 * hττ⟩
      · exact Or.inr ⟨(τ : ℤ) * (v - τ * (continuedFractionPair l).1 * u), by
          linear_combination (τ : ℤ) * s * (ncfPair a).2 * (continuedFractionPair l).1 * hσσ +
            hv - (τ : ℤ) * (continuedFractionPair l).1 * hu -
            ((p : ℤ) * (v - τ * (continuedFractionPair l).1 * u)) * hττ⟩)
  -- a link on the second plat and one on the edge
  obtain ⟨n, B, C, hB, hBC, hC⟩ : ∃ (n : ℕ) (B C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      B.carrier = platSet (twistWord true w) ∧ B.IsotopicB C ∧
        C.carrier = edge a.length (chainTurns s a) := by
    obtain ⟨L₂, hL₂⟩ := PlatModel.exists_link_image_platSet (PlatModel.twistWord_image true w)
    obtain ⟨L₃, hiso, hL₃⟩ := exists_isIsotopic_image_eq_edge hL₂
    obtain ⟨e₃, he₃⟩ := Link.exists_isotopicB_ofPeriodOne
      (L := Link.ofPeriodOne L₂ (Equiv.refl _)) (M := L₃)
      (by rwa [Link.toPeriodOne_ofPeriodOne])
    exact ⟨_, _, _, (Link.carrier_ofPeriodOne _ _).trans hL₂, he₃,
      (Link.carrier_ofPeriodOne _ _).trans hL₃⟩
  have hAB : OrientationPreservingEquivalent A.toSphere.carrier B.toSphere.carrier := by
    refine ⟨g, TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl hg isOpen_univ
      fun _ => rfl, ?_⟩
    rw [Link.carrier_toSphere, Link.carrier_toSphere, hB, Link.carrier_ofPeriodOne, himg]
    exact hgi
  obtain rfl : 1 = n := Link.eq_of_orientationPreservingEquivalent _ _ hAB
  exact ⟨s, C, hKA.equivalent.unorientedEquivalent.trans
    ((Link.unorientedEquivalent_toSphere_iff.1
      (Link.unorientedEquivalent_of_orientationPreservingEquivalent _ _ hAB)).trans
      hBC.equivalent.unorientedEquivalent), hC⟩

end Knot.SliceRibbon.Lisca.Chessboard

end
