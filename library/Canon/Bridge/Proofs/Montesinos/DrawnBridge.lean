/-
The bridge number of a link drawn by a word.
-/
import Canon.Bridge.Proofs.Knot.MorseWord.Realisation
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Montesinos.BridgeWord
import Canon.Knot.BridgeNumber
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness

/-!
# Bridge positions of a drawn link

A link drawn by a word at whose minima a strand climbs to a crossing is isotopic to a Morse link
with as many maxima as the word: relabelling and reversing components keep the Morse condition
and the maxima, so it is enough that the word is seen on some Morse link.

## Main results

* `Knot.exists_isMorse_of_draws`
-/

open scoped Manifold
open Canon

namespace Canon.SlicedTangle

theorem isMaximum_forgetDirections :
    ∀ x : Slice Unit (NoCoupon Unit),
      UnorientedWord.isMaximum x.forgetDirections = isCapSlice x
  | ⟨_, .crossing _ _ _, _⟩ | ⟨_, .cup _, _⟩ | ⟨_, .cap _, _⟩ => rfl
  | ⟨_, .coupon box, _⟩ => box.elim

end Canon.SlicedTangle

namespace Knot

variable {n : ℕ}

/-- Relabelled and reoriented, a link keeps its maxima. -/
theorem iUnion_heightMaxima_reorient_reindex
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (⋃ i, heightMaxima (((L.reindex σ).reorient ε).component i)) =
      ⋃ i, heightMaxima (L.component i) := by
  refine (Set.iUnion_congr fun i => ?_).trans
    (σ.surjective.iUnion_comp fun i => heightMaxima (L.component i))
  cases h : ε i
  · refine congrArg heightMaxima (Link.ext fun j t => ?_)
    simp [h, Link.flip]
  · refine (congrArg heightMaxima (Link.ext fun j t => ?_)).trans (heightMaxima_reverse _)
    simp [h, Link.flip, Link.reverse_apply]

/-- Relabelled and reoriented, a Morse link is a Morse link. -/
theorem Link.IsMorse.reorient_reindex
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsMorse)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    ((L.reindex σ).reorient ε).IsMorse := by
  refine (isMorse_iff_component _).2 fun i => ?_
  have hi := (isMorse_iff_component L).1 h (σ i)
  cases he : ε i
  · convert hi using 1
    refine Link.ext fun j t => ?_
    simp [he, Link.flip]
  · convert (isMorse_reverse _).2 hi using 1
    refine Link.ext fun j t => ?_
    simp [he, Link.flip, Link.reverse_apply]

/-- A link drawn by a word whose minima reach crossings is isotopic to a Morse link with as many
maxima as the word. -/
theorem exists_isMorse_of_draws
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {W : List Canon.UnorientedSlice} (hW : UnorientedWord.CupsReachCrossings W)
    (hd : UnorientedWord.Draws W L.toPeriodOne) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L' ∧
      L'.IsMorse ∧ (⋃ i, heightMaxima (L'.component i)).encard =
        (W.countP UnorientedWord.isMaximum : ℕ) := by
  obtain ⟨d, L', hf, hL', hiso⟩ := hd
  subst hf
  obtain ⟨m, M, hM, hc, hr⟩ := Canon.SlicedTangle.exists_isMorse_represents d hW
  have h : M.toPeriodOne.IsIsotopicUnoriented L.toPeriodOne :=
    ((hr.isIsotopic hL').isIsotopicUnoriented).trans hiso.symm
  obtain rfl : m = n := by
    obtain ⟨_, e, -⟩ := h
    exact (Fin.equiv_iff_eq.1 ⟨e⟩ : m = n)
  obtain ⟨σ, ε, hσ⟩ := Link.isIsotopicUnoriented_toPeriodOne_iff.1 h
  refine ⟨_, hσ.symm, hM.reorient_reindex σ ε, ?_⟩
  rw [iUnion_heightMaxima_reorient_reindex, hc, List.countP_map]
  congr 2
  funext x
  exact (Canon.SlicedTangle.isMaximum_forgetDirections x).symm

end Knot
