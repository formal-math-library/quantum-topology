/-
The first state of Lackenby's bound for the unknot.
-/
import Canon.Diagram.MoveBound.Proofs.Assembly
import Canon.Diagram.MoveBound.Proofs.Transfers
import Canon.Lemmas.LowDimensionalTopology.MoveBound.GridStart

/-!
# The first state

A grid diagram picturing the given diagram, with at most `c` crossings and at least `c` caps,
becomes by stabilisations one of grid number at most `8 c` with a rim without twist.  Either its
pictures have no crossing, or a sheet on that rim gives the first state.

## Main results

* `LowDimensionalTopology.exists_first_of_grid`: a trivial diagram or a first state.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open Matching GridPicture

/-- **The first state.**  A drawing of `D` on a grid of grid number at most `4 c` leads, within the
cost of fewer than `8 c` stabilisations, to a trivial diagram or to a state whose sheet has weight
at most `W N`, `N` being its grid number. -/
theorem exists_first_of_grid {c C n : ℕ} {D D₀ : PlaneDiagram 1} {G : Grid.Diagram n}
    {W : ℕ → ℕ} (hiso : D.PlaneIsotopic D₀) (hpic : IsPictured G D₀) (hn : n ≤ 4 * c)
    (hX : (GridTilt.crossings G).card ≤ c) (hcaps : c ≤ (GridTilt.caps G).card)
    (hstab : ∀ {m : ℕ} {H : Grid.Diagram m} {H' : Grid.Diagram (m + 1)}, m < 8 * c →
      (∀ a b, H.next.SameCycle a b) → H.IsStabilization H' →
      Transfers C (pictureBound (8 * c)) H H')
    (hsheet : ∀ {N : ℕ} [NeZero N] {H : Grid.Diagram N} {R : Rim N} {D' : PlaneDiagram 1},
      3 ≤ N → N ≤ 8 * c → R.IsRimOf H → GridJoin.twist H R = 0 → IsPictured H D' →
      SimplifiesWithin (8 * c * C) (pictureBound (8 * c)) D D' →
      ∃ S : Sheet R, S.IsSpherical ∧ S.IsConnected ∧ S.weight ≤ W N) :
    (∃ D' : PlaneDiagram 1, SimplifiesWithin (8 * c * C) (pictureBound (8 * c)) D D' ∧
      D'.IsTrivial) ∨
    ∃ N, 1 ≤ N ∧ N ≤ 8 * c ∧ ∃ s₀ : GridState IsPictured N,
      SimplifiesWithin (8 * c * C) (pictureBound (8 * c)) D s₀.picture ∧
        s₀.sheet.weight ≤ W N := by
  obtain ⟨i, hper, -⟩ := id hpic
  obtain ⟨N, hN0, G', R, k, -, hN, hk, -, -, hR, htw, D', hD', hs⟩ :=
    GridStart.exists_start (P := fun k {m} H => ∃ D',
        IsPictured H D' ∧ SimplifiesWithin (k * C) (pictureBound (8 * c)) D D')
      (fun hm hcyc hH ⟨D₁, hD₁, hs₁⟩ => by
        obtain ⟨D₂, hD₂, hs₂⟩ := hstab hm hcyc hH D₁ hD₁
        exact ⟨D₂, hD₂, (hs₁.trans hs₂).mono (by rw [Nat.succ_mul]) le_rfl⟩)
      hper hn hX hcaps
      ⟨D₀, hpic, (SimplifiesWithin.of_planeIsotopic hiso (hiso.crossingNumber_eq ▸
        (crossingNumber_le_pictureBound hpic).trans (pictureBound_mono (by omega))))⟩
  have hs' : SimplifiesWithin (8 * c * C) (pictureBound (8 * c)) D D' :=
    hs.mono (Nat.mul_le_mul_right C hk.le) le_rfl
  rcases Nat.lt_or_ge 2 N with h3 | h2
  · obtain ⟨S, hS, hconn, hw⟩ := hsheet h3 hN hR htw hD' hs'
    exact Or.inr ⟨N, by omega, hN, ⟨G', D', R, S, hD', hR, hS, hconn⟩, hs', hw⟩
  · exact Or.inl ⟨D', hs', isTrivial_of_isPictured hD' h2⟩

end LowDimensionalTopology
