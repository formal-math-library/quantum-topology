/-
Costs of passing from one pictured grid diagram to another.
-/
import Canon.Diagram.MoveBound.Proofs.Simplifies
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.Reorder
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Pictured

/-!
# Transfers of pictures

A transfer from one grid diagram to another carries every picture of the first to a picture of the
second by a bounded simplification.  Transfers compose, a sequence of commutations is one, and a
descent through transfers ends at grid number two, where pictures have no crossing.

## Main definitions

* `LowDimensionalTopology.Transfers`.

## Main results

* `LowDimensionalTopology.Transfers.trans`, `LowDimensionalTopology.transfers_of_commutesWithin`.
* `LowDimensionalTopology.exists_isTrivial_of_descent`: a descent reaches a trivial diagram.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open GridPicture GridMoves

/-- A number of crossings that no picture of a grid number at most `n` exceeds, with room for a
passing. -/
def pictureBound (n : ℕ) : ℕ := (n - 1) ^ 2 / 2 + 2 * (n + 1)

/-- The bound grows with the grid number. -/
theorem pictureBound_mono {m n : ℕ} (h : m ≤ n) : pictureBound m ≤ pictureBound n := by
  have := Nat.div_le_div_right (c := 2) (Nat.pow_le_pow_left (Nat.sub_le_sub_right h 1) 2)
  unfold pictureBound; omega

/-- The bound is within that of the theorem. -/
theorem pictureBound_le {c n : ℕ} (hc : 1 ≤ c) (hn : n ≤ 8 * c) :
    pictureBound n ≤ (7 * c) ^ 2 := by
  refine (pictureBound_mono hn).trans ?_
  have h : (8 * c - 1) ^ 2 + 16 * c = 64 * c ^ 2 + 1 := by
    zify [show 1 ≤ 8 * c by omega]
    ring
  have hc2 : c ≤ c ^ 2 := Nat.le_self_pow two_ne_zero c
  rw [show (7 * c) ^ 2 = 49 * c ^ 2 by ring]
  unfold pictureBound
  omega

variable {n n' n'' m m' B C : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'}
  {G'' : Grid.Diagram n''} {D : PlaneDiagram 1}

/-- Pictures stay within the bound. -/
theorem crossingNumber_le_pictureBound (h : IsPictured G D) :
    D.crossingNumber ≤ pictureBound n := by
  have := h.two_mul_crossingNumber_le
  unfold pictureBound; omega

/-- Every picture of `G` is carried to one of `G'` within `m` steps and at most `B` crossings. -/
def Transfers (m B : ℕ) (G : Grid.Diagram n) (G' : Grid.Diagram n') : Prop :=
  ∀ D, IsPictured G D → ∃ D', IsPictured G' D' ∧ SimplifiesWithin m B D D'

/-- A diagram transfers to itself. -/
theorem Transfers.refl (hn : pictureBound n ≤ B) : Transfers m B G G := fun D hD =>
  ⟨D, hD, (SimplifiesWithin.of_planeIsotopic (PlaneIsotopic.refl _)
    ((crossingNumber_le_pictureBound hD).trans hn)).mono (Nat.zero_le _) le_rfl⟩

/-- Transfers compose. -/
theorem Transfers.trans (h : Transfers m B G G') (h' : Transfers m' B G' G'') :
    Transfers (m + m') B G G'' := fun D hD => by
  obtain ⟨D', hD', hs⟩ := h D hD
  obtain ⟨D'', hD'', hs'⟩ := h' D' hD'
  exact ⟨D'', hD'', hs.trans hs'⟩

/-- A transfer stays one within more steps. -/
theorem Transfers.mono (h : Transfers m B G G') (hm : m ≤ m') : Transfers m' B G G' :=
  fun D hD => by
    obtain ⟨D', hD', hs⟩ := h D hD
    exact ⟨D', hD', hs.mono hm le_rfl⟩

/-- A transfer from a diagram of a knot may be read backwards. -/
theorem Transfers.symm {G : Grid.Diagram n} {G' : Grid.Diagram n'} (h : Transfers m B G G')
    (hB : pictureBound n' ≤ B) {i : Fin n} (hper : Function.minimalPeriod G.next i = n) :
    Transfers m B G' G := fun D' hD' => by
  obtain ⟨D, hD⟩ := exists_isPictured hper
  obtain ⟨D₁, hD₁, hs⟩ := h D hD
  refine ⟨D, hD, ?_⟩
  have hiso : SimplifiesWithin 0 B D' D₁ := SimplifiesWithin.of_planeIsotopic
    (hD'.planeIsotopic hD₁) ((crossingNumber_le_pictureBound hD').trans hB)
  simpa using hiso.trans hs.symm

/-- A sequence of commutations transfers within the sum of their costs. -/
theorem transfers_of_commutesWithin (hB : pictureBound n ≤ B)
    (hcomm : ∀ {H H' : Grid.Diagram n}, H.IsCommutation H' → Transfers C B H H')
    {G G' : Grid.Diagram n} (h : CommutesWithin m G G') : Transfers (C * m) B G G' := by
  induction h with
  | refl m G => exact Transfers.refl hB
  | step h _ ih => exact ((hcomm h).trans ih).mono (le_of_eq (by ring))

/-- A picture of grid number at most two has no crossing. -/
theorem isTrivial_of_isPictured (h : IsPictured G D) (hn : n ≤ 2) : D.IsTrivial := by
  have h2 := h.two_mul_crossingNumber_le
  have h1 : (n - 1) ^ 2 ≤ 1 := by
    calc (n - 1) ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 1 := one_pow 2
  exact (Set.ncard_eq_zero (finite_crossings _)).1 (show D.crossingNumber = 0 by omega)

/-- **A descent reaches a trivial diagram.**  If from grid numbers between three and `N` a step
leads within `C` steps to a smaller measure and no larger grid number, then a picture is trivial
after `C` steps per unit of measure. -/
theorem exists_isTrivial_of_descent {N : ℕ} (hB : pictureBound N ≤ B)
    (P : ℕ → ∀ {n : ℕ}, Grid.Diagram n → Prop)
    (hstep : ∀ {μ n : ℕ} {G : Grid.Diagram n}, P μ G → 2 < n → n ≤ N →
      ∃ μ' < μ, ∃ n' ≤ n, ∃ G' : Grid.Diagram n', P μ' G' ∧ Transfers C B G G')
    {μ : ℕ} (hP : P μ G) (hn : n ≤ N) (hD : IsPictured G D) :
    ∃ D' : PlaneDiagram 1, SimplifiesWithin (C * μ) B D D' ∧ D'.IsTrivial := by
  induction μ using Nat.strong_induction_on generalizing n G D with
  | _ μ ih =>
    rcases Nat.lt_or_ge 2 n with h2 | h2
    · obtain ⟨μ', hμ, n', hn', G', hP', hT⟩ := hstep hP h2 hn
      obtain ⟨D₁, hD₁, hs₁⟩ := hT D hD
      obtain ⟨D₂, hs₂, htriv⟩ := ih μ' hμ hP' (hn'.trans hn) hD₁
      exact ⟨D₂, (hs₁.trans hs₂).mono (by nlinarith) le_rfl, htriv⟩
    · exact ⟨D, (SimplifiesWithin.of_planeIsotopic (PlaneIsotopic.refl _)
        ((crossingNumber_le_pictureBound hD).trans ((pictureBound_mono hn).trans hB))).mono
          (Nat.zero_le _) le_rfl, isTrivial_of_isPictured hD h2⟩

end LowDimensionalTopology
