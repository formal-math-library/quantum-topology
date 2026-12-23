/-
The splitting-number bound of Batson and Seed over a commutative ring: proof.
-/
import Canon.FurtherTheorems.BatsonSeed.Statements
import Canon.Lemmas.FurtherTheorems.BatsonSeed.LastPage

/-!
# The splitting-number bound over a commutative ring, proved

A change of a crossing between different components is an isomorphism of deformed complexes that
moves the filtration by at most one step, so it costs at most one page of the spectral sequence.
-/

open scoped Manifold DirectSum
open Metric

namespace FurtherTheorems.BatsonSeed

open Diagram FilteredComplex KhovanovB

universe u

/-- **The splitting-number bound over a ring**, proved.

Route: the pages do not depend on the diagram or the signs
(`KhovanovB.filteredHomotopyEquiv_batsonSeed`, from the Reidemeister moves and the change of signs,
with `FilteredComplex.FilteredHomotopyEquiv.exists_pageEquiv`); one change of a crossing between
components with invertible difference of weights moves the filtration by one step and so costs one
page (`FurtherTheorems.BatsonSeed.hasBoundaryDepth_of_mixedChange`, from
`KhovanovB.hasBoundaryDepth_crossingChange`); on a split diagram the deformed differential is
Khovanov's and the first page is the limit
(`KhovanovB.hasBoundaryDepth_zero_differential`).  Departures from the published proof: the count
of pages is carried as the boundary depth, past which every differential is zero
(`FilteredComplex.HasBoundaryDepth.pageDifferential_eq_zero`), and finiteness of the splitting
number is proved by layering a diagram (`Knot.Link.splittingNumber_ne_top`). -/
theorem linkSplitting_splittingNumber_bound_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (R : Type u) [CommRing R]
    (w : Fin n → R) (hw : ∀ i j : Fin n, i ≠ j → IsUnit (w i - w j)) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e) ∧
      ∃ b : ℕ, (b : ℕ∞) ≤ K.splittingNumber ∧
        ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
          D.IsNumberedDiagramOfSphere o K e →
          (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
          ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
            let d := batsonSeedDifferential R D s (fun a => w (e a))
            let G := fun p => batsonSeedFiltration R D o (-p)
            ∃ hd : d ∘ₗ d = 0,
              IsGreatest {k : ℕ | k = 0 ∨
                ∃ p : ℤ, pageDifferential d d d G G G G hd hd k p ≠ 0} b ∧
              ∀ k : ℕ, b < k → ∀ p : ℤ,
                Nonempty (page d d G G G k p ≃ₗ[R] pageInfty d d G G G p) := by
  obtain ⟨D₀, o₀, e₀, hD₀⟩ := PD.exists_isNumberedDiagramOfSphere K
  obtain ⟨s₀, hs₀⟩ := hD₀.isDiagramOfSphere.isPlanar.exists_signs
  have hd₀ := batsonSeedDifferential_comp_self s₀ (fun a => w (e₀ a))
    hD₀.isDiagramOfSphere.isPlanar hs₀
  have hanti₀ := batsonSeedFiltration_antitone (R := R) o₀
  obtain ⟨m, hm, hdepth⟩ := exists_hasBoundaryDepth_le_splittingNumber hw hD₀ hs₀
  obtain ⟨b, hbm, hb⟩ := exists_isGreatest_page hd₀ hanti₀ hdepth
  refine ⟨⟨D₀, o₀, e₀, hD₀⟩, b, le_trans (by exact_mod_cast hbm) hm, fun D o e hD =>
    ⟨hD.isDiagramOfSphere.isPlanar.exists_signs, fun s hs => ?_⟩⟩
  intro d G
  have hplanar := hD.isDiagramOfSphere.isPlanar
  have hd : d ∘ₗ d = 0 := batsonSeedDifferential_comp_self s _ hplanar hs
  have hanti : Antitone G := batsonSeedFiltration_antitone o
  rw [← setOf_pageDifferential_ne_zero_eq (filteredHomotopyEquiv_batsonSeed hD hD₀ w hs hs₀) hd hd₀
    hanti hanti₀] at hb
  refine ⟨hd, hb, fun k hk p => ?_⟩
  obtain ⟨N, hN⟩ := StandardForms.BatsonSeed.exists_degeneration_page (o := o) hplanar hs _ hd
  obtain ⟨E⟩ := nonempty_page_equiv_add hd hanti (r := k) (fun j hj p => by
    by_contra h
    exact absurd (hb.2 (Or.inr ⟨p, h⟩)) (by omega)) N p
  obtain ⟨-, ⟨E'⟩⟩ := hN (k + N) (Nat.le_add_left N k) p
  exact ⟨E.trans E'⟩

end FurtherTheorems.BatsonSeed
