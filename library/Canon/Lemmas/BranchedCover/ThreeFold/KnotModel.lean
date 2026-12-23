/-
A surgery on a link in symmetric position covers the sphere three times over a knot.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Connect
import Canon.Lemmas.BranchedCover.ThreeFold.Replace
import Canon.Lemmas.BranchedCover.ThreeFold.Samples
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.BranchedCover.ThreeFold.Tubes
import Canon.Lemmas.BranchedCover.ThreeFold.BranchArcs

/-!
# Surgery on a link in symmetric position

If a space is surgery on the thin tubes of a lifted link, it is a simple three-fold model over a
knot: the replaced covering has smooth branch curves and enough standard slices, and Montesinos
moves in them join the curves.

## Main results

* `BranchedCover.LiftedLink.exists_threeFoldModel_knot`.
-/

open Metric Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace BranchedCover

/-- A space that for every good radius is surgery on the tubes of a lifted link is a simple
three-fold model over a knot. -/
theorem LiftedLink.exists_threeFoldModel_knot {M : Type*} [TopologicalSpace M] [T2Space M]
    (L : LiftedLink)
    (h : ∀ (T : L.Tubes) (ρ : ℝ), T.IsGoodRadius ρ →
      ∃ (n : Fin L.numComponents → ℤ) (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (σ : Fin L.numComponents → ℝ × ℂ → M), IsOpenFilling (T.sphereTube ρ n) ψ σ) :
    ∃ (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsThreeFoldModel p K.carrier := by
  obtain ⟨T⟩ := L.nonempty_tubes
  obtain ⟨S, δ, hδ, hδπ, hdis, hev⟩ := T.exists_samples
  obtain ⟨ρ, hρ, hg⟩ := (hev.and T.eventually_isGoodRadius).exists
  obtain ⟨n, ψ, σ, hM⟩ := h T ρ hg
  obtain ⟨hmiss, hconn, hne⟩ := hρ n
  classical
  obtain ⟨p', K', hp', hK', hc⟩ := exists_isConnected_branchSet (S.image fun θ => (θ, δ))
    (hg.isThreeFoldModel_replacedCover hM) hg.isSmoothCurves_newBranch
    (fun s hs => by
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hs
      exact hg.isStandardSlice_replacedCover hM hδ hδπ (hmiss θ hθ))
    (fun s hs t ht hst => by
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 ht
      exact hdis hθ hφ fun he => hst (by rw [he]))
    (by
      rw [Finset.set_biUnion_finset_image]
      exact ⟨hne, hconn⟩)
  obtain ⟨K, hK⟩ := hK'.exists_knot hc
  exact ⟨p', K, hK.symm ▸ hp'⟩

end BranchedCover
