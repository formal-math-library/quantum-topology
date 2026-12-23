/-
The sign ratio of two systems over a class acts on the signs of its disks.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio

/-!
# Sign ratios and signs of disks

A sign ratio of two coherent systems over a class multiplies the sign of every orbit of disks in
that class.  This is the one consequence of the torsor structure that the signed counts need, kept
apart from the comparison of homologies.

## Main results

* `FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio`: the signs of the disks differ by the ratio.
-/

open Set Function HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {o o' : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {ε : ℤˣ}

/-- The sign ratio of two systems over a class multiplies the sign of each of its orbits. -/
theorem diskSign_eq_mul_of_hasSignRatio (h : HasSignRatio o o' φ ε)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    o'.diskSign J φ O = ε * o.diskSign J φ O := by
  have to' : ∀ n, o.HasDiskSign J φ O n → o'.HasDiskSign J φ O (ε * n) := by
    rintro n ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩
    exact ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, h J r hJ hr.1 b hb⟩
  by_cases hex : ∃ n, o.HasDiskSign J φ O n
  · obtain ⟨n, hn⟩ := hex
    rw [diskSign_eq o hn, diskSign_eq o' (to' n hn)]
  · have h₀ : ∀ m, ¬ o'.HasDiskSign J φ O m := by
      rintro m ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩
      exact hex ⟨_, hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩
    push Not at hex
    simp [CoherentOrientation.diskSign, hex, h₀]

end FarFloer.Signs
