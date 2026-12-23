/-
The middle of a turned arc at rest, and the points of the rest over one point.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Windows
import Canon.Lemmas.Diagram.EventTriangle

/-!
# The middle of the arc

Over the open unit interval of the axis the arc passes once, between its turns, running to the
left at the crest.  A double point of the rest over that interval has no third point over it.

## Main results

* `FloerLinks.Sweep.IsSweepRest.mem_middle`: points over the interval are between the turns.
* `FloerLinks.Sweep.IsSweepRest.strictAntiOn_middle`: **the middle runs to the left.**
* `FloerLinks.Sweep.IsSweepRest.sameParam_of_eq`: no third point of the rest is over one.
-/

noncomputable section

open Set Filter Knot
open FloerLinks.SphereLoops
open Diagram (SameParam)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂)

/-- The coordinates of a link are smooth. -/
theorem contDiff_linkCoord (M : Link (𝓡 3) Space n) (j : Fin n) (k : Fin 3) :
    ContDiff ℝ ∞ fun θ => M j θ k :=
  contDiff_euclidean.1 (M.contMDiff j).contDiff k

namespace IsSweepRest

include h

/-- **Points of the arc over the open interval are between the turns.** -/
theorem mem_middle {φ : ℝ} (hφ : φ ∈ Icc a b) (hX : |M i φ 0| < 1) : φ ∈ Ioo θ₁ θ₂ := by
  obtain ⟨u, hu, -, huniq⟩ := h.exists_middle hX
  rwa [huniq φ hφ rfl]

/-- **The middle runs to the left.** -/
theorem strictAntiOn_middle : StrictAntiOn (fun u => M i u 0) (Icc θ₁ θ₂) :=
  strictAntiOn_of_deriv_neg (convex_Icc θ₁ θ₂)
    (contDiff_linkCoord M i 0).continuous.continuousOn
    fun _ hx => h.deriv_place_neg (by rwa [interior_Icc] at hx)

/-- Over the open interval the middle is at the crest. -/
theorem radius_eq_four {φ : ℝ} (hφ : φ ∈ Ioo θ₁ θ₂) (hX : |M i φ 0| ≤ 1) : ρ φ = 4 :=
  h.crest φ ⟨h.turn_mem.1.trans hφ.1, hφ.2.trans h.turn_mem.2.2⟩ hX

omit h in
/-- The open arc and the rest have no point in common. -/
theorem not_offArc {φ : ℝ} (hφ : φ ∈ Ioo a b) (z : ℤ) :
    ¬ OffArc i a b i (φ + z * (2 * Real.pi)) := by
  rintro (hne | ⟨h₁, h₂⟩)
  · exact hne rfl
  have hpi := Real.two_pi_pos
  rcases le_or_gt z 0 with hz | hz
  · have : (z : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hz) hpi.le
    linarith [hφ.2]
  · have : (1 : ℝ) ≤ z := by exact_mod_cast hz
    nlinarith [hφ.1]

/-- **No third point of the rest is over a double point.** -/
theorem sameParam_of_eq {j k l : Fin n} {θ κ u : ℝ}
    (hp : FoamCat.planeProj (M j θ) = FoamCat.planeProj (M k κ)) (hZ : M j θ 2 ≠ M k κ 2)
    (hu : FoamCat.planeProj (M l u) = FoamCat.planeProj (M j θ)) :
    SameParam l j u θ ∨ SameParam l k u κ := by
  obtain ⟨P, hP⟩ := h.projection
  have e : ∀ {i₁ i₂ : Fin n} {s t : ℝ},
      FoamCat.planeProj (M i₁ s) = FoamCat.planeProj (M i₂ t) → P i₁ s = P i₂ t :=
    fun {i₁ i₂ s t} he => by
      simp only [FoamCat.planeProj, Prod.mk.injEq] at he
      rw [hP.1, hP.1]
      ext m
      fin_cases m <;> simp [Diagram.vertProj, he]
  rcases P.no_triple (e hu) (e hp) with h' | ⟨rfl, z, hz⟩ | h'
  · exact .inl h'
  · refine absurd ?_ hZ
    rw [show θ = κ + z * (2 * Real.pi) by linarith, (M.periodic j).int_mul z κ]
  · exact .inr h'

end IsSweepRest

end FloerLinks.Sweep

end
