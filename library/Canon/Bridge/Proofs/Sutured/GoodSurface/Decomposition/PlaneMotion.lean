/-
Motions of a space that are composed of motions in plane charts.
-/
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Composed plane motions

## Main definitions

* `Sutured.GoodSurface.IsPlaneMotion`: a homeomorphism composed of compactly supported motions in
  plane charts.

## Main results

* `Sutured.GoodSurface.exists_planeMotion`: a motion of the plane acts through a chart.
-/

open Set Function Topology

noncomputable section

namespace Sutured.GoodSurface

variable {X : Type*} [TopologicalSpace X]

/-- A homeomorphism composed of compactly supported motions in plane charts. -/
inductive IsPlaneMotion : (X ≃ₜ X) → Prop
  /-- The identity is one. -/
  | refl : IsPlaneMotion (Homeomorph.refl X)
  /-- A motion in a plane chart is one. -/
  | chart (f : ℝ × ℝ → X) (hf : IsOpenEmbedding f) (r : ℝ × ℝ ≃ₜ ℝ × ℝ) (C : Set (ℝ × ℝ))
      (hC : IsCompact C) (hout : ∀ x ∉ C, r x = x) (ψ : X ≃ₜ X) (hin : ∀ x, ψ (f x) = f (r x))
      (hfix : ∀ y ∉ f '' C, ψ y = y) : IsPlaneMotion ψ
  /-- A composite of two is one. -/
  | trans {φ ψ : X ≃ₜ X} (hφ : IsPlaneMotion φ) (hψ : IsPlaneMotion ψ) :
      IsPlaneMotion (φ.trans ψ)

/-- A compactly supported motion of the plane acts through a chart. -/
theorem exists_planeMotion [T2Space X] {f : ℝ × ℝ → X} (hf : IsOpenEmbedding f)
    (r : ℝ × ℝ ≃ₜ ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hout : ∀ x ∉ C, r x = x) :
    ∃ ψ : X ≃ₜ X, IsPlaneMotion ψ ∧ (∀ x, ψ (f x) = f (r x)) ∧ ∀ y ∉ f '' C, ψ y = y := by
  obtain ⟨ψ, hin, hfix⟩ := Canon.exists_homeomorph_extend hf r hC hout
  exact ⟨ψ, .chart f hf r C hC hout ψ hin hfix, hin, hfix⟩

/-- A motion through a chart keeps a set which its plane motion keeps there. -/
theorem apply_mem_iff_of_chart {f : ℝ × ℝ → X} {r : ℝ × ℝ ≃ₜ ℝ × ℝ} {ψ : X ≃ₜ X}
    (hin : ∀ x, ψ (f x) = f (r x)) (hfix : ∀ y ∉ range f, ψ y = y) {s : Set X}
    (h : ∀ x, f (r x) ∈ s ↔ f x ∈ s) (y : X) : ψ y ∈ s ↔ y ∈ s := by
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    rw [hin]
    exact h x
  · rw [hfix y hy]

end Sutured.GoodSurface
