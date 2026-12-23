/-
Strips about a basis of arcs of a page.
-/
import Canon.HeegaardFloer.Contact
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Strips about the arcs of a basis

A strip system is a family of disjoint strips `[0, 1] × [-1, 1]` in the closed page of angle `π`,
smooth on the open box and straight in the tubes of the binding near their two ends: there the
second coordinate runs along the core, with it at the end `1` and against it at the end `0`, and
the first coordinate along the radius.

## Main definitions

* `FarFloer.Contact.IsStripSystem π T δ F`: the strips `F i` are such a system, straight at
  distance at most `δ` from their ends.

## Main results

* `FarFloer.Contact.IsStripSystem.eq_of_apply_eq`: a point of two strips comes from one strip and
  one point of the box.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact

variable {M : Type*} [TopologicalSpace M]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The family `F` is a system of strips in the closed page of angle `π`: disjoint, embedded,
smooth on the open box, in the page off their ends, and straight in the tubes `T` where the first
coordinate is within `δ` of `0` or `1`. -/
structure IsStripSystem {κ : Type*} (π : M → ℂ) (T : Knot.Tube L) (δ : ℝ)
    (F : κ → ℝ × ℝ → M) : Prop where
  /-- The straight parts are not empty. -/
  pos : 0 < δ
  /-- The straight parts are short. -/
  le_quarter : δ ≤ 1 / 4
  /-- The strips are continuous. -/
  continuousOn : ∀ i, ContinuousOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- They are embedded. -/
  injOn : ∀ i, InjOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j =>
    Disjoint (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) (F j '' (Icc 0 1 ×ˢ Icc (-1) 1))
  /-- Off their ends they lie in the page. -/
  mem_page : ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    π (F i p) = -1 ∧ F i p ∉ ⋃ j, range (L j)
  /-- They are smooth on the open box. -/
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F i) (Ioo 0 1 ×ˢ Ioo (-1) 1)
  /-- They are immersed there. -/
  mfderiv_injective : ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) p)
  /-- Near the end `1` they are straight and run with the core. -/
  exists_end_one : ∀ i, ∃ (j : Fin n) (t c k : ℝ), 0 < c ∧ 0 < k ∧ k ≤ 1 ∧
    ∀ s ∈ Icc (1 - δ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      F i (s, u) = T j (t + c * u, ((-(k * (1 - s)) : ℝ) : ℂ))
  /-- Near the end `0` they are straight and run against the core. -/
  exists_end_zero : ∀ i, ∃ (j : Fin n) (t c k : ℝ), 0 < c ∧ 0 < k ∧ k ≤ 1 ∧
    ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1,
      F i (s, u) = T j (t - c * u, ((-(k * s) : ℝ) : ℂ))

namespace IsStripSystem

variable {κ : Type*} {π : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {F : κ → ℝ × ℝ → M}
  (h : IsStripSystem π T δ F)

include h

/-- A point of two strips comes from one strip and one point of the box. -/
theorem eq_of_apply_eq {i j : κ} {p q : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (he : F i p = F j q) : i = j ∧ p = q := by
  obtain rfl : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (h.disjoint hne) ⟨p, hp, rfl⟩ ⟨q, hq, he.symm⟩
  exact ⟨rfl, h.injOn i hp hq he⟩

end IsStripSystem

end FarFloer.Contact
