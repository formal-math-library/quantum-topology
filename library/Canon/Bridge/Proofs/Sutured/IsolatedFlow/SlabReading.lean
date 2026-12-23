/-
What is read off the slab of a sheet in a side flow that extends a flow of the cut.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Extension
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Basic

/-!
# Readings of the slab

Over the slab of a sheet the two middle copies of the sheet, at the angles `± c`, are invariant:
no orbit from a zero of index one meets the upper one and none to a zero of index two the lower
one, and between them lie only the middle fibres.  The sheet itself is crossed upwards and at most
once by every orbit, and the discs that meet it are those of the middle zeros, along the
separatrices of the flow along it.

## Main definitions

* `Canon.Sutured.SideFlow.IsSlabReading`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured.SideFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {φ : N → ℂ}

/-- What the middle band `|arg φ| < c` and the open sheet `φ = 1` in it say of a side flow with
the zeros `lo`, `hi` over the saddles of a flow along the sheet. -/
structure IsSlabReading (F : SideFlow o h s) (G : SheetFlow o h s φ) {d : ℕ}
    (lo hi : SlabIndex d G.size ≃ Fin F.size) (c : ℝ) : Prop where
  angle_mem : c ∈ Ioo 0 Real.pi
  /-- No disc out of a zero of index one meets the upper middle copy. -/
  notMem_upper : ∀ x, 0 < h x → φ x = Complex.exp (c * Complex.I) →
    ∀ i, x ∉ unstableIn h F.field (F.low i)
  /-- No disc into a zero of index two meets the lower middle copy. -/
  notMem_lower : ∀ x, 0 < h x → φ x = Complex.exp (-c * Complex.I) →
    ∀ j, x ∉ stableIn h F.field (F.high j)
  /-- Exactly the middle fibres lie between the middle copies. -/
  middle_iff : ∀ i j, ∀ x ∈ F.connection i j,
    (Real.cos c < (φ x).re ↔ ∃ z, i = lo (mid z) ∧ j = hi (mid z))
  /-- The open sheet is crossed upwards. -/
  rise : ∀ x, 0 < h x → φ x = 1 → 0 < rateAlong F.field (fun y => (φ y).im) x
  /-- No orbit meets the open sheet twice. -/
  once : ∀ (γ : ℝ → N) (t : ℝ), 0 < t →
    IsMIntegralCurveOn (I := 𝓡 3) γ (fun y => F.field y) (Icc 0 t) →
    (∀ u ∈ Icc 0 t, 0 < h (γ u)) → φ (γ 0) = 1 → φ (γ t) ≠ 1
  notMem_stableIn_low : ∀ x, 0 < h x → φ x = 1 → ∀ i, x ∉ stableIn h F.field (F.low i)
  notMem_unstableIn_high : ∀ x, 0 < h x → φ x = 1 → ∀ j, x ∉ unstableIn h F.field (F.high j)
  regular_eq : G.regular = F.regular ∩ {x | φ x = 1}
  /-- On the sheet the discs out of the zeros of index one are the separatrices out of the
  saddles. -/
  mem_unstableIn : ∀ x, 0 < h x → φ x = 1 → ∀ k, x ∈ unstableIn h F.field (F.low (lo k)) ↔
    ∃ z, k = mid z ∧ x ∈ unstableIn h G.field (G.saddle z)
  /-- On the sheet the discs into the zeros of index two are the separatrices into the saddles. -/
  mem_stableIn : ∀ x, 0 < h x → φ x = 1 → ∀ k, x ∈ stableIn h F.field (F.high (hi k)) ↔
    ∃ z, k = mid z ∧ x ∈ stableIn h G.field (G.saddle z)

end Canon.Sutured.SideFlow

end
