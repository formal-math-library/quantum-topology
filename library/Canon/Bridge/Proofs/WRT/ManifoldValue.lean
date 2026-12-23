/-
The invariant of Witten, Reshetikhin and Turaev of a manifold in the two developments.
-/
import Canon.Bridge.Proofs.Surgery.Presentation
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.WRT.FramedDiagramExists
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySingleValued
import Canon.WRT.Invariant

/-!
# Values of manifolds from values of framed links

A number is a value of `WRT.IsValue` on an oriented manifold `(M, o)` exactly when it is a value
of `Canon.ClosedOrientedManifold.IsWRTInvariant` on a copy of `(M, o)` in the other development,
once this is known for the values of the framed links with a result of surgery: two results of
surgery on one link are homeomorphic, and the values there are unique by Kirby's theorem.

## Main results

* `WRT.IsValue.isWRTInvariant_of_diffeomorph`: values are carried to the copy.
* `WRT.isValue_iff_isWRTInvariant_of_diffeomorph`: the equivalence, for a surgery manifold.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

universe u

namespace WRT

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : Canon.ClosedOrientedManifold 3} {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ T.carrier} {r : ℕ} {A z : ℂˣ} {t : ℂ}
  (hlink : ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (s : ℂ), IsLinkValue r A L s → ∃ N : Canon.ClosedOrientedManifold 3,
      Kirby.IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation) ∧
        N.IsWRTInvariant r z s)
include hlink

/-- A value on a manifold is a value on any copy of it in the other development, if the values of
framed links are values there of results of surgery on them. -/
theorem IsValue.isWRTInvariant_of_diffeomorph (h : IsValue r A M o t)
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ) :
    T.IsWRTInvariant r z t := by
  obtain ⟨n, L, hL, ht⟩ := h
  obtain ⟨N, hN, hrz, F, ⟨P, hP, hPN⟩, hv⟩ := hlink n L t ht
  have hT : Kirby.IsSurgery L T.carrier (Manifold.Orientation.ofOther T.orientation) :=
    hL.of_diffeomorphic ⟨Φ, hΦ⟩
  exact ⟨hrz, F, ⟨P, hP, hPN.trans (hN.areOrientedHomeomorphic hT)⟩, hv⟩

/-- On a result of surgery on a framed link the two relations have the same values: the values on
the copy are unique, and the link gives one value in each development. -/
theorem isValue_iff_isWRTInvariant_of_diffeomorph (hr : 1 ≤ r)
    (hM : ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M o)
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ) :
    IsValue r A M o t ↔ T.IsWRTInvariant r z t := by
  refine ⟨fun h => h.isWRTInvariant_of_diffeomorph hlink hΦ, fun h => ?_⟩
  obtain ⟨n, L, hL⟩ := hM
  obtain ⟨D, p, f, hD⟩ := exists_isFramedDiagramOfSphere L
  obtain ⟨s, hs⟩ : ∃ s, IsValue r A M o s := by
    rcases Nat.eq_or_lt_of_le hr with h1 | h2
    · exact ⟨_, n, L, hL, Or.inl ⟨by omega, rfl⟩⟩
    · exact ⟨_, n, L, hL, Or.inr ⟨h2, D, p, f, hD, rfl⟩⟩
  rwa [h.unique (hs.isWRTInvariant_of_diffeomorph hlink hΦ)]

end WRT

end
