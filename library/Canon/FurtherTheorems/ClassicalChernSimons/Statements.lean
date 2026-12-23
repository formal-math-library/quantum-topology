/-
The exponentiated Chern–Simons action of a three-manifold with the opposite orientation.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.FurtherTheorems.ClassicalChernSimons.Reverse

/-!
# Reversal of orientation of the Chern–Simons action: statement

* `FurtherTheorems.ClassicalChernSimons.exponentiatedAction_neg`: the action of `-X` is the complex
  conjugate of the action of `X`.
-/

open ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- **Reversal of orientation.** Let `λ` be a class in the fourth integral cohomology of the
classifying space `BG` of a compact Lie group. Universal data of the level `λ` exist, and for any
of them:

* For a connection on a bundle over a closed oriented surface `Y` there is an isometry from the
  line over `-Y` to the complex conjugate of the line over `Y`, natural in the connection. It is
  written as a conjugate-linear map to the line over `Y`.
* Let `A` be a connection on a bundle over a compact oriented three-manifold `X`, restricted to
  the whole boundary `∂X` with its boundary orientation, and let `-X` be `X` with the opposite
  orientation, whose boundary is `-∂X`. Both `X` and `-X` have exactly one exponentiated action,
  and the isometry takes that of `-X` to that of `X`.
* If `X` is closed, the Chern–Simons invariant of `A` over `-X` is minus that over `X`.

Catalogue: qt-thm-w-part-freed-classical-chern-simons-1 -/
theorem exponentiatedAction_neg (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧ ∀ D : UniversalData I G ξ lam,
    let L := fun S : SurfaceField I G => D.line S.surface.orientation S.connection
    (∀ S : SurfaceField I G,
      (∃ Φ : L S.reverse →ₛₗ[starRingEnd ℂ] L S, IsReversal D S Φ ∧ IsIsometry D Φ) ∧
      ∀ (S' : SurfaceField I G) (h : S'.Iso S) (Ψ : L S' →ₗ[ℂ] L S)
        (Ψr : L S'.reverse →ₗ[ℂ] L S.reverse) (Φ : L S.reverse →ₛₗ[starRingEnd ℂ] L S)
        (Φ' : L S'.reverse →ₛₗ[starRingEnd ℂ] L S'),
        IsPushforwardOf D h Ψ → IsPushforwardOf D h.reverse Ψr →
        IsReversal D S Φ → IsReversal D S' Φ' → ∀ s : L S'.reverse, Φ (Ψr s) = Ψ (Φ' s)) ∧
    ∀ W : ThreeManifoldField I G,
      (∃! s : L W.boundary, IsActionOf D W s) ∧
      (∃! s : L W.boundary.reverse, IsActionOf D W.reverse s) ∧
      (∀ (Φ : L W.boundary.reverse →ₛₗ[starRingEnd ℂ] L W.boundary) (s : L W.boundary)
        (s' : L W.boundary.reverse), IsReversal D W.boundary Φ →
        IsActionOf D W s → IsActionOf D W.reverse s' → Φ s' = s) ∧
      ((𝓡∂ 3).boundary W.carrier = ∅ → ∃ CS : AddCircle (1 : ℝ),
        D.IsClosedActionValue W.orientation W.connection CS ∧
        D.IsClosedActionValue W.reverse.orientation W.reverse.connection (-CS)) :=
  sorry

end FurtherTheorems.ClassicalChernSimons
