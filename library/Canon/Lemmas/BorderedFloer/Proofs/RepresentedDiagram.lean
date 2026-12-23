/-
The bordered diagrams of a manifold with torus boundary are those that represent it.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Proofs.Export
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Orientation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Exists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Splitting

/-!
# Bordered diagrams of a manifold and the manifold of a bordered diagram

The bordered Heegaard diagrams of a three-manifold `M` with torus boundary, drawn in `M`, are the
bordered Heegaard diagrams that represent `M`.

## Main result

* `BorderedFloer.exists_isBorderedDiagramOf_iff_represents`.
-/

open scoped Manifold ContDiff
open Set FloerTheory.BorderedUniqueness HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)

namespace BorderedFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **The bordered diagrams of a manifold represent it.**  Let `M` be a compact oriented manifold
whose boundary is parametrised as a torus.  The crossings, edges and regions of a bordered Heegaard
diagram are those of a diagram of `M`, drawn in `M`, if and only if they are those of a diagram
whose bordered manifold is `M`. -/
theorem exists_isBorderedDiagramOf_iff_represents {φ : ℝ × ℝ → M}
    {o : Manifold.Orientation (𝓡∂ 3) M}
    (ho : IsBorderedManifold torusCircle o (torusParametrisation φ))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) {g m : ℕ} (p₀ : Fin m)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin g ⊕ Fin 2)
    (up : Fin m → Fin (g + 1)) (P : Finset (Fin m × ZMod 4)) :
    (∃ (C U : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
        (l : Fin 2 → Circle → M), IsBorderedDiagramOf ((𝓡∂ 3).boundary M) φ g C U a b l ∧
          IsBorderedCode (C ∩ U) a b l p₀ edge low up P) ↔
      ∃ (H : AnalyticBorderedDiagram torusCircle) (hg : g = H.alphaCount)
        (γ : Fin 2 → Circle → H.Surface), H.Represents o (torusParametrisation φ) ∧
          IsLoopPair H γ ∧ IsBorderedCode univ (H.alpha ∘ Fin.cast hg)
            (upperCircles H ∘ Fin.cast (congrArg (· + 1) hg)) γ p₀ edge low up P := by
  have := hφ.compactSpace
  constructor
  · rintro ⟨C, U, a, b, l, hd, pt, c, w, hcode⟩
    obtain ⟨C', U', k, a', b', l', ht, ha, hb, hl⟩ := exists_isTameDiagram hφ hd
    obtain ⟨e, Hα, Hβ, hs⟩ := exists_isTopologicalSplitting hφ ht ha hb hl hcode
    obtain ⟨H, rfl, γ, hR, -, hγ, hH, -⟩ := exists_analytic_of_isBorderedCode ho hd hcode hs
    exact ⟨H, rfl, γ, hR, hγ, hH⟩
  · rintro ⟨H, rfl, γ, hR, hγ, hH⟩
    obtain ⟨C, U, a, b, l, hd, hcode, -⟩ :=
      FloerTheory.BorderedUniqueness.exists_isBorderedDiagram hφ hR hγ hH
    exact ⟨C, U, a, b, l, hd, hcode⟩

end BorderedFloer
