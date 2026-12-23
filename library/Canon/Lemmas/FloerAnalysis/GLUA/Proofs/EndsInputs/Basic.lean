/-
First lemmas: the ends at a path with transversality.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Proofs.DiagramChains

/-!
# The ends at a path with transversality: first lemmas

## Main results

* `FloerAnalysis.GLUA.one_le_index_of_transversality`: non-constant discs have positive index.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.GLUA

variable {D : PointedDiagram}
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hTR : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∃ μ : ℤ, (∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = μ) ∧
      let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ | ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
      (μ ≤ 0 → M = ∅) ∧
      (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
      (∀ τ : ℝ, ∀ u ∈ M, translate τ u = u → τ = 0) ∧
      ∃ h : ∀ τ : ℝ, ∀ u ∈ M, translate τ u ∈ M,
        IsProperMap fun p : ℝ × M => ((⟨translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M), p.2))

include hTR in
/-- At a path with transversality a class with a non-constant disc has index at least one. -/
theorem one_le_index_of_transversality {p q : SymmetricProductSpace D.Surface D.d}
    (hp : p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hq : q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) p q ψ)
    (hne : ∃ c c', u c ≠ u c') {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ) : 1 ≤ μ := by
  obtain ⟨μ', hiff, hempty, -⟩ := hTR ⟨p, hp⟩ ⟨q, hq⟩ ψ
  obtain rfl := (hiff μ).1 hμ
  by_contra hlt
  exact (eq_empty_iff_forall_notMem.1 (hempty
      (Int.le_of_lt_add_one (lt_add_of_nonneg_of_lt (by norm_num) (not_le.1 hlt))))) u ⟨hu, hne⟩

end FloerAnalysis.GLUA
