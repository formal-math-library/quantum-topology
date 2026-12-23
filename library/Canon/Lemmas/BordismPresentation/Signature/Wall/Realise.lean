/-
Classes exact on both halves from cocycles of the two outer halves and of the seam.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Classes
import Canon.Lemmas.BordismPresentation.Signature.Wall.Duality
import Canon.Lemmas.RelativeCohomology.LocalPrimitives

/-!
# Classes with prescribed cocycles at the seam

Let two open sets `A` and `B` cover a space and let `S` be a subset.  One-cocycles of `S ∩ A`, of
`S ∩ B` and of `A ∩ B` such that, on the cycles of `S ∩ A ∩ B`, the third is the difference of
the first two are, up to coboundaries, the cochains `α`, `β`, `α - β` of a class relative to `S`
which is `δα` on `A` and `δβ` on `B`.

## Main results

* `BordismPresentation.SignatureLayer.exists_mk_mem_exactClasses`.
-/

open Set Module AlgebraicTopology

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {X : Type} [TopologicalSpace X] {S A B : Set X}

/-- Cochains on the simplices of `S ∩ A`, of `S ∩ B` and of `A ∩ B` which agree on `S ∩ A ∩ B`
come from two cochains of the space. -/
theorem exists_cochain_pair {k : ℕ} {α₀ β₀ γ₀ : singularCochain X ℝ k}
    (h : IsVanishingOn (α₀ - β₀ - γ₀) (S ∩ A ∩ B)) :
    ∃ α β : singularCochain X ℝ k, IsVanishingOn (α - α₀) (S ∩ A) ∧
      IsVanishingOn (β - β₀) (S ∩ B) ∧ IsVanishingOn (α - β - γ₀) (A ∩ B) := by
  classical
  let β : singularCochain X ℝ k := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ S ∩ B then β₀ σ else 0
  let α : singularCochain X ℝ k := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ S ∩ A then α₀ σ else β σ + γ₀ σ
  refine ⟨α, β, fun σ hσ => ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · show α σ - α₀ σ = 0
    rw [show α σ = α₀ σ from if_pos hσ, sub_self]
  · show β σ - β₀ σ = 0
    rw [show β σ = β₀ σ from if_pos hσ, sub_self]
  · show α σ - β σ - γ₀ σ = 0
    by_cases hS : ∀ t, SingularSimplex.toMap σ t ∈ S ∩ A
    · rw [show α σ = α₀ σ from if_pos hS,
        show β σ = β₀ σ from if_pos fun t => ⟨(hS t).1, (hσ t).2⟩]
      exact h σ fun t => ⟨⟨(hS t).1, (hσ t).1⟩, (hσ t).2⟩
    · rw [show α σ = β σ + γ₀ σ from if_neg hS]
      ring

/-- **Cocycles of the outer halves and of the seam which agree on the cycles of the crease come
from a class exact on both halves.** -/
theorem exists_mk_mem_exactClasses (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ)
    {α₀ β₀ γ₀ : singularCochain X ℝ 1}
    (hα : IsVanishingOn (singularCoboundary ℝ X ℝ 1 α₀) (S ∩ A))
    (hβ : IsVanishingOn (singularCoboundary ℝ X ℝ 1 β₀) (S ∩ B))
    (hγ : IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ₀) (A ∩ B))
    (h : ∀ d ∈ singularChainsIn X (S ∩ A ∩ B) 1, singularChainBoundary X 1 d = 0 →
      Finsupp.linearCombination ℤ (α₀ - β₀ - γ₀) d = 0) :
    ∃ (φ : relativeCocycles ℝ X ℝ S (1 + 1)) (α β : singularCochain X ℝ 1),
      IsVanishingOn (φ.1 - singularCoboundary ℝ X ℝ 1 α) A ∧
      IsVanishingOn (φ.1 - singularCoboundary ℝ X ℝ 1 β) B ∧
      IsVanishingOn (α - α₀) (S ∩ A) ∧ IsVanishingOn (β - β₀) (S ∩ B) := by
  obtain ⟨η, hη⟩ := exists_isVanishingOn_sub_coboundary h
  let γ₁ := γ₀ + singularCoboundary ℝ X ℝ 0 η
  have hγ₁ : IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ₁) (A ∩ B) := by
    rw [map_add, singularCoboundary_sq_apply, add_zero]
    exact hγ
  obtain ⟨α, β, hαα, hββ, hαβ⟩ := exists_cochain_pair (S := S) (A := A) (B := B) (γ₀ := γ₁)
    (by rwa [← sub_sub])
  have hα' : IsVanishingOn (singularCoboundary ℝ X ℝ 1 α) (S ∩ A) := by
    rw [← sub_add_cancel α α₀, map_add]
    exact (hαα.singularCoboundary ℝ).add hα
  have hβ' : IsVanishingOn (singularCoboundary ℝ X ℝ 1 β) (S ∩ B) := by
    rw [← sub_add_cancel β β₀, map_add]
    exact (hββ.singularCoboundary ℝ).add hβ
  have hd : IsVanishingOn (singularCoboundary ℝ X ℝ 1 (α - β)) (A ∩ B) := by
    rw [← sub_add_cancel (α - β) γ₁, map_add]
    exact (hαβ.singularCoboundary ℝ).add hγ₁
  obtain ⟨φ, hφA, hφB⟩ := exists_relativeCocycle_of_primitives hA hB hAB hα' hβ' hd
  exact ⟨φ, α, β, hφA, hφB, hαα, hββ⟩

end BordismPresentation.SignatureLayer
