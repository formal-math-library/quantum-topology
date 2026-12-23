/-
The orbits of the fundamental group on the singular simplices of a universal covering space.
-/
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains.Witnesses.Basic

/-!
# Orbits of singular simplices

For a universal covering `p : E → X` the fundamental group of the base acts freely on the
singular simplices of `E`, and two simplices lie in one orbit exactly when they have the same
image in the base: the singular simplices of the base that lift are the orbits.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace IsUniversalCovering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {p : E → X} {e₀ : E} {x₀ : X}

/-- Two points of the total space with the same image in the base are related by the covering
transformation of a loop class. -/
theorem exists_deck_apply_eq (h : IsUniversalCovering p e₀ x₀) {a b : E} (hab : p a = p b) :
    ∃ g : FundamentalGroup X x₀, h.deck g a = b := by
  have := h.2.1
  have := h.1.locallyPathConnectedSpace
  obtain ⟨φ, hφ, hφa⟩ := h.1.exists_homeomorph_of_simplyConnected h.1 a b hab
  have hφ₀ : p (φ e₀) = x₀ := (congrFun hφ e₀).trans h.2.2
  obtain ⟨γ, hγ⟩ := h.1.monodromy_surjective_of_pathConnected ⟨e₀, h.2.2⟩ ⟨φ e₀, hφ₀⟩
  refine ⟨FundamentalGroup.fromPath γ, ?_⟩
  rw [← h.eq_deck (g := FundamentalGroup.fromPath γ) hφ (congrArg Subtype.val hγ).symm]
  exact hφa

/-- Two loop classes whose covering transformations agree at one point are equal. -/
theorem eq_of_deck_apply_eq (h : IsUniversalCovering p e₀ x₀) {g g' : FundamentalGroup X x₀}
    {a : E} (ha : h.deck g a = h.deck g' a) : g = g' := by
  have := h.2.1
  refine h.deck_injective (Homeomorph.ext fun b => congrFun
    (h.1.eq_of_comp_eq (h.deck g).continuous (h.deck g').continuous
      ((h.comp_deck g).trans (h.comp_deck g').symm) a ha) b)

/-- The fundamental group acts freely on the singular simplices of the universal covering
space: a loop class is determined by where it sends the chain of one simplex. -/
theorem op_of_smul_simplexChain_injective (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    Function.Injective fun g : FundamentalGroup X x₀ =>
      MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g) • h.simplexChain n σ := by
  intro g g' hgg'
  simp only [op_of_smul_simplexChain] at hgg'
  have h2 := h.simplexChain_injective n hgg'
  exact h.eq_of_deck_apply_eq (a := σ (stdSimplex.vertex 0))
    (congrArg (fun f => f (stdSimplex.vertex 0)) h2)

/-- Two singular simplices of the universal covering space have the same image in the base
exactly when a loop class sends the chain of one to the chain of the other. -/
theorem comp_eq_comp_iff_exists_op_of_smul (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (σ τ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    p ∘ σ = p ∘ τ ↔ ∃ g : FundamentalGroup X x₀,
      MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g) • h.simplexChain n σ =
        h.simplexChain n τ := by
  constructor
  · intro hστ
    obtain ⟨g, hg⟩ := h.exists_deck_apply_eq (congrFun hστ (stdSimplex.vertex 0))
    refine ⟨g, ?_⟩
    rw [op_of_smul_simplexChain]
    congr 1
    refine ContinuousMap.ext fun s => congrFun
      (h.1.eq_of_comp_eq ((h.deck g).continuous.comp σ.continuous) τ.continuous ?_
        (stdSimplex.vertex 0) hg) s
    funext s
    exact (congrFun (h.comp_deck g) (σ s)).trans (congrFun hστ s)
  · rintro ⟨g, hg⟩
    rw [op_of_smul_simplexChain] at hg
    have h2 := h.simplexChain_injective n hg
    funext s
    rw [← h2]
    exact (congrFun (h.comp_deck g) (σ s)).symm

end IsUniversalCovering
