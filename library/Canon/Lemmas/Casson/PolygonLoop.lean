/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Casson.Heegaard

/-!
# The boundary of the polygon and the product of commutators

Mathlib's product `p * q` in a fundamental group is the loop `q` followed by `p`.  So the boundary
of the polygon of a family of loops, read in the order of travel and run backwards, is the product
of the commutators of consecutive loops.

## Main results

* `Casson.IsCassonOrientation.fromPath_symm_polygonLoop`: the identity.
* `Casson.IsCassonOrientation.IsMarking.representsLoop_commutatorWord`: in a marking the product
  of commutators represents the boundary circle.
-/

open scoped Manifold ContDiff

namespace Casson.IsCassonOrientation

/-- Running through a list of loops one after the other gives, in Mathlib's product, the product
of the reversed list. -/
theorem foldl_trans_eq_prod_reverse {X : Type*} [TopologicalSpace X] {x : X}
    (l : List (FundamentalGroup X x)) (p : FundamentalGroup X x) :
    FundamentalGroup.fromPath (l.foldl Path.Homotopic.Quotient.trans p) = l.reverse.prod * p := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.prod_append, List.prod_singleton, mul_assoc]
    rfl

/-- The boundary of the polygon of `c`, run backwards, is the product of commutators of `c`. -/
theorem fromPath_symm_polygonLoop {g : ℕ} {X : Type*} [TopologicalSpace X] {x : X}
    (c : Fin (2 * g) → FundamentalGroup X x) :
    FundamentalGroup.fromPath (polygonLoop c).symm = commutatorWord c := by
  show (FundamentalGroup.fromPath (polygonLoop c))⁻¹ = commutatorWord c
  have h : FundamentalGroup.fromPath (polygonLoop c) =
      (List.ofFn fun i : Fin g => oddTerms c i *
        (evenTerms c i * ((oddTerms c i)⁻¹ * (evenTerms c i)⁻¹))).reverse.prod * 1 :=
    foldl_trans_eq_prod_reverse _ _
  rw [h, mul_one, List.prod_inv_reverse, List.map_reverse, List.reverse_reverse, List.map_ofFn,
    commutatorWord]
  congr 1
  exact congrArg List.ofFn (funext fun i => by
    simp only [Function.comp_apply, evenTerms, oddTerms, mul_inv_rev, inv_inv, mul_assoc])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {x₀ : M}
  {hx₀ : x₀ ∈ H₁ ∩ H₂} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ} {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}

/-- In a marking the product of commutators of the basis is the class of the boundary circle. -/
theorem IsMarking.representsLoop_commutatorWord
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) :
    FundamentalGroup.RepresentsLoop (commutatorWord c) ℓ :=
  fromPath_symm_polygonLoop (c := ⇑c) ▸ hm.2.2.1

end Casson.IsCassonOrientation
