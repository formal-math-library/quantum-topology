/-
Blanchet's category is not modular for every root in the place of its framing parameter.
-/
import Canon.Lemmas.Checks.Homfly.TransparentBox

/-!
# The framing parameter has to be primitive

Ask only of the parameters `s` and `x` that `s` is a primitive `2(N + K)`-th root of
unity and that `x ^ N = s⁻¹`.  This is not enough for the category `H^{N,K}` to be modular: Blanchet
takes for `x` a primitive `2N(N + K)`-th root.

## Main results

* `Homfly.not_forall_sunSkeinCategory_modular`: the theorem with these weaker conditions is false.
-/

open CategoryTheory MonoidalCategory

namespace Homfly

/-- **The theorem with these weaker conditions is false**: it is not true for all `N ≥ 2`, `K ≥ 1`, all primitive
`2(N + K)`-th roots of unity `s` and all `x` with `x ^ N = s⁻¹` that `H^{N,K}` is a modular category
with the simple objects `V_μ` and the duality `μ ↦ μ†`.  For `N = 3`, `K = 1` and `x = s⁻³` the
matrix of the invariants of the Hopf link is singular. -/
theorem not_forall_sunSkeinCategory_modular :
    ¬ ∀ (N K : ℕ) (_ : 2 ≤ N) (_ : 1 ≤ K) (x s : ℂˣ)
      (_ : IsPrimitiveRoot s (2 * (N + K))) (_ : x ^ N = s⁻¹),
      let θ := SUNSkeinCategory.twist (k := ℂ) (N := N) x s
      let V := fun μ : YoungDiagram => SUNSkeinCategory.young (k := ℂ) (N := N) x s μ
      TensorCat.IsRibbon θ ∧
        (∀ μ ∈ YoungDiagram.admissible N K, IsSimpleObject ℂ (V μ)) ∧
        (∀ μ ∈ YoungDiagram.admissible N K, ∀ ν ∈ YoungDiagram.admissible N K,
          Nonempty (V μ ≅ V ν) → μ = ν) ∧
        (YoungDiagram.admissible N K).Finite ∧
        TensorCat.Dominates ℂ (fun μ : YoungDiagram.admissible N K => V μ) ∧
        Nonempty (V ⊥ ≅ 𝟙_ (SUNSkeinCategory ℂ N x s)) ∧
        (∀ μ ∈ YoungDiagram.admissible N K,
          YoungDiagram.sunDual N μ ∈ YoungDiagram.admissible N K ∧
            Nonempty (((V μ)ᘁ : SUNSkeinCategory ℂ N x s) ≅ V (YoungDiagram.sunDual N μ))) ∧
        ∀ (Γ : Finset YoungDiagram), (∀ μ, μ ∈ Γ ↔ μ ∈ YoungDiagram.admissible N K) →
          open scoped Classical in
          (Matrix.of fun μ ν : Γ =>
            SUNSkeinCategory.hopfInvariant (k := ℂ) (N := N) x s μ.1 ν.1).det ≠ 0 := by
  intro h
  have hζ := Complex.isPrimitiveRoot_exp (2 * (3 + 1)) (by decide)
  obtain ⟨s, hs⟩ := hζ.isUnit (by decide)
  rw [← hs, IsPrimitiveRoot.coe_units_iff] at hζ
  obtain ⟨hx, h0⟩ := SUNSkeinCategory.det_hopfInvariant_eq_zero le_rfl (by decide) hζ
  obtain ⟨-, -, -, hfin, -, -, -, hdet⟩ := h 3 1 (by decide) le_rfl (-s) s hζ hx
  exact hdet hfin.toFinset (fun μ => hfin.mem_toFinset) (h0 _ fun μ => hfin.mem_toFinset)

end Homfly
