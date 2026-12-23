/-
Invariant sections with a constant value of the line bundle of a group 3-cocycle over the empty
space.
-/
import Canon.FiniteGauge.LineBundle
import Canon.Lemmas.Bordism.Lagrangian

/-!
# Constant sections of the line bundle of a cocycle over the empty space

An element of the line of a principal bundle, for a group `3`-cocycle `ω` and a base cycle, is a
function of a choice of a point in every fibre and of a cycle, which changes by the values of
two cochains made from `ω` (`FiniteGauge.PrincipalBundleB.line`).  Over the empty space there is
no simplex to evaluate the cochains on, so the constant functions are elements of the lines, and
the function with the value `c` at every bundle is an invariant section of the line bundle.

## Main results

* `FiniteGauge.exists_section_apply_eq_of_isEmpty`: over the empty space, the section with the
  value `c`.
-/

universe u v

open CategoryTheory AlgebraicTopology

namespace FiniteGauge

open PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- Over the empty space every complex number `c` is the value of an invariant section of the
line bundle of a cocycle: the section with the value `c` at every bundle, at its one choice of
points and its one cycle, the zero chain. -/
theorem exists_section_apply_eq_of_isEmpty [IsEmpty X] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (y₀ : singularChain X 2)
    [Fact (singularChainBoundary X 2 y₀ = 0)] (c : ℂ) :
    ∃ v : ModuleCat.sectionsSubmodule
        (cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)),
      ∀ (Q : PrincipalBundleB Γ X) (S : ∀ x, Q.proj ⁻¹' {x}) (z : homologousChains y₀),
        (v.1 Q : Q.line ω y₀).1 S z = c := by
  have := isEmpty_singularSimplex (X := X) 2
  have := isEmpty_singularSimplex (X := X) 3
  refine ⟨⟨fun Q => ⟨fun _ _ => c, fun S z z' a _ => ?_, fun S S' z => ?_⟩, fun {Q Q'} f => rfl⟩,
    fun _ _ _ => rfl⟩
  · rw [Subsingleton.elim a 0, map_zero, toMul_zero, Circle.coe_one, one_mul]
  · rw [Subsingleton.elim (z : singularChain X 2) 0, map_zero, toMul_zero, Circle.coe_one,
      one_mul]

end FiniteGauge
