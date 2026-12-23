/-
An element of a surface group that is not a power of a simple element.
-/
import Canon.Surface.KoberdaSantharoubane.Proofs.FiniteOrderRep

/-!
# Elements that are not powers of simple elements

The conjecture of Andersen, Masbaum and Ueno for surface groups is about the non-trivial elements of
the fundamental group that are not powers of a simple element.  A closed surface of genus at least
two has one: some homomorphism on a subgroup of finite index is not trivial, but trivial on all
powers of simple elements.

## Main result

* `Checks.NonSimpleElement.exists_case`: the element.
-/

namespace Checks.NonSimpleElement

/-- **There is such an element**: on a closed surface of genus at least two, at every base point. -/
theorem exists_case {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) (x₀ : S) :
    ∃ γ : FundamentalGroup S x₀, γ ≠ 1 ∧
      ¬ ∃ (s : FundamentalGroup S x₀) (k : ℤ), Surface.IsSimpleElement s ∧ γ = s ^ k := by
  obtain ⟨_, _, K, θ, -, -, -, -, -, hθ, h⟩ :=
    Surface.FiniteOrderSimple.exists_finiteOrder_rep hS (by omega) x₀
  obtain ⟨γ, hγ⟩ : ∃ γ : K, θ γ ≠ 1 := by
    by_contra! h1
    exact hθ (MonoidHom.ext h1)
  refine ⟨γ, fun h1 => hγ ?_, fun ⟨s, k, hs, hk⟩ => hγ ?_⟩
  · rw [show γ = 1 from Subtype.ext h1, map_one]
  · rw [show γ = ⟨s ^ k, hk ▸ γ.2⟩ from Subtype.ext hk]
    exact h s hs k _

end Checks.NonSimpleElement
