/-
The one-relator presentation of a surface group by standard generators.
-/
import Canon.Surface.StandardGenerators
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PresentedGroup

/-!
# The presented surface group

The statement that a group with a standard system of surface generators is isomorphic, generator
by generator, to the presented group with one relation, the product of commutators.
-/

universe u

open scoped Manifold ContDiff commutatorElement

namespace Export.Manifold

/-- Let `a₁, …, a_g, b₁, …, b_g` be a standard system of generators of a surface group `π`:
some isomorphism of `π` with the fundamental group of a closed connected oriented surface
carries them to a standard system of generators there. Then there is an isomorphism with `π` of
the group presented on letters `xᵢ`, `yᵢ` by the relation `[x₁, y₁] ⋯ [x_g, y_g] = 1` which sends
`xᵢ` to `aᵢ` and `yᵢ` to `bᵢ`. More generally, such an isomorphism exists for any `2g` elements
`cᵢ`, `dᵢ` that generate `π` and satisfy the relation, whether or not they come from loops on the
surface: no further relation between them is assumed.

Catalogue: qt-thm-w-export-exists-mulequiv-presentedgroup -/
theorem exists_mulEquiv_presentedGroup {π : Type u} [Group π] {g : ℕ} (a b : Fin g → π)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) (e : π ≃* FundamentalGroup.Concat S x)
    (hab : Surface.IsStandardGeneratorSystem o x (e ∘ a) (e ∘ b) Fin.elim0) :
    (∃ θ : PresentedGroup ({(List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
          FreeGroup.of (Sum.inr i)⁆).prod} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃* π,
      ∀ i, θ (PresentedGroup.of (Sum.inl i)) = a i ∧ θ (PresentedGroup.of (Sum.inr i)) = b i) ∧
    ∀ c d : Fin g → π, Subgroup.closure (Set.range c ∪ Set.range d) = ⊤ →
      (List.ofFn fun i => ⁅c i, d i⁆).prod = 1 →
      ∃ θ : PresentedGroup ({(List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
          FreeGroup.of (Sum.inr i)⁆).prod} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃* π,
        ∀ i, θ (PresentedGroup.of (Sum.inl i)) = c i ∧ θ (PresentedGroup.of (Sum.inr i)) = d i :=
  sorry

end Export.Manifold
