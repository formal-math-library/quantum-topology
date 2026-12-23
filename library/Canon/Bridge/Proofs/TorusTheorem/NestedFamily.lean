/-
The tree of a nested family, in the vocabulary of actions on trees.
-/
import Canon.Lemmas.TorusTheorem.NestedFamily
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting

/-!
# The action on the tree of a nested family

A nested family with finitely many members separating any two points gives an action on a tree
without inversion, in which the stabiliser of each point fixes a vertex and each edge stabiliser
fixes a member; no vertex is fixed by the whole group unless a member is, or an invariant choice
of sides almost agrees with a point.

## Main results

* `TorusTheorem.exists_tree_of_isNestedFamily`
-/

open Set Canon
open scoped Pointwise

universe u v

namespace TorusTheorem

/-- **The tree of a nested family.** -/
theorem exists_tree_of_isNestedFamily {W : Type u} {G : Type v} [Group G] [MulAction G W]
    {F : Set (Set W)} (hF : IsNestedFamily G F) (hne : F.Nonempty)
    (hmove : ∀ E ∈ F, ∃ g : G, g • E ≠ E ∧ g • E ≠ Eᶜ)
    (hfree : ∀ s ⊆ F, (∀ E ∈ F, E ∈ s ↔ Eᶜ ∉ s) → (∀ E ∈ s, ∀ E' ∈ F, E ⊆ E' → E' ∈ s) →
      (∀ g : G, ∀ E ∈ s, g • E ∈ s) → (∀ w, {E ∈ s | w ∉ E}.Finite) → False) :
    ∃ (V : Type u) (_ : MulAction G V) (T : SimpleGraph V), T.IsTree ∧
      TreeSplitting.PreservesAdj G T ∧ TreeSplitting.NoInversion G T ∧
      (∀ w : W, ∃ v : V, ∀ g ∈ MulAction.stabilizer G w, g • v = v) ∧
      (∀ v : V, ∃ g : G, g • v ≠ v) ∧
      ∀ u v : V, T.Adj u v → ∃ E ∈ F, ∀ g : G, g • u = u → g • v = v → g • E = E :=
  ⟨_, hF.mulAction, hF.tree, hF.isTree hne, fun g _ _ h => hF.adj_smul g h,
    fun g _ _ h e => absurd e (hF.smul_ne_of_adj g h), hF.exists_fixed hne,
    hF.exists_smul_ne hmove hfree, fun _ _ h => hF.exists_mem_forall_smul_eq h⟩

end TorusTheorem
