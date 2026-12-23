/-
Statement: manifolds that are Y_n-equivalent are not separated by finite type invariants of
degree less than n.
-/
import Canon.Clasper.YFiltration

universe u

/-- Closed oriented 3-manifolds `M` and `M'` which are `Y_n`-equivalent, `n ≥ 1`, are
`Y_1`-equivalent, so that `M'` has a class among the manifolds `Y_1`-equivalent to `M`, and every
finite type invariant `v` of degree `d < n` in the sense of Goussarov and Habiro, with values in
an abelian group `A`, takes the same value on the classes of `M` and of `M'`.

Catalogue: qt-thm-newst-055
First proved or stated (we believe): Goussarov (1999), Finite type invariants and n-equivalence of 3-manifolds; Habiro (2000), Claspers and finite type invariants of links. -/
theorem Clasper.yEquivalent_invariant_eq {A : Type u} [AddCommGroup A] (n : ℕ) (hn : 1 ≤ n)
    (M M' : BordismB.ClosedOrientedManifold 3) (h : Clasper.YEquivalent n M M') :
    ∃ h₁ : Clasper.YEquivalent 1 M M',
      ∀ (d : ℕ) (v : FreeAbelianGroup (Clasper.YClass M) →+ A), d < n →
        Clasper.IsYInvariantOfDegree M d v →
        v (FreeAbelianGroup.of (Clasper.YClass.mk M M (Relation.EqvGen.refl M))) =
          v (FreeAbelianGroup.of (Clasper.YClass.mk M M' h₁)) := sorry
