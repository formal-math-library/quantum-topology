/-
Finite type invariants and clasper surgery on integral homology 3-spheres: statement.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Clasper.YFiltration

/-!
# Finite type invariants of integral homology spheres: statement

* `FurtherTheorems.yEquivalent_succ_iff_forall_invariant_eq`: two integral homology 3-spheres are
  `Y_{k+1}`-equivalent if and only if no finite type invariant of degree `k`, in the sense of
  Goussarov and Habiro, distinguishes them.
-/

universe u

namespace FurtherTheorems

/-- **Integral homology spheres that finite type invariants do not distinguish** (Goussarov,
Habiro).  Let `k ≥ 0` and let `M` and `M'` be integral homology 3-spheres.  They are
`Y_1`-equivalent, so `M'` has a class in the free abelian group on the manifolds `Y_1`-equivalent
to `M`, on which the finite type invariants are defined.  And `M` and `M'` are
`Y_{k+1}`-equivalent if and only if every finite type invariant `v` of degree `k`, with values in
any abelian group `X`, takes the same value on the class of `M` and on the class of `M'`.

Catalogue: qt-thm-w-part-goussarov-habiro-claspers-1 -/
theorem yEquivalent_succ_iff_forall_invariant_eq (k : ℕ)
    (M M' : BordismB.ClosedOrientedManifold 3)
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier)
    (hM' : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M'.carrier) :
    ∃ h : Clasper.YEquivalent 1 M M',
      (Clasper.YEquivalent (k + 1) M M' ↔
        ∀ (X : Type u) [AddCommGroup X] (v : FreeAbelianGroup (Clasper.YClass M) →+ X),
          Clasper.IsYInvariantOfDegree M k v →
            v (FreeAbelianGroup.of (Clasper.YClass.mk M M (Relation.EqvGen.refl M))) =
              v (FreeAbelianGroup.of (Clasper.YClass.mk M M' h))) := sorry

end FurtherTheorems
