/-
The theorem of Ayala and Francis: factorization homology identifies disk algebras with
homology theories for topological manifolds.
-/
import Canon.FactorizationHomology.GluedHomology
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.TensorColimits

/-!
# Factorization homology of topological manifolds: statements

* `FactorizationHomology.adjoint_equivalence_algDisk_homologyTheory`: for a symmetric monoidal
  ∞-category `V` with sifted colimits that the tensor product preserves in each variable,
  factorization homology is a functor from `n`-disk algebras in `V` to homology theories for
  finitary `n`-manifolds with values in `V`, left adjoint to restriction to disks, and the
  adjunction is an adjoint equivalence of ∞-categories.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FurtherTheory

namespace FactorizationHomology

/-- **Theorem of Ayala and Francis** (Theorem 1.2).  Let `n` be a natural number and let
`q : V ⟶ N(Fin_*)` be a symmetric monoidal ∞-category that has the colimits indexed by every
small sifted `K`, which the tensor products preserve in each variable separately.  Then there
are a functor `int` from the ∞-category of `n`-disk algebras in `V` to the ∞-category of homology
theories for finitary `n`-manifolds with values in `V`, a functor `ev` in the other direction,
and an adjunction of ∞-categories with left adjoint `int` and right adjoint `ev`, such that:

* `int` sends every disk algebra `A` to its factorization homology `M ↦ ∫_M A`;
* `ev` is the restriction of homology theories to disks;
* the adjunction is an adjoint equivalence: its unit and its counit are invertible.

A manifold is finitary when it is glued from finite disjoint unions of copies of `ℝ^n` by finitely
many collar-gluings.  Smallness of `K` is relative to the universe of the manifolds.

Catalogue: qt-thm-ayala-francis-factorization-homology-theorem
First proved or stated (we believe): Ayala, Francis (2015), Factorization homology of topological manifolds. -/
theorem adjoint_equivalence_algDisk_homologyTheory (n : ℕ) {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) :
    ∃ (int : GluedAlgDisk n q ⟶ GluedHomologyTheory n q)
      (ev : GluedHomologyTheory n q ⟶ GluedAlgDisk n q) (adj : InfinityCat.Adjunction int ev),
      (∀ A, IsGluedFactorizationHomology n q A
        (GluedHomologyTheory.toHom n q (int.hom.app _ A))) ∧
        IsGluedDiskRestriction n q ev ∧ adj.IsAdjointEquivalence :=
  sorry

end FactorizationHomology
