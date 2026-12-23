/-
The theorem of Ayala and Francis in dimension two.
-/
import Canon.FactorizationHomology.KanExtension
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.TensorColimits

/-!
# Homology theories for two-dimensional manifolds: statements

* `HomologyTheories.adjoint_equivalence_algDisk_homologyTheory_two`: for a symmetric monoidal
  ∞-category `V` with sifted colimits that the tensor product preserves in each variable,
  factorization homology of `2`-manifolds is left adjoint to evaluation on planes, and the
  adjunction is an adjoint equivalence between `2`-disk algebras and homology theories.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology

namespace HomologyTheories

/-- **Theorem of Ayala and Francis in dimension `2`** (the case `n = 2` of Theorem 1.2).  Let
`q : V ⟶ N(Fin_*)` be a symmetric monoidal ∞-category that is compatible with `K`-indexed
colimits for every small sifted `K`: its underlying ∞-category has these colimits and the tensor
products preserve them separately in each variable.  Then there are a functor `int` from the
∞-category of `2`-disk algebras in `V` to the ∞-category of the symmetric monoidal functors
on finitary topological `2`-manifolds with values in `V` that satisfy ⊗-excision, a functor `ev`
in the other direction, and an adjunction of ∞-categories with left adjoint `int` and right
adjoint `ev`, such that:

* `int` sends every disk algebra `A` to its factorization homology `M ↦ ∫_M A`: the functor
  `F` on finitary `2`-manifolds that underlies `int A` takes at every `M` a value that is a
  factorization homology of `M` with coefficients in `A`, and `F` is a left Kan extension of
  its restriction to disks; that `int A` is a homology theory says that it satisfies
  ⊗-excision;
* `ev` is the restriction of homology theories to disks, the finite disjoint unions of planes;
* the adjunction is an adjoint equivalence: its unit and its counit are invertible.

The surfaces carry no smooth structure and no orientation.  Smallness of `K` is relative to the
universe of the manifolds.

Catalogue: qt-thm-w-step-factorization-homology-theorem-in-dimension-two -/
theorem adjoint_equivalence_algDisk_homologyTheory_two {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) :
    ∃ (int : AlgDisk 2 q ⟶ HomologyTheory 2 q) (ev : HomologyTheory 2 q ⟶ AlgDisk 2 q)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A (F : MfldOp.{u} 2 ⟶ V), F = HomologyTheory.toHom 2 q (int.hom.app _ A) →
        (∀ (M : TopCat.{u}) (hM : IsFinitaryManifold 2 M),
          IsFactorizationHomology 2 q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks 2 q F) ∧
        IsDiskRestriction 2 q ev ∧ adj.IsAdjointEquivalence :=
  sorry

end HomologyTheories
