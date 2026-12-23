/-
The theorem of Ayala and Francis in dimension zero.
-/
import Canon.FactorizationHomology.KanExtension
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.TensorColimits

/-!
# Homology theories for zero-dimensional manifolds: statements

* `HomologyTheories.adjoint_equivalence_algDisk_homologyTheory_zero`: for a symmetric monoidal
  ∞-category `V` with sifted colimits that the tensor product preserves in each variable,
  factorization homology of `0`-manifolds is left adjoint to restriction to points, and the
  adjunction is an adjoint equivalence between `0`-disk algebras and homology theories.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology

namespace HomologyTheories

/-- **Theorem of Ayala and Francis in dimension `0`** (the case `n = 0` of Theorem 1.2).  Let
`q : V ⟶ N(Fin_*)` be a symmetric monoidal ∞-category that is compatible with `K`-indexed
colimits for every small sifted `K`: its underlying ∞-category has these colimits and the tensor
products preserve them separately in each variable.  Then there are a functor `int` from the
∞-category of `0`-disk algebras in `V` to the ∞-category of the symmetric monoidal functors
on finitary `0`-manifolds with values in `V` that satisfy ⊗-excision, a functor `ev` in the
other direction, and an adjunction of ∞-categories with left adjoint `int` and right adjoint
`ev`, such that:

* `int` sends every disk algebra `A` to its factorization homology `M ↦ ∫_M A`: the functor
  `F` on finitary `0`-manifolds that underlies `int A` takes at every `M` a value that is a
  factorization homology of `M` with coefficients in `A`, and `F` is a left Kan extension of
  its restriction to disks; that `int A` is a homology theory says that it satisfies
  ⊗-excision;
* `ev` is the restriction of homology theories to disks, the finite disjoint unions of points;
* the adjunction is an adjoint equivalence: its unit and its counit are invertible.

A `0`-manifold is discrete, so the collar of a collar-gluing of one is empty.  Smallness of `K`
is relative to the universe of the manifolds.

Catalogue: qt-thm-w-step-factorization-homology-theorem-in-dimension-zero -/
theorem adjoint_equivalence_algDisk_homologyTheory_zero {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) :
    ∃ (int : AlgDisk 0 q ⟶ HomologyTheory 0 q) (ev : HomologyTheory 0 q ⟶ AlgDisk 0 q)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A (F : MfldOp.{u} 0 ⟶ V), F = HomologyTheory.toHom 0 q (int.hom.app _ A) →
        (∀ (M : TopCat.{u}) (hM : IsFinitaryManifold 0 M),
          IsFactorizationHomology 0 q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks 0 q F) ∧
        IsDiskRestriction 0 q ev ∧ adj.IsAdjointEquivalence :=
  sorry

end HomologyTheories
