/-
The theorem of Ayala and Francis in dimension one.
-/
import Canon.FactorizationHomology.KanExtension
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.TensorColimits

/-!
# Homology theories for one-dimensional manifolds: statements

* `HomologyTheories.adjoint_equivalence_algDisk_homologyTheory_one`: for a symmetric monoidal
  ∞-category `V` with sifted colimits that the tensor product preserves in each variable,
  factorization homology of `1`-manifolds is left adjoint to evaluation on lines, and the
  adjunction is an adjoint equivalence between `1`-disk algebras and homology theories.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology

namespace HomologyTheories

/-- **Theorem of Ayala and Francis in dimension `1`** (the case `n = 1` of Theorem 1.2).  Let
`q : V ⟶ N(Fin_*)` be a symmetric monoidal ∞-category that is compatible with `K`-indexed
colimits for every small sifted `K`: its underlying ∞-category has these colimits and the tensor
products preserve them separately in each variable.  Then there are a functor `int` from the
∞-category of `1`-disk algebras in `V` to the ∞-category of the symmetric monoidal functors
on finitary `1`-manifolds with values in `V` that satisfy ⊗-excision, a functor `ev` in the
other direction, and an adjunction of ∞-categories with left adjoint `int` and right adjoint
`ev`, such that:

* `int` sends every disk algebra `A` to its factorization homology `M ↦ ∫_M A`: the functor
  `F` on finitary `1`-manifolds that underlies `int A` takes at every `M` a value that is a
  factorization homology of `M` with coefficients in `A`, and `F` is a left Kan extension of
  its restriction to disks; that `int A` is a homology theory says that it satisfies
  ⊗-excision;
* `ev` is the restriction of homology theories to disks, the finite disjoint unions of lines;
* the adjunction is an adjoint equivalence: its unit and its counit are invertible.

Smallness of `K` is relative to the universe of the manifolds.

Catalogue: qt-thm-w-step-factorization-homology-theorem-in-dimension-one -/
theorem adjoint_equivalence_algDisk_homologyTheory_one {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) :
    ∃ (int : AlgDisk 1 q ⟶ HomologyTheory 1 q) (ev : HomologyTheory 1 q ⟶ AlgDisk 1 q)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A (F : MfldOp.{u} 1 ⟶ V), F = HomologyTheory.toHom 1 q (int.hom.app _ A) →
        (∀ (M : TopCat.{u}) (hM : IsFinitaryManifold 1 M),
          IsFactorizationHomology 1 q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks 1 q F) ∧
        IsDiskRestriction 1 q ev ∧ adj.IsAdjointEquivalence :=
  sorry

end HomologyTheories
