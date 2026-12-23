/-
Disk algebras, homology theories, and factorization homology as a relation between them.
-/
import Canon.FactorizationHomology.DiskOperad
import Canon.FactorizationHomology.Excision
import Canon.InfinityCat.OverSlice
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# Disk algebras, homology theories and factorization homology

For a symmetric monoidal ∞-category `V`, presented by a map `q : V ⟶ N(Fin_*)`, and a dimension
`n`, this file defines the two ∞-categories that the theorem of Ayala and Francis compares, and
the two functors between them:

* `FactorizationHomology.AlgDisk n q`: the ∞-category of `n`-disk algebras in `V`, the symmetric
  monoidal functors from `n`-disks to `V`;
* `FactorizationHomology.HomologyTheory n q`: the ∞-category of homology theories, the
  symmetric monoidal functors from finitary `n`-manifolds to `V` that satisfy ⊗-excision;
* `FactorizationHomology.HomologyTheory.toHom n q F`: the functor from finitary `n`-manifolds
  to `V` underlying the homology theory `F`;
* `FactorizationHomology.IsFactorizationHomology n q A M F`: the value at the manifold `M` of
  the functor `F` is a factorization homology of `M` with coefficients in the disk algebra `A`;
* `FactorizationHomology.IsDiskRestriction n q ev`: the functor `ev` from homology theories to
  disk algebras is restriction to disks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable (n : ℕ) {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1})

/-- The ∞-category of `n`-disk algebras in the symmetric monoidal ∞-category `V`, presented by
`q : V ⟶ N(Fin_*)`: the simplicial set of symmetric monoidal functors to `V` from the
∞-category of `n`-disks.  The ∞-category of `n`-disks is the full simplicial subset `DiskOp n`
of `MfldOp n`, with the restriction of the structure map of `MfldOp n`.  This simplicial set is
a quasicategory because `q` is an inner fibration.

See more: ayala-francis-factorization-homology p.3 ; ayala-francis-factorization-homology p.14
Convention: unframed disks, B = BTop(n) in Definition 3.1, as for the n-disk algebras AlgDisk_n(V) of Theorem 1.2; B-framed disks for other B are not treated by this notion. -/
noncomputable def AlgDisk [IsSymmetricMonoidal q] : SSet.QCat.{u+1} :=
  ⟨(FunTensor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q : SSet.{u+1}), inferInstance⟩

/-- The ∞-category of homology theories for finitary `n`-manifolds with values in the symmetric
monoidal ∞-category `V`, presented by `q : V ⟶ N(Fin_*)`: the full simplicial subset of the
simplicial set of symmetric monoidal functors from `MfldOp n` to `V` spanned by the functors
that satisfy ⊗-excision.

See more: ayala-francis-factorization-homology p.18 -/
noncomputable def HomologyTheory [IsSymmetricMonoidal q] : SSet.QCat.{u+1} :=
  ⟨(fullSubcomplex (FunTensor (MfldOp.proj.{u} n) q : SSet.{u+1})
      {F | IsExcisive n q ((homVertexEquiv (MfldOp.{u} n) V).symm F.1)} : SSet.{u+1}),
    inferInstance⟩

/-- The map from `n`-disks to `V` underlying a disk algebra. -/
noncomputable def AlgDisk.toHom [IsSymmetricMonoidal q] (A : (AlgDisk n q).obj _⦋0⦌) :
    (DiskOp.{u} n : SSet.{u+1}) ⟶ V :=
  (homVertexEquiv _ V).symm A.1

/-- The functor underlying a homology theory: the map from `MfldOp n`, the ∞-category of
finitary `n`-manifolds with its disjoint unions, to `V` that the homology theory `F` is.  A
homology theory is a vertex of a simplicial subset of the simplicial set of maps from
`MfldOp n` to `V`, and a vertex of that simplicial set is a map of simplicial sets.

See more: standard textbooks -/
noncomputable def HomologyTheory.toHom [IsSymmetricMonoidal q]
    (F : (HomologyTheory n q).obj _⦋0⦌) : MfldOp.{u} n ⟶ V :=
  (homVertexEquiv _ V).symm F.1.1

namespace IsFactorizationHomology

/-- The object of the ∞-category of finitary `n`-manifolds, the underlying ∞-category of
`MfldOp n`, given by a manifold `M`. -/
noncomputable def mfldVertex (M : Mfld.{u} n) :
    (underlying (MfldOp.proj.{u} n) : SSet.{u+1}) _⦋0⦌ :=
  ⟨MfldOp.pt M, (vertex_mem_fibre_iff _ _ _).2 (congrArg
    (fun φ : nerve (Mfld.{u} n) ⟶ NFin.{u+1} => φ.app (op ⦋0⦌) (nerveEquiv.symm M))
    (MfldOp.ofNerve_comp_proj n))⟩

/-- The ∞-category of disks over a manifold `M`: inside the fat slice over `M` of the
∞-category of finitary `n`-manifolds, the simplices that the projection of the slice sends
into `DiskOp n`.  Its objects are the embeddings in `M` of finite disjoint unions of copies of
Euclidean space. -/
noncomputable def diskOver (M : Mfld.{u} n) :
    (altSliceOver (SSet.yonedaEquiv.symm (mfldVertex n M))).Subcomplex :=
  (DiskOp n).preimage (altSliceOver.forget _ ≫ (underlying (MfldOp.proj n)).ι)

/-- The vertex `x` of `V` is a colimit, formed in the underlying ∞-category of `V`, of the
diagram indexed by the disks over `M` that sends an embedding of a disjoint union of Euclidean
spaces in `M` to the value of the map `A` on its source: there is a colimit cocone in the
underlying ∞-category of `V` whose diagram is the projection from the disks over `M` to disks
followed by `A`, and whose vertex is `x`. -/
def IsDiskColimit (A : (DiskOp.{u} n : SSet.{u+1}) ⟶ V) (M : Mfld.{u} n) (x : V _⦋0⦌) :
    Prop :=
  ∃ (h : (diskOver n M : SSet.{u+1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u+1}))
    (x' : (underlying q : SSet.{u+1}) _⦋0⦌),
    ι₀ ≫ h ≫ (underlying q).ι = (DiskOp n).fromPreimage _ ≫ A ∧ x'.1 = x ∧
      IsColimitCocone h x'

end IsFactorizationHomology

/-- The value at the finitary `n`-manifold `M` of the functor `F` from finitary `n`-manifolds to
`V` *is a factorization homology* of `M` with coefficients in the `n`-disk algebra `A`: the
vertex `F(M)` of `V` is a colimit, in the underlying ∞-category of `V`, of the diagram
`Disk_{n/M} → Disk_n → V` given by the projection from the disks over `M` followed by `A`.
The disks over `M` are the simplices of the fat slice over `M` of the ∞-category of finitary
`n`-manifolds that project into `DiskOp n`.  Here `F` is any map from `MfldOp n` to `V`, and
only its value at `M` enters.

See more: ayala-francis-factorization-homology p.14 ; ayala-francis-factorization-homology p.6
Convention: manifolds are the objects of Mfld_n (Definition 2.1: a finite good cover, so no ℕ × ℝ^n), unframed (B = BTop(n), as in Theorem 1.2); a colimit is unique up to equivalence, so this is a relation: the value of F at M is a factorization homology when it is a colimit over the disks over M. -/
def IsFactorizationHomology [IsSymmetricMonoidal q] (A : (AlgDisk n q).obj _⦋0⦌)
    (M : Mfld.{u} n) (F : MfldOp.{u} n ⟶ V) : Prop :=
  IsFactorizationHomology.IsDiskColimit n q (AlgDisk.toHom n q A) M (F.app _ (MfldOp.pt M))

/-- The functor `ev` from homology theories to `n`-disk algebras *is the evaluation on `ℝ^n`*,
the restriction of homology theories to disks: it sends a homology theory `F` to the disk
algebra formed by the values of `F` on the disjoint unions of Euclidean spaces.  Precisely,
`ev` followed by the inclusion of disk algebras in the simplicial set of all maps from
`DiskOp n` to `V` is the inclusion of homology theories in the simplicial set of all maps from
`MfldOp n` to `V` followed by precomposition with the inclusion of `DiskOp n` in `MfldOp n`.

See more: ayala-francis-factorization-homology p.23
See more: ayala-francis-factorization-homology p.3
Convention: the functor of evaluation on ℝ^n takes a homology theory F to the disk algebra formed by the values of F on disjoint unions of Euclidean spaces, that is, to the restriction of F along the inclusion of disks; it is given as a property of a functor, which determines the functor. -/
def IsDiskRestriction [IsSymmetricMonoidal q] (ev : HomologyTheory n q ⟶ AlgDisk n q) : Prop :=
  ev.hom ≫ Subcomplex.ι _ =
    (fullSubcomplex _ _).ι ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre (DiskOp.{u} n).ι).app V

end FactorizationHomology
