/-
Functors on finitary manifolds that are left Kan extensions of their restrictions to disks.
-/
import Canon.FactorizationHomology.Basic
import Canon.Lemmas.InfinityCat.OverSliceCocone

/-!
# Left Kan extension from disks

Factorization homology with coefficients in a disk algebra `A` is a functor on finitary
manifolds, `M ↦ ∫_M A`: the left Kan extension of `A` along the inclusion of disks in
manifolds.  This file defines the property of a functor on finitary `n`-manifolds that says
that its values on all manifolds and embeddings are determined in this way by its values on
disks:

* `FactorizationHomology.LeftKanExtendedFromDisks n q F`: the functor `F` from finitary
  `n`-manifolds to the symmetric monoidal ∞-category `V`, presented by `q : V ⟶ N(Fin_*)`, lies
  over `N(Fin_*)` and is a left Kan extension of its restriction to disks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable (n : ℕ) {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1})

namespace LeftKanExtendedFromDisks

/-- The tautological cocone on the disks over a manifold `M`: the map from the product of the
disks over `M` with the interval to the ∞-category of finitary `n`-manifolds whose edge at a
disk over `M`, an embedding of a disjoint union of Euclidean spaces in `M`, is that embedding.
It starts at the projection from the disks over `M` and ends at the constant map at `M`. -/
noncomputable def diskCocone (M : Mfld.{u} n) :
    (IsFactorizationHomology.diskOver n M : SSet.{u+1}) ⊗ Δ[1] ⟶
      (underlying (MfldOp.proj.{u} n) : SSet.{u+1}) :=
  ((IsFactorizationHomology.diskOver n M).ι ▷ Δ[1]) ≫
    altSliceOver.cocone (IsFactorizationHomology.mfldVertex n M)

end LeftKanExtendedFromDisks

/-- A functor `F` from finitary `n`-manifolds to a symmetric monoidal ∞-category `V` over
`N(Fin_*)` *is a left Kan extension of its restriction to disks*: `F` is compatible with the
structure maps to `N(Fin_*)`, so that it restricts to a functor of the underlying
∞-categories, and for every finitary `n`-manifold `M` the cocone that `F` makes on the disks
over `M` is a colimit cocone in the underlying ∞-category of `V`, with vertex `F(M)`.  The
disks over `M` are the embeddings in `M` of the finite disjoint unions of Euclidean spaces, and
the cocone sends such an embedding of `D` in `M` to the edge from `F(D)` to `F(M)` that `F`
assigns to it.  So `F(M)` is the colimit of the values of `F` on the disks over `M`, by the
maps that `F` itself gives.

See more: lurie-htt p.289
See more: lurie-htt p.290
Convention: the Kan extension along a full subcategory, here disks among finitary n-manifolds, for the functor that a map over N(Fin_*) gives on underlying ∞-categories; a map not over N(Fin_*) is not one; the slice over M is the fat slice, a cone is a map out of the product with the interval. -/
def LeftKanExtendedFromDisks [IsSymmetricMonoidal q] (F : MfldOp.{u} n ⟶ V) : Prop :=
  F ≫ q = MfldOp.proj n ∧ ∀ M : Mfld.{u} n,
    ∃ (h : (IsFactorizationHomology.diskOver n M : SSet.{u+1}) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u+1})) (x : (underlying q : SSet.{u+1}) _⦋0⦌),
      h ≫ (underlying q).ι =
          LeftKanExtendedFromDisks.diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ F ∧
        x.1 = F.app _ (MfldOp.pt M) ∧ IsColimitCocone h x

end FactorizationHomology
