/-
The functor that factorization homology attaches to an embedding of discs in a surface.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.PrTensor.OperadObject
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.OperadicNerveMember

/-!
# The functor of an embedding of discs

Factorization homology of surfaces with coefficients in a category `A` sends an embedding `ι`
of the disjoint union of `n` planes in a surface `S` to a functor `F_ι` from the `n`-fold
tensor power of `A` to the factorization homology of `S`: objects of `A` are inserted on the
embedded discs.  This file says when a functor of `n` variables is `F_ι`, for a factorization
homology given as a map `𝔽` from the ∞-category of surfaces to `PrTensor.PrOp k`.

## Main definitions

* `FactorizationHomology.Mfld2Op.planesHom e he`: the morphism from the family of `n` planes to
  the family of a surface `S` given by `n` embeddings of the plane in `S` with disjoint images.
* `FactorizationHomology.SendsPlanesTo 𝔽 e A M G`: the map `𝔽` sends this morphism to the
  functor `G` of `n` variables.
* `FactorizationHomology.SendsPlaneProjectionsTo 𝔽 n A`: the map `𝔽` sends the projections of
  the family of `n` planes to the projections of the family of `n` copies of `A`.
* `FactorizationHomology.IsInsertionFunctor 𝔽 e A M G`: the map `𝔽` is a factorization homology
  of surfaces with value `A` on the plane, and the functor `G` of `n` variables in `A`, with
  values in `M`, is the image under `𝔽` of the embedding `e` of `n` planes in a surface.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

variable {k : Type w} [CommRing k]

/-- The morphism of families of surfaces that an embedding of the disjoint union of `n` planes
in a surface `S` is: from the family of `n` planes to the family with the one member `S`, the
`i`-th plane going into `S` by the embedding `e i`; the images of the `e i` are pairwise
disjoint. -/
def Mfld2Op.planesHom {s : Bool} {S : Surface.{w} s} {n : ℕ}
    (e : Fin n → (Surface.plane.{w} s ⟶ S))
    (he : ∀ i j, i ≠ j → Disjoint (Set.range (Surface.Hom.toContinuousMap (e i)))
      (Set.range (Surface.Hom.toContinuousMap (e j)))) :
    Fam.copies (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) n (Surface.plane s) ⟶
      Fam.singleObj _ _ S :=
  Fam.Hom.ofCopies (fun _ => 0) e (fun i => Surface.Hom.injective (e i))
    (fun i j hij _ => he i j hij)

/-- The map `𝔽` from the ∞-category of surfaces to `PrOp k` *sends the embedding of `n` planes*
with the components `e i` in the surface `S` to the functor `G` of `n` variables in the
category `A`, with values in the category `M`: the embeddings `e i` have pairwise disjoint
images, so that they make a morphism from the family of `n` planes to `S`; the functor `G` is
cocontinuous and `k`-linear in each variable, so that it makes a morphism from the family of `n`
copies of `A` to `M`; and the image under `𝔽` of the first morphism is the second.  In
particular the value of `𝔽` on the family of `n` planes is the family of `n` copies of `A`, and
its value on `S` is `M`. -/
def SendsPlanesTo {s : Bool} (𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrTensor.PrOp.{w} k) {n : ℕ}
    {S : Surface.{w+1} s} (e : Fin n → (Surface.plane.{w+1} s ⟶ S))
    (A M : CategoryTheory.Pr.{w, w, w+1} k) (G : (Fin n → A.carrier) ⥤ M.carrier) : Prop :=
  ∃ (he : ∀ i j, i ≠ j → Disjoint (Set.range (Surface.Hom.toContinuousMap (e i)))
      (Set.range (Surface.Hom.toContinuousMap (e j))))
    (hG : PrTensor.IsCocontinuousMultilinear k G),
    𝔽.app _ ((Mfld2Op.ofNerve s).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Mfld2Op.planesHom e he))) =
      PrTensor.PrOp.edge
        (PrTensor.PrOp.Fam.Hom.ofMulti (X := PrTensor.PrOp.Fam.of fun _ : Fin n => A) G hG)

/-- The map `𝔽` from the ∞-category of surfaces to `PrOp k` *sends the projections of `n`
planes to the projections of `n` copies of the category `A`*: for every `i`, the image under
`𝔽` of the morphism from the family of `n` planes to the plane that keeps the `i`-th plane,
by the identity, and discards the others is the projection of the family of `n` copies of `A`
to its `i`-th member, the morphism of the functor `(V_1, …, V_n) ↦ V_i`.  So, for `n ≥ 1`, the
value of `𝔽` on the family of `n` planes is the family of `n` copies of `A`, and the
equivalence between the two that a symmetric monoidal `𝔽` with value `A` on the plane gives
is the identity. -/
def SendsPlaneProjectionsTo {s : Bool} (𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrTensor.PrOp.{w} k) (n : ℕ)
    (A : CategoryTheory.Pr.{w, w, w+1} k) : Prop :=
  ∀ i : Fin n,
    𝔽.app _ ((Mfld2Op.ofNerve s).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Fam.memberHom
          (Fam.copies (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s) n
            (Surface.plane s)) i))) =
      PrTensor.PrOp.edge
        (PrTensor.PrOp.Fam.Hom.proj (PrTensor.PrOp.Fam.of fun _ : Fin n => A) i)

/-- The functor `G` of `n` variables in `A`, with values in `M`, is *the functor `F_ι` of the
embedding* `ι` of `n` planes in the framed or oriented surface `S`, for the factorization
homology `𝔽`, a map from surfaces to the presentable `k`-linear categories:

* the restriction of `𝔽` to the discs is an algebra over the framed or oriented discs with
  value `A` on the plane, and `𝔽` is symmetric monoidal and a left Kan extension of this
  restriction, so its value on a small surface `T` is `∫_T A`;
* `𝔽` sends the projections of `n` planes to those of `n` copies of `A`: `A^⊠n` is
  identified with the value of `𝔽` on `n` planes by the identity;
* `ι` is given by its restrictions `e i`, embeddings of the plane in `S` with disjoint images,
  and `𝔽` sends it to `G`, cocontinuous and linear in each variable; `M` is the value of `𝔽`
  on `S`.

So `G` inserts `V_i` on the `i`-th embedded disc.  That an `𝔽` as in the first item exists is
the existence theorem of factorization homology; here `𝔽` is given.

See more: bzbj-integrating-quantum-groups p.41; bzbj-integrating-quantum-groups p.41
Convention: a relation with a factorization homology `𝔽`, as `F_ι` is unique only up to isomorphism; `𝔽` must send `n` planes, with their projections, to `n` copies of `A` itself; `A` is braided as the value of the disc algebra `𝔽|Disk`; `A^⊠n → M` is a functor of `n` variables; any `n ≥ 0` and `S` allowed. -/
def IsInsertionFunctor {s : Bool} (𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrTensor.PrOp.{w} k) {n : ℕ}
    {S : Surface.{w+1} s} (e : Fin n → (Surface.plane.{w+1} s ⟶ S))
    (A M : CategoryTheory.Pr.{w, w, w+1} k) (G : (Fin n → A.carrier) ⥤ M.carrier) : Prop :=
  (IsDiskAlgebra s false (PrTensor.PrOp.proj k) ((Disk2Op.{w+1} s false).ι ≫ 𝔽) ∧
      InfinityCat.IsSymMonFunctor (Mfld2Op.{w+1} s).2 (PrTensor.PrOp.proj k) 𝔽 ∧
      IsLeftKanExtendedFromDisk2.{w+1, w} s false (PrTensor.PrOp.proj k) 𝔽) ∧
    𝔽.app _ (Mfld2Op.pt (Surface.plane s)) = PrTensor.PrOp.pt A ∧
    SendsPlaneProjectionsTo 𝔽 n A ∧ SendsPlanesTo 𝔽 e A M G

end FactorizationHomology
