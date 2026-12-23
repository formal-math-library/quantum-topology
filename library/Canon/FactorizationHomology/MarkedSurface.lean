/-
The module category that a marked interval makes of the value of a functor on a surface, and
the distinguished object.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.PrTensor.LFPOperad
import Canon.PrTensor.ModuleCells
import Canon.FactorizationHomology.CollarCells
import Canon.FactorizationHomology.Coefficient
import Canon.Lemmas.InfinityCat.OperadicNerveMember

/-!
# Module structure from a marked interval, and the distinguished object

Factorization homology of a surface with coefficients in a balanced braided monoidal category
`A` is a category, pointed by the image of the empty surface, and an interval marked in the
boundary of the surface makes it a module category over `A`: discs are attached along the
interval.  This file says when a map `𝔽` from the ∞-category of oriented surfaces to
`PrTensor.PrOp k` gives a prescribed module category and a prescribed object in this way.

## Main definitions

* `PrTensor.PrOp.CarriesRightAction A M …`: five 2-simplices of `PrOp k` present the associator
  and the inverse of the unitor of the right action of `A` on `M`.
* `PrTensor.PrOp.IsTensorBeside A M …`: two 2-simplices of `PrOp k` say that the tensor product
  of the last two members of `(M, A, A)`, computed next to `M` or after `M` is forgotten, is the
  tensor product of `A`.
* `FactorizationHomology.Mfld2Op.mulBesideTriangles S`: the two 2-simplices that forget `S`
  next to two discs, before or after the discs are multiplied.
* `FactorizationHomology.SendsMulBesideTo 𝔽 A M S`: next to the surface `S` the map `𝔽`
  sends the multiplication of two discs to the tensor product of `A`, on the nose.
* `FactorizationHomology.SendsAttachmentsTo 𝔽 c A M`: `𝔽` sends the attachment of discs along
  `c` to the right action of `A` on `M`.
* `FactorizationHomology.IsIntervalModuleOf 𝔽 c A θ M`: the map `𝔽` is factorization homology
  with coefficients in `(A, θ)`, the embedding `c` of the plane is a collar of an interval of the
  boundary, and the value of `𝔽` on the surface of `c`, with the action of `A` given by attaching
  discs along `c`, is the right `A`-module category `M`.
* `FactorizationHomology.IsDistinguishedObject 𝔽 S M O`: the map `𝔽` is a factorization
  homology of surfaces, and the object `O` of `M` is the image under `𝔽` of the embedding of
  the empty surface in `S`.
* `FactorizationHomology.IsLFPDistinguishedObject 𝔽 S M O`: the same for a factorization
  homology `𝔽` of oriented surfaces computed in the locally finitely presentable categories,
  `PrTensor.LFPOp k`.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp

open PrOp.Fam

/-- The index map of `Fam.Hom.tripleSndThd`: the first of three indices goes to the base point,
the other two to the two indices, in this order. -/
def Fam.tripleSndThdIndex : Option (Fin 3) → Option (Fin 2) :=
  fun o => o.bind ![none, some 0, some 1]

/-- The functor `(a, b, c) ↦ (b, c)` between the products of the families `(A, B, C)` and
`(B, C)`. -/
def Fam.tripleSndThdFunctor (A B C : Pr.{w, w, w+1} k) :
    (Fam.triple A B C).total ⥤ (Fam.pair B C).total :=
  Functor.pi' fun j => match j with
    | 0 => tripleSnd A B C
    | 1 => tripleThd A B C

/-- The morphism from the family `(A, B, C)` to the family `(B, C)` that forgets the first
member: its functor is `(a, b, c) ↦ (b, c)`. -/
def Fam.Hom.tripleSndThd (A B C : Pr.{w, w, w+1} k) : Fam.triple A B C ⟶ Fam.pair B C :=
  ⟨(tripleSndThdIndex, tripleSndThdFunctor A B C), rfl, fun j => by
    fin_cases j
    · exact exists_multilinear_of_eval (X := Fam.triple A B C) (Y := Fam.pair B C)
        tripleSndThdIndex _ 0 1 rfl
        (by decide : ∀ i : Fin 3, tripleSndThdIndex (some i) = some 0 → i = 1)
        (𝟭 B.carrier) (id_additive_linear_preservesColimits B) rfl
    · exact exists_multilinear_of_eval (X := Fam.triple A B C) (Y := Fam.pair B C)
        tripleSndThdIndex _ 1 2 rfl
        (by decide : ∀ i : Fin 3, tripleSndThdIndex (some i) = some 1 → i = 2)
        (𝟭 C.carrier) (id_additive_linear_preservesColimits C) rfl⟩

/-- Five 2-simplices of `PrOp k` *carry the right action of `A` on `M`*.  As `PrOp k` has no
chosen composition of edges, each composite comes with a 2-simplex of which it is the third edge,
up to the isomorphism in that simplex:

* `actTensor` is a 2-simplex on `(m, a, b) ↦ (m, a ⊗ b)` and the action, `actLeft` one on
  `(m, a, b) ↦ (m ⊙ᵣ a, b)` and the action, and the homotopy `assoc` gives with them the
  associator `m ⊙ᵣ (a ⊗ b) ≅ (m ⊙ᵣ a) ⊙ᵣ b`;
* `actUnit` is a 2-simplex on `m ↦ (m, 𝟙)` and the action, and the homotopy `unit` gives with it
  the inverse of the unitor, from the identity to `m ↦ m ⊙ᵣ 𝟙`;

the tensor product and the action being cocontinuous and linear in each variable.  The simplices
are the arguments because they are what a map into `PrOp k` is evaluated to.

See more: standard notion (an auxiliary relation: five 2-simplices of the nerve of presentable categories present the associator and inverse unitor of a given right action, read through triangles of composites)
Convention: the action and the tensor product in the simplices are the functors themselves, not isomorphic ones; only the third edges, the chosen composites, are free up to isomorphism. -/
def CarriesRightAction (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier]
    (actTensor actLeft assoc actUnit unit : (PrOp.{w} k) _⦋2⦌) : Prop :=
  ∃ (tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (act : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)),
    IsComparisonCell actTensor actLeft assoc (actionTensorHom A M tensor) (actionHom A M act)
        (actionLeftHom A M act) (actionHom A M act) (actionAssocCell A M tensor act) ∧
      IsCompositeCell actUnit unit (actionUnitHom A M) (actionHom A M act)
        (Groupoid.inv (actionUnitCell A M act))

/-- Two 2-simplices of `PrOp k` say that *next to a member `M` the tensor product is that of
the monoidal category `A`*: forgetting `M` commutes strictly with the tensor product.  That is:

* `mulForget` is the 2-simplex of `(m, a, b) ↦ (m, a ⊗ b)` and the projection `(m, a) ↦ a`, with
  the identity of their composite as its homotopy;
* `forgetMul` is the 2-simplex of the projection `(m, a, b) ↦ (a, b)` and `(a, b) ↦ a ⊗ b`, with
  the identity of their composite as its homotopy.

The two composites are the same morphism of families, `(m, a, b) ↦ a ⊗ b`, so the two
2-simplices have their third edge in common.

See more: standard notion (an auxiliary relation: forgetting the first of three factors commutes strictly with multiplying the other two)
Convention: the morphisms in the simplices are the projections and the tensor product themselves, not isomorphic ones. -/
def IsTensorBeside (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    (mulForget forgetMul : (PrOp.{w} k) _⦋2⦌) : Prop :=
  ∃ tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)),
    mulForget = triangle (actionTensorHom A M tensor) (Fam.Hom.proj (Fam.pair M A) 1) (𝟙 _) ∧
    forgetMul = triangle (Fam.Hom.tripleSndThd M A A) (tensorHom A tensor) (𝟙 _)

end PrOp

end PrTensor

namespace FactorizationHomology

variable {k : Type w} [CommRing k]

/-- The morphism from the family of a surface `S` and two planes to the family of the two planes
that forgets `S` and keeps the planes. -/
def Mfld2Op.forgetFirstHom (S : Surface.{w+1} false) :
    Mfld2Op.withTwoDisks S ⟶ Fam.copies _ _ 2 (Surface.plane.{w+1} false) :=
  ⟨fun i => match i with
      | 0 => Sum.inl PUnit.unit
      | 1 => Sum.inr ⟨0, 𝟙 _⟩
      | 2 => Sum.inr ⟨1, 𝟙 _⟩,
    fun i j f h => Surface.injective_forget_false_map _,
    fun i i' j f f' hne h h' => by
      fin_cases i <;> fin_cases i' <;> first
        | exact absurd rfl hne
        | exact absurd h Sum.inl_ne_inr
        | exact absurd h' Sum.inl_ne_inr
        | exact absurd ((congrArg Sigma.fst (Sum.inr.inj h)).trans
            (congrArg Sigma.fst (Sum.inr.inj h')).symm) (show (0 : Fin 2) ≠ 1 by decide)
        | exact absurd ((congrArg Sigma.fst (Sum.inr.inj h)).trans
            (congrArg Sigma.fst (Sum.inr.inj h')).symm) (show (1 : Fin 2) ≠ 0 by decide)⟩

/-- The two 2-simplices of surfaces that say that *forgetting `S` commutes with multiplying two
discs next to it*.  With the constant path as homotopy, the first composes the embedding
`S ⊔ ℝ² ⊔ ℝ² → S ⊔ ℝ²` of the two discs as the left and the right half-plane with the morphism
to the disc that forgets `S`, the second the morphism to the two discs that forgets `S` with
their multiplication; the composites are the same morphism.

See more: standard notion (an auxiliary pair of 2-simplices: forgetting a surface beside two discs, before or after the discs are multiplied)
Convention: the first disc goes to the left half-plane, the second to the right. -/
def Mfld2Op.mulBesideTriangles (S : Surface.{w+1} false) :
    Fin 2 → (Mfld2Op.{w+1} false).1 _⦋2⦌ :=
  ![OperadicNerve.triangle (Mfld2Op.attachMulHom S)
      (Fam.memberHom (Mfld2Op.withDisk S) 1) (Path.refl _),
    OperadicNerve.triangle (Mfld2Op.forgetFirstHom S)
      Disk2Op.mulMap.toHom (Path.refl _)]

/-- The map `𝔽` *sends the multiplication of two discs next to the surface `S` to the tensor
product of `A`* on the nose, compatibly with forgetting `S`: it sends

* the embedding `S ⊔ ℝ² ⊔ ℝ² → S ⊔ ℝ²` that multiplies the two discs, followed by the morphism
  to the disc that forgets `S`, to `(m, a, b) ↦ (m, a ⊗ b)` followed by `(m, a) ↦ a`;
* the morphism to the two discs that forgets `S`, followed by their multiplication, to
  `(m, a, b) ↦ (a, b)` followed by `(a, b) ↦ a ⊗ b`;

both with the identity as homotopy: the two composites are one morphism of surfaces, and their
images one functor `(m, a, b) ↦ a ⊗ b`.  So no automorphism of `⊗` can come between the
multiplication next to `S` and that of the discs.

This is a normalisation of `𝔽`, not a further property: a functor to `PrOp k` is only determined
up to natural equivalence, and every map that sends these four morphisms of surfaces to morphisms
isomorphic to the four functors above is naturally equivalent over pointed sets to one that
satisfies it. -/
def SendsMulBesideTo (𝔽 : (Mfld2Op.{w+1} false).1 ⟶ PrTensor.PrOp.{w} k)
    (A M : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    (S : Surface.{w+1} false) : Prop :=
  PrTensor.PrOp.IsTensorBeside A M (𝔽.app _ (Mfld2Op.mulBesideTriangles S 0))
    (𝔽.app _ (Mfld2Op.mulBesideTriangles S 1))

open PrTensor in
/-- The map `𝔽` *sends the attachment of discs* along the collar `c` of an interval of the
boundary of `S` to the right action of the monoidal category `A` on `M`: the images of the
half-planes `t ≤ x` under `c` are closed in `S`, so that nothing of `S` lies beyond the interval
and `S` can be pushed away from it, and `𝔽` sends

* the attaching embedding `S ⊔ ℝ² → S`, which pushes `S` away from the end of the collar and
  embeds the disc in the part of the collar that this leaves free, to the action
  `(m, a) ↦ m ⊙ᵣ a`; and, next to `S`, the embedding of two discs in a disc as the left and
  the right half-plane to the tensor product `(a, b) ↦ a ⊗ b` of `A`;
* the straight isotopy from the embedding `S ⊔ ℝ² ⊔ ℝ² → S` that multiplies the two discs
  and attaches the result to the embedding that attaches them one after the other, to the
  associator `m ⊙ᵣ (a ⊗ b) ≅ (m ⊙ᵣ a) ⊙ᵣ b` of the action;
* the straight isotopy from the identity of `S` to the embedding of `S` in itself that the
  attaching embedding gives when the disc is empty, to the inverse of the unitor
  `m ⊙ᵣ 𝟙 ≅ m`;
* the multiplication of two discs next to `S` to the tensor product, compatibly with the
  forgetting of `S` (`SendsMulBesideTo`).

The isomorphisms are read off the images of the triangles of composition, as `PrOp k` has no
chosen composition of edges.  In particular the value of `𝔽` on `S` is `M`, and its value on the
family of `S` and the plane is the family of `M` and `A`.  This asks nothing else of `𝔽`. -/
def SendsAttachmentsTo (𝔽 : (Mfld2Op.{w+1} false).1 ⟶ PrOp.{w} k)
    {S : Surface.{w+1} false} (c : Surface.plane.{w+1} false ⟶ S)
    (A M : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier] : Prop :=
  ∃ hc : Surface.IsProperAtEnd c,
    PrOp.CarriesRightAction A M
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachMulHom S) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachLeftHom c hc) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.homotopy (Mfld2Op.attachAssocPath c hc)))
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.besideDiskHom S) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.homotopy (Mfld2Op.attachUnitPath c hc))) ∧
    SendsMulBesideTo 𝔽 A M S

/-- For the factorization homology `𝔽` with coefficients in the balanced braided monoidal
category `(A, θ)`, its value on the oriented surface `S` *is the right `A`-module category `M`
through the embedding `c` of the plane*, a collar of an interval marked in the boundary of `S`:

* the set of points of `S` is `w`-small, for the universe `w` of the colimits of the categories,
  as it is for every second countable surface, so that the value of `𝔽` on `S` is a colimit over
  the discs in `S`;
* the restriction of `𝔽` to the disjoint unions of discs is the disc algebra of `(A, θ)`, so
  that the value on the plane is `A` with its own tensor product, and `𝔽` is the factorization
  homology with these coefficients: a symmetric monoidal functor from surfaces that is a left
  Kan extension of its restriction to the discs;
* `M` is the value of `𝔽` on `S`, and the action `(m, a) ↦ m ⊙ᵣ a` is the image of the embedding
  `S ⊔ ℝ² → S` that attaches a disc along the interval, with the associator and the unitor
  given by the straight isotopies of attachments, and two discs next to `S` multiply as discs
  do: forgetting `S` commutes strictly with their multiplication (`SendsAttachmentsTo`).

So `M` with this action is `∫_S A` as a module category over `∫_{ℝ²} A = A`.

Asking for the functors themselves is a normalisation of `𝔽`: unless `S` is the plane, a map with
coherently isomorphic values is equivalent to one with these values, and equivalent maps give
equivalent action functors.

See more: bzbj-integrating-quantum-groups p.34 ; entries p.4595
Convention: values on standard embeddings are the functors themselves, not isomorphic ones; right modules, as in the first source; a relation with `𝔽`, `∫ A` being unique up to equivalence; `S` boundaryless, small like second countable ones; interval: collar `c`; locally presentable widens compactly generated. -/
def IsIntervalModuleOf (𝔽 : (Mfld2Op.{w+1} false).1 ⟶ PrTensor.PrOp.{w} k)
    {S : Surface.{w+1} false} (c : Surface.plane.{w+1} false ⟶ S)
    (A : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    (M : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier M.carrier] : Prop :=
  (IsDiskAlgebraOf ((Disk2Op.{w+1} false false).ι ≫ 𝔽) A θ ∧
      InfinityCat.IsSymMonFunctor (Mfld2Op.{w+1} false).2 (PrTensor.PrOp.proj k) 𝔽 ∧
      IsLeftKanExtendedFromDisk2.{w+1, w} false false (PrTensor.PrOp.proj k) 𝔽) ∧
    SendsAttachmentsTo 𝔽 c A M ∧ Small.{w} S

/-- The map `𝔽` from the ∞-category of surfaces to the ∞-operad of locally presentable
`k`-linear categories *sends the empty surface in `S` to the object `O`* of the category `M`:
the image under `𝔽` of the embedding of the empty manifold in `S`, the morphism from the empty
family of surfaces to `S`, is the object `O`, seen as a morphism from the empty family of
categories to `M`.  In particular the value of `𝔽` on `S` is `M`. -/
def SendsEmptyTo {s : Bool} (𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrTensor.PrOp.{w} k)
    (S : Surface.{w+1} s) (M : CategoryTheory.Pr.{w, w, w+1} k) (O : M.carrier) : Prop :=
  𝔽.app _ ((Mfld2Op.ofNerve s).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Fam.Hom.ofEmpty (Fam.singleObj _ _ S)))) =
    PrTensor.PrOp.edge (PrTensor.PrOp.Fam.Hom.ofObj O)

/-- The object `O` of the locally presentable `k`-linear category `M` is *the distinguished
object* `O_{A,S}` of the framed or oriented surface `S`, also called the quantum structure
sheaf, for the factorization homology `𝔽`:

* the coefficient algebra `A`, the restriction of `𝔽` to the disjoint unions of discs, is an
  algebra over the framed, respectively oriented, discs in the locally presentable `k`-linear
  categories;
* `𝔽` is the factorization homology with coefficients in `A`: a symmetric monoidal functor
  from surfaces that is a left Kan extension of its restriction `A` to the discs, so that its
  value on a surface `T` with a small set of points is `∫_T A`;
* `𝔽` sends the embedding of the empty manifold in `S` to the object `O` of `M`, the value
  of `𝔽` on `S`, which is `∫_S A` when `S` has a small set of points.

A morphism from the empty family of categories to `M` is an object of `M`.  The value of such
an `𝔽` on an empty surface `E` is a unit category with its unit object, as `Vect_k` with `k`
is in the sources, and `O` is, up to isomorphism, the image of the unit object under the
functor that `𝔽` gives on the embedding of `E` in `S`.

See more: bzbj-integrating-quantum-groups p.33
See more: bzbj-integrating-quantum-groups p.34
Convention: `s`: `true` framed, `false` oriented; `∫ A` is unique only up to equivalence, so this is a relation with a functor `𝔽`, whose restriction to disks is the algebra `A`; the functor from `Vect_k` induced by `∅ ⊂ S` is the image of the morphism from the empty family: an object, the image of `k`; the small sets are those of the universe `w` of the colimits of the categories, the Kan extension is asked at the surfaces whose set of points is small, as the surfaces of the sources are, and for any other surface `S` the relation only records the values of `𝔽`. -/
def IsDistinguishedObject {s : Bool} (𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrTensor.PrOp.{w} k)
    (S : Surface.{w+1} s) (M : CategoryTheory.Pr.{w, w, w+1} k) (O : M.carrier) : Prop :=
  (IsDiskAlgebra s false (PrTensor.PrOp.proj k) ((Disk2Op.{w+1} s false).ι ≫ 𝔽) ∧
      InfinityCat.IsSymMonFunctor (Mfld2Op.{w+1} s).2 (PrTensor.PrOp.proj k) 𝔽 ∧
      IsLeftKanExtendedFromDisk2.{w+1, w} s false (PrTensor.PrOp.proj k) 𝔽) ∧
    SendsEmptyTo 𝔽 S M O

/-- The object `O` of the `k`-linear category `M` is *the distinguished object* `O_{E,Σ}` of the
oriented surface `S`, for the factorization homology `𝔽` computed in `LFP_k`, the locally
finitely presentable `k`-linear categories:

* the coefficients `E`, the restriction of `𝔽` to the disjoint unions of discs, are an algebra
  over the oriented discs in `LFP_k`;
* `𝔽` is the factorization homology with coefficients in `E` computed in `LFP_k`: a symmetric
  monoidal functor from oriented surfaces to `LFP_k` that is a left Kan extension, among the
  functors to `LFP_k`, of its restriction `E` to the discs, so that its value on a surface `T`
  with a small set of points is `∫_T E`;
* the pointing map of `S`, the image under `𝔽` of the embedding of the empty manifold in `S`,
  is the object `O` of `M`, the value of `𝔽` on `S`, which is `∫_S E` when `S` has a small
  set of points.

A morphism from the empty family of categories to `M` is an object of `M`.  The value of such
an `𝔽` on an empty surface `E` is a unit category of `LFP_k` with its unit object, as `kMod`
with `k` is in the source, and `O` is, up to isomorphism, the image of the unit object under
the pointing map, the functor that `𝔽` gives on the embedding of `E` in `S`.

For a surface `S` without a small set of points the relation only records the values of `𝔽`;
small refers to the universe `w` of the colimits of the categories.

See more: cooke-excision-skein-categories p.34; cooke-excision-skein-categories p.34
Convention: `∫ E` is unique only up to equivalence, so this is a relation with a functor `𝔽` to `LFP_k` restricting to `E` on disks; `S` is any oriented surface; the Kan extension is asked at surfaces with a small set of points, as the sources' are; the image of `k` is the value of `∅ ⊂ S`. -/
def IsLFPDistinguishedObject
    (𝔽 : (Mfld2Op.{w+1} false).1 ⟶ (PrTensor.LFPOp.{w} k : SSet.{w+2}))
    (S : Surface.{w+1} false) (M : CategoryTheory.Pr.{w, w, w+1} k) (O : M.carrier) : Prop :=
  (IsDiskAlgebra false false ((PrTensor.LFPOp.{w} k).ι ≫ PrTensor.PrOp.proj k)
        ((Disk2Op.{w+1} false false).ι ≫ 𝔽) ∧
      InfinityCat.IsSymMonFunctor (Mfld2Op.{w+1} false).2
        ((PrTensor.LFPOp.{w} k).ι ≫ PrTensor.PrOp.proj k) 𝔽 ∧
      IsLeftKanExtendedFromDisk2.{w+1, w} false false
        ((PrTensor.LFPOp.{w} k).ι ≫ PrTensor.PrOp.proj k) 𝔽) ∧
    SendsEmptyTo (𝔽 ≫ (PrTensor.LFPOp.{w} k).ι) S M O

end FactorizationHomology
