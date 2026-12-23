import Canon.FactorizationHomology.CubeFamilies
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.OverSlice
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.OverSliceCocone

/-!
# Topological chiral homology

Let `V` be a symmetric monoidal ∞-category, presented by `q : V ⟶ N(Fin_*)`.  The disjoint
unions of cubes and rectilinear embeddings form, under disjoint union, a symmetric monoidal
∞-category, and an algebra over the little cubes in `V` is the same thing as a symmetric
monoidal functor from it to `V`: the functor sends `k` cubes to the tensor product of `k`
copies of the algebra.  The topological chiral homology of a framed manifold with coefficients
in the algebra is the colimit of this functor over the cubes in the manifold.

## Main definitions

* `FactorizationHomology.IsChiralHomology.cubesOver G`: the cubes over a framed manifold.
* `FactorizationHomology.IsChiralHomology q 𝔸 G x`: the object `x` is the topological chiral
  homology of the framed manifold `G` with coefficients in the algebra `𝔸`.
* `FactorizationHomology.IsChiralHomologyFunctor q 𝔸 F`: the functor `F` on framed manifolds and
  their open embeddings sends a manifold to its topological chiral homology with coefficients
  in `𝔸`, and an embedding to the map of colimits that it induces.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace IsChiralHomology

/-- The object of the underlying ∞-category of `FrOp n` given by a piece: the family with this
one member. -/
def pieceVertex (P : Piece n) : (underlying (FrOp.proj.{w} n) : SSet.{w}) _⦋0⦌ :=
  ⟨FrOp.vertex (FrFam.single P), (vertex_mem_fibre_iff _ _ _).2 (FrOp.proj_vertex _)⟩

/-- The ∞-category of cubes over the framed manifold `G`: inside the fat
slice over this manifold of the underlying ∞-category of `FrOp n`, the simplices that the
projection of the slice sends into `CubeUnions n`.  Its objects are the framed embeddings in
the manifold of disjoint unions of finitely many standard cubes, and its morphisms are given by
the rectilinear embeddings compatible with them. -/
def cubesOver (G : FramedManifold n) :
    (altSliceOver (SSet.yonedaEquiv.symm (pieceVertex.{w} (Sum.inr G)))).Subcomplex :=
  (CubeUnions n).preimage (altSliceOver.forget _ ≫ (underlying (FrOp.proj n)).ι)

/-- The tautological cocone on the cubes over a framed manifold: the map from the product of
the cubes over the manifold with the interval to the underlying ∞-category of `FrOp n` whose
edge at a framed embedding of a disjoint union of cubes is that embedding. -/
def cubesCocone (G : FramedManifold n) :
    (cubesOver.{w} G : SSet.{w}) ⊗ Δ[1] ⟶ (underlying (FrOp.proj.{w} n) : SSet.{w}) :=
  ((cubesOver G).ι ▷ Δ[1]) ≫ altSliceOver.cocone (pieceVertex (Sum.inr G))

/-- The forgetful functor from the cubes over a framed manifold to the unions of cubes: a
framed embedding of cubes in the manifold goes to the union of these cubes. -/
def forget (G : FramedManifold n) :
    (cubesOver.{w} G : SSet.{w}) ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
  (CubeUnions n).fromPreimage _ ≫ Subcomplex.homOfLE cubeUnions_le_cubeFamilies

end IsChiralHomology

/-- The object `x` of the underlying ∞-category of the symmetric monoidal ∞-category `V`,
presented by `q : V ⟶ N(Fin_*)`, *is the topological chiral homology* `∫_G 𝔸` of the framed
`n`-manifold `G` with coefficients in the `Eₙ`-algebra `𝔸`:

* `q` is a symmetric monoidal ∞-category and `𝔸` is an algebra over the little `n`-cubes in
  it, given as a symmetric monoidal functor on the disjoint unions of cubes and rectilinear
  embeddings.  The object of the algebra is the value at one cube, the value at `k` cubes is
  its `k`-th tensor power, and the rectilinear embeddings act by the operations of the
  algebra;
* `x` is the colimit, in the underlying ∞-category of `V`, of this functor composed with the
  forgetful functor from the cubes over `G`, the framed embeddings in `G` of finite disjoint
  unions of cubes.

See more: lurie-classification-tft-cobordism-hypothesis p.90
Convention: an Eₙ-algebra is given by the functor g it determines on disjoint unions of cubes, with its symmetric monoidal structure (Higher Algebra 2.2.4.9); cubes stand for disks; instead of asking q to be good, only this one colimit is asked to exist. -/
def IsChiralHomology {V : SSet.{w}} (q : V ⟶ NFin.{w})
    (𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V) (G : FramedManifold n)
    (x : (underlying q : SSet.{w}) _⦋0⦌) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧ IsSymMonFunctor (cubeFamilies.proj n) q 𝔸 ∧
    ∃ h : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) ⊗ Δ[1] ⟶ (underlying q : SSet.{w}),
      ι₀ ≫ h ≫ (underlying q).ι = IsChiralHomology.forget G ≫ 𝔸 ∧ IsColimitCocone h x

/-- The map `F` from the underlying ∞-category of `FrOp n`, the framed `n`-manifolds and
disjoint unions of cubes with their framed open embeddings, to the underlying ∞-category of the
symmetric monoidal ∞-category `V`, presented by `q : V ⟶ N(Fin_*)`, *is topological chiral
homology with coefficients in the `Eₙ`-algebra `𝔸` as a functor of the manifold*:

* `q` is a symmetric monoidal ∞-category and `𝔸` is an algebra over the little `n`-cubes in it;
* on the disjoint unions of cubes and their rectilinear embeddings `F` is `𝔸`;
* for every framed manifold `G` the cocone that `F` makes on the cubes over `G` is a colimit
  cocone with vertex `F(G)`.  So `F(G)` is the topological chiral homology `∫_G 𝔸`, and an open
  embedding of `G` in `G'` goes to the map of colimits that it induces, as it carries the cubes
  over `G` to cubes over `G'`.

The compatibility of the functor with disjoint unions is no part of the definition.

See more: lurie-classification-tft-cobordism-hypothesis p.91
Convention: open inclusions are taken as framed open embeddings, and unions of cubes are extra objects on which F equals 𝔸; instead of q being good, it is symmetric monoidal and these colimits exist. -/
def IsChiralHomologyFunctor {V : SSet.{w}} (q : V ⟶ NFin.{w})
    (𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V)
    (F : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶ (underlying q : SSet.{w})) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧ IsSymMonFunctor (cubeFamilies.proj n) q 𝔸 ∧
    Subcomplex.homOfLE (show CubeUnions.{w} n ≤ underlying (FrOp.proj n) from inf_le_left) ≫
        F ≫ (underlying q).ι =
      Subcomplex.homOfLE cubeUnions_le_cubeFamilies ≫ 𝔸 ∧
    ∀ G : FramedManifold n,
      IsColimitCocone (IsChiralHomology.cubesCocone G ≫ F)
        (F.app _ (IsChiralHomology.pieceVertex (Sum.inr G)))

end FactorizationHomology
