/-
⊗-excision, homology theories and the gluing morphism for manifolds with a tangential structure.
-/
import Canon.DerivedGeometry.Descent
import Canon.FactorizationHomology.Excision
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.InfinityCat.Cofinal
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# ⊗-excision for manifolds with a tangential structure

A tangential structure `B` of dimension `n` gives the symmetric monoidal ∞-category `Mfld^B_n` of
`B`-framed manifolds, with its forgetful functor to the symmetric monoidal ∞-category `MfldOp n`
of all finitary `n`-manifolds.  This functor is symmetric monoidal, and a framing can be pulled
back along every embedding in exactly one way up to homotopy: on underlying ∞-categories it is a
right fibration.  Framings are also local: a framing of a manifold is the same as a coherent
family of framings of its open balls.  So the framings of Euclidean space determine all framings,
and they form the space `B` over the classifying space `BTop(n)`.  The notions of this file take
a functor `π : D ⟶ MfldOp n` of symmetric monoidal ∞-categories with these properties as the
tangential structure.

## Main definitions

* `ComplementaryLemmas.HasLocalFramings n p π h`: a framing is a coherent family of framings of open balls.
* `FactorizationHomology.IsFramingFunctor n p π`: `π` forgets framings that restrict and are local.
* `FactorizationHomology.IsFramingTheory n p π`: `π : D ⟶ MfldOp n` presents manifolds with
  framings of some kind, `p : D ⟶ N(Fin_*)` being the symmetric monoidal structure.
* `FactorizationHomology.IsFramedExcisive n p π q hπ F`: the functor `F` on framed manifolds is
  symmetric monoidal and satisfies ⊗-excision.
* `FactorizationHomology.FramedHomologyTheory n p π q hπ`: the ∞-category of these functors.
* `FactorizationHomology.IsGluingMorphism n p π q hπ F Mf f g`: the edge `g` of `V` is the
  canonical gluing morphism of the collar-gluing `f` of the framed manifold `Mf`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable (n : ℕ) {D : SSet.{u+1}} (p : D ⟶ NFin.{u+1}) (π : D ⟶ MfldOp.{u} n)

/-- For a map `π` over the nerve of pointed finite sets, the map that it induces between the
parts over the pointed set `⟨1⟩`: a framed manifold goes to its manifold. -/
noncomputable def IsFramingTheory.forget (h : π ≫ MfldOp.proj n = p) :
    (underlying p : SSet.{u+1}) ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u+1}) :=
  Subcomplex.lift ((underlying p).ι ≫ π)
    (range_le_fibre _ _ _ (by rw [Category.assoc, h, fibre_ι_comp]))

/-- The open balls of the manifold `M`: the embeddings in `M` of manifolds that are homeomorphic to
Euclidean space, among all embeddings of finitary manifolds in `M`. -/
def _root_.ComplementaryLemmas.openBalls (M : Mfld.{u} n) : ObjectProperty (Over M) :=
  fun U => Nonempty (U.left ≃ₜ EuclideanSpace ℝ (Fin n))

/-- The diagram of all finitary manifolds embedded in `M`, with the embeddings over `M`.  It has a
last object, `M` itself. -/
noncomputable def _root_.ComplementaryLemmas.embeddedManifolds (M : Mfld.{u} n) :
    nerve (Over M) ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u+1}) :=
  Subcomplex.lift (nerveMap (Over.forget M) ≫ MfldOp.ofNerve n)
    (range_le_fibre _ _ _ (by rw [Category.assoc, MfldOp.ofNerve_comp_proj, comp_const]))

/-- Framings are *local*: for every manifold `M`, the space of framings of `M`, with their
restrictions to all manifolds embedded in `M`, is equivalent by restriction to the space of coherent
families of framings of the open balls of `M`.  So the empty manifold has one framing, and a framing
of a disjoint union is a pair of framings, each up to contractible choice. -/
def _root_.ComplementaryLemmas.HasLocalFramings (h : π ≫ MfldOp.proj n = p) : Prop :=
  ∀ M : Mfld.{u} n, SSet.IsLocalAlong
    (Over.homMk (nerveMap (ComplementaryLemmas.openBalls n M).ι) :
      Over.mk (nerveMap (ComplementaryLemmas.openBalls n M).ι ≫ ComplementaryLemmas.embeddedManifolds n M) ⟶
        Over.mk (ComplementaryLemmas.embeddedManifolds n M))
    (Over.mk (IsFramingTheory.forget n p π h))

/-- The map `π : D ⟶ MfldOp n` over the nerve of pointed finite sets forgets framings: it is a
symmetric monoidal functor, on the objects over `⟨1⟩` it is a right fibration, so that a framing of
a manifold restricts along each embedding into it, uniquely up to coherent homotopy, and framings
are local. -/
def IsFramingFunctor : Prop :=
  ∃ h : IsSymMonFunctor p (MfldOp.proj.{u} n) π,
    IsRightFibration (IsFramingTheory.forget n p π h.1) ∧
      ComplementaryLemmas.HasLocalFramings n p π h.1

/-- The map `π : D ⟶ MfldOp n` presents the finitary `n`-manifolds with framings of some kind,
with `p` the map to the nerve of pointed finite sets that records disjoint unions: `p` makes `D`
a symmetric monoidal ∞-category and `π` forgets framings.  For a space `B` over `BTop(n)` the
forgetful functor of `B`-framed manifolds is of this kind: it is a base change of the right
fibration from spaces over `B` to spaces over `BTop(n)`, and a manifold is the homotopy colimit of
its open balls, so that maps from it to `B` over `BTop(n)` are local. -/
def IsFramingTheory : Prop :=
  IsSymmetricMonoidal p ∧ IsFramingFunctor n p π

/-- A lift of the cocone of preimages: `L` gives, coherently in the disc-like subset `U` of
`[-1, 1]`, the manifold `f ⁻¹' U` with a framing and its inclusion in the framed manifold
`Mf`.  It lies over the cocone of inclusions of the preimages in `M`, and is constant at `Mf`
at the cocone point. -/
def IsFramingTheory.IsPreimageLift {M : Mfld.{u} n} (Mf : D _⦋0⦌) (f : C(M, ℝ))
    (L : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ D) : Prop :=
  L ≫ π = nerveCocone (IsExcisive.preimageCocone n f) ≫ MfldOp.ofNerve n ∧
    ι₁ ≫ L = SSet.const Mf

variable {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1})

/-- The map `F` from `n`-manifolds with framings, presented by `π : D ⟶ MfldOp n`, to the
symmetric monoidal ∞-category `V`, presented by `q`, is a symmetric monoidal functor that
*satisfies ⊗-excision*.

Let `Mf` be a framed manifold, `M` its manifold, and `f` a collar-gluing of `M` whose two pieces
and whose collar are finitary.  Each preimage `f ⁻¹' U` of a disc-like open subset `U` of
`[-1, 1]` gets the framing restricted from `Mf`; the relative tensor product
`F(M′) ⊗_{F(M₀ × ℝ)} F(M″)` is the colimit of the `F(f ⁻¹' U)`, and the condition is that the
gluing morphism from it to `F(Mf)` is an equivalence: the cocone of the `F(f ⁻¹' U)` with
vertex `F(Mf)` is a colimit cocone in the underlying ∞-category of `V`.

See more: standard textbooks
See more: ayala-francis-factorization-homology p.6
Convention: manifolds, pieces and collars are finitary, as Mfld_n; B-framed ones enter as a symmetric monoidal right fibration π : D → Mfld_n with local framings; the relative tensor product is colim F(f⁻¹ U) over 1-disks U in [-1, 1]; no colimits are asked of V; symmetric monoidality is included. -/
def IsFramedExcisive [IsSymmetricMonoidal q] (_hπ : IsFramingTheory n p π)
    (F : D ⟶ V) : Prop :=
  IsSymMonFunctor p q F ∧
    ∀ (M : Mfld.{u} n) (Mf : D _⦋0⦌), π.app _ Mf = MfldOp.pt M →
      ∀ f : C(M, ℝ), IsCollarGluing n f →
        IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) →
        IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
        IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
        ∀ L : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ D,
          IsFramingTheory.IsPreimageLift n π Mf f L →
            ∃ (h : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶
                (underlying q : SSet.{u+1}))
              (x : (underlying q : SSet.{u+1}) _⦋0⦌),
              h ≫ (underlying q).ι = L ≫ F ∧ IsColimitCocone h x

/-- The ∞-category of *homology theories on framed `n`-manifolds* with values in `V`: the full
simplicial subset of the ∞-category of symmetric monoidal functors from framed manifolds to `V`
spanned by those that satisfy ⊗-excision.

See more: ayala-francis-factorization-homology p.6
Convention: H(Mfld^B_n, V) on the finitary manifolds, the source's meaning of Mfld_n, with B-framed manifolds entering through their forgetful functor π : D → Mfld_n, a symmetric monoidal functor that is a right fibration on underlying ∞-categories and whose framings are local; no colimits are asked of V. -/
noncomputable def FramedHomologyTheory [IsSymmetricMonoidal q] (_hπ : IsFramingTheory n p π) :
    SSet.QCat.{u+1} :=
  ⟨(fullSubcomplex (FunTensor p q : SSet.{u+1})
      {F | IsFramedExcisive n p π q _hπ ((homVertexEquiv D V).symm F.1)} : SSet.{u+1}),
    inferInstance⟩

/-- The functor from framed manifolds to `V` underlying a homology theory. -/
noncomputable def FramedHomologyTheory.toHom [IsSymmetricMonoidal q] (_hπ : IsFramingTheory n p π)
    (F : (FramedHomologyTheory n p π q _hπ).obj _⦋0⦌) : D ⟶ V :=
  (homVertexEquiv D V).symm F.1.1

/-- The edge `g` of the underlying ∞-category of `V` *is the canonical gluing morphism*
`F(M′) ⊗_{F(M₀ × ℝ)} F(M″) ⟶ F(M)` of the collar-gluing `f` of the framed manifold `Mf`, for
the symmetric monoidal functor `F`.

Its source `a` is the relative tensor product, presented as the integral of `F ∘ f⁻¹` over
`[-1, 1]`: the vertex of a colimit cocone `h` of the values of `F` on the preimages of the
disc-like subsets of the interval.  Its target `b` is `F(Mf)`, the vertex of the cocone `c`
made by `F` of the inclusions of the preimages.  The gluing morphism is the map out of the
colimit that this cocone induces: `g` is the image of an edge from `h` to `c` in the
∞-category of cocones.  The two pieces are the preimages of `[-1, 1)` and `(-1, 1]`.

See more: standard textbooks
See more: ayala-francis-factorization-homology p.6
Convention: finitary manifolds, pieces and collar; a relation on edges, fixing the morphism up to equivalence of source and homotopy; the relative tensor product is colim F(f⁻¹ U) over 1-disks U in [-1, 1], so the composite's first map is the identity; B-framings enter through π; any symmetric monoidal V. -/
def IsGluingMorphism [IsSymmetricMonoidal q] (_hπ : IsFramingTheory n p π)
    (F : D ⟶ V) {M : Mfld.{u} n} (Mf : D _⦋0⦌) (f : C(M, ℝ))
    {a b : (underlying q : SSet.{u+1}) _⦋0⦌} (g : Edge a b) : Prop :=
  IsSymMonFunctor p q F ∧ π.app _ Mf = MfldOp.pt M ∧ IsCollarGluing n f ∧
    IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) ∧
    IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) ∧
    IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) ∧
    ∃ (L : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ D)
      (h c : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u+1}))
      (ha : ι₁ ≫ h = SSet.const a) (hc : ι₀ ≫ c = ι₀ ≫ h) (hb : ι₁ ≫ c = SSet.const b),
      IsFramingTheory.IsPreimageLift n π Mf f L ∧ c ≫ (underlying q).ι = L ≫ F ∧
        IsColimitCocone h a ∧
        ∃ e : Edge (altSlice.coconeVertex h a ha) (altSlice.coconeVertexOf c b hc hb),
          (altSlice.forget (ι₀ ≫ h)).app _ e.edge = g.edge

end FactorizationHomology
