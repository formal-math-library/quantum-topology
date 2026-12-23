/-
Excision for functors on the symmetric monoidal ∞-category of finitary manifolds.
-/
import Canon.FactorizationHomology.CollarGluing
import Canon.FactorizationHomology.MfldOperad
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.SymmetricMonoidal

/-!
# ⊗-excision

A functor `F` from finitary `n`-manifolds to a symmetric monoidal ∞-category `V` satisfies
⊗-excision when it turns every collar-gluing `M = M' ∪ M''` with collar `M₀ × ℝ` into a relative
tensor product: `F(M') ⊗_{F(M₀ × ℝ)} F(M'') ≃ F(M)`.

A collar-gluing is a map `f : M → [-1, 1]`, and the relative tensor product is formed over the
interval: the open subsets of `[-1, 1]` that are finite disjoint unions of intervals are pulled
back along `f` to open submanifolds of `M`, and the relative tensor product is the colimit of
the values of `F` on them.

## Main definitions

* `FactorizationHomology.IsExcisive n q F`: the map `F : MfldOp n ⟶ V` is a symmetric monoidal
  functor that satisfies ⊗-excision.

Its ingredients carry its name:

* `FactorizationHomology.IsExcisive.IsDiscLike U`: the set `U` of real numbers is a finite
  disjoint union of intervals `[-1, a)`, `(a, b)`, `(b, 1]` inside `[-1, 1]`.
* `FactorizationHomology.IsExcisive.DiscLikeIndex n f`: the disc-like sets whose preimage under
  `f` is a finitary `n`-manifold, ordered by inclusion.
* `FactorizationHomology.IsExcisive.preimageCocone n f`: the diagram `U ↦ f ⁻¹' U` of finitary
  manifolds indexed by them, with its cocone to `M`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

/-- A basic open subinterval of `[-1, 1]`: a half-open interval `[-1, a)` at the left end, an
open interval `(a, b)`, or a half-open interval `(b, 1]` at the right end; none of them is
empty, and the whole interval `[-1, 1]` is not one of them. -/
def IsExcisive.IsCollarInterval (J : Set ℝ) : Prop :=
  (∃ a, -1 < a ∧ a ≤ 1 ∧ J = Set.Ico (-1) a) ∨
    (∃ a b, -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧ J = Set.Ioo a b) ∨ ∃ b, -1 ≤ b ∧ b < 1 ∧ J = Set.Ioc b 1

/-- A disc-like open subset of `[-1, 1]`: the union of a finite family of pairwise disjoint
basic open subintervals.  The empty set is disc-like; the interval `[-1, 1]` itself is not.
These are the images of the embeddings in `[-1, 1]` of finite disjoint unions of copies of the
line and of the two half-lines. -/
def IsExcisive.IsDiscLike (U : Set ℝ) : Prop :=
  ∃ (k : ℕ) (I : Fin k → Set ℝ), (∀ i, IsExcisive.IsCollarInterval (I i)) ∧
    Pairwise (Function.onFun Disjoint I) ∧ U = ⋃ i, I i

variable (n : ℕ) {M : Mfld.{u} n} (f : C(M, ℝ))

/-- The disc-like open subsets of `[-1, 1]` whose preimage under the real function `f` on the
manifold `M` is a finitary manifold of dimension `n`; the type is lifted to the universe of the
type of all such manifolds. -/
def IsExcisive.DiscLikeIndex : Type (u+1) :=
  ULift.{u+1} {U : Set ℝ // IsExcisive.IsDiscLike U ∧ IsFinitaryManifold n (f ⁻¹' U)}

/-- The disc-like open sets with finitary preimage form a category: the partial order by
inclusion, with one morphism from `U` to `U'` when `U ⊆ U'` and none otherwise. -/
instance IsExcisive.DiscLikeIndex.instCategory :
    Category.{u} (IsExcisive.DiscLikeIndex n f) where
  Hom X Y := ULift.{u} (PLift (X.down.1 ⊆ Y.down.1))
  id _ := ⟨⟨subset_rfl⟩⟩
  comp a b := ⟨⟨a.down.down.trans b.down.down⟩⟩

/-- The diagram of finitary manifolds `U ↦ f ⁻¹' U`, indexed by the disc-like open subsets `U`
of `[-1, 1]` with finitary preimage: an inclusion `U ⊆ U'` is sent to the inclusion of
`f ⁻¹' U` in `f ⁻¹' U'`, which is an embedding. -/
def IsExcisive.preimageFunctor : IsExcisive.DiscLikeIndex n f ⥤ Mfld.{u} n where
  obj X := ⟨TopCat.of (f ⁻¹' X.down.1), X.down.2.2⟩
  map a := ⟨⟨Set.inclusion (Set.preimage_mono a.down.down), by fun_prop⟩,
    Topology.IsEmbedding.inclusion (Set.preimage_mono a.down.down)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone under the diagram `U ↦ f ⁻¹' U` with vertex `M`: its legs are the inclusions of
the open subsets `f ⁻¹' U` in `M`. -/
def IsExcisive.preimageCocone :
    CategoryTheory.Limits.Cocone (IsExcisive.preimageFunctor n f) where
  pt := M
  ι :=
    { app := fun _ => ⟨⟨Subtype.val, continuous_subtype_val⟩, Topology.IsEmbedding.subtypeVal⟩
      naturality := fun _ _ _ => rfl }

/-- The map `F` from the symmetric monoidal ∞-category of finitary `n`-manifolds to the
symmetric monoidal ∞-category `V`, presented by `q : V ⟶ N(Fin_*)`, is a symmetric monoidal
functor that *satisfies ⊗-excision*.

Let `f` be a collar-gluing of a finitary `n`-manifold `M` such that the two pieces
`f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]` and the product of the level set `f ⁻¹' {0}` with the real
line, which is homeomorphic to the collar `f ⁻¹' (-1, 1)`, are finitary.  The disc-like open
subsets `U` of `[-1, 1]` with finitary preimage (under these hypotheses that is all of them:
the preimage is a finite disjoint union of copies of the two pieces and of the collar) give
the diagram `U ↦ f ⁻¹' U` of open submanifolds of `M` and inclusions, with its cocone to `M`.
Excision asks that the image under `F` of this cocone factors through the underlying
∞-category of `V` as a colimit cocone there: `F(M)` is the colimit of the `F(f ⁻¹' U)`.
The source states ⊗-excision for symmetric monoidal functors; here being a symmetric monoidal
functor is part of the property, so that a map that is not one does not satisfy it.  No colimits
are asked of `V`: when it has the colimits of these diagrams, the condition is that the morphism
from the relative tensor product to `F(M)` is an equivalence.  The functors are those on
`Mfld_n`, all finitary `n`-manifolds with embeddings, the setting of Theorem 1.2 of the source:
a `B`-framing for `B = BTop(n)` is no datum.  For manifolds with other framings, such as
orientations, ⊗-excision is `FactorizationHomology.IsFramedExcisive`.

The disc-like open subsets of `[-1, 1]` and their inclusions are, up to equivalence, the
ordinary category of oriented `1`-disks with boundary over `[-1, 1]` (such a disk is determined
by its image), and `U ↦ f ⁻¹' U` is the functor `f⁻¹` that Construction 2.21 of the source
defines on it.  In the source the relative tensor product is the colimit of `F ∘ f⁻¹` over the
∞-category of such disks, a localisation of the ordinary category (Proposition 2.19 of the
source); here the colimit is taken over the ordinary category itself.

See more: ayala-francis-factorization-homology p.18 ; ayala-francis-factorization-homology p.3
Convention: B = BTop(n), so B-framed n-manifolds are all n-manifolds; the relative tensor product is the colimit of F(f⁻¹ U) over the ordinary category of 1-disks U in Icc (-1) 1 (finite disjoint unions of Ico (-1) a, Ioo a b, Ioc b 1), not its localisation; any V; F symmetric monoidal is part of the property. -/
def IsExcisive {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1}) [IsSymmetricMonoidal q]
    (F : MfldOp.{u} n ⟶ V) : Prop :=
  IsSymMonFunctor (MfldOp.proj.{u} n) q F ∧
    ∀ (M : Mfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
      IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) →
      IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
      IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
      ∃ (h : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u+1}))
        (x : (underlying q : SSet.{u+1}) _⦋0⦌),
        h ≫ (underlying q).ι =
          nerveCocone (IsExcisive.preimageCocone n f) ≫ MfldOp.ofNerve n ≫ F ∧
          IsColimitCocone h x

end FactorizationHomology
