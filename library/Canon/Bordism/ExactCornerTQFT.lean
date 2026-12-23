/-
Exact topological quantum field theories with corners.
-/
import Canon.Bordism.CornerTQFT
import Canon.Bordism.Cylinder
import Canon.Surface.MappingClassGroup
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Exact topological quantum field theories with corners

A topological quantum field theory with corners whose functors are exact and which respects the
mapping class groups: the functor of the mapping cylinder of a diffeomorphism of a closed
manifold `K` depends, up to natural isomorphism, only on the class of the diffeomorphism in the
mapping class group of `K`.

## Main definitions

* `BordismB.ExactTQFTWithCorners.mappingCylinder φ`: the 1-cell of the mapping cylinder of an
  orientation-preserving diffeomorphism `φ` of the manifold of an object.
* `BordismB.ExactTQFTWithCorners m`: the exact topological quantum field theories with corners.
-/

open CategoryTheory Bicategory Limits

open scoped Manifold ContDiff

universe v u

noncomputable section

namespace BordismB

open Oriented (CobBicat)

variable {m : ℕ}

/-- The 1-cell of the *mapping cylinder* `C_φ` of an orientation-preserving diffeomorphism `φ`
of the closed oriented manifold `K` of an object `a` of the bicategory of manifolds with corners:
the 1-cell from `a` to `a` whose cobordism is the cylinder `[0, 1] × K` with its incoming end
`{0} × K` identified with `K` by the identity and its outgoing end `{1} × K` identified with `K`
by `φ`. -/
def ExactTQFTWithCorners.mappingCylinder {a : CobBicat m}
    (φ : Surface.diffeoGroup a.as.orientation ∅) : a ⟶ a :=
  ofDiffeo
    { toEquiv := (φ : a.as.carrier ≃ₜ a.as.carrier).toEquiv
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup φ.2
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup φ.2 }
    φ.2.1.1.2.2

/-- An *exact topological quantum field theory with corners* of dimension `m + 2`: a topological
quantum field theory with corners `F`, that is, a 2-functor from the bicategory of manifolds with
corners of dimensions `m`, `m + 1` and `m + 2`, built from gluings, to the 2-category of
additive categories which restricts to a topological quantum field theory on the closed
manifolds of dimension `m + 1`, a tensor functor carrying every twist of two closed manifolds to
the symmetry of the category of the empty manifold, such that

* the functor `F M` of every cobordism `M` of dimension `m + 1` is exact: it is additive and
  preserves finite limits and finite colimits;
* for every closed oriented manifold `K` of dimension `m`, the functor `F C_φ` of the mapping
  cylinder `C_φ` of an orientation-preserving diffeomorphism `φ` of `K` depends, up to natural
  isomorphism, only on the class of `φ` in the mapping class group of `K`, the group of the
  connected components of the group of orientation-preserving diffeomorphisms of `K`.

See more: khovanov-functor-valued-tangles p.5
See more: khovanov-functor-valued-tangles p.53
See more: khovanov-functor-valued-tangles p.66
Convention: exactness is asked of the functors of a `BordismB.TQFTWithCorners`, whose target has all additive functors as 1-cells; the mapping class group is `Surface.Mod` of `K` with no marked point, classes up to smooth isotopy; the source's `n` is `m + 2`. -/
structure ExactTQFTWithCorners (m : ℕ) extends TQFTWithCorners.{v, u} m where
  /-- The functors of the cobordisms preserve finite limits. -/
  preservesFiniteLimits : ∀ {a b : CobBicat m} (f : a ⟶ b),
    PreservesFiniteLimits (toPseudofunctor.map f).hom.toFunctor
  /-- The functors of the cobordisms preserve finite colimits. -/
  preservesFiniteColimits : ∀ {a b : CobBicat m} (f : a ⟶ b),
    PreservesFiniteColimits (toPseudofunctor.map f).hom.toFunctor
  /-- The functor of a mapping cylinder depends, up to natural isomorphism, only on the mapping
  class. -/
  nonempty_iso_map_mappingCylinder : ∀ {a : CobBicat m}
    (φ ψ : Surface.diffeoGroup a.as.orientation ∅),
    (QuotientGroup.mk φ : Surface.Mod a.as.orientation ∅) = QuotientGroup.mk ψ →
    Nonempty (toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder φ) ≅
      toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder ψ))

namespace ExactTQFTWithCorners

variable (Z : ExactTQFTWithCorners.{v, u} m)

instance instPreservesFiniteLimits {a b : CobBicat m} (f : a ⟶ b) :
    PreservesFiniteLimits (Z.toPseudofunctor.map f).hom.toFunctor :=
  Z.preservesFiniteLimits f

instance instPreservesFiniteColimits {a b : CobBicat m} (f : a ⟶ b) :
    PreservesFiniteColimits (Z.toPseudofunctor.map f).hom.toFunctor :=
  Z.preservesFiniteColimits f

end ExactTQFTWithCorners

end BordismB
