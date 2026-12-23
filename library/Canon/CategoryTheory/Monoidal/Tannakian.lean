import Canon.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.RepresentationTheory.FDRep

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The *internal Hom* `Hom(X, Y) := X* ⊗ Y` of two objects of a rigid monoidal category, where
`X* = Xᘁ` is the dual of `X`, with evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C`. In a braided rigid category it
represents `T ↦ (T ⊗ X ⟶ Y)`.

See more: Fontaine, Représentations p-adiques semi-stables, 1.2.1, unnumbered (p. 119).
Catalogue: nt-def-internal-hom-in-a-tensor-category. -/
def internalHomOfDual (X Y : C) : C := Xᘁ ⊗ Y

end MonoidalCategory

end CategoryTheory

namespace FDRep

open CategoryTheory MonoidalCategory

/-- The *ambient category* `Rep(G)` of Fontaine §1: for an abstract group `G` and a field `E`, a
strictly full subcategory of the category `FDRep E G` of finite-dimensional `E`-linear
representations of `G`, given by the property `property` of objects, stable under subobjects,
quotients, direct sums (binary (bi)products), tensor products and duals, and non-trivial: it
contains a representation of non-zero dimension. Strict fullness (closure under isomorphisms) is
implied by closure under subobjects. The two guiding examples of the source are all of
`FDRep E G`, and (for topological `G`, `E`) the continuous representations.

See more: Fontaine, Représentations p-adiques semi-stables, §1.1, unnumbered (standing choice
preceding §1.2, p. 118).
Catalogue: nt-def-the-ambient-category-rep-g. -/
structure AmbientSubcategory (E : Type u) [Field E] (G : Type v) [Group G] where
  /-- The objects of `Rep(G)` among the finite-dimensional representations. -/
  property : ObjectProperty (FDRep E G)
  /-- Stability under subobjects (hence under isomorphisms). -/
  isClosedUnderSubobjects : property.IsClosedUnderSubobjects
  /-- Stability under quotients. -/
  isClosedUnderQuotients : property.IsClosedUnderQuotients
  /-- Stability under direct sums. -/
  isClosedUnderBinaryProducts : property.IsClosedUnderBinaryProducts
  /-- Stability under tensor products. -/
  tensor_mem (X Y : FDRep E G) : property X → property Y → property (X ⊗ Y)
  /-- Stability under duals. -/
  dual_mem (X : FDRep E G) : property X → property Xᘁ
  /-- Non-triviality: some representation in `Rep(G)` has non-zero dimension. -/
  exists_finrank_ne_zero : ∃ X : FDRep E G, property X ∧ Module.finrank E X ≠ 0

end FDRep

namespace CategoryTheory

open MonoidalCategory Limits

/-- A *fibre functor* of `C` over `k` with values in a field extension `k'` of `k`: a `k`-linear
exact `⊗`-functor from `C` to the category `FGModuleCat k'` of finite-dimensional `k'`-vector
spaces. The `⊗`-structure is symmetric (`Functor.Braided`); `k`-linearity is additivity and
`F (c • f) = algebraMap k k' c • F f`; exactness is preservation of finite limits and colimits.
Faithfulness, which the source notes is automatic on a Tannakian category, is part of the data
(as in Deligne–Milne), so that the notion stays correct on any `k`-linear braided category `C`.
At `k' = k` it agrees field for field with Ginzburg's `FiberFunctorWithValues k C (FGModuleCat k)`;
the mutually inverse conversions `FiberFunctorOver.toWithValues` and
`FiberFunctorWithValues.toOver` are in `Canon.CategoryTheory.Monoidal.Tannakian.FiberFunctorBridge`.

See more: Fontaine, Représentations p-adiques semi-stables, 1.2.1, unnumbered (p. 119).
Catalogue: nt-def-fiber-functor. -/
structure FiberFunctorOver (k : Type w) (k' : Type w) [Field k] [Field k'] [Algebra k k']
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] where
  /-- The underlying functor to finite-dimensional `k'`-vector spaces. -/
  toFunctor : C ⥤ FGModuleCat.{w} k'
  /-- The symmetric tensor-functor structure. -/
  [braided : toFunctor.Braided]
  /-- Additivity (part of `k`-linearity). -/
  [additive : toFunctor.Additive]
  /-- Compatibility with `k`-scalars, acting on `k'`-linear maps through `k → k'`. -/
  map_smul {X Y : C} (c : k) (f : X ⟶ Y) :
    toFunctor.map (c • f) = algebraMap k k' c • toFunctor.map f
  /-- Faithfulness. -/
  [faithful : toFunctor.Faithful]
  /-- Left exactness. -/
  [preservesFiniteLimits : PreservesFiniteLimits toFunctor]
  /-- Right exactness. -/
  [preservesFiniteColimits : PreservesFiniteColimits toFunctor]

/-- A *Tannakian category* over a field `k`: an abelian `k`-linear category `C` with a symmetric
monoidal structure whose tensor product is `k`-bilinear, which is rigid (every object has a
dual), whose unit has `End(𝟙) = k` (the map `c ↦ c • 𝟙` is bijective), and which has a fibre
functor over `k` with values in some field extension `k'` of `k`.

See more: Fontaine, Représentations p-adiques semi-stables, 1.2.1 (cf. [De90], §2) (p. 118).
Catalogue: nt-def-tannakian-category. -/
class TannakianCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RightRigidCategory C] : Prop where
  /-- `End(𝟙) = k`. -/
  bijective_smul_id_unit : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)
  /-- Existence of a fibre functor over some field extension of `k`. -/
  exists_fiberFunctorOver :
    ∃ (k' : Type w) (_ : Field k') (_ : Algebra k k'), Nonempty (FiberFunctorOver k k' C)

/-- A Tannakian category over `k` is *neutral* if it has a fibre functor over `k` itself, with
values in finite-dimensional `k`-vector spaces and not merely over an extension of `k`.

See more: Fontaine, Représentations p-adiques semi-stables, 1.2.1, unnumbered (p. 119).
See more: Simpson, Higgs bundles and local systems, §6, p. 67, prose.
Catalogue: nt-def-neutral-tannakian-category. -/
class NeutralTannakianCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RightRigidCategory C] : Prop extends TannakianCategory k C where
  /-- Existence of a fibre functor with values in `k`-vector spaces. -/
  nonempty_fiberFunctorOver_self : Nonempty (FiberFunctorOver k k C)

end CategoryTheory
