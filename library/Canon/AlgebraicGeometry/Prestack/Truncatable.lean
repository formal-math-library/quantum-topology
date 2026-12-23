import Canon.AlgebraicGeometry.Prestack.QuasiCoherent
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal.Duality
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Topology.Sets.Opens

universe w v u

open CategoryTheory MonoidalCategory Limits Simplicial TopologicalSpace Opposite

namespace AlgebraicGeometry

section MappingPrestack

variable {C : Type u} [Category.{v} C]

/-- The *mapping prestack* `Maps(X, Z)` of prestacks `X`, `Z` on the affine test schemes `C`:
`Maps(S, Maps(X, Z)) = Maps(S × X, Z)` for `S ∈ C`, the internal Hom of the category of
prestacks (Mathlib's `Functor.functorHom`, `ihom X` of `FunctorToTypes.monoidalClosed`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §B.1.1, unnumbered.
Catalogue: rt-def-mapping-stack-internal-hom-prestacks. -/
abbrev mappingPrestack (X Z : Cᵒᵖ ⥤ Type (max w v u)) : Cᵒᵖ ⥤ Type (max w v u) :=
  X.functorHom Z

end MappingPrestack

section Truncatable

variable {X : Type v} [TopologicalSpace X] (D : (Opens X)ᵒᵖ ⥤ SSet.{u})

/-- An open substack `U` of `X` (an open of the space of points `|X|`) is *co-truncative* for the
D-modules `D` on the opens of `X`: `U` is quasi-compact and `j_!`, the partially defined left
adjoint of the restriction `j^* : D(X) → D(U)`, is defined on all of `D(U)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, pp. 396–397, unnumbered.
Catalogue: rt-def-truncatable-stack. -/
def IsCotruncative (U : Opens X) : Prop :=
  IsCompact (U : Set X) ∧ ∀ F : SSet.hoFunctor.obj (D.obj (op U)),
    (SSet.hoFunctor.map (D.map (homOfLE (le_top : U ≤ ⊤)).op)).toFunctor.leftAdjointObjIsDefined F

/-- A (possibly non-quasi-compact) stack `X`, with D-modules `D` on its open substacks, is
*truncatable*: it is covered by quasi-compact open substacks `U` on all of whose `D(U)` the
extension `j_!` is defined (co-truncative opens).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, pp. 396–397, unnumbered.
Catalogue: rt-def-truncatable-stack. -/
def IsTruncatable : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ IsCotruncative D U

end Truncatable

section Miraculous

/-- The D-modules of a stack `X` entering miraculous duality, DG categories over `V`
(`Vect_k`): `D(X)`, `D(X × X)` with the Künneth functor `⊠`, exhibiting `D(X × X)` as
`D(X) ⊗ D(X)`, the continuous `Δ^! : D(X × X) → D(X)` and de Rham cohomology
`π_{dR,*} : D(X) → V`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, p. 398, unnumbered.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §8.7.1, unnumbered.
Catalogue: rt-def-miraculous-duality. -/
structure StackDModules (V : SSet.{u}) (μ : SSet.MonoidalData V) where
  /-- `D(X)`. -/
  dmod : SSet.DGCat.{w} V μ
  /-- `D(X × X)`. -/
  dmodSq : SSet.DGCat.{w} V μ
  /-- The exterior product `(F, G) ↦ F ⊠ G`. -/
  boxtimes : dmod.carrier ⊗ dmod.carrier ⟶ dmodSq.carrier
  /-- The symmetry of the tensor product of `V`. -/
  symmetric : μ.SymmetricData
  /-- Künneth: `⊠` exhibits `D(X × X)` as `D(X) ⊗ D(X)`. -/
  isTensorProduct_boxtimes : SSet.DGCat.IsTensorProduct symmetric dmod dmod boxtimes
  /-- `Δ^! : D(X × X) → D(X)`. -/
  diagShriek : dmodSq.carrier ⟶ dmod.carrier
  continuous_diagShriek : SSet.PreservesSmallColimits.{w} diagShriek
  /-- `π_{dR,*} : D(X) → V`. -/
  deRham : dmod.carrier ⟶ V

variable {V : SSet.{u}} {μ : SSet.MonoidalData V}

/-- The predicate that a stack `X` is *miraculous*, expressed through the self-duality of `D(X)`:
`π^* k` (left adjoint of `π_{dR,*}` at `k`) and `Δ_! π^* k` (left adjoint of `Δ^!`) are
defined, and some duality datum for `D(X)` with dual `D(X)` has unit carried to `Δ_! π^* k` by
the continuous comparison of its `D(X) ⊗ D(X)` with `D(X × X)` that matches the universal
pairing with `⊠`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, p. 398, unnumbered.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §8.7.1, unnumbered.
Catalogue: rt-def-miraculous-duality. -/
def StackDModules.IsMiraculous (X : StackDModules.{w} V μ) : Prop :=
  ∃ (hk : (SSet.hoFunctor.map X.deRham).toFunctor.leftAdjointObjIsDefined
      ((SSet.hoFunctor.obj.equiv V).symm μ.unit))
    (hΔ : (SSet.hoFunctor.map X.diagShriek).toFunctor.leftAdjointObjIsDefined
      ((SSet.hoFunctor.map X.deRham).toFunctor.partialLeftAdjointObj ⟨_, hk⟩))
    (D : X.dmod.DualityDatum) (h : D.dual = X.dmod) (G : D.tensor ⟶ X.dmodSq.carrier),
    D.symmetric = X.symmetric ∧ SSet.PreservesSmallColimits.{w} G ∧
    (∃ H : SSet.Homotopy (D.pair ≫ G)
        (X.dmod.carrier ◁ eqToHom (congrArg SSet.DGCat.carrier h) ≫ X.boxtimes),
      H.ComponentwiseInvertible) ∧
    Nonempty ((SSet.hoFunctor.obj.equiv _).symm (G.app _ D.unit) ≅
      (SSet.hoFunctor.map X.diagShriek).toFunctor.partialLeftAdjointObj ⟨_, hΔ⟩)

end Miraculous

end AlgebraicGeometry
