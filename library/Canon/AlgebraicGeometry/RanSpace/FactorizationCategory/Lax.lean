import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.PointFamily
import Canon.InfinityCat.EdgeSubcomplex
import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.RegularAlgebra
import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# Lax unital factorization categories

Let `V` be a presentable infinity-category with a symmetric tensor product that preserves colimits
in each variable, for instance the infinity-category of complexes of vector spaces.  A lax unital
factorization category on a set `P` of points assigns to each finite subset `S` of `P` a presentable
infinity-category `C_S` over `V`, to an inclusion a functor, and to disjoint subsets a functor from
the tensor product over `V` of their infinity-categories to that of the union, with all coherence.
It is a map from the nerve of the finite families of finite subsets to the infinity-operad of
presentable infinity-categories over `V`.

## Main definitions

* `ComplementaryLemmas.LaxFactorizationCategory P V`: lax unital factorization categories.
* `ComplementaryLemmas.LaxFactorizationCategory.total` and `proj`: the objects of all the
  infinity-categories and of their products, as a coCartesian fibration over the families.
* `ComplementaryLemmas.LaxFactorizationCategory.obj`: the infinity-category `C_S`.
* `ComplementaryLemmas.LaxFactorizationCategory.vect`: the constant family at `V`.
-/

universe w u

open CategoryTheory MonoidalCategory SSet Simplicial InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- The presentable infinity-categories with a symmetric tensor product that preserves colimits in
each variable: the commutative algebras in the operad of presentable infinity-categories. -/
abbrev PresentableBase : Type (u + 1) :=
  (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌

/-- A *lax unital factorization category* over `V`, on the discrete Ran space of the set `P`: a map
`C` from the nerve of the finite families of finite subsets of `P` to the infinity-operad of
presentable infinity-categories over `V`.  It takes a family `S₁, …, Sₙ` to the family of the
infinity-categories `C_{S₁}, …, C_{Sₙ}`, an inclusion `S ⊆ T` to the functor `C_S → C_T` that
inserts the unit, and the union of disjoint sets to the product `C_S ⊗ C_T → C_{S ∪ T}`.  The value
at the empty set is `V`, with its products, as an equality of maps.

The source takes a crystal of categories on the Ran space of a curve, and for `V` the complexes of
vector spaces.  Here the points form a set, without geometry.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.12.
See more: GLC II (Kac–Moody localization and the FLE), §J.3.2.
Catalogue: rt-def-lax-unital-factorization-categories-equipped-t-structure. -/
structure LaxFactorizationCategory (P : Type u) (V : PresentableBase.{w, u}) where
  /-- The map of the families. -/
  toMap : SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P)) ⟶
    (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1})
  /-- A family goes to a family with the same indices. -/
  toMap_proj : toMap ≫ commutativeModulesOver.proj PrLTensor.proj V =
    SSet.uliftFunctor.{u + 1, u}.map (PointFamily.toNFin P) ≫ NFin.ofULift
  /-- The members of the value at a family are the values at its members. -/
  isCoCartesianEdge_of_isInert (e : (nerve (PointFamily P)) _⦋1⦌) : PointFamily.IsUnionEdge e →
    NFin.IsInertEdge ((PointFamily.toNFin P).app _ e) →
      IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj V) (toMap.app _ ⟨e⟩)
  /-- The value at the empty set is `V`, with its tensor product. -/
  toMap_empty : SSet.uliftFunctor.{u + 1, u}.map (PointFamily.ofNFin P) ≫ toMap =
    NFin.ofULift ≫ regularAlgebra PrLTensor.proj V

namespace LaxFactorizationCategory

/-- The *unit factorization category*, as a lax one: the constant family at `V`, in which the unit
insertions are the identity and the product is the tensor product of `V`.
See more: GLC II (Kac–Moody localization and the FLE), §B.11.2.
Catalogue: rt-def-unit-factorization-category-vect. -/
def vect (P : Type u) (V : PresentableBase.{w, u}) : LaxFactorizationCategory P V where
  toMap := SSet.uliftFunctor.{u + 1, u}.map (PointFamily.toNFin P) ≫ NFin.ofULift ≫
    regularAlgebra PrLTensor.proj V
  toMap_proj := by
    ext n σ
    exact Equiv.apply_symm_apply _ _
  isCoCartesianEdge_of_isInert e _ h := by
    have := PrLTensor.innerFibration_proj.{w, u}
    exact isCoCartesianEdge_regularAlgebra_of_isInertEdge V
      (e := NFin.ofULift.app _ ⟨(PointFamily.toNFin P).app _ e⟩) h
  toMap_empty := rfl

variable {P : Type u} {V : PresentableBase.{w, u}} (C : LaxFactorizationCategory P V)

/-- The underlying families of presentable infinity-categories. -/
def toPresentable : SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P)) ⟶ PrLTensor.{w, u} :=
  C.toMap ≫ (commutativeModulesOver PrLTensor.proj V).ι ≫ commutativeModules.forget PrLTensor.proj

/-- The diagram that takes a family `S₁, …, Sₙ` to the product of `C_{S₁}, …, C_{Sₙ}`. -/
def diagram : SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P)) ⟶ CatInfty.{u} :=
  C.toPresentable ≫ PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The total infinity-category of a lax factorization category: an object is a family
`S₁, …, Sₙ` with an object of each `C_{Sᵢ}`. -/
def total : SSet.{u} :=
  catElements C.diagram

/-- The projection of the total infinity-category to the families. -/
def proj : C.total ⟶ nerve (PointFamily P) :=
  catElements.proj C.diagram

theorem isCoCartesianFibration_proj : IsCoCartesianFibration C.proj :=
  isCoCartesianFibration_catElementsProj C.diagram

instance : InnerFibration C.proj :=
  C.isCoCartesianFibration_proj.1

instance : Quasicategory C.total :=
  quasicategory_of_innerFibration C.proj

/-- The infinity-category `C_S` of a finite set `S` of points. -/
def obj (S : Finset P) : SSet.QCat.{u} :=
  ⟨fibre C.proj (PointFamily.single S).pt, inferInstance⟩

/-- An object of `C_S` is a *unit object* if it comes from the family without members, by the
functor of the morphism to `S`: it is the image of the unit of `V`. -/
def IsUnitObject {S : Finset P} (x : (C.obj S).obj _⦋0⦌) : Prop :=
  ∃ F z, IsAssociatedFunctor C.proj (PointFamily.edge (PointFamily.create S)) F ∧ F.app _ z = x

variable [DecidableEq P] in
/-- A functor `M : C_S × C_T → C_{S ∪ T}` is an *external product* for disjoint `S` and `T` if, on
the pairs of objects over the family `S, T`, it is the functor of the morphism that joins `S` and
`T`, up to a natural equivalence. -/
def IsExternalProduct {S T : Finset P} (h : Disjoint S T)
    (M : (C.obj S).obj ⊗ (C.obj T).obj ⟶ (C.obj (S ∪ T)).obj) : Prop :=
  ∀ F G H,
    IsAssociatedFunctor C.proj (PointFamily.edge ((PointFamily.pair S T).member (0 : Fin 2))) F →
    IsAssociatedFunctor C.proj (PointFamily.edge ((PointFamily.pair S T).member (1 : Fin 2))) G →
    IsAssociatedFunctor C.proj (PointFamily.edge (PointFamily.union h)) H →
      AreNaturallyEquivalent (CartesianMonoidalCategory.lift F G ≫ M) H

/-- The part of the total infinity-category over the morphisms that join disjoint sets. -/
def unions : C.total.Subcomplex :=
  edgeSubcomplex C.total {e | PointFamily.IsUnionEdge (C.proj.app _ e)}

instance : Quasicategory (C.unions : SSet.{u}) :=
  quasicategory_edgeSubcomplex _ fun t h₂ h₀ => by
    have h (i) := δ_naturality_apply C.proj i t
    exact (congrArg PointFamily.IsUnionEdge (h 1)).mpr (PointFamily.IsUnionEdge.comp _
      ((congrArg PointFamily.IsUnionEdge (h 2)).mp h₂)
      ((congrArg PointFamily.IsUnionEdge (h 0)).mp h₀))

/-- The objects over a family, with their morphisms over its identity, lie in this part. -/
theorem fibre_le_unions (S : PointFamily P) : fibre C.proj S.pt ≤ C.unions := by
  intro Δ x hx e
  have h := congr_arg (fun φ => φ.app _ ((fibre C.proj S.pt : SSet.{u}).map e.op ⟨x, hx⟩))
    (fibre_ι_comp C.proj S.pt)
  exact (congrArg PointFamily.IsUnionEdge h).mpr fun j _ hp => ⟨j, rfl, hp⟩

theorem toPresentable_empty : SSet.uliftFunctor.{u + 1, u}.map (PointFamily.ofNFin P) ≫
    C.toPresentable = NFin.ofULift ≫ algebraSection PrLTensor.proj V := by
  rw [toPresentable, ← Category.assoc, C.toMap_empty]
  rfl

theorem diagram_empty : SSet.uliftFunctor.{u + 1, u}.map (PointFamily.ofNFin P) ≫ C.diagram =
    PrLTensor.algebraDiagram V := by
  rw [diagram, ← Category.assoc, C.toPresentable_empty]
  rfl

/-- The inclusion of `V` and its powers, as the part over the families of empty sets. -/
def base : catElements (PrLTensor.algebraDiagram V) ⟶ C.total :=
  eqToHom (congrArg catElements C.diagram_empty.symm) ≫
    elementsPull CatObj.forget (PointFamily.ofNFin P) C.diagram

theorem base_proj :
    C.base ≫ C.proj = catElements.proj (PrLTensor.algebraDiagram V) ≫ PointFamily.ofNFin P := by
  have h : ∀ {D : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ CatInfty.{u}}
      (h : SSet.uliftFunctor.{u + 1, u}.map (PointFamily.ofNFin P) ≫ C.diagram = D),
      (eqToHom (congrArg catElements h.symm) ≫
        elementsPull CatObj.forget (PointFamily.ofNFin P) C.diagram) ≫ C.proj =
          catElements.proj D ≫ PointFamily.ofNFin P := by
    rintro _ rfl
    exact congrArg (· ≫ C.proj)
      (Category.id_comp (elementsPull CatObj.forget (PointFamily.ofNFin P) C.diagram))
  exact h C.diagram_empty

/-- The families of empty sets have no points to add. -/
theorem range_base_le : Subcomplex.range C.base ≤ C.unions := by
  rintro Δ _ ⟨x, rfl⟩ e
  refine (congrArg PointFamily.IsUnionEdge ?_).mpr (PointFamily.isUnionEdge_ofNFin
    ((catElements.proj (PrLTensor.algebraDiagram V)).app _
      ((catElements (PrLTensor.algebraDiagram V)).map e.op x)))
  rw [← NatTrans.naturality_apply C.base e.op x]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app C.base_proj _) _

end LaxFactorizationCategory

end ComplementaryLemmas

end
