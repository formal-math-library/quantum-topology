import Canon.AlgebraicGeometry.RanSpace.Monoidal
import Canon.CategoryTheory.Presentable.DGCategory.BraidingLaws
import Canon.CategoryTheory.Presentable.DGCategory.Postnikov
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.ExternalProduct
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.SSet.CoconeSpaceMap
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Shift.Basic

universe w u

open CategoryTheory MonoidalCategory Limits Simplicial

namespace ComplementaryLemmas.LaxFactorizationCategory

open InfinityCat

variable {P : Type u} {V : PresentableBase.{w, u}} (C : LaxFactorizationCategory P V)

/-- The unit insertion `C_S → C_T`, `c ↦ c ⊠ 1_{T ∖ S}`, of an inclusion `S ⊆ T`: a functor
associated to the inclusion, unique up to a natural equivalence. -/
noncomputable def ins {S T : Finset P} (h : S ⊆ T) : C.obj S ⟶ C.obj T :=
  ObjectProperty.homMk (IsAssociatedFunctor.exists_of_isCoCartesianFibration
    C.isCoCartesianFibration_proj (PointFamily.edge (PointFamily.inclusion h))).choose

/-- The unit object `1 ∈ C_S`, unique up to an equivalence. -/
noncomputable def unit (S : Finset P) : (C.obj S).obj _⦋0⦌ :=
  (C.exists_isUnitObject S).choose

variable [DecidableEq P] in
/-- The factorization product `⊠ : C_S × C_T → C_{S ∪ T}` of disjoint sets, unique up to a natural
equivalence. -/
noncomputable def ext (S T : Finset P) (h : Disjoint S T) :
    (C.obj S).obj ⊗ (C.obj T).obj ⟶ (C.obj (S ∪ T)).obj :=
  (C.exists_isExternalProduct h).choose

end ComplementaryLemmas.LaxFactorizationCategory

namespace SSet

open ComplementaryLemmas InfinityCat

variable {P : Type u} {V : PresentableBase.{w, u}}

variable (P V) in
/-- A *unital factorization category* over `V`, on the discrete Ran space of the set `P`: a lax one
in which the product of disjoint sets `S` and `T` is an equivalence from `C_S ⊗ C_T`, the tensor
product over `V`, to `C_{S ∪ T}`.  The source takes the Ran space of a curve, and for `V` the
complexes of vector spaces.
See more: GLC II (Kac–Moody localization and the FLE), §B.11.12.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.1, (C.47)–(C.48).
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
structure UnitalFactorizationCategory extends LaxFactorizationCategory P V where
  /-- The infinity-category of a union of disjoint sets is the tensor product of theirs. -/
  isCoCartesianEdge_of_isUnionEdge (e : (nerve (PointFamily P)) _⦋1⦌) : PointFamily.IsUnionEdge e →
    IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj V) (toMap.app _ ⟨e⟩)

/-- The functor `C₁_S → C₂_S` of a map `F` between the parts of the total
infinity-categories over the morphisms that join disjoint sets.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
noncomputable def unionsApp {C₁ C₂ : LaxFactorizationCategory P V}
    (F : (C₁.unions : SSet.{u}) ⟶ C₂.unions) (h : F ≫ C₂.unions.ι ≫ C₂.proj = C₁.unions.ι ≫ C₁.proj)
    (S : Finset P) : C₁.obj S ⟶ C₂.obj S :=
  ObjectProperty.homMk (Subcomplex.lift
    (Subcomplex.homOfLE (C₁.fibre_le_unions (PointFamily.single S)) ≫ F ≫ C₂.unions.ι)
    (range_le_fibre C₂.proj _ _ (by
      rw [Category.assoc, Category.assoc, h, ← Category.assoc, Subcomplex.homOfLE_ι,
        fibre_ι_comp])))

/-- A *factorization functor* `Φ : C₁ → C₂`: functors `Φ_S : C₁_S → C₂_S` over `V` that preserve
small colimits, with equivalences `Φ(c ⊠ d) ≃ Φ(c) ⊠ Φ(d)` that are compatible with the
commutativity and associativity of the products in all degrees.  These are one functor, of the parts
of the total infinity-categories over the morphisms that join disjoint sets, which carries products
to products and is the identity at the empty set, where both have the value `V`.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
structure FactorizationFunctor (C₁ C₂ : LaxFactorizationCategory P V) where
  /-- The functor on families of objects. -/
  toMap : (C₁.unions : SSet.{u}) ⟶ C₂.unions
  toMap_proj : toMap ≫ C₂.unions.ι ≫ C₂.proj = C₁.unions.ι ≫ C₁.proj
  /-- `Φ(c ⊠ d) ≃ Φ(c) ⊠ Φ(d)`. -/
  isCoCartesianEdge (e : (C₁.unions : SSet.{u}) _⦋1⦌) : IsCoCartesianEdge C₁.proj e.1 →
    IsCoCartesianEdge C₂.proj (toMap.app _ e).1
  /-- The functor is the identity on `V`. -/
  toMap_base : Subcomplex.lift C₁.base C₁.range_base_le ≫ toMap =
    Subcomplex.lift C₂.base C₂.range_base_le
  preservesSmallColimits (S : Finset P) :
    PreservesSmallColimits.{w} (unionsApp toMap toMap_proj S).hom

namespace FactorizationFunctor

/-- The functor `Φ_S : C₁_S → C₂_S` of a factorization functor.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
noncomputable def app {C₁ C₂ : LaxFactorizationCategory P V} (Φ : FactorizationFunctor C₁ C₂)
    (S : Finset P) : C₁.obj S ⟶ C₂.obj S :=
  unionsApp Φ.toMap Φ.toMap_proj S

theorem unionsApp_id (C : LaxFactorizationCategory P V) (S : Finset P) :
    unionsApp (𝟙 (C.unions : SSet.{u})) (Category.id_comp _) S = 𝟙 (C.obj S) :=
  ObjectProperty.hom_ext _ ((cancel_mono (fibre C.proj (PointFamily.single S).pt).ι).1 rfl)

/-- The identity factorization functor `C → C`.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
noncomputable def id (C : LaxFactorizationCategory P V) : FactorizationFunctor C C where
  toMap := 𝟙 _
  toMap_proj := Category.id_comp _
  isCoCartesianEdge _ h := h
  toMap_base := Category.comp_id _
  preservesSmallColimits S := by
    rw [unionsApp_id]
    exact fun _ _ _ _ hc => mapsToColimit_of_isIso (𝟙 (C.obj S).obj) hc

theorem id_app (C : LaxFactorizationCategory P V) (S : Finset P) : (id C).app S = 𝟙 (C.obj S) :=
  unionsApp_id C S

end FactorizationFunctor

/-- A *lax unital functor* `Φ` of unital factorization categories (a 1-morphism of
`FactCat^{untl,lax}(X)`): a factorization functor with morphisms `Φ_S(c) ⊠ 1 → Φ_T(c ⊠ 1)` for
`S ⊆ T`, compatible with composition and with the products in all degrees.  These are one functor of
the total infinity-categories.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
structure LaxUnitalFunctor (C₁ C₂ : LaxFactorizationCategory P V) where
  /-- The functor on families of objects. -/
  toMap : C₁.total ⟶ C₂.total
  toMap_proj : toMap ≫ C₂.proj = C₁.proj
  /-- `Φ(c ⊠ d) ≃ Φ(c) ⊠ Φ(d)`. -/
  isCoCartesianEdge (e : C₁.total _⦋1⦌) : PointFamily.IsUnionEdge (C₁.proj.app _ e) →
    IsCoCartesianEdge C₁.proj e → IsCoCartesianEdge C₂.proj (toMap.app _ e)
  /-- The functor is the identity on `V`. -/
  toMap_base : C₁.base ≫ toMap = C₂.base
  preservesSmallColimits (S : Finset P) :
    PreservesSmallColimits.{w} (fibreMap toMap toMap_proj (PointFamily.single S).pt)

namespace LaxUnitalFunctor

/-- The identity lax unital functor of `C`.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
noncomputable def id (C : LaxFactorizationCategory P V) : LaxUnitalFunctor C C where
  toMap := 𝟙 _
  toMap_proj := Category.id_comp _
  isCoCartesianEdge _ _ h := h
  toMap_base := Category.comp_id _
  preservesSmallColimits S := by
    have h : fibreMap (𝟙 C.total) (Category.id_comp C.proj) (PointFamily.single S).pt = 𝟙 _ := by
      rw [← cancel_mono (Subcomplex.ι _)]
      rfl
    rw [h]
    exact fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc

variable {C₁ C₂ : LaxFactorizationCategory P V} (Φ : LaxUnitalFunctor C₁ C₂)

theorem range_unions_le : Subcomplex.range (C₁.unions.ι ≫ Φ.toMap) ≤ C₂.unions := by
  rintro Δ _ ⟨x, rfl⟩ e
  refine (congrArg PointFamily.IsUnionEdge ?_).mpr (x.2 e)
  rw [← Φ.toMap_proj]
  exact congrArg (C₂.proj.app _) (NatTrans.naturality_apply Φ.toMap e.op x.1).symm

/-- The factorization functor that a lax unital functor is.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
noncomputable def toFactorizationFunctor : FactorizationFunctor C₁ C₂ where
  toMap := Subcomplex.lift (C₁.unions.ι ≫ Φ.toMap) Φ.range_unions_le
  toMap_proj := by rw [Subcomplex.lift_ι_assoc, Category.assoc, Φ.toMap_proj]
  isCoCartesianEdge e := Φ.isCoCartesianEdge e.1
    (edge_mem_of_mem_edgeSubcomplex (X := C₁.total) e.2)
  toMap_base := by
    rw [← cancel_mono C₂.unions.ι]
    simp [Φ.toMap_base]
  preservesSmallColimits S := Φ.preservesSmallColimits S

/-- The functor `Φ_S : C₁_S → C₂_S` of a lax unital functor.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
noncomputable abbrev app (S : Finset P) : C₁.obj S ⟶ C₂.obj S :=
  Φ.toFactorizationFunctor.app S

/-- A lax unital functor is *strictly unital* (a 1-morphism of `FactCat^{untl,strict}(X)`) when
its morphisms `Φ_S(c) ⊠ 1 → Φ_T(c ⊠ 1)` are equivalences: it carries unit insertions to unit
insertions.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.3.
Catalogue: rt-def-lax-unital-strictly-unital-functors-unital-factorization-cat. -/
def IsStrictlyUnital : Prop :=
  ∀ e, IsCoCartesianEdge C₁.proj e → IsCoCartesianEdge C₂.proj (Φ.toMap.app _ e)

end LaxUnitalFunctor

variable (P V) in
/-- An object of `FactCat^{untl,lax}_lax(X)^{t-str}`: a lax unital factorization category with a
t-structure on each `C_S`, the factorization product `⊠` being t-exact.
See more: GLC II (Kac–Moody localization and the FLE), §J.3.2.
Catalogue: rt-def-lax-unital-factorization-categories-equipped-t-structure. -/
structure TStructuredFactorizationCategory [DecidableEq P] extends
    LaxFactorizationCategory P V where
  /-- The t-structure on `C_S`. -/
  tStructure (S : Finset P) : (toLaxFactorizationCategory.obj S).obj.TStructure
  ext_le (S T : Finset P) (h : Disjoint S T) (x : (toLaxFactorizationCategory.obj S).obj _⦋0⦌)
    (y : (toLaxFactorizationCategory.obj T).obj _⦋0⦌) : (tStructure S).le 0 x →
      (tStructure T).le 0 y →
        (tStructure _).le 0 ((toLaxFactorizationCategory.ext S T h).app _ (x, y))
  ext_ge (S T : Finset P) (h : Disjoint S T) (x : (toLaxFactorizationCategory.obj S).obj _⦋0⦌)
    (y : (toLaxFactorizationCategory.obj T).obj _⦋0⦌) : (tStructure S).ge 0 x →
      (tStructure T).ge 0 y →
        (tStructure _).ge 0 ((toLaxFactorizationCategory.ext S T h).app _ (x, y))

/-- `F : X → Y` is *left t-exact*: `F(X^{≥0}) ⊆ Y^{≥0}` (cohomological indexing).
See more: GLC II (Kac–Moody localization and the FLE), §J.3.2.
Catalogue: rt-def-lax-unital-factorization-categories-equipped-t-structure. -/
def TStructure.IsLeftTExact {X Y : SSet.{u}} (t₁ : X.TStructure) (t₂ : Y.TStructure)
    (F : X ⟶ Y) : Prop :=
  ∀ x, t₁.ge 0 x → t₂.ge 0 (F.app _ x)

/-- A 1-morphism of the 1-full subcategory `FactCat^{untl,lax}_lax(X)^{t-str}`: a lax unital
functor each of whose components `Φ_S` is left t-exact.
See more: GLC II (Kac–Moody localization and the FLE), §J.3.2.
Catalogue: rt-def-lax-unital-factorization-categories-equipped-t-structure. -/
def LaxUnitalFunctor.IsLeftTExact [DecidableEq P] {C₁ C₂ : TStructuredFactorizationCategory P V}
    (Φ : LaxUnitalFunctor C₁.toLaxFactorizationCategory C₂.toLaxFactorizationCategory) : Prop :=
  ∀ S, (C₁.tStructure S).IsLeftTExact (C₂.tStructure S) (Φ.app S).hom

/-- `Φ` *admits a factorization right adjoint* (the 1-morphisms `(Φ, φ)` of
`((FactAlg ∈ FactCat^lax)^untl(X))^adj` are those with this property): a factorization functor
`Ψ : C₂ → C₁` that is right adjoint to `Φ`, with a unit over the identities.  So each `Ψ_S` is right
adjoint to `Φ_S`, and the equivalences `Ψ(c ⊠ d) ≃ Ψ(c) ⊠ Ψ(d)` are those that the adjunctions give.
See more: GLC II (Kac–Moody localization and the FLE), §J.4.9.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.21.
Catalogue: rt-def-adjointable-1-full-subcategory-untl-adj. -/
def LaxUnitalFunctor.HasFactorizationRightAdjoint {C₁ C₂ : LaxFactorizationCategory P V}
    (Φ : LaxUnitalFunctor C₁ C₂) : Prop :=
  ∃ Ψ : FactorizationFunctor C₂ C₁, IsRelativeLeftAdjoint
    (C := ⟨C₁.unions, inferInstance⟩) (D := ⟨C₂.unions, inferInstance⟩)
    (C₁.unions.ι ≫ C₁.proj) (C₂.unions.ι ≫ C₂.proj) (ObjectProperty.homMk Ψ.toMap)
    (ObjectProperty.homMk Φ.toFactorizationFunctor.toMap)

/-- A property `Pr` of functors holds for `Φ` *at the pointwise level*: `Φ_x : C₁_x → C₂_x` has
it for every `k`-point `x` of `Ran` (a nonempty finite `S ⊆ P`).
See more: GLC II (Kac–Moody localization and the FLE), §0.4.6.
Catalogue: rt-def-pointwise-versus-factorization-level-property-functor. -/
def FactorizationFunctor.IsPointwise {C₁ C₂ : LaxFactorizationCategory P V}
    (Pr : ∀ ⦃X Y : SSet.{u}⦄, (X ⟶ Y) → Prop) (Φ : FactorizationFunctor C₁ C₂) : Prop :=
  ∀ S : Finset P, S.Nonempty → Pr (Φ.app S).hom

/-- `Pr` holds for `Φ` *at the factorization level*: `Φ_Z : C₁_Z → C₂_Z` has it for every
`z : Z → Ran`, `C_Z = ∏_{ζ ∈ Z} C_{z(ζ)}` (discrete `Z`).
See more: GLC II (Kac–Moody localization and the FLE), §0.4.6.
Catalogue: rt-def-pointwise-versus-factorization-level-property-functor. -/
def FactorizationFunctor.IsFactorizationLevel {C₁ C₂ : LaxFactorizationCategory P V}
    (Pr : ∀ ⦃X Y : SSet.{u}⦄, (X ⟶ Y) → Prop) (Φ : FactorizationFunctor C₁ C₂) : Prop :=
  ∀ (Z : Type u) (z : Z → Finset P), (∀ ζ, (z ζ).Nonempty) →
    Pr (Limits.Pi.map fun ζ => (Φ.app (z ζ)).hom)

/-- `G : M → N` is *balanced along* `p : R → V` for actions of `R` on `M` and of `V` on
`N`: `G(r · m) ≃ p(r) · G(m)` naturally.
See more: gaitsgory-outline-gl2, §5.8.2.
Catalogue: rt-con-unitalization-rep-unital-ran. -/
def IsBalancedAlong {R M V N : SSet.{u}} {μ : MonoidalData V} (act : R ⊗ M ⟶ M) (p : R ⟶ V)
    (a : μ.LeftAction N) (G : M ⟶ N) : Prop :=
  ∃ H : Homotopy (act ≫ G) ((p ⊗ₘ G) ≫ a.act), H.ComponentwiseInvertible

/-- The *unitalization* `M ⊗_R V` (`M`, `R`, `V` for `Rep(Ǧ)_{Ran}`, `D-mod(Ran)`, `Vect`, with
their (non-unital) monoidal structures `ν`, `ρ`, `μ`; `σ` is the symmetry of `M`, `p = p_†` and the
unit map `ι : R → M` are monoidal; `R` acts on `M` by `r · m = ι(r) ⊗ m`): a (non-unital) symmetric
monoidal `M ⊗_R V` with a `V`-action, its product `V`-linear (`(v · x) ⊗ y ≃ v · (x ⊗ y)`), a
symmetric monoidal balanced base change `M → M ⊗_R V`, universal among `V`-linear maps into
quasi-categories up to unique equivalence, and the monoidal, `V`-linear functor `V → M ⊗_R V`
induced by `ι`.
See more: gaitsgory-outline-gl2, §5.8.2.
Catalogue: rt-con-unitalization-rep-unital-ran. -/
structure Unitalization {R M V : SSet.{u}} (ρ : NonUnitalMonoidalData R)
    (ν : NonUnitalMonoidalData M) (σ : Homotopy (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd M M) (CartesianMonoidalCategory.fst M M) ≫ ν.tensor) ν.tensor)
    (μ : MonoidalData V) (p : R ⟶ V) (ι : R ⟶ M) where
  /-- `p(r ⊗ r') ≃ p(r) ⊗ p(r')`. -/
  p_monoidal : ∃ H : Homotopy (ρ.tensor ≫ p) ((p ⊗ₘ p) ≫ μ.tensor), H.ComponentwiseInvertible
  /-- `ι(r ⊗ r') ≃ ι(r) ⊗ ι(r')`. -/
  ι_monoidal : ∃ H : Homotopy (ρ.tensor ≫ ι) ((ι ⊗ₘ ι) ≫ ν.tensor), H.ComponentwiseInvertible
  /-- The unit of `V` lies over `R`: `p(r) ≃ 1_V` for some `r`. The first-order form of the
  source's `Vect ≃ D-mod(Ran(X)) ⊗_{D-mod(Ran(X))} Vect`, which holds since `p_†(ω_{Ran X}) ≃ k`
  (`Ran X` is homologically contractible). -/
  p_unit : ∃ r : R _⦋0⦌, ∃ e : Edge (p.app _ r) μ.unit, Nonempty e.InvStruct
  /-- `M ⊗_R V`, with its `V`-action. -/
  obj : SSet.{u}
  /-- The `V`-action `v · (m ⊗ w) = m ⊗ (v ⊗ w)` on `M ⊗_R V`. -/
  action : μ.LeftAction obj
  /-- The (non-unital) monoidal structure on `M ⊗_R V`. -/
  monoidal : NonUnitalMonoidalData obj
  /-- `V`-linearity of the product: `(v · x) ⊗ y ≃ v · (x ⊗ y)`. -/
  monoidal_linear : ∃ H : Homotopy ((α_ V obj obj).inv ≫ action.act ▷ obj ≫ monoidal.tensor)
    (V ◁ monoidal.tensor ≫ action.act), H.ComponentwiseInvertible
  /-- The symmetry `y ⊗ x ≃ x ⊗ y`. -/
  braiding : Homotopy (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _)
    (CartesianMonoidalCategory.fst _ _) ≫ monoidal.tensor) monoidal.tensor
  /-- The symmetry obeys the hexagon and is its own inverse. -/
  braiding_laws : BraidingLaws monoidal.associator braiding
  /-- The base change `M → M ⊗_R V`. -/
  baseChange : M ⟶ obj
  isBalanced : IsBalancedAlong (ι ▷ M ≫ ν.tensor) p action baseChange
  /-- `F(a ⊗ b) ≃ F(a) ⊗ F(b)` for the base change `F`, in a way that respects the symmetries: the
  two ways from `F(b ⊗ a)` to `F(a) ⊗ F(b)` agree. -/
  baseChange_monoidal : ∃ H : Homotopy (ν.tensor ≫ baseChange)
      ((baseChange ⊗ₘ baseChange) ≫ monoidal.tensor), H.ComponentwiseInvertible ∧
    ∀ {K : SSet.{u}} (a b : K ⟶ M), ∃ r s : K ⊗ Δ[2] ⟶ obj,
      K ◁ stdSimplex.δ 2 ≫ r = CartesianMonoidalCategory.lift a b ▷ Δ[1] ≫ σ.h ≫ baseChange ∧
      K ◁ stdSimplex.δ 0 ≫ r = CartesianMonoidalCategory.lift a b ▷ Δ[1] ≫ H.h ∧
      K ◁ stdSimplex.δ 2 ≫ s = CartesianMonoidalCategory.lift b a ▷ Δ[1] ≫ H.h ∧
      K ◁ stdSimplex.δ 0 ≫ s = CartesianMonoidalCategory.lift (a ≫ baseChange) (b ≫ baseChange) ▷
        Δ[1] ≫ braiding.h ∧
      K ◁ stdSimplex.δ 1 ≫ s = K ◁ stdSimplex.δ 1 ≫ r
  universal (N : QCat.{u}) (a : μ.LeftAction N.obj) (G : M ⟶ N.obj) :
    IsBalancedAlong (ι ▷ M ≫ ν.tensor) p a G →
    ∃ G' : obj ⟶ N.obj, IsBalancedAlong action.act (𝟙 V) a G' ∧
      (∃ H : Homotopy G (baseChange ≫ G'), H.ComponentwiseInvertible) ∧
      ∀ G'' : obj ⟶ N.obj, IsBalancedAlong action.act (𝟙 V) a G'' →
        (∃ H : Homotopy G (baseChange ≫ G''), H.ComponentwiseInvertible) →
        ∃ H : Homotopy G' G'', H.ComponentwiseInvertible
  /-- `V ≃ R ⊗_R V → M ⊗_R V`, the base change of `ι`. -/
  unitFunctor : V ⟶ obj
  /-- The unit functor is `V`-linear (it is a base change): `1(v ⊗ w) ≃ v · 1(w)`. -/
  unitFunctor_linear : IsBalancedAlong μ.tensor (𝟙 V) action unitFunctor
  unitFunctor_comp : ∃ H : Homotopy (p ≫ unitFunctor) (ι ≫ baseChange), H.ComponentwiseInvertible
  unitFunctor_monoidal : ∃ H : Homotopy (μ.tensor ≫ unitFunctor)
    ((unitFunctor ⊗ₘ unitFunctor) ≫ monoidal.tensor), H.ComponentwiseInvertible

/-- The unit object `1_{Rep(Ǧ)^{unital}}`: the image of `k ∈ Vect` under `V → M ⊗_R V`.
See more: gaitsgory-outline-gl2, §5.8.2.
Catalogue: rt-con-unitalization-rep-unital-ran. -/
def Unitalization.unit {R M V : SSet.{u}} {ρ : NonUnitalMonoidalData R}
    {ν : NonUnitalMonoidalData M} {σ : Homotopy (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd M M) (CartesianMonoidalCategory.fst M M) ≫ ν.tensor) ν.tensor}
    {μ : MonoidalData V} {p : R ⟶ V} {ι : R ⟶ M} (U : Unitalization ρ ν σ μ p ι) : U.obj _⦋0⦌ :=
  U.unitFunctor.app _ μ.unit

end SSet

namespace AlgebraicGeometry

variable {A B : Type*} [Category A] [Category B] [MonoidalCategory B] [HasShift B ℤ]
  (G : Type*) [Monoid G] [HasLimitsOfShape (SingleObj G) B]

/-- `S_I : Rep(Ĝ^I, Ind Loc(X^I)) → Ind Sat_{X^I}`, `S_I(F) = ((e_I)_* F[|I|] ⋆ R_{X^I})^{Ĝ^I}`
(`G = Ĝ^I`, `e = (e_I)_*`, `⋆` the monoidal structure of `B`, diagonal action; invariants = limit).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§5.5, unnumbered (p. 82).
Catalogue: rt-con-explicit-inverse-functor-s-i-built-r-x-i. -/
noncomputable def satakeInverse (I : Type*) [Fintype I] (e : A ⥤ B) (R : Action B G) :
    Action A G ⥤ B :=
  (e ⋙ shiftFunctor B (Fintype.card I : ℤ)).mapAction G ⋙ tensorRight R ⋙
    (Action.functorCategoryEquivalence B G).functor ⋙ lim

end AlgebraicGeometry
