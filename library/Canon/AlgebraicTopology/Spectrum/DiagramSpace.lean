import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadAlgebra
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

universe u

open CategoryTheory MonoidalCategory OnePoint

noncomputable section

/-- The category `I_c`: objects are real inner product spaces of countable dimension
(Hamel dimension `≤ ℵ₀`), morphisms are linear isometries.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
structure LinearIsometryCat : Type (u + 1) where
  /-- The underlying type of the inner product space. -/
  carrier : Type u
  /-- The norm of the inner product space. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- The real inner product. -/
  [innerProductSpace : InnerProductSpace ℝ carrier]
  /-- The Hamel dimension is at most `ℵ₀`. -/
  rank_le_aleph0 : Module.rank ℝ carrier ≤ Cardinal.aleph0

attribute [instance] LinearIsometryCat.normedAddCommGroup LinearIsometryCat.innerProductSpace

namespace LinearIsometryCat

/-- An object of `I_c` as a type.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
instance : CoeSort LinearIsometryCat.{u} (Type u) := ⟨carrier⟩

/-- A morphism of `I_c`: a linear isometry.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
@[ext] structure Hom (V W : LinearIsometryCat.{u}) where
  /-- The underlying linear isometry. -/
  hom : V →ₗᵢ[ℝ] W

/-- Composition of linear isometries.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
instance : Category LinearIsometryCat.{u} where
  Hom := Hom
  id _ := ⟨LinearIsometry.id⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- The inclusion of a subspace `V ⊆ W` as a morphism of `I_c`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
def ofSubmoduleIncl (W : LinearIsometryCat.{u}) (V : Submodule ℝ W) :
    (⟨V, (Submodule.rank_le V).trans W.rank_le_aleph0⟩ : LinearIsometryCat.{u}) ⟶ W :=
  ⟨V.subtypeₗᵢ⟩

/-- A linear isometric equivalence as an isomorphism of `I_c`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
def isoOfLinearIsometryEquiv {V W : LinearIsometryCat.{u}} (e : V ≃ₗᵢ[ℝ] W) : V ≅ W where
  hom := ⟨e.toLinearIsometry⟩
  inv := ⟨e.symm.toLinearIsometry⟩
  hom_inv_id := Hom.ext (LinearIsometry.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (LinearIsometry.ext e.apply_symm_apply)

/-- The orthogonal sum `V ⊕ W = WithLp 2 (V × W)`, unit `0`, with associator and unitors.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
instance : MonoidalCategoryStruct LinearIsometryCat.{u} where
  tensorObj V W := ⟨WithLp 2 (V × W), by
    rw [(WithLp.linearEquiv 2 ℝ (V × W)).rank_eq, rank_prod']
    exact Cardinal.add_le_aleph0.2 ⟨V.rank_le_aleph0, W.rank_le_aleph0⟩⟩
  whiskerLeft V _ _ f := ⟨LinearIsometry.withLpProdMap 2 (LinearIsometry.id (E := V)) f.hom⟩
  whiskerRight f W := ⟨LinearIsometry.withLpProdMap 2 f.hom (LinearIsometry.id (E := W))⟩
  tensorHom f g := ⟨LinearIsometry.withLpProdMap 2 f.hom g.hom⟩
  tensorUnit := ⟨PUnit, by simp only [rank_subsingleton', zero_le]⟩
  associator U V W := isoOfLinearIsometryEquiv (LinearIsometryEquiv.withLpProdAssoc 2 ℝ U V W)
  leftUnitor V := isoOfLinearIsometryEquiv (LinearIsometryEquiv.withLpUniqueProd 2 ℝ PUnit V)
  rightUnitor V := isoOfLinearIsometryEquiv (LinearIsometryEquiv.withLpProdUnique 2 ℝ V PUnit)

/-- The underlying-set functor `I_c ⥤ Type`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
def forgetToType : LinearIsometryCat.{u} ⥤ Type u where
  obj V := V
  map f := TypeCat.ofHom f.hom

/-- Linear isometries are determined by their values.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
instance : forgetToType.{u}.Faithful where
  map_injective h := Hom.ext (LinearIsometry.ext (types_congr_hom h))

/-- `forgetToType` carries `⊕` to `×` (`WithLp.equiv`) and `0` to the point.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
def inducingFunctorData : Monoidal.InducingFunctorData forgetToType.{u} where
  μIso V W := (WithLp.equiv 2 (V × W)).symm.toIso
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

/-- `I_c` is monoidal under `⊕`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
instance : MonoidalCategory LinearIsometryCat.{u} := Monoidal.induced _ inducingFunctorData

/-- `forgetToType` is monoidal.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
instance : forgetToType.{u}.Monoidal := Monoidal.fromInducedMonoidal _ inducingFunctorData

/-- The braiding `V ⊕ W ≅ W ⊕ V`, `(v, w) ↦ (w, v)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
instance : BraidedCategory LinearIsometryCat.{u} :=
  .ofFaithful forgetToType
    (fun V W => isoOfLinearIsometryEquiv (LinearIsometryEquiv.withLpProdComm 2 ℝ V W))
    fun _ _ => ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ => rfl

/-- `I_c` is symmetric monoidal (`forgetToType` is braided).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-category-of-real-inner-product-spaces-and-linear-isometries. -/
instance : SymmetricCategory LinearIsometryCat.{u} :=
  letI : forgetToType.{u}.Braided :=
    { braided _ _ := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ => rfl }
  .ofFaithful forgetToType

/-- A functor `X : I_c ⥤ Top` is *continuous*: `J(V, W) × X(V) → X(W)`, `(f, x) ↦ X(f) x`, is
continuous on the k-ified product, `J(V, W)` the space of linear isometries (compact-open,
colimit topologies).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-ic-space. -/
def IsContinuousFunctor : ObjectProperty (LinearIsometryCat.{u} ⥤ TopCat.{u}) := fun X =>
  ∀ V W : LinearIsometryCat.{u},
    @Continuous _ _ (TopologicalSpace.compactlyGenerated.{u}
        (CoordinateFree.LinearIsometrySpace V W × X.obj V)) _
      fun p : CoordinateFree.LinearIsometrySpace V W × X.obj V =>
        (X.map (Hom.mk p.1.toLinearIsometry)).hom p.2

end LinearIsometryCat

/-- The category of `I_c`-spaces: continuous functors `I_c ⥤ Top`, natural transformations.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-ic-space. -/
abbrev IcSpace : Type (u + 1) := LinearIsometryCat.IsContinuousFunctor.{u}.FullSubcategory

/-- An *`I_c`-FCP*: an `I_c`-space `T` with a commutative monoid structure (lax symmetric monoidal
on `T ⋙ forget`, `μ : T(U) × T(V) → T(U ⊕ V)` the Whitney sum, μ continuous on the k-ified
product), every `T(V) → T(W)` a closed embedding, and every `T(W)` the colimit (union, colimit
topology) of `T(V)`, `V ⊆ W` finite-dimensional.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-def-functor-with-cartesian-product-fcp. -/
structure IcFCP where
  /-- The underlying functor `T : I_c ⥤ Top`. -/
  toFunctor : LinearIsometryCat.{u} ⥤ TopCat.{u}
  /-- The commutative monoid structure on the underlying sets: unit `ε` and Whitney sum `μ`,
  lax braided. -/
  laxBraided : (toFunctor ⋙ forget TopCat.{u}).LaxBraided
  /-- The Whitney sum `μ` is continuous on the k-ified product (`ε` has the point as domain). -/
  continuous_μ : ∀ U V : LinearIsometryCat.{u}, letI := laxBraided
    @Continuous _ _ (TopologicalSpace.compactlyGenerated.{u}
      (toFunctor.obj U × toFunctor.obj V)) _
      fun p => (show toFunctor.obj (U ⊗ V) from
        Functor.LaxMonoidal.μ (toFunctor ⋙ forget TopCat.{u}) U V (p.1, p.2))
  /-- `T` is an `I_c`-space. -/
  isContinuousFunctor : LinearIsometryCat.IsContinuousFunctor toFunctor
  /-- Condition (1): every `T(f)` is a closed embedding. -/
  isClosedEmbedding_map : ∀ {V W : LinearIsometryCat.{u}} (f : V ⟶ W),
    Topology.IsClosedEmbedding (toFunctor.map f).hom
  /-- Condition (2), sets: `T(W)` is the union of the `T(V)`, `V ⊆ W` finite-dimensional. -/
  iUnion_range : ∀ W : LinearIsometryCat.{u},
    ⋃ (V : Submodule ℝ W) (_ : FiniteDimensional ℝ V),
      Set.range (toFunctor.map (LinearIsometryCat.ofSubmoduleIncl W V)).hom = Set.univ
  /-- Condition (2), topology: `T(W)` carries the colimit topology of the `T(V)`. -/
  str_eq_iSup : ∀ W : LinearIsometryCat.{u}, (toFunctor.obj W).str =
    ⨆ (V : Submodule ℝ W) (_ : FiniteDimensional ℝ V), TopologicalSpace.coinduced
      (toFunctor.map (LinearIsometryCat.ofSubmoduleIncl W V)).hom inferInstance

attribute [instance] IcFCP.laxBraided

/-- `F(V)`: based homotopy self-equivalences of `S^V = OnePoint V`, compact-open topology.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-con-f-v-and-the-ic-fcp-f-modeling-gl1-s. -/
abbrev SphereSelfEquiv (V : LinearIsometryCat.{u}) : Type u :=
  {f : C(OnePoint V, OnePoint V) // ∃ e : ContinuousMap.BasedHomotopyEquiv (∞ : OnePoint V) ∞,
    e.toFun.1 = f}

/-- The `I_c`-FCP `F` modelling `GL₁ S`: an `I_c`-FCP `T` with `T(V) ≅ F(V)`
(`V` finite-dimensional) under which `T(φ)` for `φ : V → W` is `f ↦ φfφ⁻¹ ∧ id_{S^{W - φV}}`
and the Whitney sum is `(f, g) ↦ f ∧ g` on `S^{U ⊕ V} = S^U ∧ S^V`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
§3.6 (p. 21).
Catalogue: ht-con-f-v-and-the-ic-fcp-f-modeling-gl1-s. -/
structure SphereUnitsFCP where
  /-- The underlying `I_c`-FCP `T`. -/
  fcp : IcFCP.{u}
  /-- The homeomorphisms `T(V) ≃ₜ F(V)` for finite-dimensional `V`. -/
  levelHomeomorph : ∀ V : LinearIsometryCat.{u}, FiniteDimensional ℝ V →
    (fcp.toFunctor.obj V ≃ₜ SphereSelfEquiv V)
  /-- `T(φ)` is `f ↦ φfφ⁻¹ ∧ id_{S^{W - φV}}`, stated on `φ(v) + w`, `w ⊥ im φ`. -/
  levelHomeomorph_map : ∀ {V W : LinearIsometryCat.{u}} (hV hW) (φ : V ⟶ W)
    (x : fcp.toFunctor.obj V) (v : V) (w : W), w ∈ (LinearMap.range φ.hom.toLinearMap)ᗮ →
    (levelHomeomorph W hW ((fcp.toFunctor.map φ).hom x)).1 (OnePoint.some (φ.hom v + w)) =
      ((levelHomeomorph V hV x).1 (OnePoint.some v)).elim ∞ fun v' =>
        OnePoint.some (φ.hom v' + w)
  /-- The Whitney sum is `(f, g) ↦ f ∧ g`, stated on pairs `(a, b)`. -/
  levelHomeomorph_μ : ∀ {U V : LinearIsometryCat.{u}} (hU hV hUV) (x : fcp.toFunctor.obj U)
    (y : fcp.toFunctor.obj V) (a : U) (b : V),
    (levelHomeomorph (U ⊗ V) hUV
        (Functor.LaxMonoidal.μ (fcp.toFunctor ⋙ forget TopCat) U V (x, y))).1
        (OnePoint.some (WithLp.toLp 2 (a, b))) =
      ((levelHomeomorph U hU x).1 (OnePoint.some a)).elim ∞ fun a' =>
        ((levelHomeomorph V hV y).1 (OnePoint.some b)).elim ∞ fun b' =>
          OnePoint.some (WithLp.toLp 2 (a', b'))

end
