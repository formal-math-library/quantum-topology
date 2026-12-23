import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal


/-!
# Categorical notions for simplicial spaces

A complete Segal space `X` stands for an ∞-category: its objects are the points of `X₀`, and the
morphisms from `x` to `y` form the homotopy fibre of `(d₁, d₀) : X₁ → X₀ × X₀` over `(x, y)`.  This
file reads the elementary categorical notions through these mapping spaces.

## Main definitions

* `CategoryTheory.SimplicialObject.maps`: the mapping space, as a topological space.
* `CategoryTheory.SimplicialObject.IsOrdinary`: all mapping spaces are homotopy discrete.
* `CategoryTheory.SimplicialObject.IsIsoMap`: a morphism with an inverse up to homotopy.
* `CategoryTheory.SimplicialObject.fullSubcategory`: the full simplicial subspace on a set of
  components of objects.
* `CategoryTheory.SimplicialObject.IsEquivalence`: a levelwise weak homotopy equivalence.
* `CategoryTheory.SimplicialObject.IsFullyFaithful`: a weak homotopy equivalence on every mapping
  space.
-/

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u})

/-- The space of morphisms from `x` to `y`: the homotopy fibre of the two end maps over `(x, y)`. -/
abbrev maps (x y : X _⦋0⦌) : TopCat.{u} :=
  TopCat.of (X.MappingSpace x y)

/-- All mapping spaces are homotopy discrete: at every base point their homotopy groups of positive
degree are trivial. -/
def IsOrdinary : Prop :=
  ∀ (x y : X _⦋0⦌) (φ : X.maps x y) (n : ℕ),
    Subsingleton (HomotopyGroup.Pi (n + 1) (X.maps x y) φ)

/-- The morphism `φ : x → y` is an isomorphism: some class of morphisms `y → x` composes with the
class of `φ` to the classes of the degenerate edges at `x` and at `y`. -/
def IsIsoMap {x y : X _⦋0⦌} (φ : X.MappingSpace x y) : Prop :=
  ∃ (b : ZerothHomotopy (X.MappingSpace y x)) (ex : ZerothHomotopy (X.MappingSpace x x))
    (ey : ZerothHomotopy (X.MappingSpace y y)), X.IsClassOf (X.σ 0 x) ex ∧
      X.IsClassOf (X.σ 0 y) ey ∧ X.Composes (.mk φ) b ex ∧ X.Composes b (.mk φ) ey

/-- The simplicial subspace of the simplices whose vertices all lie in the components `S` of `X₀`,
each level with the subspace topology. -/
def fullSubcategory (S : Set (ZerothHomotopy (X _⦋0⦌))) : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (Subtype fun a : X.obj n => ∀ i : Fin (n.unop.len + 1),
    ZerothHomotopy.mk (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op a) ∈ S)
  map {n m} θ := TopCat.ofHom ⟨fun a => ⟨X.map θ a.1, fun i => by
      rw [← ConcreteCategory.comp_apply, ← X.map_comp]
      exact a.2 (θ.unop.toOrderHom i)⟩,
    ((X.map θ).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id n := by
    ext a
    exact ConcreteCategory.congr_hom (X.map_id n) a.1
  map_comp θ θ' := by
    ext a
    exact ConcreteCategory.congr_hom (X.map_comp θ θ') a.1

/-- The inclusion of the full simplicial subspace on `S`. -/
def fullSubcategoryι (S : Set (ZerothHomotopy (X _⦋0⦌))) : X.fullSubcategory S ⟶ X where
  app _ := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  naturality _ _ _ := rfl

variable {X} {Y : SimplicialObject TopCat.{u}}

/-- A map of simplicial spaces is a weak homotopy equivalence at every level; between complete
Segal spaces these are the equivalences of ∞-categories. -/
def IsEquivalence (F : X ⟶ Y) : Prop :=
  ∀ n : SimplexCategoryᵒᵖ,
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (F.app n))

/-- The map of mapping spaces induced by `F`, applying `F` to the edge and to the two paths. -/
def mapsMap (F : X ⟶ Y) (x y : X _⦋0⦌) : C(X.maps x y, Y.maps (F.app _ x) (F.app _ y)) where
  toFun φ := ⟨(((F.app _).hom.prodMap (F.app _).hom).comp φ.1.1, F.app _ φ.1.2.1, φ.1.2.2), by
    obtain ⟨⟨γ, f, u⟩, h0, h1⟩ := φ
    refine ⟨?_, ?_⟩
    · simp only [ContinuousMap.comp_apply, h0]
      exact Prod.ext (ConcreteCategory.congr_hom (δ_naturality F 1) f)
        (ConcreteCategory.congr_hom (δ_naturality F 0) f)
    · simp only [ContinuousMap.comp_apply, h1]
      rfl⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
    · exact (ContinuousMap.continuous_postcomp _).comp (continuous_fst.comp continuous_subtype_val)
    · exact (F.app _).hom.continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    · exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

/-- A map of simplicial spaces induces a weak homotopy equivalence on every mapping space. -/
def IsFullyFaithful (F : X ⟶ Y) : Prop :=
  ∀ x y : X _⦋0⦌, DeltaGenerated.weakHomotopyEquivalences
    (TopCat.toDeltaGenerated.map (TopCat.ofHom (mapsMap F x y)))

end CategoryTheory.SimplicialObject
