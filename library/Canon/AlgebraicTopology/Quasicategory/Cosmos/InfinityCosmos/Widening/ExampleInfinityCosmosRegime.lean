import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

universe u v

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
  HomotopicalAlgebra InfinityCosmos

namespace InfinityCosmosRegimeProbe

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The cotensor `A^U` carries, for every object `X`, an isomorphism of simplicial sets
`Fun(X, A^U) ≅ Fun(X, A)^U` whose forward map is the comparison map induced by the counit.
Catalogue: ht-def-cotensor-power-object-simplicially-enriched-limit. -/
theorem exists_iso_sHom_cotensor {U : SSet.{v}} {A : C} (P : SimplicialCategory.Cotensor U A)
    (X : C) :
    ∃ e : sHom X P.obj ≅ (ihom U).obj (sHom X A), e.hom = cotensorComparison SSet P.counit X :=
  ⟨P.homIso X, rfl⟩

/-- The isomorphisms `Fun(X, A^U) ≅ Fun(X, A)^U` of a cotensor are natural in `X`: for
`g : X' ⟶ X`, precomposition with `g` on both sides commutes with them.
Catalogue: ht-def-cotensor-power-object-simplicially-enriched-limit. -/
theorem cotensor_homIso_natural {U : SSet.{v}} {A : C} (P : SimplicialCategory.Cotensor U A)
    {X' X : C} (g : X' ⟶ X) :
    eHomWhiskerRight SSet g P.obj ≫ (P.homIso X').hom =
      (P.homIso X).hom ≫ (ihom U).map (eHomWhiskerRight SSet g A) := by
  change eHomWhiskerRight SSet g P.obj ≫ cotensorComparison SSet P.counit X' =
    cotensorComparison SSet P.counit X ≫ (ihom U).map (eHomWhiskerRight SSet g A)
  rw [cotensorComparison, cotensorComparison, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_right]
  congr 1
  simp only [Category.assoc]
  rw [eComp_eHomWhiskerRight, whisker_exchange_assoc,
    ← BraidedCategory.braiding_naturality_right_assoc]

end General

section SSet

open SSet.modelCategoryQuillen in
/-- Being a Kan complex is invariant under isomorphism. -/
theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [SSet.KanComplex X] :
    SSet.KanComplex Y :=
  have : Fibration e.inv := ⟨by rw [fibrations_eq]; exact MorphismProperty.rlp_of_isIso _ _⟩
  isFibrant_of_fibration e.inv

/-- In `sSet` an object is discrete (`IsDiscrete`) iff it is a Kan complex. The source defines
discrete objects inside an ∞-cosmos.
Catalogue: ht-def-discrete-category. -/
theorem isDiscrete_sSet_iff (E : SSet.{u}) : IsDiscrete E ↔ SSet.KanComplex E := by
  refine ⟨fun h ↦ ?_, fun h X ↦ inferInstanceAs (SSet.KanComplex ((ihom X).obj E))⟩
  have : SSet.KanComplex ((ihom (𝟙_ SSet.{u})).obj E) := h (𝟙_ SSet.{u})
  exact kanComplex_of_iso (MonoidalClosed.unitNatIso.app E).symm

/-- Every object of `DiscreteObject SSet` is a Kan complex. The source forms the discrete objects
inside an ∞-cosmos.
Catalogue: ht-con-cosmos-of-discrete-categories. -/
theorem kanComplex_of_discreteObject_sSet (A : DiscreteObject SSet.{u}) :
    SSet.KanComplex A.obj :=
  (isDiscrete_sSet_iff _).1 A.property

end SSet

end InfinityCosmosRegimeProbe
