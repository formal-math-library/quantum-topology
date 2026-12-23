import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The functor of counits of a family of adjunctions

Let `L j ⊣ R j` be adjunctions with values in one category, indexed by the objects of a category
`J`, such that the counit of `j` becomes invertible under `R i` whenever there is an arrow from `i`
to `j`. Then the endofunctors `A ↦ L j (R j A)` form a functor on `J`.
-/

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable {J D : Type*} [Category* J] [Category* D] {E : J → Type*} [∀ j, Category* (E j)]
  {L : ∀ j, E j ⥤ D} {R : ∀ j, D ⥤ E j} (adj : ∀ j, L j ⊣ R j)

omit [Category J] in
/-- Maps from `L i B` to `L j (R j A)` are determined by their composites with the counit, if the
counit becomes invertible under `R i`. -/
lemma counits_hom_ext {i j : J} {A : D} (h : IsIso ((R i).map ((adj j).counit.app A))) {B : E i}
    {a b : (L i).obj B ⟶ (L j).obj ((R j).obj A)}
    (hab : a ≫ (adj j).counit.app A = b ≫ (adj j).counit.app A) : a = b := by
  refine ((adj i).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    ← cancel_mono ((R i).map ((adj j).counit.app A)), Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, hab]

variable (h : ∀ {i j : J} (_ : i ⟶ j) (A : D), IsIso ((R i).map ((adj j).counit.app A)))

/-- The map from `L i (R i A)` to `L j (R j A)` over `A`. -/
def counitsMap {i j : J} (f : i ⟶ j) (A : D) : (L i).obj ((R i).obj A) ⟶ (L j).obj ((R j).obj A) :=
  ((adj i).homEquiv _ _).symm (have := h f A; inv ((R i).map ((adj j).counit.app A)))

/-- The map from `L i (R i A)` to `L j (R j A)` lies over `A`. -/
@[reassoc]
lemma counitsMap_comp {i j : J} (f : i ⟶ j) (A : D) :
    counitsMap adj h f A ≫ (adj j).counit.app A = (adj i).counit.app A := by
  have := h f A
  rw [counitsMap, Adjunction.homEquiv_counit, Category.assoc, ← Adjunction.counit_naturality,
    ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The endofunctors `A ↦ L i (R i A)` of a family of adjunctions, functorial in `i`, if the counit
of `j` becomes invertible under `R i` whenever there is an arrow from `i` to `j`. -/
def counits : J ⥤ D ⥤ D where
  obj j := R j ⋙ L j
  map {i j} f :=
    { app := counitsMap adj h f
      naturality A B g := counits_hom_ext adj (h f B) <|
        calc ((L i).map ((R i).map g) ≫ counitsMap adj h f B) ≫ (adj j).counit.app B
            = (L i).map ((R i).map g) ≫ (adj i).counit.app B := by
              rw [Category.assoc, counitsMap_comp]
          _ = (adj i).counit.app A ≫ g := (adj i).counit.naturality g
          _ = counitsMap adj h f A ≫ (adj j).counit.app A ≫ g :=
              (counitsMap_comp_assoc adj h f A g).symm
          _ = counitsMap adj h f A ≫ (L j).map ((R j).map g) ≫ (adj j).counit.app B :=
              congrArg _ ((adj j).counit.naturality g).symm
          _ = _ := (Category.assoc _ _ _).symm }
  map_id j := NatTrans.ext (funext fun A => counits_hom_ext adj (h (𝟙 j) A)
    ((counitsMap_comp adj h (𝟙 j) A).trans (Category.id_comp _).symm))
  map_comp f g := NatTrans.ext (funext fun A => counits_hom_ext adj (h (f ≫ g) A) (by
    rw [counitsMap_comp, NatTrans.comp_app, Category.assoc, counitsMap_comp, counitsMap_comp]))

end ComplementaryLemmas.DerivedFunctors
