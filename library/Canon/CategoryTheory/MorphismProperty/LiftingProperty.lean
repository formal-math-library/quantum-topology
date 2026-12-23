import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Canon.CategoryTheory.Basic

namespace CategoryTheory

universe v u v' u'

variable {C : Type u} [Category.{v} C]

namespace MorphismProperty

/-- Two classes of maps `L` and `R` satisfy `L ⧄ R` when every map of `L` has the left lifting
property against every map of `R`, i.e. `L ⊂ ⧄R` (`L ≤ R.llp`), equivalently `R ⊂ L⧄`.
Original citation: Riehl, Categorical Homotopy Theory, §11.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2.1, prose before Definition 2.3;
Riehl, Inductive presentations of generalized Reedy categories, Definition 3.1; Hovey, Shipley and
Smith, Symmetric spectra, arXiv:math/9801077.
Catalogue: ht-def-notation-l-r-for-two-classes-of-maps. -/
def LiftsAgainst (L R : MorphismProperty C) : Prop :=
  L ≤ R.llp

@[inherit_doc]
scoped infix:50 " ⧄ " => LiftsAgainst

end MorphismProperty

namespace Functor

variable {D : Type u'} [Category.{v'} D]

/-- For a category of arrows `J : D ⥤ Arrow C` and a map `f : X ⟶ Y`, a *coherent system of
lifts* of `f` against `J`: for every object `j` of `D` and every commutative square
`sq : J.obj j ⟶ Arrow.mk f`, a diagonal lift `lift j sq` making both triangles commute, such that
for every morphism `α : j ⟶ j'` of `D` the lift of the restricted square `J.map α ≫ sq` is the
lift of `sq` precomposed with the codomain component of `J.map α`.
Riehl states the coherence by reference to the right-hand side of (12.5.13); the field
`naturality` spells it out as the left-hand diagram of Definition 12.6.3.
Where Riehl speaks of a subcategory of arrows, this declaration takes an arbitrary functor
`J : D ⥤ Arrow C`, which is not required to be injective on objects or faithful.
Original citation: Riehl, Categorical Homotopy Theory, §12.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.25.
Catalogue: ht-not-right-lifting-class-j-l-when-j-is-a-small-category-of-arrows. -/
structure CoherentLifts (J : D ⥤ Arrow C) {X Y : C} (f : X ⟶ Y) where
  /-- The chosen lift against the square `sq` from the arrow `J.obj j`. -/
  lift : ∀ (j : D) (_ : J.obj j ⟶ Arrow.mk f), (J.obj j).right ⟶ X
  /-- The upper triangle commutes. -/
  fac_left : ∀ (j : D) (sq : J.obj j ⟶ Arrow.mk f), (J.obj j).hom ≫ lift j sq = sq.left
  /-- The lower triangle commutes. -/
  fac_right : ∀ (j : D) (sq : J.obj j ⟶ Arrow.mk f), lift j sq ≫ f = sq.right
  /-- The lifts are compatible with the morphisms of `D`. -/
  naturality : ∀ {j j' : D} (α : j ⟶ j') (sq : J.obj j' ⟶ Arrow.mk f),
    lift j (J.map α ≫ sq) = (J.map α).right ≫ lift j' sq

/-- The *coherent right lifting class* `J⧄` of a category of arrows `J : D ⥤ Arrow C`: the maps
`f` admitting a coherent system of lifts against `J` (`Functor.CoherentLifts J f`), i.e. lifts
against every object of `J` compatible with every morphism of `J`. Riehl requires `D` small;
nothing in the definition uses smallness, so `D` is an arbitrary category here.
Original citation: Riehl, Categorical Homotopy Theory, §12.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.25.
Catalogue: ht-not-right-lifting-class-j-l-when-j-is-a-small-category-of-arrows. -/
def coherentRlp (J : D ⥤ Arrow C) : MorphismProperty C :=
  fun _ _ f ↦ Nonempty (J.CoherentLifts f)

end Functor

end CategoryTheory
