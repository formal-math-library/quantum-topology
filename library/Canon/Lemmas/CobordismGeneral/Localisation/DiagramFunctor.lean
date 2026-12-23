import Canon.AlgebraicTopology.Quasicategory.Colimit
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Products.Basic

/-!
# Strict diagrams as objects of a complex of coherent diagrams

A map `L : N A ⟶ C` out of the nerve of a category sends a diagram `F : J ⥤ A` on a small
category to a vertex of the complex of maps `Fun(N J, C)`, and a natural transformation to an
edge.  Passing to the homotopy category gives a functor on diagrams.

## Main definitions

* `CobordismGeneral.Localisation.diagramFamily`: the map `N(J ⥤ A) ⟶ Fun(N J, N A)`.
* `CobordismGeneral.Localisation.diagramFunctor J L`: the functor
  `(J ⥤ A) ⥤ ho Fun(N J, C)`.

## Main results

* `CobordismGeneral.Localisation.diagramObj_eq`: the vertex of a diagram is the vertex named by
  its map of nerves followed by `L`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace CobordismGeneral.Localisation

variable {A : Type (u + 1)} [Category.{u} A] {J : Type} [SmallCategory J]

/-- The nerve of a small category in the universe of large simplicial sets; for Segal's category `Γ`
it is `HigherCat.SegalGamma.liftedNerve`. -/
abbrev bigNerve (J : Type) [SmallCategory J] : SSet.{u + 1} := nerve (AsSmall.{u + 1} J)

/-- The map of large nerves of a functor of small categories. -/
abbrev bigNerveMap {P' P : Type} [SmallCategory P'] [SmallCategory P] (p : P' ⥤ P) :
    bigNerve.{u} P' ⟶ bigNerve.{u} P :=
  nerveMap (AsSmall.down ⋙ p ⋙ AsSmall.up)

/-- The map of nerves given by a chain of diagrams: over a pair of a chain of `J` and a simplex
`t` of `Δ[q]`, the diagram number `t i` is evaluated at the object number `i`. -/
def chainFamily {q : SimplexCategory} (c : ComposableArrows (J ⥤ A) q.len) :
    bigNerve.{u} J ⊗ SSet.stdSimplex.obj q ⟶ nerve A where
  app _ := ↾fun x =>
    Functor.prod' (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone.functor
      (x.1 ⋙ AsSmall.down) ⋙ Functor.uncurry.obj c
  naturality _ _ _ := rfl

/-- The simplices of a chain of diagrams, as a simplex of the complex of maps. -/
noncomputable def diagramFamily (A : Type (u + 1)) [Category.{u} A] (J : Type) [SmallCategory J] :
    nerve (J ⥤ A) ⟶ (ihom (bigNerve.{u} J)).obj (nerve A) where
  app q := ↾fun c => SSet.yonedaEquiv (curry (chainFamily (q := q.unop) c))
  naturality q q' θ := ConcreteCategory.hom_ext _ _ fun c => by
    change SSet.yonedaEquiv (curry (chainFamily (q := q'.unop) _)) =
      ((ihom (bigNerve.{u} J)).obj (nerve A)).map θ
        (SSet.yonedaEquiv (curry (chainFamily (q := q.unop) c)))
    refine Eq.trans ?_
      (SSet.yonedaEquiv_naturality θ.unop (curry (chainFamily (q := q.unop) c))).symm
    rw [← curry_natural_left]
    rfl

variable {C : SSet.{u + 1}} (L : nerve A ⟶ C) (J)

/-- The map that sends chains of diagrams to simplices of `Fun(N J, C)`. -/
noncomputable def diagramMap : nerve (J ⥤ A) ⟶ (ihom (bigNerve.{u} J)).obj C :=
  diagramFamily A J ≫ (ihom (bigNerve.{u} J)).map L

/-- The vertex of `Fun(N J, C)` of a diagram. -/
noncomputable def diagramObj (F : J ⥤ A) : ((ihom (bigNerve.{u} J)).obj C) _⦋0⦌ :=
  (diagramMap J L).app _ (nerveEquiv.symm F)

/-- The map of nerves of a diagram. -/
def plainMap (F : J ⥤ A) : bigNerve.{u} J ⟶ nerve A where
  app _ := ↾fun s => s ⋙ AsSmall.down ⋙ F
  naturality _ _ _ := rfl

/-- The vertex of a diagram is named by its map of nerves followed by `L`. -/
theorem diagramObj_eq (F : J ⥤ A) :
    diagramObj J L F = SSet.diagramVertex (plainMap J F ≫ L) := by
  have h : chainFamily (J := J) (q := ⦋0⦌) (nerveEquiv.symm F) = fst _ _ ≫ plainMap J F := by
    ext d x
    refine CategoryTheory.Functor.ext (fun i => rfl) fun a b f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.id_comp _
  change ((ihom (bigNerve.{u} J)).map L).app _
    (SSet.yonedaEquiv (curry (chainFamily (q := ⦋0⦌) (nerveEquiv.symm F)))) = _
  rw [h, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
  rfl

/-- The functor from strict diagrams to the homotopy category of `Fun(N J, C)`. -/
noncomputable def diagramFunctor :
    (J ⥤ A) ⥤ ((SSet.truncation 2).obj ((ihom (bigNerve.{u} J)).obj C)).HomotopyCategory where
  obj F := SSet.Truncated.HomotopyCategory.mk (diagramObj J L F)
  map α := SSet.Truncated.HomotopyCategory.homMk ((nerve.edgeMk α).map (diagramMap J L)).toTruncated
  map_id F := by
    have h : ((nerve.edgeMk (𝟙 F)).map (diagramMap J L)).toTruncated =
        SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj ((ihom (bigNerve.{u} J)).obj C))
          (diagramObj J L F) := by
      rw [nerve.edgeMk_id]
      exact SSet.Truncated.Edge.map_id _ ((SSet.truncation 2).map (diagramMap J L))
    rw [h]
    exact SSet.Truncated.HomotopyCategory.homMk_id _
  map_comp {F G H} α β :=
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk
      (((nerve.nonempty_compStruct_iff _ _ _).2 (rfl : α ≫ β = α ≫ β)).some.map
        (diagramMap J L)).toTruncated).symm

end CobordismGeneral.Localisation
