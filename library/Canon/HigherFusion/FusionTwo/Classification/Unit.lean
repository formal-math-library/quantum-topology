import Canon.HigherFusion.FusionTwo.Classification.UnitMap
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The functor on endomorphisms of units is braided linear

The functor that a strict functor induces on the endomorphisms of a unit is linear and braided
monoidal, its coherence cells being identities.

## Main definitions

* `HigherFusion.LinearGrayCat.Functor.endMapBraided`: the braiding is preserved.
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion

variable {k : Type w} [Field k]

open LinearTwoCat

namespace LinearGrayCat.Functor

variable {ι ι' : Type} {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'} {f : ι → ι'}

instance endMap_additive (Φ : Functor D E f) (i : ι) : (Φ.endMap i).Additive := by
  have := ((Φ.fn i i).linear (D.unit i) (D.unit i)).1
  exact inferInstanceAs (_ ⋙ castEnd _).Additive

instance endMap_linear (Φ : Functor D E f) (i : ι) : (Φ.endMap i).Linear k := by
  have := ((Φ.fn i i).linear (D.unit i) (D.unit i)).1
  have := ((Φ.fn i i).linear (D.unit i) (D.unit i)).2
  exact inferInstanceAs ((_ ⋙ castEnd _).Linear k)

/-- The monoidal structure of the induced functor: its coherence cells are identities. -/
def endMapCore (Φ : Functor D E f) (i : ι) : (Φ.endMap i).CoreMonoidal where
  εIso := eqToIso (Φ.endMap_id i).symm
  μIso z z' := eqToIso (Φ.endMap_comp i z z').symm
  μIso_hom_natural_left {X Y} η z := by
    change ((Φ.endMap i).map η ▷ (Φ.endMap i).obj z) ≫ eqToHom (Φ.endMap_comp i Y z).symm =
      eqToHom (Φ.endMap_comp i X z).symm ≫ (Φ.endMap i).map (η ▷ z)
    simp [endMap_whiskerRight]
  μIso_hom_natural_right {X Y} z η := by
    change ((Φ.endMap i).obj z ◁ (Φ.endMap i).map η) ≫ eqToHom (Φ.endMap_comp i z Y).symm =
      eqToHom (Φ.endMap_comp i z X).symm ≫ (Φ.endMap i).map (z ◁ η)
    simp [endMap_whiskerLeft]
  associativity X Y Z := by
    change (eqToHom (Φ.endMap_comp i X Y).symm ▷ (Φ.endMap i).obj Z) ≫
        eqToHom (Φ.endMap_comp i (X ≫ Y) Z).symm ≫ (Φ.endMap i).map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ ((Φ.endMap i).obj X ◁ eqToHom (Φ.endMap_comp i Y Z).symm) ≫
        eqToHom (Φ.endMap_comp i X (Y ≫ Z)).symm
    simp [Bicategory.Strict.associator_eqToIso, eqToHom_map]
  left_unitality X := by
    change (λ_ _).hom = (eqToHom (Φ.endMap_id i).symm ▷ (Φ.endMap i).obj X) ≫
      eqToHom (Φ.endMap_comp i (𝟙 _) X).symm ≫
      (Φ.endMap i).map (Bicategory.leftUnitor X).hom
    simp [Bicategory.Strict.leftUnitor_eqToIso, eqToHom_map]
  right_unitality X := by
    change (ρ_ _).hom = ((Φ.endMap i).obj X ◁ eqToHom (Φ.endMap_id i).symm) ≫
      eqToHom (Φ.endMap_comp i X (𝟙 _)).symm ≫
      (Φ.endMap i).map (Bicategory.rightUnitor X).hom
    simp [Bicategory.Strict.rightUnitor_eqToIso, eqToHom_map]

instance endMapMonoidal (Φ : Functor D E f) (i : ι) : (Φ.endMap i).Monoidal :=
  (Φ.endMapCore i).toMonoidal

/-- The induced functor on endomorphisms of a unit is braided. -/
instance endMapBraided (Φ : Functor D E f) (i : ι) : (Φ.endMap i).Braided where
  braided X Y := by
    change eqToHom (Φ.endMap_comp i X Y).symm ≫
        (Φ.endMap i).map ((D.grayMonoid i).endUnitBraiding Y X).inv =
      ((E.grayMonoid (f i)).endUnitBraiding ((Φ.endMap i).obj Y) ((Φ.endMap i).obj X)).inv ≫
        eqToHom (Φ.endMap_comp i Y X).symm
    apply eq_of_heq
    refine (eqToHom_comp_heq _ _).trans (HEq.trans ?_ (comp_eqToHom_heq _ _).symm)
    refine ((castEnd_map_heq _ _).trans ?_).trans
      ((E.grayMonoid (f i)).endUnitBraiding_inv _ _).symm
    have hR : ∀ z : D.EndUnit i,
        HEq (((D.right (D.unit i)).map (D.unit i) (D.unit i)).obj z) z :=
      fun z => heq_obj (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) z
    have hL : ∀ z : D.EndUnit i,
        HEq (((D.left (D.unit i)).map (D.unit i) (D.unit i)).obj z) z :=
      fun z => heq_obj (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) z
    have hu := (D.tensor_unit (D.unit i)).symm
    have hu' : Φ.obj i i (D.tensor (D.unit i) (D.unit i)) = E.tensor (E.unit (f i)) (E.unit (f i)) :=
      (Φ.obj_tensor _ _).trans (congrArg₂ E.tensor (Φ.obj_unit i) (Φ.obj_unit i))
    have h1 : HEq (((Φ.fn i i).map _ _).map ((D.grayMonoid i).endUnitBraiding Y X).inv)
        (((Φ.fn i i).map _ _).map (D.interchange Y X).inv) :=
      (Φ.fn i i).heq_map hu hu
        (LinearTwoCat.heq_comp hu hu hu (hL X).symm (hR Y).symm)
        (LinearTwoCat.heq_comp hu hu hu (hR Y).symm (hL X).symm)
        ((D.grayMonoid i).endUnitBraiding_inv Y X)
    have hc : ∀ z : D.EndUnit i,
        HEq (((Φ.fn i i).map _ _).obj z) ((Φ.endMap i).obj z) :=
      fun z => (castEnd_obj_heq (Φ.obj_unit i) _).symm
    have hR' : ∀ z : E.EndUnit (f i),
        HEq (((E.right (E.unit (f i))).map (E.unit (f i)) (E.unit (f i))).obj z) z :=
      fun z => heq_obj (E.tensor_unit _) (E.tensor_unit _) (E.right_unit _ _) z
    have hL' : ∀ z : E.EndUnit (f i),
        HEq (((E.left (E.unit (f i))).map (E.unit (f i)) (E.unit (f i))).obj z) z :=
      fun z => heq_obj (E.unit_tensor _) (E.unit_tensor _) (E.left_unit _ _) z
    have hR'' : ∀ z : D.EndUnit i, HEq
        (((Φ.fn i i).map _ _).obj (((D.right (D.unit i)).map (D.unit i) (D.unit i)).obj z))
        (((E.right (E.unit (f i))).map (E.unit (f i)) (E.unit (f i))).obj ((Φ.endMap i).obj z)) :=
      fun z => ((map_obj_heq (Φ.fn i i) hu.symm hu.symm (hR z)).trans (hc z)).trans (hR' _).symm
    have hL'' : ∀ z : D.EndUnit i, HEq
        (((Φ.fn i i).map _ _).obj (((D.left (D.unit i)).map (D.unit i) (D.unit i)).obj z))
        (((E.left (E.unit (f i))).map (E.unit (f i)) (E.unit (f i))).obj ((Φ.endMap i).obj z)) :=
      fun z => ((map_obj_heq (Φ.fn i i) hu.symm hu.symm (hL z)).trans (hc z)).trans (hL' _).symm
    refine h1.trans ?_
    have key : HEq (((Φ.fn i i).map _ _).map (D.interchange Y X).hom)
        (E.interchange ((Φ.endMap i).obj Y) ((Φ.endMap i).obj X)).hom := by
      refine (Φ.fn_interchange Y X).trans ?_
      exact interchange_heq E (Φ.obj_unit i) (Φ.obj_unit i) (Φ.obj_unit i) (Φ.obj_unit i)
        (hc Y) (hc X)
    exact heq_iso_inv (((Φ.fn i i).map _ _).mapIso (D.interchange Y X)) _ hu' hu'
      ((heq_of_eq ((Φ.fn i i).map_comp _ _)).trans
        (LinearTwoCat.heq_comp hu' hu' hu' (hR'' Y) (hL'' X)))
      ((heq_of_eq ((Φ.fn i i).map_comp _ _)).trans
        (LinearTwoCat.heq_comp hu' hu' hu' (hL'' X) (hR'' Y))) key

end LinearGrayCat.Functor

end HigherFusion
