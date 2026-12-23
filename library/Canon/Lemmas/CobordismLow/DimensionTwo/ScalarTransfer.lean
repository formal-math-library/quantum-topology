import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarForcing
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Scalars on bent equivalences

A pseudofunctor, such as tensoring with a dual, carries scalars to scalars and their actions to
their actions. Bending, a pseudofunctor followed by whiskering with a fixed 1-morphism such as a
coevaluation, thus carries the scalars of an object to the scalars acting on bent endomorphisms.
When bending is fully faithful and the endomorphism is an equivalence, this action is bijective.

## Main definitions

* `CategoryTheory.Pseudofunctor.mapScalar`: the image of a scalar.
* `CategoryTheory.Bicategory.bend`, `bendOut`: whiskering by a 1-morphism, on the left (as for a
  coevaluation) or on the right (as for an evaluation), after a pseudofunctor.

## Main results

* `CategoryTheory.Bicategory.idEndActRight_bijective`: on an equivalence scalars act bijectively.
* `CategoryTheory.Bicategory.exists_idEndActRight_eq_of_bend`,
  `mapScalar_eq_id_of_bendOut`: on a 1-morphism isomorphic to a bent equivalence they act
  surjectively and detect the identity.
* `CategoryTheory.Bicategory.exists_scalars_of_bend`: the two together.
-/

universe w v u w' v' u'

namespace CategoryTheory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

namespace Pseudofunctor

variable (T : Pseudofunctor B C) {x y : B}

/-- The image of a scalar under a pseudofunctor. -/
def mapScalar (m : 𝟙 x ⟶ 𝟙 x) : 𝟙 (T.obj x) ⟶ 𝟙 (T.obj x) :=
  (T.mapId x).inv ≫ T.map₂ m ≫ (T.mapId x).hom

/-- The image of the trivial scalar is trivial. -/
theorem mapScalar_id (x : B) : T.mapScalar (𝟙 (𝟙 x)) = 𝟙 _ := by
  simp [mapScalar]

/-- Pseudofunctors carry the action from the right to the action from the right. -/
theorem map₂_idEndActRight {f g : x ⟶ y} (m : 𝟙 y ⟶ 𝟙 y) (η : f ⟶ g) :
    T.map₂ (idEndActRight m η) = idEndActRight (T.mapScalar m) (T.map₂ η) := by
  simp only [idEndActRight, mapScalar, PrelaxFunctor.map₂_comp, T.map₂_whisker_left,
    T.map₂_right_unitor, T.map₂_iso_inv]
  simp

/-- Pseudofunctors carry the action from the left to the action from the left. -/
theorem map₂_idEndAct {f g : x ⟶ y} (m : 𝟙 x ⟶ 𝟙 x) (η : f ⟶ g) :
    T.map₂ (idEndAct m η) = idEndAct (T.mapScalar m) (T.map₂ η) := by
  simp only [idEndAct, mapScalar, PrelaxFunctor.map₂_comp, T.map₂_whisker_right,
    T.map₂_left_unitor, T.map₂_iso_inv]
  simp

end Pseudofunctor

namespace Bicategory

/-- On an equivalence the scalars of the target act bijectively. -/
theorem idEndActRight_bijective {a b : B} {u : a ⟶ b} {u' : b ⟶ a} (i : 𝟙 a ≅ u ≫ u')
    (j : u' ≫ u ≅ 𝟙 b) : Function.Bijective fun m : 𝟙 b ⟶ 𝟙 b => idEndActRight m (𝟙 u) := by
  have h := (((precompEquivalenceOfIso i j b).fullyFaithfulFunctor.homEquiv
    (X := 𝟙 b) (Y := 𝟙 b)).trans ((ρ_ u).homCongr (ρ_ u))).bijective
  convert h using 2 with m
  show _ = (ρ_ u).inv ≫ (u ◁ m) ≫ (ρ_ u).hom
  simp [idEndActRight]

variable (T : Pseudofunctor B C) {x : B} {a : C} (c : a ⟶ T.obj x)

/-- Bending: a pseudofunctor followed by whiskering with a fixed 1-morphism. -/
def bend : (x ⟶ x) ⥤ (a ⟶ T.obj x) :=
  T.mapFunctor x x ⋙ (precomposing a (T.obj x) (T.obj x)).obj c

variable {u u' : x ⟶ x} {f : a ⟶ T.obj x}

/-- Bending carries the action of a scalar to the action of its image. -/
theorem bend_map_idEndActRight (m : 𝟙 x ⟶ 𝟙 x) :
    (bend T c).map (idEndActRight m (𝟙 u)) =
      idEndActRight (T.mapScalar m) (𝟙 ((bend T c).obj u)) := by
  show c ◁ T.map₂ (idEndActRight m (𝟙 u)) = _
  rw [T.map₂_idEndActRight, whiskerLeft_idEndActRight, T.map₂_id, whiskerLeft_id]
  rfl

/-- The action of an image scalar on a 1-morphism isomorphic to a bent one. -/
theorem idEndActRight_mapScalar (e : (bend T c).obj u ≅ f) (m : 𝟙 x ⟶ 𝟙 x) :
    idEndActRight (T.mapScalar m) (𝟙 f) =
      e.inv ≫ (bend T c).map (idEndActRight m (𝟙 u)) ≫ e.hom := by
  rw [bend_map_idEndActRight, idEndActRight_comp, Category.id_comp, comp_idEndActRight,
    Iso.inv_hom_id]

/-- If bending is full, the image scalars act surjectively on a bent equivalence. -/
theorem exists_idEndActRight_eq_of_bend [(bend T c).Full] (i : 𝟙 x ≅ u ≫ u') (j : u' ≫ u ≅ 𝟙 x)
    (e : (bend T c).obj u ≅ f) (χ : f ⟶ f) :
    ∃ m : 𝟙 x ⟶ 𝟙 x, idEndActRight (T.mapScalar m) (𝟙 f) = χ := by
  obtain ⟨φ, hφ⟩ := (bend T c).map_surjective (e.hom ≫ χ ≫ e.inv)
  obtain ⟨m, rfl⟩ := (idEndActRight_bijective i j).2 φ
  refine ⟨m, ?_⟩
  rw [idEndActRight_mapScalar T c e, hφ]
  simp

/-- On an equivalence the scalars of the source act bijectively. -/
theorem idEndAct_bijective {a b : B} {u : a ⟶ b} {u' : b ⟶ a} (i : 𝟙 a ≅ u ≫ u')
    (j : u' ≫ u ≅ 𝟙 b) : Function.Bijective fun m : 𝟙 a ⟶ 𝟙 a => idEndAct m (𝟙 u) := by
  have h := (((postcompEquivalenceOfIso i j a).fullyFaithfulFunctor.homEquiv
    (X := 𝟙 a) (Y := 𝟙 a)).trans ((λ_ u).homCongr (λ_ u))).bijective
  convert h using 2 with m
  show _ = (λ_ u).inv ≫ (m ▷ u) ≫ (λ_ u).hom
  simp [idEndAct]

section Out

variable {d : C} (k : T.obj x ⟶ d) {g : T.obj x ⟶ d}

/-- Bending out: a pseudofunctor followed by whiskering on the right with a fixed 1-morphism. -/
def bendOut : (x ⟶ x) ⥤ (T.obj x ⟶ d) :=
  T.mapFunctor x x ⋙ (postcomposing (T.obj x) (T.obj x) d).obj k

/-- Bending out carries the action of a scalar to the action of its image. -/
theorem bendOut_map_idEndAct (m : 𝟙 x ⟶ 𝟙 x) :
    (bendOut T k).map (idEndAct m (𝟙 u)) = idEndAct (T.mapScalar m) (𝟙 ((bendOut T k).obj u)) := by
  show T.map₂ (idEndAct m (𝟙 u)) ▷ k = _
  rw [T.map₂_idEndAct, idEndAct_whiskerRight, T.map₂_id, id_whiskerRight]
  rfl

/-- If bending out is faithful, an image scalar that fixes a bent equivalence is trivial. -/
theorem mapScalar_eq_id_of_bendOut [(bendOut T k).Faithful] (i : 𝟙 x ≅ u ≫ u')
    (j : u' ≫ u ≅ 𝟙 x) (e : (bendOut T k).obj u ≅ g) (m : 𝟙 x ⟶ 𝟙 x)
    (h : idEndAct (T.mapScalar m) (𝟙 g) = 𝟙 g) : T.mapScalar m = 𝟙 _ := by
  have h' : (bendOut T k).map (idEndAct m (𝟙 u)) = (bendOut T k).map (𝟙 u) := by
    have hm := congrArg (fun z => e.hom ≫ z ≫ e.inv) h
    simp only [idEndAct_comp, comp_idEndAct, Category.id_comp, Iso.hom_inv_id] at hm
    rw [bendOut_map_idEndAct, hm, CategoryTheory.Functor.map_id]
  have hm : m = 𝟙 _ := (idEndAct_bijective i j).1
    (((bendOut T k).map_injective h').trans (idEndAct_id _).symm)
  rw [hm, T.mapScalar_id]

end Out

section Scalars

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u'} [Bicategory.{w', v'} D]

/-- Bendings by `f` and by `g` which are full and faithful respectively make the image scalars
act surjectively on `f` and detect the identity on `g`. -/
theorem exists_scalars_of_bend (T : Pseudofunctor B D) {x : B} {a c : D} (f : a ⟶ T.obj x)
    (g : T.obj x ⟶ c) [(bend T f).Full] [(bendOut T g).Faithful] :
    ∃ (M : Type w) (r : M → (𝟙 (T.obj x) ⟶ 𝟙 (T.obj x))),
      (Function.Surjective fun m => idEndActRight (r m) (𝟙 f)) ∧
        ∀ m, idEndAct (r m) (𝟙 g) = 𝟙 g → r m = 𝟙 _ :=
  ⟨_, T.mapScalar,
    exists_idEndActRight_eq_of_bend T f (u := 𝟙 x) (u' := 𝟙 x) (λ_ (𝟙 x)).symm (λ_ (𝟙 x))
      (whiskerLeftIso f (T.mapId x) ≪≫ ρ_ f),
    mapScalar_eq_id_of_bendOut T g (u := 𝟙 x) (u' := 𝟙 x) (λ_ (𝟙 x)).symm (λ_ (𝟙 x))
      (whiskerRightIso (T.mapId x) g ≪≫ λ_ g)⟩

end Scalars

end Bicategory

end CategoryTheory
