/-
The structure 2-morphisms of a lax 2-functor from a category to the Burnside category, and
little boxes.
-/
import Canon.Lemmas.Burnside.Boxes
import Canon.Lemmas.Burnside.CarrierFinite
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Structure 2-morphisms of a lax 2-functor and little boxes

Let `F` be a strictly unitary lax 2-functor from a category `C`, seen as a 2-category with
only identity 2-morphisms, to the Burnside category. For morphisms of `C` with `f ≫ g = fg`
this file names the structure 2-morphism `F f ≫ F g ⟶ F fg`, and the 2-morphism `F f ⟶ F f'`
of an equality `f = f'`, and it restates the associativity of `F` in terms of collections of
little boxes.

## Main definitions

* `Burnside.castHom F h`: the 2-morphism `F f ⟶ F f'` of an equality `h : f = f'`.
* `Burnside.compHom F f g fg h`: the structure 2-morphism `F f ≫ F g ⟶ F fg`, for
  `h : f ≫ g = fg`.

## Main results

* `Burnside.compHom_assoc`: the associativity of the structure 2-morphisms.
* `Burnside.relabel_compHom_assoc`: the two ways to compose three collections of little
  boxes and to relabel the composite along the structure 2-morphisms agree.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) {k : ℕ}

/-- The 2-morphism `F f ⟶ F f'` of an equality `f = f'` of morphisms of `C`. -/
def castHom {x y : C} {f f' : x ⟶ y} (h : f = f') : F.map f.toLoc ⟶ F.map f'.toLoc :=
  eqToHom (by rw [h])

/-- The structure 2-morphism `F f ≫ F g ⟶ F fg` of `F`, for morphisms of `C` with
`f ≫ g = fg`. -/
def compHom {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z) (h : f ≫ g = fg) :
    F.map f.toLoc ≫ F.map g.toLoc ⟶ F.map fg.toLoc :=
  F.mapComp f.toLoc g.toLoc ≫ castHom F h

variable {x y z w : C}

theorem relabel_castHom_castHom {f f' f'' : x ⟶ y} (h : f = f') (h' : f' = f'')
    (e : Config k (F.map f.toLoc).source) :
    relabel (castHom F h') (relabel (castHom F h) e) = relabel (castHom F (h.trans h')) e := by
  subst h
  subst h'
  rfl

theorem relabel_castHom_compHom (f : x ⟶ y) (g : y ⟶ z) {fg fg' : x ⟶ z} (h : f ≫ g = fg)
    (h' : fg = fg') (e : Config k (F.map f.toLoc ≫ F.map g.toLoc).source) :
    relabel (castHom F h') (relabel (compHom F f g fg h) e) =
      relabel (compHom F f g fg' (h.trans h')) e := by
  subst h'
  rfl

theorem relabel_compHom_castHom_right (f : x ⟶ y) {g g' : y ⟶ z} {fg : x ⟶ z} (hg : g = g')
    (h : f ≫ g' = fg) (e₂ : Config k (F.map g.toLoc).source)
    (e₁ : Config k (F.map f.toLoc).source) :
    relabel (compHom F f g' fg h) (boxComp (relabel (castHom F hg) e₂) e₁) =
      relabel (compHom F f g fg (by rw [hg]; exact h)) (boxComp e₂ e₁) := by
  subst hg
  rfl

theorem relabel_compHom_castHom_left {f f' : x ⟶ y} (g : y ⟶ z) {fg : x ⟶ z} (hf : f = f')
    (h : f' ≫ g = fg) (e₂ : Config k (F.map g.toLoc).source)
    (e₁ : Config k (F.map f.toLoc).source) :
    relabel (compHom F f' g fg h) (boxComp e₂ (relabel (castHom F hf) e₁)) =
      relabel (compHom F f g fg (by rw [hf]; exact h)) (boxComp e₂ e₁) := by
  subst hf
  rfl

/-- The associativity of the structure 2-morphisms of a lax 2-functor from a category, with
the associator of the category written as an equality. -/
theorem mapComp_assoc_eqToHom {a b c d : LocallyDiscrete C} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (h₄ : f ≫ g ≫ h = (f ≫ g) ≫ h) :
    F.mapComp f g ▷ F.map h ≫ F.mapComp (f ≫ g) h =
      (α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ F.mapComp g h ≫
        F.mapComp f (g ≫ h) ≫ eqToHom (congrArg F.map h₄) := by
  have aux : ∀ {u v : a ⟶ d} (e : u = v), F.map₂ (eqToHom e) = eqToHom (congrArg F.map e) := by
    intro u v e
    subst e
    simp
  have hα : F.map₂ (α_ f g h).hom = eqToHom (congrArg F.map h₄.symm) := aux h₄.symm
  have key := F.map₂_associator f g h
  rw [hα] at key
  have key2 : (F.mapComp f g ▷ F.map h ≫ F.mapComp (f ≫ g) h) ≫
      eqToHom (congrArg F.map h₄.symm) =
      (α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ F.mapComp g h ≫ F.mapComp f (g ≫ h) :=
    (Category.assoc _ _ _).trans key
  have hinv : eqToHom (congrArg F.map h₄.symm) ≫ eqToHom (congrArg F.map h₄) = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  calc F.mapComp f g ▷ F.map h ≫ F.mapComp (f ≫ g) h
      = (F.mapComp f g ▷ F.map h ≫ F.mapComp (f ≫ g) h) ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = (F.mapComp f g ▷ F.map h ≫ F.mapComp (f ≫ g) h) ≫
          eqToHom (congrArg F.map h₄.symm) ≫ eqToHom (congrArg F.map h₄) :=
        congrArg (fun t => (F.mapComp f g ▷ F.map h ≫ F.mapComp (f ≫ g) h) ≫ t) hinv.symm
    _ = ((F.mapComp f g ▷ F.map h ≫ F.mapComp (f ≫ g) h) ≫
          eqToHom (congrArg F.map h₄.symm)) ≫ eqToHom (congrArg F.map h₄) :=
        (Category.assoc _ _ _).symm
    _ = ((α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ F.mapComp g h ≫
          F.mapComp f (g ≫ h)) ≫ eqToHom (congrArg F.map h₄) :=
        congrArg (fun t => t ≫ eqToHom (congrArg F.map h₄)) key2
    _ = _ := by simp only [Category.assoc]

/-- The associativity of the structure 2-morphisms of a lax 2-functor, for composites in
`C` that are given up to equality. -/
theorem compHom_assoc (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) {fg : w ⟶ y} {gh : x ⟶ z}
    {fgh : w ⟶ z} (h₁ : f ≫ g = fg) (h₂ : g ≫ h = gh) (h₃ : fg ≫ h = fgh)
    (h₄ : f ≫ gh = fgh) :
    compHom F f g fg h₁ ▷ F.map h.toLoc ≫ compHom F fg h fgh h₃ =
      (α_ (F.map f.toLoc) (F.map g.toLoc) (F.map h.toLoc)).hom ≫
        F.map f.toLoc ◁ compHom F g h gh h₂ ≫ compHom F f gh fgh h₄ := by
  subst h₁ h₂ h₃
  have key := mapComp_assoc_eqToHom F f.toLoc g.toLoc h.toLoc (congrArg Quiver.Hom.toLoc h₄)
  have e1 : compHom F f g (f ≫ g) rfl = F.mapComp f.toLoc g.toLoc := Category.comp_id _
  have e2 : compHom F (f ≫ g) h ((f ≫ g) ≫ h) rfl = F.mapComp (f.toLoc ≫ g.toLoc) h.toLoc :=
    Category.comp_id _
  have e3 : compHom F g h (g ≫ h) rfl = F.mapComp g.toLoc h.toLoc := Category.comp_id _
  rw [e1, e2, e3]
  exact key

/-- The two ways to compose three collections of little boxes and to relabel the composite
along the structure 2-morphisms of `F` agree. -/
theorem relabel_compHom_assoc (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) {fg : w ⟶ y} {gh : x ⟶ z}
    {fgh : w ⟶ z} (h₁ : f ≫ g = fg) (h₂ : g ≫ h = gh) (h₃ : fg ≫ h = fgh)
    (h₄ : f ≫ gh = fgh) (e₃ : Config k (F.map h.toLoc).source)
    (e₂ : Config k (F.map g.toLoc).source) (e₁ : Config k (F.map f.toLoc).source) :
    relabel (compHom F fg h fgh h₃) (boxComp e₃ (relabel (compHom F f g fg h₁) (boxComp e₂ e₁))) =
      relabel (compHom F f gh fgh h₄)
        (boxComp (relabel (compHom F g h gh h₂) (boxComp e₃ e₂)) e₁) := by
  rw [← relabel_whiskerRight, ← relabel_comp, compHom_assoc F f g h h₁ h₂ h₃ h₄, relabel_comp,
    relabel_comp, relabel_associator_hom, relabel_whiskerLeft]

end Burnside
