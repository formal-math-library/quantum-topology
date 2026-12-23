import Canon.DerivedGeometry.ClassicalStack.OfPseudofunctor
import Canon.Lemmas.CategoryTheory.Bicategory.GrothendieckEquivalence
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of prestacks in groupoids from pseudofunctors

* The points over an algebra form the given groupoid up to equivalence, so two of them are
  connected over the identity exactly when they are isomorphic there.
* A morphism over `f : R ⟶ S` from `x` to `y` is a map from the push-forward `f_* x` to `y`.
* A functor of sets gives its category of elements.
* With the units as automorphisms of one point, the morphisms over `R ⟶ S` are the units of `S`.
* A constant pair of points gives two non-isomorphic points over every algebra.
-/

namespace DerivedGeometry.OfPseudofunctorSanity

universe u

open CategoryTheory
open scoped CategoryTheory.Bicategory

variable {k : Type u} [CommRing k]

section

variable {F : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  (hF : ∀ R, IsGroupoid (F.obj R)) (R : CommAlgCat.{u} k)

/-- The point over `R` given by an object of the groupoid of `R`. -/
abbrev pointOf (x : F.obj ⟨R⟩) : (ClassicalPrestack.ofPseudofunctor F hF).obj :=
  (⟨R, x⟩ : Pseudofunctor.Grothendieck F)

/-- The groupoid of points over `R` is equivalent to the given one. -/
theorem nonempty_fiber_equivalence :
    Nonempty ((ClassicalPrestack.ofPseudofunctor F hF).p.Fiber R ≌ F.obj ⟨R⟩) :=
  have := Pseudofunctor.Grothendieck.isEquivalence_inducedFunctor_fibreInclusion F R
  ⟨(Functor.asEquivalence (Functor.Fiber.inducedFunctor
    (Pseudofunctor.Grothendieck.fibreInclusion_comp_forget F R))).symm⟩

variable {R} in
/-- A morphism over `f : R ⟶ S` from `x` to `y` is a map `f_* x ⟶ y`. -/
theorem nonempty_hom_over_equiv {S : CommAlgCat.{u} k} (f : R ⟶ S) (x : F.obj ⟨R⟩)
    (y : F.obj ⟨S⟩) :
    Nonempty ({φ : pointOf hF R x ⟶ pointOf hF S y //
      (ClassicalPrestack.ofPseudofunctor F hF).p.map φ = f} ≃
        ((F.map f.toLoc).toFunctor.obj x ⟶ y)) :=
  ⟨{
    toFun := fun ⟨⟨g, χ⟩, hg⟩ => by
      obtain rfl : g = f := hg
      exact χ
    invFun := fun χ => ⟨{ base := f, fiber := χ }, rfl⟩
    left_inv := fun ⟨⟨g, χ⟩, hg⟩ => by
      obtain rfl : g = f := hg
      rfl
    right_inv := fun _ => rfl }⟩

/-- Points over `R` are connected over the identity iff they are isomorphic in the groupoid. -/
theorem hom_over_id_iff (x y : F.obj ⟨R⟩) :
    (∃ φ : pointOf hF R x ⟶ pointOf hF R y,
      (ClassicalPrestack.ofPseudofunctor F hF).p.map φ = 𝟙 R) ↔ Nonempty (x ≅ y) := by
  constructor
  · rintro ⟨⟨f, χ⟩, hφ⟩
    obtain rfl : f = 𝟙 R := hφ
    exact ⟨((Cat.Hom.toNatIso (F.mapId ⟨R⟩)).app x).symm ≪≫ @asIso _ _ _ _ χ ((hF ⟨R⟩).all_isIso χ)⟩
  · rintro ⟨e⟩
    exact ⟨{ base := 𝟙 R, fiber := (F.mapId ⟨R⟩).hom.toNatTrans.app x ≫ e.hom }, rfl⟩

end

section Units

attribute [local instance] uliftCategory

variable (k)

/-- The groupoids with one object and the units of an algebra as automorphisms. -/
def unitGroupoids : CommAlgCat.{u} k ⥤ Cat.{u, u + 1} where
  obj R := Cat.of (ULift.{u + 1} (SingleObj Rˣ))
  map f := (ULift.downFunctor ⋙ (Units.map f.hom.toRingHom.toMonoidHom).toFunctor ⋙
    ULift.upFunctor).toCatHom

/-- All morphisms of these groupoids are invertible. -/
theorem isGroupoid_unitGroupoids (R : LocallyDiscrete (CommAlgCat.{u} k)) :
    IsGroupoid ((unitGroupoids k).toPseudofunctor'.obj R) where
  all_isIso f :=
    let v : R.asˣ := f
    ⟨(v⁻¹ : R.asˣ), inv_mul_cancel v, mul_inv_cancel v⟩

/-- The prestack with one point over each algebra, the units being its automorphisms. -/
abbrev unitPrestack : ClassicalPrestack k :=
  ClassicalPrestack.ofPseudofunctor (unitGroupoids k).toPseudofunctor' (isGroupoid_unitGroupoids k)

/-- With the units as automorphisms, the morphisms between two points over a map `R ⟶ S` are the
units of `S`. -/
theorem nonempty_hom_over_equiv_units (a b : (unitPrestack k).obj)
    (f : (unitPrestack k).p.obj a ⟶ (unitPrestack k).p.obj b) :
    Nonempty ({φ : a ⟶ b // (unitPrestack k).p.map φ = f} ≃ ((unitPrestack k).p.obj b)ˣ) :=
  nonempty_hom_over_equiv (isGroupoid_unitGroupoids k) f a.fiber b.fiber

end Units

section Sets

attribute [local instance] uliftCategory

variable (G : CommAlgCat.{u} k ⥤ Type u)

/-- The sets of a functor as groupoids without morphisms but identities. -/
def discreteGroupoids : CommAlgCat.{u} k ⥤ Cat.{u, u + 1} where
  obj R := Cat.of (ULift.{u + 1} (Discrete (G.obj R)))
  map f := (ULift.downFunctor ⋙ Discrete.functor (fun x => Discrete.mk (G.map f x)) ⋙
    ULift.upFunctor).toCatHom
  map_id R := congrArg Functor.toCatHom (CategoryTheory.Functor.ext
    (fun x => congrArg (fun y => ULift.up (Discrete.mk y)) (G.map_id_apply R x.down.as))
    fun _ _ _ => Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _)
  map_comp f g := congrArg Functor.toCatHom (CategoryTheory.Functor.ext
    (fun x => congrArg (fun y => ULift.up (Discrete.mk y)) (G.map_comp_apply f g x.down.as))
    fun _ _ _ => Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _)

/-- All morphisms of these groupoids are invertible. -/
theorem isGroupoid_discreteGroupoids (R : LocallyDiscrete (CommAlgCat.{u} k)) :
    IsGroupoid ((discreteGroupoids G).toPseudofunctor'.obj R) where
  all_isIso {x y} f :=
    have hs : ∀ z : Discrete (G.obj R.as), Subsingleton (z ⟶ z) := fun _ => inferInstance
    ⟨Discrete.eqToHom (X := y.down) (Y := x.down) (Discrete.eq_of_hom (X := x.down) (Y := y.down) f).symm,
      (hs _).elim _ _, (hs _).elim _ _⟩

/-- For a functor of sets the prestack in groupoids is its category of elements. -/
theorem exists_equivalence_ofFunctor :
    ∃ E : (ClassicalPrestack.ofFunctor G).toBasedCategory ⥤ᵇ
        (ClassicalPrestack.ofPseudofunctor (discreteGroupoids G).toPseudofunctor'
          (isGroupoid_discreteGroupoids G)).toBasedCategory, E.toFunctor.IsEquivalence := by
  let F := (discreteGroupoids G).toPseudofunctor'
  have hs : ∀ {R} (x y : F.obj R), Subsingleton (x ⟶ y) := fun x y =>
    inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  let obj (a : G.Elements) : Pseudofunctor.Grothendieck F := ⟨a.1, ⟨⟨a.2⟩⟩⟩
  let map {a b : G.Elements} (φ : a ⟶ b) : obj a ⟶ obj b :=
    { base := φ.1, fiber := Discrete.eqToHom φ.2 }
  have hext {a b : Pseudofunctor.Grothendieck F} (φ ψ : a ⟶ b) (h : φ.base = ψ.base) : φ = ψ :=
    Pseudofunctor.Grothendieck.Hom.ext _ _ h ((hs _ _).elim _ _)
  let E : G.Elements ⥤ Pseudofunctor.Grothendieck F :=
    { obj := obj, map := map, map_id := fun _ => hext _ _ rfl, map_comp := fun _ _ => hext _ _ rfl }
  refine ⟨{ toFunctor := E, w := rfl }, ?_⟩
  exact
    { faithful := ⟨fun h => CategoryOfElements.ext _ _ _ (congrArg Pseudofunctor.Grothendieck.Hom.base h)⟩
      full := ⟨fun φ => ⟨⟨φ.base, Discrete.eq_of_hom φ.fiber⟩, hext _ _ rfl⟩⟩
      essSurj := ⟨fun a => ⟨⟨a.base, a.fiber.down.as⟩, ⟨Iso.refl _⟩⟩⟩ }

end Sets

section

variable (k)

/-- Two points with no morphism between them, as a category. -/
abbrev TwoPoints : Type (u + 1) :=
  ULiftHom.{u} (ULift.{u + 1} (Discrete Bool))

/-- All morphisms of the two points are isomorphisms. -/
theorem isGroupoid_twoPoints : IsGroupoid TwoPoints.{u} :=
  ⟨fun f => ⟨⟨⟨⟨⟨(Discrete.eq_of_hom f.down).symm⟩⟩⟩,
    ULift.ext _ _ (Subsingleton.elim (α := ULift (PLift _)) _ _),
    ULift.ext _ _ (Subsingleton.elim (α := ULift (PLift _)) _ _)⟩⟩⟩

/-- The constant pseudofunctor at the two points. -/
noncomputable abbrev constantTwoPoints : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1} :=
  ((Functor.const (CommAlgCat.{u} k)).obj (Cat.of TwoPoints.{u})).toPseudofunctor'

/-- The two points are not isomorphic over any algebra. -/
theorem exists_not_isomorphic (R : CommAlgCat.{u} k) :
    ∃ a b : (ClassicalPrestack.ofPseudofunctor (constantTwoPoints k)
        fun _ => isGroupoid_twoPoints).obj,
      (ClassicalPrestack.ofPseudofunctor (constantTwoPoints k)
          fun _ => isGroupoid_twoPoints).p.obj a = R ∧
        (ClassicalPrestack.ofPseudofunctor (constantTwoPoints k)
            fun _ => isGroupoid_twoPoints).p.obj b = R ∧ IsEmpty (a ⟶ b) :=
  ⟨(⟨R, ⟨⟨false⟩⟩⟩ : Pseudofunctor.Grothendieck (constantTwoPoints k)),
    (⟨R, ⟨⟨true⟩⟩⟩ : Pseudofunctor.Grothendieck (constantTwoPoints k)), rfl, rfl,
    ⟨fun φ => Bool.false_ne_true (Discrete.eq_of_hom φ.fiber.down)⟩⟩

end

end DerivedGeometry.OfPseudofunctorSanity
