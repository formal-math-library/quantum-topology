import Canon.DerivedGeometry.PointsWithBaseChange
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests of the points with base changes

A prestack in groupoids keeps all points and morphisms, of the quotients of the base ring only
the zero algebras remain, and a category with a non-invertible morphism over an identity at
every point keeps nothing.
-/

namespace DerivedGeometry.PointsWithBaseChangeSanity

universe u

open CategoryTheory Polynomial

open ClassicalPrestack (hasBaseChanges withBaseChanges)

variable {k : Type u} [CommRing k]

/-- In a prestack in groupoids every point has base changes. -/
theorem hasBaseChanges_of_prestack (X : ClassicalPrestack k) (a : X.obj) :
    hasBaseChanges X.p a :=
  ⟨fun f => X.exists_lift a f, fun _ φ => X.isStronglyCocartesian φ⟩

/-- The points over an algebra of a prestack in groupoids are all kept. -/
theorem nonempty_pointsEquiv (X : ClassicalPrestack k) (R : CommAlgCat.{u} k) :
    Nonempty ({a : (withBaseChanges X.p).obj // (withBaseChanges X.p).p.obj a = R} ≃
      {a : X.obj // X.p.obj a = R}) :=
  ⟨{ toFun := fun a => ⟨a.1.obj, a.2⟩
     invFun := fun a => ⟨⟨a.1, hasBaseChanges_of_prestack X a.1⟩, a.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- A prestack in groupoids comes back with its category of points, over algebras. -/
theorem exists_equivalence (X : ClassicalPrestack k) :
    ∃ e : (withBaseChanges X.p).obj ≌ X.obj,
      e.functor ⋙ X.p = (withBaseChanges X.p).p := by
  refine ⟨{
    functor := (hasBaseChanges X.p).ι
    inverse := (hasBaseChanges X.p).lift (𝟭 _) (hasBaseChanges_of_prestack X)
    unitIso := Iso.refl _
    counitIso := Iso.refl _
    functor_unitIso_comp := fun a => ?_ }, rfl⟩
  exact Category.comp_id _

/-- The points with base changes are the most that can be kept: they contain every class of points
that is closed under maps out and cofibred in groupoids over the algebras. -/
theorem le_hasBaseChanges {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ CommAlgCat.{u} k)
    (Q : ObjectProperty C) (hQ : ∀ {a b : C}, (a ⟶ b) → Q a → Q b)
    (hlift : ∀ (a : Q.FullSubcategory) {S : CommAlgCat.{u} k} (f : p.obj a.obj ⟶ S),
      ∃ (b : Q.FullSubcategory) (φ : a ⟶ b), (Q.ι ⋙ p).IsHomLift f φ)
    (hcart : ∀ {a b : Q.FullSubcategory} (φ : a ⟶ b),
      (Q.ι ⋙ p).IsStronglyCocartesian (p.map φ.hom) φ) :
    Q ≤ hasBaseChanges p := by
  refine fun a ha => ⟨fun {S} f => ?_, fun b φ => ?_⟩
  · obtain ⟨b, φ, hφ⟩ := hlift ⟨a, ha⟩ f
    exact ⟨b.obj, φ.hom, IsHomLift.of_fac' p f φ.hom rfl
      (@IsHomLift.codomain_eq _ _ _ _ (Q.ι ⋙ p) _ _ _ _ f φ hφ)
      (@IsHomLift.fac' _ _ _ _ (Q.ι ⋙ p) _ _ _ _ f φ hφ)⟩
  · refine ClassicalPrestack.isStronglyCocartesian_of_unique p φ fun {c} g φ' h => ?_
    let a' : Q.FullSubcategory := ⟨a, ha⟩
    let b' : Q.FullSubcategory := ⟨b, hQ φ ha⟩
    let c' : Q.FullSubcategory := ⟨c, hQ φ' ha⟩
    let ψ : a' ⟶ b' := ObjectProperty.homMk φ
    let ψ' : a' ⟶ c' := ObjectProperty.homMk φ'
    have hψ' : (Q.ι ⋙ p).IsHomLift (p.map ψ.hom ≫ g) ψ' := h ▸ IsHomLift.map (Q.ι ⋙ p) ψ'
    obtain ⟨χ, ⟨hχ, e⟩, hu⟩ := (hcart ψ).universal_property' (b' := c') g ψ'
    refine ⟨χ.hom, ⟨(@IsHomLift.eq_of_isHomLift _ _ _ _ (Q.ι ⋙ p) b' c' g χ hχ).symm,
      congrArg (fun z => z.hom) e⟩, fun θ hθ => ?_⟩
    exact congrArg (fun z => z.hom) (hu (ObjectProperty.homMk θ)
      ⟨hθ.1 ▸ IsHomLift.map (Q.ι ⋙ p) (ObjectProperty.homMk θ : b' ⟶ c'),
        ObjectProperty.hom_ext _ hθ.2⟩)

/-- The algebras that are quotients of the base ring. -/
abbrev quotients : ObjectProperty (CommAlgCat.{u} k) :=
  fun R => Function.Surjective (algebraMap k R)

/-- Of the quotients of the base ring only the zero algebras have base changes, as a nonzero one
maps to its polynomial ring. -/
theorem hasBaseChanges_quotient_iff (a : (quotients (k := k)).FullSubcategory) :
    hasBaseChanges (quotients (k := k)).ι a ↔ Subsingleton a.obj := by
  constructor
  · rintro ⟨hlift, -⟩
    by_contra hne
    obtain ⟨b, φ, hφ⟩ := hlift (S := CommAlgCat.of k (a.obj : Type u)[X])
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k a.obj (a.obj : Type u)[X]))
    have hb : quotients (CommAlgCat.of k (a.obj : Type u)[X]) :=
      @IsHomLift.codomain_eq _ _ _ _ (quotients (k := k)).ι _ _ _ _ _ φ hφ ▸ b.property
    obtain ⟨c, hc⟩ := hb X
    have : Nontrivial a.obj := not_subsingleton_iff_nontrivial.mp hne
    exact X_ne_C _ hc.symm
  · intro hsub
    refine ⟨fun {S} f => ?_, fun b φ => ?_⟩
    · have : Subsingleton S := subsingleton_of_zero_eq_one (by
        rw [← map_zero f.hom, ← map_one f.hom]
        exact congrArg f.hom (Subsingleton.elim (α := a.obj) _ _))
      let b : (quotients (k := k)).FullSubcategory := ⟨S, fun s => ⟨0, Subsingleton.elim _ _⟩⟩
      exact ⟨b, ObjectProperty.homMk f,
        IsHomLift.map (quotients (k := k)).ι (ObjectProperty.homMk f : a ⟶ b)⟩
    · exact ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {c} g φ' h =>
        ⟨ObjectProperty.homMk g, ⟨rfl, ObjectProperty.hom_ext _ h.symm⟩,
          fun χ hχ => ObjectProperty.hom_ext _ hχ.1⟩

/-- The quotients with base changes have a point over the zero algebra. -/
theorem exists_point_over_zero :
    ∃ a : (withBaseChanges (quotients (k := k)).ι).obj,
      (withBaseChanges (quotients (k := k)).ι).p.obj a = CommAlgCat.of k PUnit.{u + 1} :=
  ⟨⟨⟨CommAlgCat.of k PUnit.{u + 1}, fun _ => ⟨0, rfl⟩⟩,
    (hasBaseChanges_quotient_iff _).2 inferInstance⟩, rfl⟩

/-- The quotients with base changes have no point over a nonzero algebra. -/
theorem subsingleton_of_point
    (a : (withBaseChanges (quotients (k := k)).ι).obj) :
    Subsingleton ((withBaseChanges (quotients (k := k)).ι).p.obj a) :=
  (hasBaseChanges_quotient_iff a.obj).1 a.property

/-- Algebras with a set attached keep no point: adding an element is not a base change. -/
theorem isEmpty_product :
    IsEmpty (withBaseChanges (CategoryTheory.Prod.fst (CommAlgCat.{u} k) (Type u))).obj := by
  refine ⟨fun a => ?_⟩
  let φ : a.obj ⟶ (a.obj.1, Option a.obj.2) := (𝟙 a.obj.1, TypeCat.ofHom some)
  have hc := a.property.2 _ φ
  have : IsIso ((CategoryTheory.Prod.fst (CommAlgCat.{u} k) (Type u)).map φ) := inferInstanceAs (IsIso (𝟙 _))
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso
    (CategoryTheory.Prod.fst (CommAlgCat.{u} k) (Type u)) ((CategoryTheory.Prod.fst (CommAlgCat.{u} k) (Type u)).map φ) φ
  have h2 : IsIso φ.2 := (CategoryTheory.Prod.snd (CommAlgCat.{u} k) (Type u)).map_isIso φ
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective φ.2).mp h2).2 none
  exact Option.some_ne_none x hx

end DerivedGeometry.PointsWithBaseChangeSanity
