import Canon.DerivedGeometry.ClassicalStack
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Points with base changes

Moduli given as a category of points over algebras form a prestack in groupoids on the points
that have base changes along all maps of algebras and whose maps out are base changes.  When all
points do, nothing is left out.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.hasBaseChanges p`: these points.
* `DerivedGeometry.ClassicalPrestack.withBaseChanges p`: the prestack that they form.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ CommAlgCat.{u} k)

/-- A point has base changes along all maps and all maps out of it are base changes. -/
def hasBaseChanges : ObjectProperty C := fun a =>
  (∀ {S : CommAlgCat.{u} k} (f : p.obj a ⟶ S), ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ) ∧
    ∀ (b : C) (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ

variable {p}

/-- A base change of a point with base changes has them too. -/
theorem hasBaseChanges_of_hom {a b : C} (h : hasBaseChanges p a) (φ : a ⟶ b) :
    hasBaseChanges p b := by
  have := h.2 b φ
  refine ⟨fun {S} f => ?_, fun c ψ => ?_⟩
  · obtain ⟨c, θ, hθ⟩ := h.1 (p.map φ ≫ f)
    exact ⟨c, Functor.IsStronglyCocartesian.map p (p.map φ) φ (f' := p.map φ ≫ f) rfl θ,
      inferInstance⟩
  · have := h.2 c (φ ≫ ψ)
    rw [p.map_comp] at this
    have := IsHomLift.map p ψ
    exact Functor.IsStronglyCocartesian.of_comp p (f := p.map φ) (φ := φ)

variable (p) in
/-- The points with base changes as a prestack in groupoids.

See more: standard notion (Stacks Project, Tag 003T)
Convention: the largest full subcategory of a category of points over algebras that is cofibred in groupoids and closed under maps out; for a moduli problem with base change it is everything. -/
def withBaseChanges : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor ((hasBaseChanges p).ι ⋙ p)
  exists_lift a S f := by
    obtain ⟨b, φ, hφ⟩ := a.property.1 f
    refine ⟨⟨b, hasBaseChanges_of_hom a.property φ⟩, ObjectProperty.homMk φ, ?_⟩
    obtain rfl : p.obj b = S := @IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ f φ hφ
    obtain rfl : f = p.map φ := @IsHomLift.eq_of_isHomLift _ _ _ _ p _ _ f φ hφ
    exact IsHomLift.map ((hasBaseChanges p).ι ⋙ p)
      (ObjectProperty.homMk φ : a ⟶ ⟨b, hasBaseChanges_of_hom a.property φ⟩)
  isStronglyCocartesian {a b} φ := isStronglyCocartesian_of_unique _ φ fun {c} g φ' h => by
    have hc := a.property.2 b.obj φ.hom
    have hl : p.IsHomLift (p.map φ.hom ≫ g) φ'.hom := by
      have h' : p.map φ'.hom = p.map φ.hom ≫ g := h
      rw [← h']
      exact IsHomLift.map p φ'.hom
    let χ := Functor.IsStronglyCocartesian.map p (p.map φ.hom) φ.hom
      (f' := p.map φ.hom ≫ g) rfl φ'.hom
    have hχ : p.IsHomLift g χ := Functor.IsStronglyCocartesian.map_isHomLift p (p.map φ.hom) φ.hom rfl φ'.hom
    refine ⟨ObjectProperty.homMk χ, ⟨(@IsHomLift.eq_of_isHomLift _ _ _ _ p _ _ g χ hχ).symm,
      ObjectProperty.hom_ext _ (Functor.IsStronglyCocartesian.fac p (p.map φ.hom) φ.hom rfl φ'.hom)⟩,
      fun χ' hχ' => ObjectProperty.hom_ext _ ?_⟩
    have e : p.map χ'.hom = g := hχ'.1
    have : p.IsHomLift g χ'.hom := by
      rw [← e]
      exact IsHomLift.map p χ'.hom
    exact @Functor.IsStronglyCocartesian.map_uniq _ _ _ _ p _ _ _ _ (p.map φ.hom) φ.hom hc _ _ g _
      rfl φ'.hom hl χ'.hom this
      (congrArg (fun z => z.hom) hχ'.2)

end DerivedGeometry.ClassicalPrestack
