import Canon.DerivedGeometry.ClassicalStack
import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-!
# Prestacks in groupoids from pseudofunctors

A pseudofunctor on commutative algebras with values in groupoids gives a prestack in groupoids:
the category of pairs of an algebra and an object of its groupoid, the Grothendieck construction.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.ofPseudofunctor`: the category of points.
-/

universe u

open CategoryTheory
open scoped CategoryTheory.Bicategory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (F : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1})
  (hF : ∀ R, IsGroupoid (F.obj R))

include hF in
/-- In the category of points of a pseudofunctor to groupoids a morphism factors uniquely through
another with the same source, over a factorisation of the maps of algebras. -/
theorem existsUnique_grothendieck_factorisation {a b c : Pseudofunctor.Grothendieck F}
    (φ : a ⟶ b) (g : b.base ⟶ c.base) (φ' : a ⟶ c) (h : φ'.base = φ.base ≫ g) :
    ∃! χ : b ⟶ c, χ.base = g ∧ φ ≫ χ = φ' := by
  obtain ⟨θ, hθ, hθ'⟩ := ((hF ⟨b.base⟩).all_isIso φ.fiber).out
  obtain ⟨f', ψ⟩ := φ'
  obtain rfl : f' = φ.base ≫ g := h
  refine ⟨{ base := g, fiber := (F.map g.toLoc).toFunctor.map θ ≫
    (F.mapComp φ.base.toLoc g.toLoc).inv.toNatTrans.app a.fiber ≫ ψ }, ⟨rfl, ?_⟩, ?_⟩
  · refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, eqToHom_refl,
      ← Functor.map_comp_assoc, hθ]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.id_comp _).trans
      ((Cat.Hom.toNatIso (F.mapComp φ.base.toLoc g.toLoc)).hom_inv_id_app_assoc a.fiber ψ)
  · rintro ⟨g', χ⟩ ⟨hb, hc⟩
    obtain rfl : g' = g := hb
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    have e := Pseudofunctor.Grothendieck.Hom.congr hc
    simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, eqToHom_refl,
      Category.id_comp] at e ⊢
    simp [← e, ← Cat.Hom₂.comp_app_assoc, ← Functor.map_comp_assoc, hθ']

/-- The prestack in groupoids of a pseudofunctor `F` from commutative algebras to groupoids: a
point over `R` is an object of `F R`, and a morphism over `f : R ⟶ S` from `a` to `b` is a map
`f_* a ⟶ b` in `F S`.

See more: standard textbooks -/
def ofPseudofunctor : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (Pseudofunctor.Grothendieck.forget F)
  exists_lift a S f :=
    let b : Pseudofunctor.Grothendieck F := ⟨S, (F.map f.toLoc).toFunctor.obj a.fiber⟩
    let φ : a ⟶ b := { base := f, fiber := 𝟙 _ }
    ⟨b, φ, IsHomLift.map (Pseudofunctor.Grothendieck.forget F) φ⟩
  isStronglyCocartesian φ := isStronglyCocartesian_of_unique _ φ fun g φ' h =>
    existsUnique_grothendieck_factorisation F hF φ g φ' h

end DerivedGeometry.ClassicalPrestack
