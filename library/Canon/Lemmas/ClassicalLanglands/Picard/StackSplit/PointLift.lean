import Canon.CategoryTheory.Bicategory.PseudofunctorCore

/-!
# Maps into a product with a presheaf of sets

A transformation of category-valued pseudofunctors and a natural family of points of a presheaf
of sets, constant on connected components, give a transformation into their product.

## Main results

* `CategoryTheory.Pseudofunctor.pointLift`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

universe v v' u

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {G : C ⥤ Type v'}
  {Φ Ψ : LocallyDiscrete C ⥤ᵖ Cat.{v', v' + 1}} (R : StrongTrans Φ Ψ)
  (pt : ∀ c, Φ.obj ⟨c⟩ → G.obj c) (hpt : ∀ c {M M' : Φ.obj ⟨c⟩}, (M ⟶ M') → pt c M = pt c M')
  (hnat : ∀ {c d} (f : c ⟶ d) (M : Φ.obj ⟨c⟩),
    pt d ((Φ.map f.toLoc).toFunctor.obj M) = G.map f (pt c M))

/-- The functor to the product on one object. -/
def pointLiftFunctor (c : C) : Φ.obj ⟨c⟩ ⥤ Discrete (G.obj c) × Ψ.obj ⟨c⟩ where
  obj M := (⟨pt c M⟩, (R.app ⟨c⟩).toFunctor.obj M)
  map φ := (Discrete.eqToHom (hpt c φ), (R.app ⟨c⟩).toFunctor.map φ)
  map_id M := Prod.ext (Subsingleton.elim _ _) ((R.app ⟨c⟩).toFunctor.map_id M)
  map_comp φ ψ := Prod.ext (Subsingleton.elim _ _) ((R.app ⟨c⟩).toFunctor.map_comp φ ψ)

/-- A transformation and a natural family of points give a transformation into the product. -/
def pointLift : StrongTrans Φ (discreteProd G Ψ) where
  app c := (pointLiftFunctor R pt hpt c.as).toCatHom
  naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun M => Iso.prod (Discrete.eqToIso (hnat f.as M))
      ((Cat.Hom.toNatIso (R.naturality f)).app M))
    fun φ => Prod.ext (Subsingleton.elim _ _) ((R.naturality f).hom.toNatTrans.naturality φ))
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
  naturality_id c := by
    apply Cat.Hom₂.ext
    ext M
    exact Prod.ext (Subsingleton.elim _ _)
      (congrArg (fun t => t.toNatTrans.app M) (R.naturality_id c))
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext M
    exact Prod.ext (Subsingleton.elim _ _)
      (congrArg (fun t => t.toNatTrans.app M) (R.naturality_comp f g))

end CategoryTheory.Pseudofunctor
