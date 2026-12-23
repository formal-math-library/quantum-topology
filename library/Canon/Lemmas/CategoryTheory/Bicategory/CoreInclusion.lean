import Canon.CategoryTheory.Bicategory.PseudofunctorCore

/-!
# The underlying groupoids of a pseudofunctor

The underlying groupoids of a category-valued pseudofunctor on a locally discrete bicategory map to
it, by the inclusions of the isomorphisms. If all its values are groupoids, this is an equivalence
of categories everywhere.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

universe w v v' u u'

namespace SatakeTheory

variable {B : Type u} [Bicategory.{w, v} B] [IsLocallyDiscrete B] (Φ : B ⥤ᵖ Cat.{v', u'})

/-- The inclusion of the underlying groupoids. -/
def coreInclusion : Pseudofunctor.StrongTrans Φ.coreLocallyDiscrete Φ where
  app b := (Core.inclusion (Φ.obj b)).toCatHom
  naturality f := eqToIso rfl
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext x
    show 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext x
    exact (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext x
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (Φ.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp only [Functor.map_id, Category.comp_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **A groupoid-valued pseudofunctor is equivalent to its underlying groupoids.** -/
theorem isEquivalence_coreInclusion [∀ b, IsGroupoid (Φ.obj b)] (b : B) :
    ((coreInclusion Φ).app b).toFunctor.IsEquivalence := by
  show (Core.inclusion (Φ.obj b)).IsEquivalence
  have : (Core.inclusion (Φ.obj b)).Full := ⟨fun {x y} (f : x.of ⟶ y.of) =>
    ⟨⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f)⟩, rfl⟩⟩
  have : (Core.inclusion (Φ.obj b)).Faithful := inferInstance
  have : (Core.inclusion (Φ.obj b)).EssSurj := ⟨fun x => ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

end SatakeTheory
