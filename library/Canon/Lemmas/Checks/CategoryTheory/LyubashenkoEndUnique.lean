/-
Two ends of a ribbon category are isomorphic in exactly one way.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoEnd

/-!
# The end of a ribbon category up to a unique isomorphism

## Main results

* `Checks.LyubashenkoEnd.existsUnique_iso`: between any two ends of a ribbon category there is
  exactly one isomorphism that carries the projections of one to those of the other.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Checks.LyubashenkoEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- Between any two ends of a ribbon category there is exactly one isomorphism that carries the
projections of one to those of the other. -/
theorem existsUnique_iso (E F : RibbonCategory.LyubashenkoEnd C) :
    ∃! i : E.obj ≅ F.obj, ∀ X, i.hom ≫ F.π X = E.π X := by
  obtain ⟨f, hf, -⟩ := F.universal E.obj E.π E.dinatural
  obtain ⟨g, hg, -⟩ := E.universal F.obj F.π F.dinatural
  have hfg : f ≫ g = 𝟙 _ := (E.universal E.obj E.π E.dinatural).unique
    (fun X => by rw [Category.assoc, hg, hf]) fun X => Category.id_comp _
  have hgf : g ≫ f = 𝟙 _ := (F.universal F.obj F.π F.dinatural).unique
    (fun X => by rw [Category.assoc, hf, hg]) fun X => Category.id_comp _
  exact ⟨⟨f, g, hfg, hgf⟩, hf, fun j hj =>
    Iso.ext ((F.universal E.obj E.π E.dinatural).unique hj hf)⟩

end Checks.LyubashenkoEnd
