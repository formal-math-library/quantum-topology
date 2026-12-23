import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Coequalizers of reflexive pairs as pushouts

## Main results

* `CategoryTheory.Limits.isPushout_of_isColimit_cofork`: the coequalizer of a pair with a common
  section is their pushout.
-/

universe v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {X Y : C} {f g : X ⟶ Y}

/-- The coequalizer of a pair with a common section is their pushout. -/
theorem isPushout_of_isColimit_cofork {s : Y ⟶ X} (hf : s ≫ f = 𝟙 Y) (hg : s ≫ g = 𝟙 Y)
    {c : Cofork f g} (hc : IsColimit c) : IsPushout f g c.π c.π := by
  have h (t : PushoutCocone f g) : t.inl = t.inr := by
    simpa [reassoc_of% hf, reassoc_of% hg] using s ≫= t.condition
  refine ⟨⟨c.condition⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => Cofork.IsColimit.desc hc t.inl (t.condition.trans (congrArg (g ≫ ·) (h t)).symm))
    (fun t => Cofork.IsColimit.π_desc' hc _ _)
    (fun t => (Cofork.IsColimit.π_desc' hc _ _).trans (h t)) fun t m hm _ => ?_⟩⟩
  exact Cofork.IsColimit.hom_ext hc (hm.trans (Cofork.IsColimit.π_desc' hc _ _).symm)

end CategoryTheory.Limits
