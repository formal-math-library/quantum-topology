import Canon.CategoryTheory.Enriched.FunctorCategory
import Canon.CategoryTheory.Enriched.PresheafCategory.Representable

/-!
# Constant presheaves of sets

The constant presheaf and the constant copresheaf with value a set on a small category, as
functors enriched over sets, and their coend on a category with one object.

* `CategoryTheory.TypePresheaf.const`, `CategoryTheory.TypePresheaf.coconst`: the constant
  presheaf and the constant copresheaf.
* `CategoryTheory.TypePresheaf.constCowedge_isUniversal`: on a category with one object, the
  coend of the constant presheaf `S` and the constant copresheaf `T` is the product `T × S`.
-/

namespace CategoryTheory.TypePresheaf

universe w

open MonoidalCategory Opposite

attribute [local instance] MonoidalClosed.enrichedCategorySelf

attribute [local instance low] enriched

variable (C : Type w) [Category.{w} C]

/-- The constant presheaf with value the set `S` on a small category, enriched over sets: every
morphism acts by the identity of `S`. -/
abbrev const (S : Type w) : EnrichedFunctor (Type w) Cᵒᵖ (Type w) where
  obj _ := S
  map _ _ := ↾fun _ => 𝟙 S
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The constant copresheaf with value the set `S` on a small category, enriched over sets:
every morphism acts by the identity of `S`. -/
abbrev coconst (S : Type w) : EnrichedFunctor (Type w) C (Type w) where
  obj _ := S
  map _ _ := ↾fun _ => 𝟙 S
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The cowedge with vertex `T × S` of the constant presheaf `S` and the constant copresheaf `T`
on a category with one object: its leg sends `s` to the map `t ↦ (t, s)`. -/
abbrev constCowedge [Unique C] (S T : Type w) : EnrichedCowedge (const C S) (coconst C T) where
  pt := T × S
  ι _ := ↾fun s => ↾fun t => (t, s)
  condition _ _ := rfl

/-- On a category with one object, the coend of the constant presheaf `S` and the constant
copresheaf `T` is the product `T × S`. -/
theorem constCowedge_isUniversal [Unique C] (S T : Type w) : (constCowedge C S T).IsUniversal := by
  intro m A ι' _
  refine ⟨↾fun a => ↾fun x => (ι' default (x.2, a)).hom x.1, fun d => ?_, fun g' hg' => ?_⟩
  · rw [Unique.eq_default d]
    rfl
  · refine ConcreteCategory.hom_ext _ _ fun a => ?_
    refine ConcreteCategory.hom_ext (C := Type w) _ _ fun x => ?_
    exact types_congr_hom (types_congr_hom (hg' default) (x.2, a)) x.1

end CategoryTheory.TypePresheaf
