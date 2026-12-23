import Canon.CategoryTheory.Bicategory.CompositionFunctor
import Mathlib.CategoryTheory.Category.Cat

/-!
# Tests for pre-composition and post-composition with a 1-morphism
-/

namespace CompositionFunctorSanity

universe w v u

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} (σ : a ⟶ b)

/-- `σ*` sends `τ : b ⟶ c` to `σ ≫ τ`, and a 2-morphism `θ : τ ⟶ τ'` to `σ ◁ θ`. -/
theorem fst_obj_map (c d : B) {τ τ' : b ⟶ c} (θ : τ ⟶ τ') :
    (compositionFunctors σ c d).1.obj τ = σ ≫ τ ∧ (compositionFunctors σ c d).1.map θ = σ ◁ θ :=
  ⟨rfl, rfl⟩

/-- `σ_*` sends `ρ : d ⟶ a` to `ρ ≫ σ`, and a 2-morphism `θ : ρ ⟶ ρ'` to `θ ▷ σ`. -/
theorem snd_obj_map (c d : B) {ρ ρ' : d ⟶ a} (θ : ρ ⟶ ρ') :
    (compositionFunctors σ c d).2.obj ρ = ρ ≫ σ ∧ (compositionFunctors σ c d).2.map θ = θ ▷ σ :=
  ⟨rfl, rfl⟩

/-- Whiskering by `σ` respects vertical composition and identities of 2-morphisms, on both
sides. -/
theorem whisker_comp_id (c d : B) {τ τ' τ'' : b ⟶ c} (θ : τ ⟶ τ') (θ' : τ' ⟶ τ'')
    {ρ ρ' ρ'' : d ⟶ a} (η : ρ ⟶ ρ') (η' : ρ' ⟶ ρ'') :
    (σ ◁ (θ ≫ θ') = σ ◁ θ ≫ σ ◁ θ' ∧ σ ◁ 𝟙 τ = 𝟙 (σ ≫ τ)) ∧
      ((η ≫ η') ▷ σ = η ▷ σ ≫ η' ▷ σ ∧ 𝟙 ρ ▷ σ = 𝟙 (ρ ≫ σ)) :=
  ⟨⟨(compositionFunctors σ c d).1.map_comp θ θ', (compositionFunctors σ c d).1.map_id τ⟩,
    ⟨(compositionFunctors σ c d).2.map_comp η η', (compositionFunctors σ c d).2.map_id ρ⟩⟩

/-- Pre-composition and post-composition with an identity 1-morphism are isomorphic to the
identity functors, through the unitors. -/
theorem id_iso (c d : B) :
    Nonempty ((compositionFunctors (𝟙 a) c d).1 ≅ 𝟭 (a ⟶ c)) ∧
      Nonempty ((compositionFunctors (𝟙 a) c d).2 ≅ 𝟭 (d ⟶ a)) :=
  ⟨⟨leftUnitorNatIso a c⟩, ⟨rightUnitorNatIso d a⟩⟩

/-- Pre-composition is contravariant and post-composition covariant in `σ`, up to the
associator: `(σ ≫ σ')* ≅ σ'* ⋙ σ*` and `(σ ≫ σ')_* ≅ σ_* ⋙ σ'_*`. -/
theorem comp_iso {b' : B} (σ' : b ⟶ b') (c d : B) :
    Nonempty ((compositionFunctors (σ ≫ σ') c d).1 ≅
      (compositionFunctors σ' c d).1 ⋙ (compositionFunctors σ c d).1) ∧
    Nonempty ((compositionFunctors (σ ≫ σ') c d).2 ≅
      (compositionFunctors σ c d).2 ⋙ (compositionFunctors σ' c d).2) :=
  ⟨⟨associatorNatIsoRight σ σ' c⟩, ⟨(associatorNatIsoLeft d σ σ').symm⟩⟩

/-- Pre-composition with `σ` commutes with post-composition with `τ : c ⟶ c'`, up to the
associator. -/
theorem pre_post_iso {c c' : B} (τ : c ⟶ c') (d : B) :
    Nonempty ((compositionFunctors σ c d).1 ⋙ (compositionFunctors τ d a).2 ≅
      (compositionFunctors τ d b).2 ⋙ (compositionFunctors σ c' d).1) :=
  ⟨associatorNatIsoMiddle σ τ⟩

/-- In the bicategory of categories, `σ*` for a functor `σ : C ⟶ D` is composition of functors
with `σ` on the source side: a natural transformation `θ` goes to the natural transformation with
components `θ_{σ x}`. -/
theorem cat_fst {C D E : Cat.{v, u}} (σ : C ⟶ D) {τ τ' : D ⟶ E} (θ : τ ⟶ τ') (x : C) :
    ((compositionFunctors σ E C).1.obj τ).toFunctor = σ.toFunctor ⋙ τ.toFunctor ∧
      ((compositionFunctors σ E C).1.map θ).toNatTrans.app x =
        θ.toNatTrans.app (σ.toFunctor.obj x) :=
  ⟨rfl, Cat.whiskerLeft_app σ θ x⟩

/-- In the bicategory of categories, `σ_*` for a functor `σ : C ⟶ D` is composition of functors
with `σ` on the target side: a natural transformation `θ` goes to the natural transformation with
components `σ (θ_x)`. -/
theorem cat_snd {C D E : Cat.{v, u}} (σ : C ⟶ D) {ρ ρ' : E ⟶ C} (θ : ρ ⟶ ρ') (x : E) :
    ((compositionFunctors σ D E).2.obj ρ).toFunctor = ρ.toFunctor ⋙ σ.toFunctor ∧
      ((compositionFunctors σ D E).2.map θ).toNatTrans.app x =
        σ.toFunctor.map (θ.toNatTrans.app x) :=
  ⟨rfl, Cat.whiskerRight_app σ θ x⟩

end CompositionFunctorSanity
