/-
The dolphin functor to the centre of the ambient category.
-/
import Canon.Lemmas.DefectTQFT.Walls.DolphinProduct

/-!
# The lax monoidal functor of dolphins into the centre of the ambient category

* `DefectTQFT.Walls.revLiftFunctor`: a braided category in its centre by the inverse braiding.
* `DefectTQFT.Walls.dolLax`: the lax monoidal functor `(N, K) ↦ N ⊗ K` with the dolphin
  half-braiding; its comparison is `DefectTQFT.Walls.dolMul`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

variable (E) in
/-- A braided category in its centre, by the inverse braiding. -/
def revLiftFunctor : E ⥤ Center E where
  obj := revLift
  map f := revLiftMap f
  map_id _ := Center.ext _ _ rfl
  map_comp _ _ := Center.ext _ _ rfl

/-- The unit comparison of the inverse lifting. -/
def revLiftε : 𝟙_ (Center E) ⟶ revLift (𝟙_ E) where
  f := 𝟙 (𝟙_ E)
  comm U := by
    have h : (β_ U (𝟙_ E)).inv = (λ_ U).hom ≫ (ρ_ U).inv := by
      rw [← cancel_epi (β_ U (𝟙_ E)).hom, Iso.hom_inv_id, braiding_tensorUnit_right]
      simp
    change 𝟙 (𝟙_ E) ▷ U ≫ (β_ U (𝟙_ E)).inv = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ 𝟙 (𝟙_ E)
    rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, h]

instance : (revLiftFunctor E).LaxMonoidal where
  ε := revLiftε
  μ X Y := revLiftμ X Y
  μ_natural_left f X := by
    apply Center.ext
    change f ▷ X ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ X
    simp
  μ_natural_right X f := by
    apply Center.ext
    change X ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ X ◁ f
    simp
  associativity X Y Z := by
    apply Center.ext
    change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
    simp
  left_unitality X := by
    apply Center.ext
    change (λ_ X).hom = 𝟙 (𝟙_ E) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
    simp
  right_unitality X := by
    apply Center.ext
    change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ E) ≫ 𝟙 _ ≫ (ρ_ X).hom
    simp

open scoped MonObj

variable (A B : E) [MonObj A] [MonObj B] [IsCommMonObj A] [IsCommMonObj B] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The lax monoidal functor of dolphins. -/
abbrev dolLax : LocalMod A × LocalMod B ⥤ Center E :=
  (LocalMod.forget A ⋙ Center.ofBraided E).prod (LocalMod.forget B ⋙ revLiftFunctor E) ⋙
    MonoidalCategory.tensor (Center E)

variable {A B}

/-- The unit comparison of the dolphin functor, on underlying objects. -/
theorem dolLax_ε_f :
    (Functor.LaxMonoidal.ε (dolLax A B)).f = (λ_ (𝟙_ E)).inv ≫ (η[A] ⊗ₘ η[B]) := by
  have h : (Functor.LaxMonoidal.ε (dolLax A B)).f =
      (λ_ (𝟙_ E)).inv ≫ ((𝟙 (𝟙_ E) ≫ η[A]) ⊗ₘ (𝟙 (𝟙_ E) ≫ η[B])) := by
    refine (congrArg₂ (· ≫ ·) (Center.leftUnitor_inv_f (X := 𝟙_ (Center E))) rfl).trans ?_
    rfl
  rw [h, Category.id_comp, Category.id_comp]

end DefectTQFT.Walls
