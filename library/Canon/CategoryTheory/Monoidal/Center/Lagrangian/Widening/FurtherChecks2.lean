import Canon.CategoryTheory.Monoidal.Center.Lagrangian

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace CentralFunctor

/-- Mathlib's `Center.ofBraided C`, its tensor structure pinned to Mathlib's own (`hμ`), is braided
for DGNO's braiding `reverseBraiding (Center C)` on `Z(C)` only if `C` is symmetric:
`c_{Y,X} ∘ c_{X,Y} = id`. Catalogue: qt-def-central-functor. -/
theorem symmetric_of_ofBraided_pinned (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C]
    (h : @Functor.Braided C _ _ _ (Center C) _ _ (reverseBraiding (Center C)) (Center.ofBraided C))
    (hμ : h.toMonoidal = (inferInstance : (Center.ofBraided C).Monoidal)) (X Y : C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  let _inst : BraidedCategory (Center C) := reverseBraiding (Center C)
  have hβ : ∀ A B : Center C, (β_ A B).hom.f = (B.2.β A.1).inv := fun A B => by
    show inv (B.2.β A.1).hom = _
    simp
  cases h with
  | mk b =>
    dsimp only at hμ
    subst hμ
    have h1 := congrArg Center.Hom.f (b X Y)
    simp only [Center.comp_f, Center.ofBraided_μ_f, Center.ofBraided_map_f, hβ] at h1
    have h2 : (β_ X Y).hom = (β_ Y X).inv :=
      (Category.id_comp _).symm.trans (h1.trans (Category.comp_id _))
    rw [h2, Iso.inv_hom_id]

end CentralFunctor

end CategoryTheory
