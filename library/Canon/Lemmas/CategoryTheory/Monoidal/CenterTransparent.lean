/-
The two embeddings of a braided category in its Drinfeld centre agree on the Müger centre.
-/
import Canon.CategoryTheory.Monoidal.Fusion.CategoryOver
import Canon.Lemmas.CategoryTheory.Monoidal.CenterEqToHom

/-!
# The two embeddings of a braided category in its centre, on transparent objects

A braided category `C` embeds in its Drinfeld centre by `X ↦ (X, c_{X,-})` (Mathlib's
`Center.ofBraided`) and by `X ↦ (X, c_{-,X}⁻¹)` (`Center.ofReverseBraided`).  On a transparent
object `X`, one with `c_{Y,X} ∘ c_{X,Y} = id` for all `Y`, the two half-braidings are equal, so
the two objects of the centre are equal.

## Main statements

* `Functor.Monoidal.eq_of_ε_μ`: a monoidal structure on a functor is determined by its unit
  and tensor comparison maps.
* `Center.ofBraided_obj_eq`, `Center.comp_ofBraided_eq`: the two embeddings agree on transparent
  objects, and a functor with transparent values has the same composite with both.
* `Center.comp_ofBraided_monoidal_heq`: for a monoidal functor, the monoidal structures of the
  two composites correspond.
* `FusionCategoryOverSymmetric.eq_of_ofBraided`: a braided fusion category over `E` gives the
  same fusion category over `E` through either embedding.
-/

universe w v u v₁ u₁ v₂ u₂

namespace CategoryTheory

open MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- Two monoidal structures on a functor with the same unit and tensor comparison maps are
equal. -/
theorem Functor.Monoidal.eq_of_ε_μ {F : C ⥤ D} (m₁ m₂ : F.Monoidal)
    (hε : @ε _ _ _ _ _ _ F m₁.toLaxMonoidal = @ε _ _ _ _ _ _ F m₂.toLaxMonoidal)
    (hμ : ∀ X Y, @μ _ _ _ _ _ _ F m₁.toLaxMonoidal X Y = @μ _ _ _ _ _ _ F m₂.toLaxMonoidal X Y) :
    m₁ = m₂ := by
  obtain @⟨⟨ε₁, μ₁, _, _, _, _, _⟩, ⟨η₁, δ₁, _, _, _, _, _⟩, h₁, h₂, h₃, h₄⟩ := m₁
  obtain @⟨⟨ε₂, μ₂, _, _, _, _, _⟩, ⟨η₂, δ₂, _, _, _, _, _⟩, k₁, k₂, k₃, k₄⟩ := m₂
  dsimp only at hε hμ h₁ h₂ h₃ h₄ k₁ k₂ k₃ k₄
  obtain rfl : ε₁ = ε₂ := hε
  obtain rfl : μ₁ = μ₂ := funext fun X => funext fun Y => hμ X Y
  obtain rfl : η₁ = η₂ := by
    calc η₁ = η₁ ≫ ε₁ ≫ η₂ := by rw [k₁, Category.comp_id]
      _ = η₂ := by rw [← Category.assoc, h₂, Category.id_comp]
  obtain rfl : δ₁ = δ₂ := funext fun X => funext fun Y => by
    calc δ₁ X Y = δ₁ X Y ≫ μ₁ X Y ≫ δ₂ X Y := by rw [k₃, Category.comp_id]
      _ = δ₂ X Y := by rw [← Category.assoc, h₄, Category.id_comp]
  rfl

/-- Monoidal structures on two equal functors whose unit and tensor comparison maps correspond
under the equality are heterogeneously equal. -/
theorem Functor.Monoidal.heq_of_eq {F₁ F₂ : C ⥤ D} (h : F₁ = F₂) (m₁ : F₁.Monoidal)
    (m₂ : F₂.Monoidal)
    (hε : @ε _ _ _ _ _ _ F₁ m₁.toLaxMonoidal ≫ eqToHom (by rw [h]) =
      @ε _ _ _ _ _ _ F₂ m₂.toLaxMonoidal)
    (hμ : ∀ X Y, @μ _ _ _ _ _ _ F₁ m₁.toLaxMonoidal X Y ≫ eqToHom (by rw [h]) =
      eqToHom (by rw [h]) ≫ @μ _ _ _ _ _ _ F₂ m₂.toLaxMonoidal X Y) : HEq m₁ m₂ := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hε hμ
  obtain rfl := Functor.Monoidal.eq_of_ε_μ m₁ m₂ hε hμ
  rfl

/-- Braided structures on two equal functors with heterogeneously equal monoidal structures are
heterogeneously equal. -/
theorem Functor.Braided.heq_of_toMonoidal [BraidedCategory C] [BraidedCategory D] {F₁ F₂ : C ⥤ D}
    (h : F₁ = F₂) (b₁ : F₁.Braided) (b₂ : F₂.Braided) (hm : HEq b₁.toMonoidal b₂.toMonoidal) :
    HEq b₁ b₂ := by
  subst h
  obtain @⟨m₁, p₁⟩ := b₁
  obtain @⟨m₂, p₂⟩ := b₂
  obtain rfl : m₁ = m₂ := eq_of_heq hm
  rfl

end Monoidal

section Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [BraidedCategory C]

/-- On a transparent object the two embeddings of a braided category in its centre agree:
`(X, c_{X,-}) = (X, c_{-,X}⁻¹)`. -/
theorem Center.ofBraided_obj_eq {X : C} (hX : BraidedCategory.IsTransparent X) :
    (Center.ofBraided C).obj X = (Center.ofReverseBraided C).obj X := by
  have key : ∀ h₁ h₂ : HalfBraiding X, h₁.β = h₂.β → h₁ = h₂ := by
    rintro ⟨β₁, _, _⟩ ⟨β₂, _, _⟩ h
    obtain rfl : β₁ = β₂ := h
    rfl
  refine Sigma.ext rfl (heq_of_eq (key _ _ (funext fun Y => Iso.ext ?_)))
  change (β_ X Y).hom = (β_ Y X).inv
  rw [← cancel_mono (β_ Y X).hom, Iso.inv_hom_id]
  exact hX Y

/-- A functor with transparent values has the same composite with the two embeddings of a
braided category in its centre. -/
theorem Center.comp_ofBraided_eq {E : Type u₁} [Category.{v₁} E] (T : E ⥤ C)
    (hT : ∀ X, BraidedCategory.IsTransparent (T.obj X)) :
    T ⋙ Center.ofBraided C = T ⋙ Center.ofReverseBraided C := by
  refine Functor.ext (fun X => Center.ofBraided_obj_eq (hT X)) fun X Y f => ?_
  apply Center.ext
  simp only [Center.comp_f, Center.eqToHom_f]
  change T.map f = eqToHom (rfl : T.obj X = T.obj X) ≫ T.map f ≫ eqToHom (rfl : T.obj Y = T.obj Y)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- For a monoidal functor with transparent values, the monoidal structures of its composites
with the two embeddings of a braided category in its centre correspond. -/
theorem Center.comp_ofBraided_monoidal_heq {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
    (T : E ⥤ C) [T.Monoidal] (hT : ∀ X, BraidedCategory.IsTransparent (T.obj X)) :
    HEq (inferInstance : (T ⋙ Center.ofBraided C).Monoidal)
      (inferInstance : (T ⋙ Center.ofReverseBraided C).Monoidal) := by
  have key : ∀ {A B : C} (f g : A ⟶ B) (p : A = A) (q : B = B), f = g →
      f ≫ eqToHom q = eqToHom p ≫ g := fun f g p q h => by
    rw [h, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Functor.Monoidal.heq_of_eq (Center.comp_ofBraided_eq T hT) _ _ ?_ fun X Y => ?_
  · apply Center.ext
    simp only [Center.comp_f, Center.eqToHom_f]
    exact (key _ _ rfl _ rfl).trans (Category.id_comp _)
  · apply Center.ext
    simp only [Center.comp_f, Center.eqToHom_f]
    exact key _ _ _ _ rfl

end Center

section Over

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [HasFiniteBiproducts E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]

/-- Two structures of fusion category over `E` on `C` with the same functor to the centre and
corresponding braided structures on it are equal. -/
theorem FusionCategoryOverSymmetric.eq_of_toFunctor_eq (T₁ T₂ : FusionCategoryOverSymmetric k E C)
    (h : T₁.toFunctor = T₂.toFunctor) (hb : HEq T₁.braided T₂.braided) : T₁ = T₂ := by
  obtain @⟨⟨F₁, b₁⟩, a₁, l₁⟩ := T₁
  obtain @⟨⟨F₂, b₂⟩, a₂, l₂⟩ := T₂
  dsimp only at h hb
  subst h
  obtain rfl := eq_of_heq hb
  rfl

variable [BraidedCategory C]

/-- A braided fusion category over `E` gives the same structure of fusion category over `E`
through either embedding of `C` in its centre, `X ↦ (X, c_{X,-})` or `X ↦ (X, c_{-,X}⁻¹)`: the
image of `E` lies in the Müger centre, on which the two half-braidings agree. -/
theorem FusionCategoryOverSymmetric.eq_of_ofBraided (B : BraidedCategoryOver k E C)
    (T₁ T₂ : FusionCategoryOverSymmetric k E C)
    (h₁ : T₁.toFunctor = B.toFunctor ⋙ Center.ofBraided C)
    (h₂ : T₂.toFunctor = B.toFunctor ⋙ Center.ofReverseBraided C)
    (m₁ : HEq T₁.braided.toMonoidal
      (inferInstance : (B.toFunctor ⋙ Center.ofBraided C).Monoidal))
    (m₂ : HEq T₂.braided.toMonoidal
      (inferInstance : (B.toFunctor ⋙ Center.ofReverseBraided C).Monoidal)) : T₁ = T₂ := by
  have hF : T₁.toFunctor = T₂.toFunctor :=
    h₁.trans ((Center.comp_ofBraided_eq _ B.obj_mem_mugerCenter).trans h₂.symm)
  let _ : BraidedCategory (Center C) := reverseBraiding (Center C)
  exact FusionCategoryOverSymmetric.eq_of_toFunctor_eq T₁ T₂ hF
    (Functor.Braided.heq_of_toMonoidal hF _ _ (m₁.trans
      ((Center.comp_ofBraided_monoidal_heq B.toFunctor B.obj_mem_mugerCenter).trans m₂.symm)))

end Over

end CategoryTheory
