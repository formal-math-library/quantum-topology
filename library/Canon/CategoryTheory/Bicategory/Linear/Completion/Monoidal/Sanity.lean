import Canon.CategoryTheory.Bicategory.Linear.Completion.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.NormNum

universe v u

namespace CompletionMonoidalSanity

open CategoryTheory MonoidalCategory

section Printed

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The additive (biproduct) completion `Mat_ A` of a preadditive category `A` (Müger, p. 6):
the embedding `A ⥤ Mat_ A` is full and faithful, and `Mat_ A` has finite biproducts.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_full_faithful_hasFiniteBiproducts :
    Limits.HasFiniteBiproducts (Mat_ C) ∧ (Mat_.embedding C).Full ∧ (Mat_.embedding C).Faithful :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- For a monoidal preadditive category `A`, the embedding `A ⥤ Mat_ A` is a monoidal functor
that is full and faithful (Müger, p. 6), so `[X] ⊗ [Y] ≅ [X ⊗ Y]` and `𝟙_ (Mat_ A) ≅ [𝟙_ A]`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_monoidal_full_faithful (X Y : C) :
    Nonempty ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y ≅
        (Mat_.embedding C).obj (X ⊗ Y)) ∧
      Nonempty (𝟙_ (Mat_ C) ≅ (Mat_.embedding C).obj (𝟙_ C)) ∧
      (Mat_.embedding C).Full ∧ (Mat_.embedding C).Faithful :=
  ⟨⟨Functor.Monoidal.μIso _ X Y⟩, ⟨Functor.Monoidal.εIso _⟩, inferInstance, inferInstance⟩

end Printed

section Transport

open scoped CategoryTheory.Obj

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The monoid object `𝟙_ A` (multiplication `λ_ (𝟙_ A)`) carried by the monoidal embedding to
`Mat_ A`: the multiplication of `[𝟙_ A]` is the one-by-one matrix with entry `λ_ (𝟙_ A)`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem mul_embedding_unit_apply (i : PUnit × PUnit) (j : PUnit) :
    (MonObj.mul : (Mat_.embedding C).obj (𝟙_ C) ⊗ (Mat_.embedding C).obj (𝟙_ C) ⟶
      (Mat_.embedding C).obj (𝟙_ C)) i j = (λ_ (𝟙_ C)).hom := by
  erw [Functor.obj.μ_def, Mat_.comp_apply_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl)]
  exact Category.id_comp _

/-- The unit of the monoid `[𝟙_ A]` in `Mat_ A` is the one-by-one matrix with entry `𝟙 (𝟙_ A)`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem one_embedding_unit_apply (i : Unit) (j : PUnit) :
    (MonObj.one : 𝟙_ (Mat_ C) ⟶ (Mat_.embedding C).obj (𝟙_ C)) i j = 𝟙 (𝟙_ C) := by
  erw [Functor.obj.η_def, Mat_.comp_apply_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl)]
  exact Category.id_comp _

end Transport

section Rational

open scoped CategoryTheory.Obj

/-- The left unitor of `𝟙_ (ModuleCat ℚ) = ℚ` is not its own negative (it sends `1 ⊗ 1` to `1`).
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem leftUnitor_ne_neg :
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≠ -(λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  intro h
  have h1 := congrArg (fun f => f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) h
  simp at h1
  norm_num at h1

/-- The identity of `𝟙_ (ModuleCat ℚ) = ℚ` is not its own negative.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem id_unit_ne_neg : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ≠ -𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  intro h
  have h1 := congrArg (fun f => f.hom (1 : ℚ)) h
  simp at h1
  norm_num at h1

/-- Over `A = ModuleCat ℚ`, the multiplication of the image of the monoid `𝟙_ A` has entry
`λ_ (𝟙_ A)`, not `-λ_ (𝟙_ A)`: this fails for the twisted monoidal structure on the embedding with
`ε = -𝟙` and `μ = -𝟙`, which satisfies the same axioms.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem mul_embedding_unit_ne_neg_rat :
    (MonObj.mul : (Mat_.embedding (ModuleCat.{0} ℚ)).obj (𝟙_ _) ⊗
        (Mat_.embedding (ModuleCat.{0} ℚ)).obj (𝟙_ _) ⟶
      (Mat_.embedding (ModuleCat.{0} ℚ)).obj (𝟙_ _)) (PUnit.unit, PUnit.unit) PUnit.unit ≠
      -(λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  intro h
  exact leftUnitor_ne_neg ((mul_embedding_unit_apply _ _).symm.trans h)

/-- Over `A = ModuleCat ℚ`, the unit morphism `ε` of the embedding has entry `𝟙`, not `-𝟙`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem ε_embedding_ne_neg_rat :
    (Functor.LaxMonoidal.ε (Mat_.embedding (ModuleCat.{0} ℚ)) : Mat_.Hom _ _) () PUnit.unit ≠
      -𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  intro h
  exact id_unit_ne_neg ((Mat_.embedding_ε_apply _ _).symm.trans h)

/-- Over `A = ModuleCat ℚ`, the unit isomorphism of the structure data `embeddingCoreMonoidal`
has entry `𝟙`, not `-𝟙` (the twisted structure with `ε = -𝟙`, `μ = -𝟙` is not the one chosen).
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem εIso_embeddingCoreMonoidal_ne_neg_rat :
    ((Mat_.embeddingCoreMonoidal (ModuleCat.{0} ℚ)).εIso.hom : Mat_.Hom _ _) () PUnit.unit ≠
      -𝟙 (𝟙_ (ModuleCat.{0} ℚ)) :=
  id_unit_ne_neg

end Rational

end CompletionMonoidalSanity
