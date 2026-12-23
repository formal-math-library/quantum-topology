/-
In the additive envelope of the partition category the complement of the trivial summand of the
generating object has no image, in terms of the partition basis of the envelope.
-/
import Canon.Lemmas.CategoryTheory.DeligneEnvelope.Envelope
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Model
import Canon.Lemmas.CategoryTheory.PartitionDiagram.NoSplit

/-!
# The additive envelope of the partition category is not idempotent complete

For `t ≠ 0`, the idempotent `𝟙 - t⁻¹ • b`, for `b` the basis vector of the diagram `⊥ : [1] → [1]`
(the composite `V ⟶ 𝟙 ⟶ V`), of the image of the generating object in the additive envelope
`Mat_ (DeligneCategory.Pre k t)` has no image there:
`DeligneCategory.Pre.not_exists_split_mapTensorPowBasis`. In the Karoubi envelope it has one, the
analogue of the standard representation of a symmetric group.
-/

open CategoryTheory MonoidalCategory

universe u

namespace CategoryTheory.DeligneCategory.Pre

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embedding_linear

variable {k : Type u} [Field k] {t : k}

/-- For `t ≠ 0` the idempotent `𝟙 - t⁻¹ • b⊥` of the image of the generating object has no image
in the additive envelope of the partition category. -/
theorem not_exists_split_mapTensorPowBasis (ht : t ≠ 0) :
    ¬ ∃ (X : Mat_ (DeligneCategory.Pre k t))
        (i : X ⟶ tensorPow ((Mat_.embedding (DeligneCategory.Pre k t)).obj (V k t)) 1)
        (r : tensorPow ((Mat_.embedding (DeligneCategory.Pre k t)).obj (V k t)) 1 ⟶ X),
      i ≫ r = 𝟙 X ∧
        r ≫ i = 𝟙 (tensorPow ((Mat_.embedding (DeligneCategory.Pre k t)).obj (V k t)) 1) -
          t⁻¹ • (Mat_.embedding (DeligneCategory.Pre k t)).mapTensorPowBasis (basis k t) 1 1 ⊥ := by
  rintro ⟨X, i, r, h₁, h₂⟩
  rw [← Functor.mapTensorPow_id_sub_smul] at h₂
  obtain ⟨X, i, r, h₁, h₂⟩ :=
    Functor.exists_split_map_of_exists_split_mapTensorPow _ _ ⟨X, i, r, h₁, h₂⟩
  refine not_exists_split_single_bot ht
    ⟨X, i ≫ (Mat_.embedding _).map (eqToHom (tensorPow_V k t 1)),
      (Mat_.embedding _).map (eqToHom (tensorPow_V k t 1).symm) ≫ r, ?_, ?_⟩
  · rw [Category.assoc, ← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl, Functor.map_id,
      Category.id_comp, h₁]
  · rw [Category.assoc, reassoc_of% h₂, ← Functor.map_comp, ← Functor.map_comp, basis_apply]
    congr 1
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
      Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id]

end CategoryTheory.DeligneCategory.Pre
