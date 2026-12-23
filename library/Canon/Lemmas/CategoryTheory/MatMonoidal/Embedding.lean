/-
The tensor product of the additive envelope of a linear monoidal category is linear, and the
embedding is a linear monoidal (braided) functor.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Braided
import Canon.Lemmas.TensorCat.MatCompletion
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The embedding into the additive envelope is linear, monoidal and braided

Let `C` be a monoidal preadditive category and `Mat_ C` its additive envelope, with the tensor
product of families. The embedding `C ⥤ Mat_ C` sends an object to the one-member family. It is
monoidal: the unit of `Mat_ C` is the image of the unit, and the tensor product of the images of
`X` and `Y` is the family `X ⊗ Y` indexed by `PUnit × PUnit`, which the monomial isomorphism of
the map to `PUnit` identifies with the image of `X ⊗ Y`. When `C` is braided the embedding is
braided, and when `C` is linear over a commutative ring the embedding is linear and the tensor
product of `Mat_ C` is linear in each variable.
-/

open CategoryTheory MonoidalCategory
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear

universe w v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The tensor product of the additive envelope is linear in each variable when that of the
category is. -/
theorem monoidalLinear_envelope (k : Type w) [CommRing k] [Linear k C] [MonoidalLinear k C] :
    MonoidalLinear k (Mat_ C) where
  whiskerLeft_smul M N K r f := by
    ext p q
    change (𝟙 M : M ⟶ M) p.1 q.1 ⊗ₘ (r • f p.2 q.2) =
      r • ((𝟙 M : M ⟶ M) p.1 q.1 ⊗ₘ f p.2 q.2)
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  smul_whiskerRight r N K f M := by
    ext p q
    change (r • f p.1 q.1) ⊗ₘ (𝟙 M : M ⟶ M) p.2 q.2 =
      r • (f p.1 q.1 ⊗ₘ (𝟙 M : M ⟶ M) p.2 q.2)
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The embedding into the additive envelope is linear. -/
theorem embedding_linear (k : Type w) [CommRing k] [Linear k C] : (Mat_.embedding C).Linear k where
  map_smul f r := by
    ext ⟨⟩ ⟨⟩
    rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- A composite of matrices through a family with a single index `j` has the entries
`f i j ≫ g j l`. -/
theorem comp_apply_of_forall_index_eq {M N K : Mat_ C} (f : M ⟶ N) (g : N ⟶ K) (i : M.ι)
    (j : N.ι) (hj : ∀ j', j' = j) (l : K.ι) : (f ≫ g) i l = f i j ≫ g j l := by
  rw [comp_apply]
  exact Fintype.sum_eq_single j fun j' h => absurd (hj j') h

omit [MonoidalPreadditive C] in
/-- The entry of the associator of families on the graph of the associativity bijection. -/
theorem associator_hom_apply_self (M N K : Mat_ C) (p : (M.ι × N.ι) × K.ι) :
    (α_ M N K).hom p (p.1.1, (p.1.2, p.2)) = (α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)).hom :=
  mono_apply_self (M := tensorObj (tensorObj M N) K) (N := tensorObj M (tensorObj N K))
    (fun p => (p.1.1, (p.1.2, p.2))) (fun p => (α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)).hom) p

omit [MonoidalPreadditive C] in
/-- The entry of the left unitor of families on the graph of the second projection. -/
theorem leftUnitor_hom_apply_self (M : Mat_ C) (p : PUnit × M.ι) :
    (λ_ M).hom p p.2 = (λ_ (M.X p.2)).hom :=
  mono_apply_self (M := tensorObj unitSingle M) (N := M) (fun p => p.2)
    (fun p => (λ_ (M.X p.2)).hom) p

omit [MonoidalPreadditive C] in
/-- The entry of the right unitor of families on the graph of the first projection. -/
theorem rightUnitor_hom_apply_self (M : Mat_ C) (p : M.ι × PUnit) :
    (ρ_ M).hom p p.1 = (ρ_ (M.X p.1)).hom :=
  mono_apply_self (M := tensorObj M unitSingle) (N := M) (fun p => p.1)
    (fun p => (ρ_ (M.X p.1)).hom) p

omit [MonoidalPreadditive C] in
/-- The entry of the braiding of families on the graph of the exchange of the indices. -/
theorem braiding_hom_apply_self [BraidedCategory C] (M N : Mat_ C) (p : M.ι × N.ι) :
    (braiding M N).hom p (p.2, p.1) = (β_ (M.X p.1) (N.X p.2)).hom :=
  mono_apply_self (M := tensorObj M N) (N := tensorObj N M) (fun p => (p.2, p.1))
    (fun p => (β_ (M.X p.1) (N.X p.2)).hom) p

omit [MonoidalPreadditive C] in
/-- The tensor product of the images of two objects under the embedding is isomorphic to the
image of their tensor product: the monomial isomorphism of the map `PUnit × PUnit → PUnit` with
identity entries. -/
noncomputable def embeddingTensorIso (X Y : C) :
    (Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y ≅ (Mat_.embedding C).obj (X ⊗ Y) :=
  monoIso (M := tensorObj ((Mat_.embedding C).obj X) ((Mat_.embedding C).obj Y))
    (N := (Mat_.embedding C).obj (X ⊗ Y)) (fun _ => PUnit.unit)
    (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => 𝟙 (X ⊗ Y)) (fun _ => 𝟙 (X ⊗ Y))
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Category.comp_id _)⟩)
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Category.comp_id _)⟩)

omit [MonoidalPreadditive C] in
/-- The entry of the comparison isomorphism of the embedding is the identity. -/
theorem embeddingTensorIso_hom_apply (X Y : C) (p : PUnit × PUnit) (q : PUnit) :
    (embeddingTensorIso X Y).hom p q = 𝟙 (X ⊗ Y) :=
  mono_apply_self (M := tensorObj ((Mat_.embedding C).obj X) ((Mat_.embedding C).obj Y))
    (N := (Mat_.embedding C).obj (X ⊗ Y)) (fun _ => PUnit.unit) (fun _ => 𝟙 (X ⊗ Y)) p

/-- The embedding into the additive envelope is monoidal. -/
@[instance_reducible]
noncomputable def embeddingFunctorMonoidal : (Mat_.embedding C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := embeddingTensorIso
      μIso_hom_natural_left := by
        intro X Y f X'
        ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
        refine (comp_apply_of_forall_index_eq _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl)
          _).trans ?_
        refine Eq.trans ?_ (comp_apply_of_forall_index_eq _ _ _ PUnit.unit (fun _ => rfl)
          _).symm
        refine (congrArg₂ (· ≫ ·) (whiskerRight_apply_self _ _ _ _ _)
          (embeddingTensorIso_hom_apply _ _ _ _)).trans ?_
        refine Eq.trans ?_ (congrArg (· ≫ _) (embeddingTensorIso_hom_apply _ _ _ _)).symm
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := by
        intro X Y X' f
        ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
        refine (comp_apply_of_forall_index_eq _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl)
          _).trans ?_
        refine Eq.trans ?_ (comp_apply_of_forall_index_eq _ _ _ PUnit.unit (fun _ => rfl)
          _).symm
        refine (congrArg₂ (· ≫ ·) (whiskerLeft_apply_self _ _ _ _ _)
          (embeddingTensorIso_hom_apply _ _ _ _)).trans ?_
        refine Eq.trans ?_ (congrArg (· ≫ _) (embeddingTensorIso_hom_apply _ _ _ _)).symm
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := by
        intro X Y Z
        ext ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ ⟨⟩
        refine (comp_apply_of_forall_index_eq _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl)
          _).trans ?_
        refine Eq.trans ?_ (comp_apply_of_forall_index_eq _ _ _
          (PUnit.unit, (PUnit.unit, PUnit.unit)) (fun _ => rfl) _).symm
        refine (congrArg₂ (· ≫ ·)
          ((whiskerRight_apply_self _ _ _ _ _).trans
            (congrArg (· ▷ Z) (embeddingTensorIso_hom_apply _ _ _ _)))
          ((comp_apply_of_forall_index_eq _ _ _ PUnit.unit (fun _ => rfl) _).trans
            (congrArg (· ≫ _) (embeddingTensorIso_hom_apply _ _ _ _)))).trans ?_
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
          (associator_hom_apply_self _ _ _ _)
          ((comp_apply_of_forall_index_eq _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl) _).trans
            (congrArg₂ (· ≫ ·)
              ((whiskerLeft_apply_self _ _ _ _ _).trans
                (congrArg (X ◁ ·) (embeddingTensorIso_hom_apply _ _ _ _)))
              (embeddingTensorIso_hom_apply _ _ _ _)))).symm
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z)
        simp
      left_unitality := by
        intro X
        ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
        refine (leftUnitor_hom_apply_self ((Mat_.embedding C).obj X)
          (PUnit.unit, PUnit.unit)).trans ?_
        refine Eq.trans ?_ (comp_apply_of_forall_index_eq _ _ _ (PUnit.unit, PUnit.unit)
          (fun _ => rfl) _).symm
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
          ((whiskerRight_apply_self _ _ _ _ _).trans
            (congrArg (· ▷ X) (id_tensorUnit_apply _ _)))
          ((comp_apply_of_forall_index_eq _ _ _ PUnit.unit (fun _ => rfl) _).trans
            (congrArg (· ≫ _) (embeddingTensorIso_hom_apply _ _ _ _)))).symm
        change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom
        simp
      right_unitality := by
        intro X
        ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
        refine (rightUnitor_hom_apply_self ((Mat_.embedding C).obj X)
          (PUnit.unit, PUnit.unit)).trans ?_
        refine Eq.trans ?_ (comp_apply_of_forall_index_eq _ _ _ (PUnit.unit, PUnit.unit)
          (fun _ => rfl) _).symm
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
          ((whiskerLeft_apply_self _ _ _ _ _).trans
            (congrArg (X ◁ ·) (id_tensorUnit_apply _ _)))
          ((comp_apply_of_forall_index_eq _ _ _ PUnit.unit (fun _ => rfl) _).trans
            (congrArg (· ≫ _) (embeddingTensorIso_hom_apply _ _ _ _)))).symm
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom
        simp }

attribute [local instance] embeddingFunctorMonoidal

/-- The embedding into the additive envelope of a braided category is braided. -/
@[instance_reducible]
noncomputable def embeddingBraided [BraidedCategory C] : (Mat_.embedding C).Braided where
  braided X Y := by
    change (embeddingTensorIso X Y).hom ≫ (Mat_.embedding C).map (β_ X Y).hom =
      (β_ ((Mat_.embedding C).obj X) ((Mat_.embedding C).obj Y)).hom ≫
        (embeddingTensorIso Y X).hom
    ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
    refine (comp_apply_of_forall_index_eq _ _ _ PUnit.unit (fun _ => rfl) _).trans ?_
    refine Eq.trans ?_ (comp_apply_of_forall_index_eq _ _ _ (PUnit.unit, PUnit.unit)
      (fun _ => rfl) _).symm
    refine (congrArg (· ≫ _) (embeddingTensorIso_hom_apply _ _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
      (braiding_hom_apply_self ((Mat_.embedding C).obj X) ((Mat_.embedding C).obj Y)
        (PUnit.unit, PUnit.unit))
      (embeddingTensorIso_hom_apply _ _ _ _)).symm
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X)
    simp

end CategoryTheory.Mat_
