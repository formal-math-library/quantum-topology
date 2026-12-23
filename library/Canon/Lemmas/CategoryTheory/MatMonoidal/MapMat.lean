/-
The functor induced on additive envelopes by a (braided) monoidal additive functor is (braided)
monoidal.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding

/-!
# The functor on additive envelopes induced by a monoidal functor

Let `F : C ⥤ D` be an additive monoidal functor between monoidal preadditive categories. The
functor `F.mapMat_ : Mat_ C ⥤ Mat_ D` applies `F` to the members of a family and to the entries
of a matrix. For the tensor product of families it is monoidal: its tensorator at the families
`(X i)` and `(Y j)` is the diagonal matrix of the tensorators `F (X i) ⊗ F (Y j) ≅ F (X i ⊗ Y j)`
of `F`, and its unit comparison is the unit comparison of `F`. When `F` is braided, so is
`F.mapMat_`; when `F` is linear, so is `F.mapMat_`.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear

universe w v u₁ u₂

namespace CategoryTheory.Mat_

section Basic

variable {C : Type u₁} [Category.{v} C] [Preadditive C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- The induced functor on additive envelopes carries a monomial morphism to the monomial
morphism of the images of its components. -/
theorem mapMat_map_mono {M N : Mat_ C} (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) :
    F.mapMat_.map (mono e φ) =
      mono (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) e fun i => F.map (φ i) := by
  refine funext fun (i : M.ι) => funext fun (j : N.ι) => ?_
  change F.map (mono e φ i j) = _
  by_cases h : e i = j
  · subst h
    rw [mono_apply_self]
    exact (mono_apply_self (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) e
      (fun i => F.map (φ i)) i).symm
  · rw [mono_apply_of_ne e φ h, F.map_zero]
    exact (mono_apply_of_ne (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) e _ h).symm

instance mapMat_additive : F.mapMat_.Additive where
  map_add {M N f g} := by
    ext i j
    exact F.map_add

instance mapMat_linear (k : Type w) [CommRing k] [Linear k C] [Linear k D] [F.Linear k] :
    F.mapMat_.Linear k where
  map_smul {M N} f r := by
    refine funext fun (i : M.ι) => funext fun (j : N.ι) => ?_
    change F.map (r • f i j) = r • F.map (f i j)
    exact F.map_smul _ _

end Basic

section Monoidal

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]

/-- The tensorator of the induced functor on additive envelopes: the diagonal matrix of the
tensorators of the functor. -/
noncomputable def mapMatTensorIso (M N : Mat_ C) :
    F.mapMat_.obj M ⊗ F.mapMat_.obj N ≅ F.mapMat_.obj (M ⊗ N) :=
  monoIso (M := tensorObj (F.mapMat_.obj M) (F.mapMat_.obj N))
    (N := F.mapMat_.obj (tensorObj M N)) id id
    (fun p => μ F (M.X p.1) (N.X p.2)) (fun p => δ F (M.X p.1) (N.X p.2))
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Functor.Monoidal.μ_δ F _ _)⟩)
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Functor.Monoidal.δ_μ F _ _)⟩)

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
/-- The tensorator of the induced functor is the monomial morphism of the tensorators of the
functor. -/
theorem mapMatTensorIso_hom_def (M N : Mat_ C) :
    (mapMatTensorIso F M N).hom =
      mono (M := tensorObj (F.mapMat_.obj M) (F.mapMat_.obj N))
        (N := F.mapMat_.obj (tensorObj M N)) id fun p => μ F (M.X p.1) (N.X p.2) :=
  rfl

/-- The unit comparison of the induced functor on additive envelopes: the unit comparison of
the functor. -/
noncomputable def mapMatUnitIso : 𝟙_ (Mat_ D) ≅ F.mapMat_.obj (𝟙_ (Mat_ C)) :=
  monoIso (M := (unitSingle : Mat_ D)) (N := F.mapMat_.obj (unitSingle : Mat_ C)) id id
    (fun _ => ε F) (fun _ => η F)
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Functor.Monoidal.ε_η F)⟩)
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Functor.Monoidal.η_ε F)⟩)

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
/-- The unit comparison of the induced functor is the monomial morphism of the unit comparison of
the functor. -/
theorem mapMatUnitIso_hom_def :
    (mapMatUnitIso F).hom =
      mono (M := (unitSingle : Mat_ D)) (N := F.mapMat_.obj (unitSingle : Mat_ C)) id
        fun _ => ε F :=
  rfl

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
/-- The tensorators of the induced functor are natural in both families. -/
theorem mapMatTensorIso_hom_natural {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') :
    (F.mapMat_.map f ⊗ₘ F.mapMat_.map g) ≫ (mapMatTensorIso F M' N').hom =
      (mapMatTensorIso F M N).hom ≫ F.mapMat_.map (f ⊗ₘ g) := by
  ext p q
  refine (comp_mono_apply (M := tensorObj (F.mapMat_.obj M') (F.mapMat_.obj N'))
    (N := F.mapMat_.obj (tensorObj M' N')) _ id Function.injective_id _ p q).trans ?_
  refine Eq.trans ?_ (mono_comp_apply (M := tensorObj (F.mapMat_.obj M) (F.mapMat_.obj N))
    (N := F.mapMat_.obj (tensorObj M N)) id _ _ p q).symm
  exact μ_natural F (f p.1 q.1) (g p.2 q.2)

/-- The induced functor on additive envelopes is monoidal. -/
@[instance_reducible]
noncomputable def mapMatMonoidal : F.mapMat_.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mapMatUnitIso F
      μIso := mapMatTensorIso F
      μIso_hom_natural_left := by
        intro M M' f N
        have h := mapMatTensorIso_hom_natural F f (𝟙 N)
        rw [F.mapMat_.map_id] at h
        exact h
      μIso_hom_natural_right := by
        intro N N' M g
        have h := mapMatTensorIso_hom_natural F (𝟙 M) g
        rw [F.mapMat_.map_id] at h
        exact h
      associativity := by
        intro M N K
        rw [associator_hom_def, associator_hom_def, mapMat_map_mono, whiskerRight_def,
          whiskerLeft_def, id_eq_mono, id_eq_mono, mapMatTensorIso_hom_def,
          mapMatTensorIso_hom_def, mapMatTensorIso_hom_def, mapMatTensorIso_hom_def]
        erw [tensorHom_mono, tensorHom_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
          mono_comp_mono]
        refine mono_congr fun p => ⟨rfl, ?_⟩
        change ((μ F (M.X p.1.1) (N.X p.1.2) ⊗ₘ 𝟙 (F.obj (K.X p.2))) ≫
            μ F (M.X p.1.1 ⊗ N.X p.1.2) (K.X p.2) ≫
              F.map (α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)).hom) ≫ 𝟙 _ =
          (α_ (F.obj (M.X p.1.1)) (F.obj (N.X p.1.2)) (F.obj (K.X p.2))).hom ≫
            (𝟙 (F.obj (M.X p.1.1)) ⊗ₘ μ F (N.X p.1.2) (K.X p.2)) ≫
              μ F (M.X p.1.1) (N.X p.1.2 ⊗ K.X p.2)
        rw [Category.comp_id, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
        exact Functor.LaxMonoidal.associativity F _ _ _
      left_unitality := by
        intro M
        rw [leftUnitor_hom_def, leftUnitor_hom_def, mapMat_map_mono, whiskerRight_def,
          id_eq_mono, mapMatTensorIso_hom_def, mapMatUnitIso_hom_def]
        erw [tensorHom_mono, mono_comp_mono, mono_comp_mono]
        refine mono_congr fun p => ⟨rfl, ?_⟩
        change (λ_ (F.obj (M.X p.2))).hom ≫ 𝟙 _ =
          (ε F ⊗ₘ 𝟙 (F.obj (M.X p.2))) ≫ μ F (𝟙_ C) (M.X p.2) ≫ F.map (λ_ (M.X p.2)).hom
        rw [Category.comp_id, MonoidalCategory.tensorHom_id]
        exact Functor.LaxMonoidal.left_unitality F _
      right_unitality := by
        intro M
        rw [rightUnitor_hom_def, rightUnitor_hom_def, mapMat_map_mono, whiskerLeft_def,
          id_eq_mono, mapMatTensorIso_hom_def, mapMatUnitIso_hom_def]
        erw [tensorHom_mono, mono_comp_mono, mono_comp_mono]
        refine mono_congr fun p => ⟨rfl, ?_⟩
        change (ρ_ (F.obj (M.X p.1))).hom ≫ 𝟙 _ =
          (𝟙 (F.obj (M.X p.1)) ⊗ₘ ε F) ≫ μ F (M.X p.1) (𝟙_ C) ≫ F.map (ρ_ (M.X p.1)).hom
        rw [Category.comp_id, MonoidalCategory.id_tensorHom]
        exact Functor.LaxMonoidal.right_unitality F _ }

end Monoidal

section Braided

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
  [BraidedCategory D] (F : C ⥤ D) [F.Additive] [F.Braided]

attribute [local instance] mapMatMonoidal

/-- The induced functor on additive envelopes of a braided functor is braided. -/
@[instance_reducible]
noncomputable def mapMatBraided : F.mapMat_.Braided where
  braided M N := by
    change (mapMatTensorIso F M N).hom ≫ F.mapMat_.map (braiding M N).hom =
      (braiding (F.mapMat_.obj M) (F.mapMat_.obj N)).hom ≫ (mapMatTensorIso F N M).hom
    rw [braiding_hom_def, braiding_hom_def, mapMat_map_mono, mapMatTensorIso_hom_def,
      mapMatTensorIso_hom_def]
    erw [mono_comp_mono, mono_comp_mono]
    refine mono_congr fun p => ⟨rfl, ?_⟩
    change (μ F (M.X p.1) (N.X p.2) ≫ F.map (β_ (M.X p.1) (N.X p.2)).hom) ≫ 𝟙 _ =
      (β_ (F.obj (M.X p.1)) (F.obj (N.X p.2))).hom ≫ μ F (N.X p.2) (M.X p.1)
    rw [Category.comp_id]
    exact Functor.Braided.braided (F := F) _ _

end Braided

end CategoryTheory.Mat_
