import Canon.Lemmas.CategoryTheory.Triangulated.GluedPair
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact

/-!
# Compactness is local on a glued pair

An object of a category glued from two parts is compact when its restrictions to the parts and
the restriction of its translate to the intersection are: a morphism to a coproduct vanishing on
both parts away from finitely many summands is killed by what kills its class on the
intersection, and that class sees finitely many summands.

## Main results

* `CategoryTheory.Triangulated.GluedPair.factorsFiniteSums_of_parts`: compactness is local.
-/

universe w v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick

/-- A morphism to the image of a coproduct out of a compact object is fixed by the image of the
projection to finitely many summands. -/
theorem exists_comp_map_sigmaRestrict {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] [HasCoproducts.{w} D]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {X : D}
    (hX : factorsFiniteSums.{w} D X) {J : Type w} (Y : J → C) [HasCoproduct Y]
    (g : X ⟶ F.obj (∐ Y)) : ∃ s : Finset J, g ≫ F.map (sigmaRestrict Y s) = g := by
  obtain ⟨s, hs⟩ := hX (fun j => F.obj (Y j)) (g ≫ inv (sigmaComparison F Y))
  refine ⟨s, ?_⟩
  have h := map_sigmaRestrict F Y s
  rw [← IsIso.inv_comp_eq] at h
  rw [← h, ← assoc, ← assoc, hs, assoc, IsIso.inv_hom_id, comp_id]

/-- The projection away from a finite set of summands absorbs the projection away from a smaller
one. -/
theorem one_sub_sigmaRestrict_comp {C : Type*} [Category* C] [Preadditive C] {J : Type*}
    (Y : J → C) [HasCoproduct Y] {s t : Finset J} (h : s ⊆ t) :
    (𝟙 _ - sigmaRestrict Y s) ≫ (𝟙 _ - sigmaRestrict Y t) = 𝟙 _ - sigmaRestrict Y t := by
  have e : sigmaRestrict Y s ≫ sigmaRestrict Y t = sigmaRestrict Y s := by
    rw [sigmaRestrict, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j hj => by rw [assoc, ι_sigmaRestrict_of_mem Y (h hj)]
  rw [Preadditive.sub_comp, id_comp, Preadditive.comp_sub, e, comp_id, sub_self, sub_zero]

namespace GluedPair

variable {C : Type u₀} [Category.{v₀} C] [Preadditive C]
  {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁]
  {C₀₁ : Type u₃} [Category.{v₃} C₀₁] [Preadditive C₀₁]
  {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁} (P : GluedPair R₀ R₁ S₀ S₁)
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₁.CommShift ℤ] [R₀.IsTriangulated]
  [R₁.IsTriangulated] [S₁.IsTriangulated] [S₀.Additive]
  [HasCoproducts.{w} C₀] [HasCoproducts.{w} C₁] [HasCoproducts.{w} C₀₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (R₁ ⋙ S₁)]

include P

/-- **Compactness is local**: an object compact on both parts, whose translate is compact on the
intersection, is compact. -/
theorem factorsFiniteSums_of_parts {X : C} (h₀ : factorsFiniteSums.{w} C₀ (R₀.obj X))
    (h₁ : factorsFiniteSums.{w} C₁ (R₁.obj X))
    (h₀₁ : factorsFiniteSums.{w} C₀₁ (S₀.obj (R₀.obj (X⟦(1 : ℤ)⟧)))) :
    factorsFiniteSums.{w} C X := by
  classical
  intro J Y _ f
  obtain ⟨s₀, hs₀⟩ := exists_comp_map_sigmaRestrict R₀ h₀ Y (R₀.map f)
  obtain ⟨s₁, hs₁⟩ := exists_comp_map_sigmaRestrict R₁ h₁ Y (R₁.map f)
  let q (s : Finset J) : ∐ Y ⟶ ∐ Y := 𝟙 _ - sigmaRestrict Y s
  let g := f ≫ q (s₀ ∪ s₁)
  have e₀ : R₀.map g = 0 := by
    have : R₀.map f ≫ R₀.map (q s₀) = 0 := by
      rw [R₀.map_sub, R₀.map_id, Preadditive.comp_sub, comp_id, hs₀, sub_self]
    rw [show g = (f ≫ q s₀) ≫ q (s₀ ∪ s₁) from ((assoc _ _ _).trans (congrArg (f ≫ ·)
      (one_sub_sigmaRestrict_comp Y Finset.subset_union_left))).symm, R₀.map_comp, R₀.map_comp,
      this, zero_comp]
  have e₁ : R₁.map g = 0 := by
    have : R₁.map f ≫ R₁.map (q s₁) = 0 := by
      rw [R₁.map_sub, R₁.map_id, Preadditive.comp_sub, comp_id, hs₁, sub_self]
    rw [show g = (f ≫ q s₁) ≫ q (s₀ ∪ s₁) from ((assoc _ _ _).trans (congrArg (f ≫ ·)
      (one_sub_sigmaRestrict_comp Y Finset.subset_union_right))).symm, R₁.map_comp, R₁.map_comp,
      this, zero_comp]
  obtain ⟨w, hw, -⟩ := P.exists_forall_comp_eq_zero g e₀ e₁
  obtain ⟨t, ht⟩ := exists_comp_map_sigmaRestrict (R₁ ⋙ S₁) h₀₁ Y w
  refine ⟨s₀ ∪ s₁ ∪ t, ?_⟩
  have hgt : g ≫ q t = 0 := hw (q t) (by
    have : w ≫ S₁.map (R₁.map (q t)) = 0 := by
      rw [R₁.map_sub, R₁.map_id, S₁.map_sub, S₁.map_id, Preadditive.comp_sub, comp_id]
      exact sub_eq_zero.2 ht.symm
    rw [this]
    exact zero_mem _)
  have key : f ≫ q (s₀ ∪ s₁ ∪ t) = 0 := by
    rw [show q (s₀ ∪ s₁ ∪ t) = q (s₀ ∪ s₁) ≫ q t ≫ q (s₀ ∪ s₁ ∪ t) by
      simp only [q]
      rw [one_sub_sigmaRestrict_comp Y Finset.subset_union_right,
        one_sub_sigmaRestrict_comp Y Finset.subset_union_left], ← assoc, ← assoc, hgt, zero_comp]
  exact (sub_eq_zero.1 ((Preadditive.comp_sub _ _ _).symm.trans key)).symm.trans (comp_id f)

end GluedPair

end CategoryTheory.Triangulated
