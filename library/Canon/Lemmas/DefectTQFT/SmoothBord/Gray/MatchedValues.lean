/-
Vectors and bilinear maps that a theory gives to matched morphisms.
-/
import Canon.Lemmas.CategoryTheory.Matching
import Canon.Lemmas.DefectTQFT.Gray.TensorValue

/-!
# Vectors and bilinear maps of matched theories

Let the objects and morphisms of two symmetric monoidal categories be matched.  A theory on the
second category restricts to one on the first, and it gives the same vectors and bilinear maps to
matched morphisms.

## Main results

* `CategoryTheory.Matching.vec_functor_comp`, `CategoryTheory.Matching.bilin_functor_comp`.
-/

universe w v v₁ v₂ u₁ u₂

namespace CategoryTheory.Matching

open MonoidalCategory DefectTQFT.TensorValue

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [MonoidalCategory ℬ] [BraidedCategory ℬ]
  (M : Matching.{w} 𝒜 ℬ) {k : Type v} [Field k] (Z : ℬ ⥤ ModuleCat.{v} k) [Z.Monoidal]

/-- The vector of a morphism is that of the matched morphism. -/
theorem vec_functor_comp {N : 𝒜} (f : 𝟙_ 𝒜 ⟶ N) :
    vec (M.functor ⋙ Z) f = vec Z (M.hom M.unit (M.mark N) f) := by
  have h : M.hom M.unit (M.mark N) f = Functor.LaxMonoidal.ε M.functor ≫ M.functor.map f :=
    ((M.hom_comp M.unit (M.mark _) (M.mark N) (𝟙 _) f).trans
      (congrArg _ (Category.id_comp f))).symm
  simp [h, vec]

/-- The bilinear map of a morphism is that of the matched morphism. -/
theorem bilin_functor_comp {A B N : 𝒜} (f : A ⊗ B ⟶ N) : bilin (M.functor ⋙ Z) f =
    bilin Z (M.hom (M.tensor (M.mark A) (M.mark B)) (M.mark N) f) := by
  have h : M.hom (M.tensor (M.mark A) (M.mark B)) (M.mark N) f =
      Functor.LaxMonoidal.μ M.functor A B ≫ M.functor.map f :=
    ((M.hom_comp _ (M.mark _) (M.mark N) (𝟙 _) f).trans
      (congrArg _ (Category.id_comp f))).symm
  exact LinearMap.ext fun x => LinearMap.ext fun y => by simp [h, bilin_apply]

end CategoryTheory.Matching
