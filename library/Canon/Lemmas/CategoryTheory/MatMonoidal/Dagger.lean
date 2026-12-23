/-
The conjugate transpose on the additive envelope of a complex linear category with a dagger.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Braided
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.Lemmas.TensorCat.Unitary

/-!
# The dagger of the additive envelope

Let `C` be a `ℂ`-linear category with a dagger. The additive envelope `Mat_ C`, whose morphisms
are the matrices of morphisms of `C`, has the conjugate transpose as dagger: the entry of `F†`
at `(j, i)` is the dagger of the entry of `F` at `(i, j)`.

* `CategoryTheory.Mat_.daggerCategory`: the dagger of `Mat_ C` (for the linear structure
  `TensorCat.matCompletionLinear`; neither is a global instance).
* `CategoryTheory.Mat_.dagger_mono`: the dagger of a monomial morphism along a bijection of the
  indices is the monomial morphism of the inverse bijection and the daggers.
* `CategoryTheory.Mat_.dagger_tensorHom`, `dagger_associator_hom`, `dagger_leftUnitor_hom`,
  `dagger_rightUnitor_hom`, `dagger_braiding_hom`: when the dagger of `C` respects the tensor
  product and the structural isomorphisms of `C` are unitary, the same holds in `Mat_ C`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace CategoryTheory.Mat_

attribute [local instance] TensorCat.matCompletionLinear

section Dagger

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The conjugate transpose of matrices of morphisms, the dagger of the additive envelope of a
`ℂ`-linear category with a dagger: `(F†) j i = (F i j)†`. -/
@[instance_reducible]
def daggerCategory : DaggerCategory (Mat_ C) where
  dagger {M N} :=
    { toFun := fun F j i => DaggerCategory.dagger (F i j)
      map_add' := fun F G => by
        ext j i
        exact map_add DaggerCategory.dagger (F i j) (G i j)
      map_smul' := fun c F => by
        ext j i
        exact DaggerCategory.dagger_smul c (F i j) }
  dagger_comp {M N K} F G := by
    ext k i
    change DaggerCategory.dagger (∑ j, F i j ≫ G j k) =
      ∑ j, DaggerCategory.dagger (G j k) ≫ DaggerCategory.dagger (F i j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => DaggerCategory.dagger_comp (F i j) (G j k)
  dagger_dagger {M N} F := by
    ext i j
    exact DaggerCategory.dagger_dagger (F i j)

attribute [local instance] daggerCategory

/-- The entries of the conjugate transpose. -/
theorem dagger_apply {M N : Mat_ C} (F : M ⟶ N) (j : N.ι) (i : M.ι) :
    (DaggerCategory.dagger F : N ⟶ M) j i = DaggerCategory.dagger (F i j) :=
  rfl

/-- The dagger of a monomial morphism along a bijection of the index sets is the monomial
morphism of the inverse bijection whose components are the daggers of the components. -/
theorem dagger_mono {M N : Mat_ C} (e : M.ι → N.ι) (e' : N.ι → M.ι)
    (φ : ∀ i, M.X i ⟶ N.X (e i)) (ψ : ∀ j, N.X j ⟶ M.X (e' j)) (h₁ : ∀ i, e' (e i) = i)
    (h₂ : ∀ j, e (e' j) = j)
    (h : ∀ i, DaggerCategory.dagger (φ i) = ψ (e i) ≫ eqToHom (congrArg M.X (h₁ i))) :
    DaggerCategory.dagger (mono e φ) = mono e' ψ := by
  ext j i
  rw [dagger_apply]
  by_cases hij : e i = j
  · subst hij
    rw [mono_apply_self, mono_apply_of_eq e' ψ (h₁ i)]
    exact h i
  · rw [mono_apply_of_ne e φ hij, map_zero,
      mono_apply_of_ne e' ψ fun h' => hij (by rw [← h', h₂])]

end Dagger

section Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C]

attribute [local instance] daggerCategory instMonoidalCategoryStruct_canon
  instMonoidalCategory_canon

/-- The conjugate transpose respects the tensor product of matrices when the dagger of `C`
respects the tensor product of morphisms. -/
theorem dagger_tensorHom
    (hC : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      DaggerCategory.dagger (f ⊗ₘ g) = DaggerCategory.dagger f ⊗ₘ DaggerCategory.dagger g)
    {M M' N N' : Mat_ C} (F : M ⟶ M') (G : N ⟶ N') :
    DaggerCategory.dagger (F ⊗ₘ G) = DaggerCategory.dagger F ⊗ₘ DaggerCategory.dagger G := by
  ext q p
  exact hC (F p.1 q.1) (G p.2 q.2)

/-- The associator of the additive envelope is unitary when that of `C` is. -/
theorem dagger_associator_hom
    (hC : ∀ X Y Z : C, DaggerCategory.dagger (α_ X Y Z).hom = (α_ X Y Z).inv)
    (M N K : Mat_ C) : DaggerCategory.dagger (α_ M N K).hom = (α_ M N K).inv := by
  rw [associator_hom_def, associator_inv_def]
  refine dagger_mono (M := tensorObj (tensorObj M N) K) (N := tensorObj M (tensorObj N K)) _ _ _ _
    (fun _ => rfl) (fun _ => rfl) fun p => ?_
  rw [eqToHom_refl, Category.comp_id]
  exact hC _ _ _

/-- The left unitor of the additive envelope is unitary when that of `C` is. -/
theorem dagger_leftUnitor_hom (hC : ∀ X : C, DaggerCategory.dagger (λ_ X).hom = (λ_ X).inv)
    (M : Mat_ C) : DaggerCategory.dagger (λ_ M).hom = (λ_ M).inv := by
  rw [leftUnitor_hom_def, leftUnitor_inv_def]
  refine dagger_mono (M := tensorObj unitSingle M) (N := M) _ _ _ _
    (fun _ => rfl) (fun _ => rfl) fun p => ?_
  rw [eqToHom_refl, Category.comp_id]
  exact hC _

/-- The right unitor of the additive envelope is unitary when that of `C` is. -/
theorem dagger_rightUnitor_hom (hC : ∀ X : C, DaggerCategory.dagger (ρ_ X).hom = (ρ_ X).inv)
    (M : Mat_ C) : DaggerCategory.dagger (ρ_ M).hom = (ρ_ M).inv := by
  rw [rightUnitor_hom_def, rightUnitor_inv_def]
  refine dagger_mono (M := tensorObj M unitSingle) (N := M) _ _ _ _
    (fun _ => rfl) (fun _ => rfl) fun p => ?_
  rw [eqToHom_refl, Category.comp_id]
  exact hC _

/-- The braiding of the additive envelope is unitary when that of `C` is. -/
theorem dagger_braiding_hom [BraidedCategory C] [MonoidalPreadditive C]
    (hC : ∀ X Y : C, DaggerCategory.dagger (β_ X Y).hom = (β_ X Y).inv)
    (M N : Mat_ C) : DaggerCategory.dagger (β_ M N).hom = (β_ M N).inv := by
  rw [braiding_def, braiding_hom_def, braiding_inv_def]
  refine dagger_mono (M := tensorObj M N) (N := tensorObj N M) _ _ _ _
    (fun _ => rfl) (fun _ => rfl) fun p => ?_
  rw [eqToHom_refl, Category.comp_id]
  exact hC _ _

end Monoidal

end CategoryTheory.Mat_
