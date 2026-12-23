/-
The constant defect theory.
-/
import Canon.DefectTQFT.Bord.Category
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The constant theory

Every defect data admit the theory whose value is the field on every manifold and the identity
on every bordism. On it the unit and the product of the theory are those of the field.

## Main definitions

* `DefectTQFT.ConstantTheory.theory`: this theory.

## Main statements

* `DefectTQFT.ConstantTheory.map_ε`: the image of the unit scalar is one.
* `DefectTQFT.ConstantTheory.map_μ`: the image of a product of vectors is their product.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorProduct

namespace DefectTQFT.ConstantTheory

universe v u

variable {n : ℕ} (D : DefectData.{u} n) (k : Type v) [Field k]

/-- The theory that sends every manifold to the field and every bordism to the identity. -/
def theory : DefectObj D ⥤ ModuleCat.{v} k :=
  (Functor.const (DefectObj D)).obj (𝟙_ (ModuleCat.{v} k))

instance monoidal_theory : (theory D k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (ModuleCat.{v} k))
      μIso_hom_natural_left := fun _ _ => by simp [theory]
      μIso_hom_natural_right := fun _ _ => by simp [theory]
      associativity := fun _ _ _ => by simp [theory, unitors_equal]
      left_unitality := fun _ => by simp [theory]
      right_unitality := fun _ => by simp [theory, unitors_equal] }

instance braided_theory : (theory D k).Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun (x : k) (y : k) => mul_comm x y)

variable {D k}

/-- The image of the unit scalar in any manifold is the scalar one. -/
theorem map_ε {N : DefectObj D} (f : 𝟙_ (DefectObj D) ⟶ N) :
    (theory D k).map f (ε (theory D k) (1 : k)) = (1 : k) :=
  rfl

/-- The image of the product of two vectors is the product of the scalars. -/
theorem map_μ {A B N : DefectObj D} (f : A ⊗ B ⟶ N) (x y : k) :
    (theory D k).map f (μ (theory D k) A B (x ⊗ₜ[k] y)) = x * y :=
  rfl

end DefectTQFT.ConstantTheory

end
