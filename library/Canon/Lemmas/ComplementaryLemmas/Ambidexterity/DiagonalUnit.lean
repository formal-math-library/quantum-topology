import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Basic
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Cocycle
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.MateOfDiagonal

/-!
# The transformation `ν_f` of a morphism whose diagonal is an equivalence

Let `q` be a Beck–Chevalley fibration over a quasicategory and let `f` be an edge of the base.  If the
counit of the diagonal of `f` has an inverse `μ`, then the transformation `ν_f : f^* f_! ⟶ id` that `μ`
defines is inverse to the unit `id ⟶ f^* f_!`.

## Main results

* `ComplementaryLemmas.counitOfDiag_inverse`, `ComplementaryLemmas.unit_comp_counitOfDiag`.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatDiagonal (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] [Quasicategory X] (D : BaseChangeData q)
  {x y : X _⦋0⦌} (f : Edge x y)

/-- If the counit of the diagonal of `f` has an inverse `μ`, the transformation `f^* f_! ⟶ id` that `μ`
defines is inverse to the unit `id ⟶ f^* f_!`. -/
theorem counitOfDiag_inverse
    (μ : 𝟙 _ ⟶ (D.adj (D.kernelPair f).diag).pull ≫ (D.adj (D.kernelPair f).diag).push)
    (hμ : μ ≫ (D.adj (D.kernelPair f).diag).adj.counit = 𝟙 _)
    (hμ' : (D.adj (D.kernelPair f).diag).adj.counit ≫ μ = 𝟙 _) :
    D.counitOfDiag f μ ≫ (D.adj f).adj.unit = 𝟙 _ ∧
      (D.adj f).adj.unit ≫ D.counitOfDiag f μ = 𝟙 _ := by
  obtain ⟨k, ⟨t₁, a₀, a₁, a₂, a₃⟩, t₂, b₀, b₁, b₂, b₃⟩ := (D.kernelPair f).isDiagonal
  have := D.isIso_beckChevalley _ _ (D.kernelPair f).isPullback
  exact inv_mateEquiv_symm_of_diagonal (D.adj f).adj (D.adj (D.kernelPair f).π₁).adj
    (D.adj (D.kernelPair f).diag).adj (D.adj (.id x)).adj (D.pullId x) (D.comp k)
    (D.comp (.idComp f)) (D.comp (D.kernelPair f).τ₁) (D.comp (D.kernelPair f).τ₂)
    (D.comp (D.kernelPair f).diag₁) (D.comp (D.kernelPair f).diag₂)
    (IsPullbackComparison.cocycle (τ₁ := .idComp f) t₁ a₀ a₁ a₂ a₃ (D.isPullbackComparison_comp _)
      (D.isPullbackComparison_comp _) (D.isPullbackComparison_comp _)
      (D.isPullbackComparison_comp _))
    (IsPullbackComparison.cocycle (τ₁ := .idComp f) t₂ b₀ b₁ b₂ b₃ (D.isPullbackComparison_comp _)
      (D.isPullbackComparison_comp _) (D.isPullbackComparison_comp _)
      (D.isPullbackComparison_comp _)) μ hμ hμ' rfl

end ComplementaryLemmas
