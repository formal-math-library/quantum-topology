import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# Scaling labels

Labels in a topological vector space scale down to zero, and this is a homotopy of each level from
the identity to forgetting the labels and labelling by zero.

## Main definitions

* `CobordismGeneral.scaleLabels`, `labelHomotopy`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord value)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral

variable {n m : ℕ} {L : Type} [TopologicalSpace L] [AddCommGroup L] [Module ℝ L]
  [ContinuousSMul ℝ L] {k : Fin n → ℕ} {a : SimplexCategory}

/-- The family with the labels scaled by one less a function of the parameter. -/
def scaleLabels (x : StructuredFamily (fieldStructure (labelType n L)) m k a)
    (r : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (labelType n L)) m k a :=
  ⟨x.family, ({
    value := fun p ↦
      (((value x p).1, (1 - (r p.1.2 : ℝ)) • (value x p).2) : (Fin n → Ambient n) × L)
    continuous_value := by
      have h : Continuous fun p ↦ ((value x p) : (Fin n → Ambient n) × L) :=
        (x.str : TangentField (labelType n L) x.family.total).continuous_value
      exact h.fst.prodMk ((continuous_const.sub (continuous_subtype_val.comp
        (r.continuous.comp (continuous_snd.comp continuous_subtype_val)))).smul h.snd)
    isAdmissible := fun p ↦
      (x.str : TangentField (labelType n L) x.family.total).isAdmissible p } :
    TangentField (labelType n L) x.family.total)⟩

/-- Scaling by zero keeps the labels. -/
theorem scaleLabels_of_zero (x : StructuredFamily (fieldStructure (labelType n L)) m k a)
    (r : C(Canon.TopologicalSimplex a.len, I)) (hr : ∀ s, (r s : ℝ) = 0) : scaleLabels x r = x :=
  StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl <| by
    change (1 - (r p.2 : ℝ)) • _ = _
    rw [hr, sub_zero, one_smul]
    rfl

/-- Scaling by one forgets the labels. -/
theorem scaleLabels_of_one {d : Local.Index n} {K : SimplexCategoryᵒᵖ}
    (x : ((fieldBord (labelType n L)).obj d).obj K)
    (r : C(Canon.TopologicalSimplex K.unop.len, I)) (hr : ∀ s, (r s : ℝ) = 1) :
    scaleLabels (x : StructuredFamily (fieldStructure (labelType n L)) _ _ K.unop) r =
      ((constLabel (0 : L)).app d).app K (((forgetLabels n).app d).app K x) :=
  StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl <| by
    change (1 - (r p.2 : ℝ)) • _ = _
    rw [hr, sub_self, zero_smul]
    rfl

variable (L) in
/-- Scaling the labels down to zero is a homotopy of each level. -/
def labelHomotopy (d : Local.Index n) :
    (fieldBord (labelType n L)).obj d ⊗ Δ[1] ⟶ (fieldBord (labelType n L)).obj d where
  app _ := ↾fun z ↦ scaleLabels
    (z.1 : StructuredFamily (fieldStructure (labelType n L)) _ _ _) (edgeParam z.2)
  naturality K K' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine StructuredFamily.eq_of_value_eq rfl fun p _ hp ↦ Prod.ext rfl ?_
    change (1 - (edgeParam ((Δ[1] : SSet.{0}).map g z.2) p.2 : ℝ)) • _ = _
    rw [edgeParam_map]
    rfl

end CobordismGeneral
