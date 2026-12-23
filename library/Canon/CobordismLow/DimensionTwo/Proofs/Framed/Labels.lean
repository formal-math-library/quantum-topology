import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Classes
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# Forgetting the labels of framed surfaces

The labels of a family form a convex set, so scaling them down to zero contracts them: forgetting
the labels is a homotopy equivalence at every level and hence a local map.

## Main results

* `CobordismLow.DimensionTwo.Framed.isWeakEquivalence_forgetLabels_app`.
* `CobordismLow.DimensionTwo.Framed.isLocal_forgetLabels`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open scoped unitInterval

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}

/-- The family with the labels scaled by a function of the parameter. -/
def scaleLabels (x : StructuredFamily (fieldStructure labelType) m k a)
    (r : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure labelType) m k a :=
  ⟨x.family, ({
    value := fun p ↦
      (((value x p).1, (1 - (r p.1.2 : ℝ)) • (value x p).2) : (Fin 2 → Ambient 2) × (ℝ × ℝ))
    continuous_value := by
      have h : Continuous fun p ↦ ((value x p) : (Fin 2 → Ambient 2) × (ℝ × ℝ)) :=
        (x.str : TangentField labelType x.family.total).continuous_value
      exact h.fst.prodMk ((continuous_const.sub (continuous_subtype_val.comp
        (r.continuous.comp (continuous_snd.comp continuous_subtype_val)))).smul h.snd)
    isAdmissible := fun p ↦
      (x.str : TangentField labelType x.family.total).isAdmissible p } :
    TangentField labelType x.family.total)⟩

/-- Scaling by zero keeps the labels. -/
theorem scaleLabels_of_zero (x : StructuredFamily (fieldStructure labelType) m k a)
    (r : C(Canon.TopologicalSimplex a.len, I)) (hr : ∀ s, (r s : ℝ) = 0) : scaleLabels x r = x :=
  StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl <| by
    change (1 - (r p.2 : ℝ)) • _ = _
    rw [hr, sub_zero, one_smul]
    rfl

/-- Scaling by one forgets the labels. -/
theorem scaleLabels_of_one {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (x : ((fieldBord labelType).obj d).obj L)
    (r : C(Canon.TopologicalSimplex L.unop.len, I)) (hr : ∀ s, (r s : ℝ) = 1) :
    scaleLabels (x : StructuredFamily (fieldStructure labelType) _ _ L.unop) r =
      (zeroLabels.app d).app L ((forgetLabels.app d).app L x) :=
  StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl <| by
    change (1 - (r p.2 : ℝ)) • _ = _
    rw [hr, sub_self, zero_smul]
    rfl

/-- Scaling the labels down to zero is a homotopy of each level. -/
def labelHomotopy (d : Local.Index 2) :
    (fieldBord labelType).obj d ⊗ Δ[1] ⟶ (fieldBord labelType).obj d where
  app _ := ↾fun z ↦ scaleLabels
    (z.1 : StructuredFamily (fieldStructure labelType) _ _ _) (edgeParam z.2)
  naturality L L' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine StructuredFamily.eq_of_value_eq rfl fun p _ hp ↦ Prod.ext rfl ?_
    change (1 - (edgeParam ((Δ[1] : SSet.{0}).map g z.2) p.2 : ℝ)) • _ = _
    rw [edgeParam_map]
    rfl

/-- Forgetting the labels is a weak equivalence at every level. -/
theorem isWeakEquivalence_forgetLabels_app (d : Local.Index 2) :
    IsWeakEquivalence (forgetLabels.app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ (zeroLabels.app d) ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := labelHomotopy d, h₀ := ?_, h₁ := ?_, rel := ?_ }).symm
    · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        scaleLabels_of_zero z _ fun s ↦ edgeParam_ι₀ z s
    · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        scaleLabels_of_one z _ fun s ↦ edgeParam_ι₁ z s
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · exact congrArg HomotopyClass.mk (congrArg (fun f ↦ f.app d) zeroLabels_forgetLabels)

/-- Forgetting the labels is local. -/
theorem isLocal_forgetLabels : Local.IsLocal forgetLabels :=
  Local.isLocal_of_levelwise isWeakEquivalence_forgetLabels_app

end CobordismLow.DimensionTwo.Framed
