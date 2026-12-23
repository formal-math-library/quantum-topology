import Canon.CobordismLow.Structured.Proofs.Opens.Deform

/-!
# Deformations of values inside a subdiagram

When a continuous family of maps of values starts at the identity and the families it moves stay
in a subdiagram, a self map of the subdiagram which agrees with the map of values at time one is
homotopic to the identity at every index.

## Main results

* `CobordismProgram.homotopyClass_eq_id_of_deformValue`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CobordismLow CobordismLow.Opens
open scoped unitInterval

noncomputable section

namespace CobordismProgram

variable {n : ℕ} {D : FieldType n}

/-- **Deformations inside a subdiagram.** The map at time one of a family of maps of values which
keeps a subdiagram and starts at the identity is homotopic to the identity on it. -/
theorem homotopyClass_eq_id_of_deformValue (S : Local.Sub (fieldBord D))
    (v : C(I × D.Value, D.Value))
    (hv : ∀ t W x, D.IsAdmissible W x → D.IsAdmissible W (atTime v t x))
    (h₀ : ∀ x, atTime v 0 x = x)
    (hS : ∀ {d : Local.Index n} {l : SimplexCategoryᵒᵖ} (z : ((fieldBord D).obj d).obj l),
      S.Mem z → ∀ u : C(Canon.TopologicalSimplex l.unop.len, I),
        S.Mem (deformValue v hv u (z : StructuredFamily (fieldStructure D) _ _ _)))
    (d : Local.Index n) (r : S.toDiagram.obj d ⟶ S.toDiagram.obj d)
    (hr : r ≫ S.ι.app d = S.ι.app d ≫ (fieldBordMap (atTime v 1) (hv 1)).app d) :
    HomotopyClass.mk r = HomotopyClass.mk (𝟙 _) := by
  let T := S.set d
  let H : (T : SSet.{0}) ⊗ Δ[1] ⟶ (T : SSet.{0}) :=
    Subfunctor.lift (T.ι ▷ _ ≫ deformMap v hv d) (by
      rintro l - ⟨z, rfl⟩
      exact hS z.1.1 z.1.2 (edgeParam z.2))
  have hH : H ≫ T.ι = T.ι ▷ _ ≫ deformMap v hv d := Subfunctor.lift_ι _ _
  have hid : (fieldBordMap (atTime v 0) (hv 0)).app d = 𝟙 _ :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ h₀ _
      rfl
  refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 (T : SSet.{0})) (g := r)
    { h := H
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }).symm
  · rw [← cancel_mono T.ι, Category.assoc, hH, SSet.ι₀_comp_assoc, ι₀_deformMap, hid]
    simp
  · rw [← cancel_mono T.ι, Category.assoc, hH, SSet.ι₁_comp_assoc, ι₁_deformMap]
    exact hr.symm
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end CobordismProgram
