import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ClassDeform
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.OrbitRetract
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.Orbits

/-!
# The comparison over a space with an equivariant retraction onto one orbit

When the space of points retracts equivariantly onto the orbit of one point, pairing with the
point identifies, up to homotopy, the labelled bordisms of a class with both the orbits of that
class and points and the bordisms with classes satisfying the condition.

## Main definitions

* `CobordismProgram.unclassValue φ`: the labelled frame of a class.

## Main results

* `CobordismProgram.isWeakEquivalence_classWholeMap_of_retraction`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open HigherBord CobordismLow CobordismGeneral
open CobordismLow.Opens (fieldBord fieldBordMap mapValue value valueSub atTime)

noncomputable section

namespace CobordismProgram

attribute [local instance] labelledModObj labelledIsModHom

variable {n : ℕ} {L P : Type} [TopologicalSpace L] [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]

variable (L) in
/-- The labelled frame of a class, moved back by the matrix of the point. -/
def unclassValue (φ : C(P, Matrix.orthogonalGroup (Fin n) ℝ))
    (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p) :
    C((labelledClassType (n := n) P L).Value, (labelType n L).Value) where
  toFun := Quotient.lift (fun z ↦ (frameSMul (φ z.1.1)⁻¹ z.2, (φ z.1.1)⁻¹ • z.1.2)) fun z z'
      ⟨g, h₁, h₂⟩ ↦ by
    rw [← h₁, ← h₂]
    show _ = (frameSMul (φ (g • z.1.1))⁻¹ (frameSMul g z.2), (φ (g • z.1.1))⁻¹ • g • z.1.2)
    rw [hφ, mul_inv_rev, ← frameSMul_mul, inv_mul_cancel_right, smul_smul, inv_mul_cancel_right]
  continuous_toFun := by
    have hg : Continuous fun z : (P × L) × (Fin n → Canon.Bordism.Ambient n) ↦ (φ z.1.1)⁻¹ :=
      (φ.continuous.comp (continuous_fst.comp continuous_fst)).inv
    refine Continuous.quotient_lift ((continuous_pi fun j ↦ ?_).prodMk
      (hg.smul (continuous_snd.comp continuous_fst))) _
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_subtype_val.comp hg).matrix_elem j i).smul
      ((continuous_apply i).comp continuous_snd)

/-- The labelled frame of an admissible class is admissible. -/
theorem isAdmissible_unclassValue (φ : C(P, Matrix.orthogonalGroup (Fin n) ℝ))
    (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p)
    (W : Submodule ℝ (Canon.Bordism.Ambient n)) (x : (labelledClassType (n := n) P L).Value)
    (h : (labelledClassType (n := n) P L).IsAdmissible W x) :
    (labelType n L).IsAdmissible W (unclassValue L φ hφ x) := by
  induction x using Quotient.inductionOn with | _ z =>
  obtain ⟨hli, hspan⟩ := h ((φ z.1.1)⁻¹ • z.1) (frameSMul (φ z.1.1)⁻¹ z.2)
    (Quotient.sound ⟨(φ z.1.1)⁻¹, rfl, rfl⟩)
  exact ⟨hli, fun i ↦ hspan ▸ Submodule.subset_span (mem_range_self i)⟩

variable {R : FrameCondition n L} (hR : IsRotationStable R)
  (hF : Tower.IsPointProperty (frameProperty R))
  (hC : Tower.IsPointProperty (classProperty (P := P) R))

/-- The bordisms with classes satisfying the condition, back to the labelled ones. -/
def toFrameSub (φ : C(P, Matrix.orthogonalGroup (Fin n) ℝ))
    (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p) :
    (Tower.pointSub hC).toDiagram ⟶ (Tower.pointSub hF).toDiagram :=
  Local.Sub.lift ((Tower.pointSub hC).ι ≫
      fieldBordMap (unclassValue L φ hφ) (isAdmissible_unclassValue φ hφ)) (Tower.pointSub hF)
    fun z p ↦ by
      let τ : StructuredFamily (fieldStructure (labelledClassType (n := n) P L)) _ _ _ := z.1
      obtain ⟨w, hw⟩ := Quotient.exists_rep (value τ p)
      have hmem := z.2 p ((φ w.1.1)⁻¹ • w.1, frameSMul (φ w.1.1)⁻¹ w.2)
        (hw.symm.trans (Quotient.sound ⟨(φ w.1.1)⁻¹, rfl, rfl⟩))
      show R τ.family p (unclassValue L φ hφ (value τ p))
      rw [← hw]
      exact hmem

variable {p₀ : P} (φ : C(P, Matrix.orthogonalGroup (Fin n) ℝ))
  (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p) (h₁ : φ p₀ = 1)
  (H : C(unitInterval × P, P))
  (hH : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) p, H (t, g • p) = g • H (t, p))
  (hH₀ : ∀ p, H (0, p) = p) (hH₁ : ∀ p, H (1, p) = φ p • p₀)

include hφ h₁ hH hH₀ hH₁ in
/-- **Over a space retracting onto one orbit** the orbits of a class of labelled bordisms and
points map by weak equivalences to the bordisms with classes satisfying the condition. -/
theorem isWeakEquivalence_classWholeMap_of_retraction (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((classWholeMap hR hF hC).app d) := by
  let _ := frameSubModObj hR hF
  have := frameSubIsModHom hR hF
  let β := (orbitsAtPoint (Tower.pointSub hF).toDiagram p₀).app d ≫
    (classWholeMap hR hF hC).app d
  have hβ : HigherCat.IsWeakEquivalence β := by
    refine isWeakEquivalence_of_homotopyInverse β ((toFrameSub hF hC φ hφ).app d) ?_ ?_
    · refine congrArg HomotopyClass.mk ?_
      ext c x
      refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_)
      show (frameSMul (φ p₀)⁻¹ _, (φ p₀)⁻¹ • _) = _
      rw [h₁, inv_one, frameSMul_one, one_smul]
      rfl
    · refine homotopyClass_eq_id_of_deformValue (Tower.pointSub hC) (classValueFamily L H hH)
        (isAdmissible_classValueFamily H hH)
        (fun x ↦ Quotient.inductionOn x fun z ↦
          congrArg (Quotient.mk _) (Prod.ext (Prod.ext (hH₀ z.1.1) rfl) rfl))
        (fun z hz u p ↦ (classProperty_deformValue H hH hR u z p).2 (hz p)) d _ ?_
      ext c x
      refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
      let τ : StructuredFamily (fieldStructure (labelledClassType (n := n) P L)) _ _ _ := x.1
      obtain ⟨w, hw⟩ := Quotient.exists_rep (value τ ⟨p, hp'⟩)
      show Quotient.mk _ ((p₀, (unclassValue L φ hφ (value τ ⟨p, hp'⟩)).2),
          (unclassValue L φ hφ (value τ ⟨p, hp'⟩)).1) =
        atTime (classValueFamily L H hH) 1 (value τ ⟨p, hp'⟩)
      rw [← hw]
      refine Quotient.sound ⟨φ w.1.1, Prod.ext (hH₁ _).symm (smul_inv_smul _ _), ?_⟩
      show frameSMul (φ w.1.1) (frameSMul (φ w.1.1)⁻¹ w.2) = w.2
      rw [← frameSMul_mul, mul_inv_cancel, frameSMul_one]
  exact (isWeakEquivalence_orbitsAtPoint_app (Tower.pointSub hF).toDiagram φ hφ H hH h₁ hH₀ hH₁
    d).of_comp_left hβ

end CobordismProgram
