/-
Antipodes of quasi-bialgebras and duals of representations.
-/
import Canon.Lemmas.QuasiHopf.Regular
import Canon.Lemmas.QuasiHopf.Rigid

/-!
# Antipodes and duals of representations

Let `S` be a linear map of a finite-dimensional quasi-bialgebra `H` that reverses products and
fixes the unit.  It makes the dual space of a representation a representation.  Elements `α` and
`β` make `S` an antipode exactly when the pairing `φ ⊗ v ↦ φ (α v)` and the copairing
`1 ↦ ∑ β vᵢ ⊗ vᵢ*` exhibit this representation as a dual object, for every finite-dimensional
representation.

## Main results

* `Checks.QuasiHopf.isAntipode_iff_forall_exactPairing`: antipodes are the maps that give duals.
-/

open CategoryTheory MonoidalCategory TensorProduct Hopf Hopf.QuasiBialgebra

noncomputable section

namespace Checks.QuasiHopf

universe u v

section Insert

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The evaluation determines the endomorphism inserted in it. -/
theorem contractLeftEnd_injective {a b : Module.End k V}
    (h : contractLeftEnd a = contractLeftEnd b) : a = b := by
  refine LinearMap.ext fun v => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  exact LinearMap.congr_fun h (φ ⊗ₜ[k] v)

/-- The transpose determines the endomorphism. -/
theorem transpose_injective {a b : Module.End k V}
    (h : Module.Dual.transpose (R := k) a = Module.Dual.transpose (R := k) b) : a = b := by
  refine LinearMap.ext fun v => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun h φ) v

end Insert

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] [Module.Finite k H]
  {Q : Hopf.QuasiBialgebra k H} {S : H →ₗ[k] H} {α β : H}

/-- **Antipodes are the maps that give duals.** -/
theorem isAntipode_iff_forall_exactPairing (hS₁ : S 1 = 1)
    (hS : ∀ a b : H, S (a * b) = S b * S a) :
    Q.IsAntipode S α β ↔ ∀ M : Rep Q, ∃ p : ExactPairing M (Rep.antiDual S hS₁ hS M),
      p.evaluation'.1 = contractLeftEnd (M.ρ α) ∧
        p.coevaluation'.1 = coevaluationEnd (M.ρ β) := by
  refine ⟨fun h M => ⟨Rep.exactPairing h M, rfl, rfl⟩, fun h => ?_⟩
  obtain ⟨p, h1, h2⟩ := h (Rep.regular Q)
  have hρ : ∀ {a b : H}, (Rep.regular Q).ρ a = (Rep.regular Q).ρ b → a = b := fun hab =>
    Rep.regular_ρ_injective Q (LinearMap.congr_fun hab _)
  refine ⟨hS₁, hS, fun a => hρ (contractLeftEnd_injective ?_), fun a => hρ ?_, hρ ?_, hρ ?_⟩
  · rw [← contractLeftEnd_extTensorRep S hS₁ hS]
    have h3 := p.evaluation'.2 a
    rw [h1] at h3
    refine Eq.trans h3 (TensorProduct.ext' fun (φ : Module.Dual k (Rep.regular Q).V) v => ?_)
    change Q.counit a * φ ((Rep.regular Q).ρ α v) = φ ((Rep.regular Q).ρ (Q.counit a • α) v)
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
  · have h3 := LinearMap.congr_fun (p.coevaluation'.2 a) (1 : k)
    rw [h2] at h3
    have h4 : extTensorRep (Rep.regular Q).ρ (antiDualRep S hS₁ hS (Rep.regular Q).ρ) (Q.comul a)
        (coevaluationEnd ((Rep.regular Q).ρ β) 1) =
          coevaluationEnd ((Rep.regular Q).ρ β) (Q.counit a * 1) := h3.symm
    have h5 := tensorDualToEnd_extTensorRep_coevaluationEnd S hS₁ hS (Rep.regular Q).ρ β
      (Q.comul a) 1
    rw [h4, tensorDualToEnd_coevaluationEnd, mul_one, one_smul] at h5
    rw [← h5, map_smul]
  · have h3 : TensorProduct.map LinearMap.id p.evaluation'.1 ∘ₗ
        ((TensorProduct.assoc k (Rep.regular Q).V (Module.Dual k (Rep.regular Q).V)
          (Rep.regular Q).V).toLinearMap ∘ₗ
            act₃ (Rep.regular Q).ρ (antiDualRep S hS₁ hS (Rep.regular Q).ρ) (Rep.regular Q).ρ
              Q.associator.val) ∘ₗ TensorProduct.map p.coevaluation'.1 LinearMap.id =
        (TensorProduct.rid k (Rep.regular Q).V).symm.toLinearMap ∘ₗ
          (TensorProduct.lid k (Rep.regular Q).V).toLinearMap :=
      congrArg Subtype.val p.evaluation_coevaluation'
    rw [h1, h2] at h3
    have h4 := (zigzag_right S hS₁ hS (Rep.regular Q).ρ β α Q.associator.val).symm.trans h3
    refine LinearMap.ext fun v => ?_
    have h5 := congrArg (TensorProduct.rid k _) (LinearMap.congr_fun h4 ((1 : k) ⊗ₜ[k] v))
    simpa using h5
  · have h3 : TensorProduct.map p.evaluation'.1 LinearMap.id ∘ₗ
        (act₃ (antiDualRep S hS₁ hS (Rep.regular Q).ρ) (Rep.regular Q).ρ
          (antiDualRep S hS₁ hS (Rep.regular Q).ρ) Q.associator⁻¹.val ∘ₗ
            (TensorProduct.assoc k (Module.Dual k (Rep.regular Q).V) (Rep.regular Q).V
              (Module.Dual k (Rep.regular Q).V)).symm.toLinearMap) ∘ₗ
          TensorProduct.map LinearMap.id p.coevaluation'.1 =
        (TensorProduct.lid k (Module.Dual k (Rep.regular Q).V)).symm.toLinearMap ∘ₗ
          (TensorProduct.rid k (Module.Dual k (Rep.regular Q).V)).toLinearMap :=
      congrArg Subtype.val p.coevaluation_evaluation'
    rw [h1, h2] at h3
    have h4 := (zigzag_left S hS₁ hS (Rep.regular Q).ρ β α Q.associator⁻¹.val).symm.trans h3
    refine transpose_injective (LinearMap.ext fun φ => ?_)
    have h5 := congrArg (TensorProduct.lid k _) (LinearMap.congr_fun h4 (φ ⊗ₜ[k] (1 : k)))
    rw [map_one, show Module.Dual.transpose (R := k) (1 : Module.End k (Rep.regular Q).V) φ = φ
      from rfl]
    simpa using h5

end Checks.QuasiHopf

end
