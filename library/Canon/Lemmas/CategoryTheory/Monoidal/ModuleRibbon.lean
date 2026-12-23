/-
Ribbon elements of a Hopf algebra with central monodromy, by a copairing.
-/
import Canon.Lemmas.Hopf.DrinfeldMapTrace
import Canon.Lemmas.Hopf.Ribbon

/-!
# Ribbon elements by a copairing

For a universal R-matrix `R` of a Hopf algebra `A` with `R₂₁ R` central in `A ⊗ A`, the ribbon
elements are those of a Hopf object in a symmetric category, with the copairing `(R₂₁ R)⁻¹`.

* `Hopf.insert_eq_leg_mul`: one two-tensor inserted in another, by the legs of a three-tensor.
* `Hopf.IsUniversalRMatrix.isRibbonElement_iff_copairing`: the conditions on the copairing.
-/

open scoped TensorProduct

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The two-tensor `q` inserted in the two-tensor `p`, with the first legs multiplied, is
`p₁₃ q₁₂`. -/
theorem insert_eq_leg_mul (p q : A ⊗[k] A) :
    LinearMap.rTensor (A ⊗[k] A) (LinearMap.mul' k A)
        ((TensorProduct.assoc k (A ⊗[k] A) A A)
          (LinearMap.rTensor A
            ((TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ
              (TensorProduct.mk k A (A ⊗[k] A)).flip q) p)) =
      TensorProduct.assoc k A A A (leg13 k p * leg12 k q) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p p' hp hp' => simp only [map_add, add_mul, hp, hp']
  | tmul a b =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add q q' hq hq' =>
      simp only [map_add, mul_add, LinearMap.rTensor_add, LinearMap.comp_add, LinearMap.add_apply,
        hq, hq']
    | tmul c d => simp [leg13, leg12]

/-- If the two-tensor `M` is central, then `M₁₃` commutes with every `x₁₂`. -/
theorem commute_leg13_leg12 {M : A ⊗[k] A} (hM : ∀ x, M * x = x * M) (x : A ⊗[k] A) :
    Commute (leg13 k M) (leg12 k x) := by
  have h (b : A) (X : A ⊗[k] A) : Commute (leg13 k X) (((1 : A) ⊗ₜ[k] b) ⊗ₜ[k] (1 : A)) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add p p' hp hp' => rw [map_add]; exact hp.add_left hp'
    | tmul c d => simp [leg13, Commute, SemiconjBy]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add p p' hp hp' => rw [map_add]; exact hp.add_right hp'
  | tmul a b =>
    have e : leg12 k (a ⊗ₜ[k] b) =
        leg13 k (a ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] b) ⊗ₜ[k] (1 : A)) := by
      simp [leg12, leg13]
    rw [e]
    exact Commute.mul_right ((show Commute M (a ⊗ₜ[k] (1 : A)) from hM _).map (leg13 k)) (h b _)

/-- For a universal R-matrix `R` with `R₂₁ R` central in `A ⊗ A`, an invertible element `v` is a
ribbon element for `R` when it is central, of counit one and fixed by the antipode, and
`w = (R₂₁ R)⁻¹` is `(v⁻¹ ⊗ 1) Δ(v) (1 ⊗ v⁻¹)` and satisfies `(id ⊗ Δ)(w) = w₁₃ w₁₂`. -/
theorem IsUniversalRMatrix.isRibbonElement_iff_copairing {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R)
    (hc : ∀ x, TensorProduct.comm k A A R * R * x = x * (TensorProduct.comm k A A R * R))
    (v : Aˣ) :
    IsRibbonElement k R (v : A) ↔
      (∀ a : A, v * a = a * v) ∧ Coalgebra.counit (R := k) (v : A) = 1 ∧
        HopfAlgebra.antipode k (v : A) = v ∧
        Ring.inverse (TensorProduct.comm k A A R * R) =
          TensorProduct.map (LinearMap.mulLeft k ((v⁻¹ : Aˣ) : A))
            (LinearMap.mulRight k ((v⁻¹ : Aˣ) : A)) (Coalgebra.comul (v : A)) ∧
        comulSnd k A (Ring.inverse (TensorProduct.comm k A A R * R)) =
          leg13 k (Ring.inverse (TensorProduct.comm k A A R * R)) *
            leg12 k (Ring.inverse (TensorProduct.comm k A A R * R)) := by
  have hcop := hR.comulSnd_monodromy
  obtain ⟨M, hM⟩ := hR.isUnit_comm_mul
  rw [← hM] at hc
  have hleg := commute_leg13_leg12 hc
  rw [← hM, ← (hleg _).eq, mul_assoc, ← map_mul, ← hM] at hcop
  have hinv : Commute (leg13 k ((M⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)) (leg12 k (M : A ⊗[k] A)) :=
    Commute.units_inv_left (u := Units.map (leg13 (A := A) k).toRingHom.toMonoidHom M) (hleg M)
  have hcop' : comulSnd k A ((M⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) =
      leg13 k ((M⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * leg12 k ((M⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
    refine left_inv_eq_right_inv (a := comulSnd k A (M : A ⊗[k] A))
      (by rw [← map_mul, M.inv_mul, map_one]) ?_
    rw [hcop, mul_assoc, ← mul_assoc (leg12 k (M : A ⊗[k] A)), ← hinv.eq, mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, M.mul_inv, map_one, map_one, one_mul]
  have hmap (hv : ∀ a : A, v * a = a * v) (X : A ⊗[k] A) :
      TensorProduct.map (LinearMap.mulLeft k ((v⁻¹ : Aˣ) : A))
        (LinearMap.mulRight k ((v⁻¹ : Aˣ) : A)) X =
          (((v⁻¹ : Aˣ) : A) ⊗ₜ[k] ((v⁻¹ : Aˣ) : A)) * X := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add p p' hp hp' => rw [map_add, hp, hp', mul_add]
    | tmul a b => simp [(Commute.units_inv_left (show Commute (v : A) b from hv b)).eq]
  rw [← hM, Ring.inverse_unit]
  constructor
  · intro h
    have h1 := h.comul_mul
    rw [← hM] at h1
    refine ⟨h.central, h.counit_eq, h.antipode_eq, ?_, hcop'⟩
    rw [hmap h.central]
    refine M.inv_eq_of_mul_eq_one_left ?_
    rw [mul_assoc, h1]
    simp [Algebra.TensorProduct.one_def]
  · rintro ⟨hv, -, hS, hw, -⟩
    refine hR.isRibbonElement_of_antipode_eq v.isUnit hv ?_ hS
    rw [hmap hv] at hw
    have h1 : Coalgebra.comul (R := k) (v : A) =
        ((v : A) ⊗ₜ[k] (v : A)) * ((M⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
      rw [hw, ← mul_assoc]
      simp [← Algebra.TensorProduct.one_def]
    rw [h1, ← hM, mul_assoc, M.inv_mul, mul_one]

end Hopf
