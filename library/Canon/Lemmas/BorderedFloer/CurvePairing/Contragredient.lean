/-
The decorated curve with the contragredient local system.
-/
import Canon.BorderedFloer.IntersectionFloer
import Canon.Lemmas.BorderedFloer.CurvePairing.WordArcs

/-!
# Contragredient local systems

Morphisms from one local system to another are the tensor product of the contragredient of the
first with the second.  So the morphisms of type D structures see a curve with the local system
`Φ` where Floer homology sees the same curve with `(Φᵀ)⁻¹`.

## Main definitions

* `BorderedFloer.CurvePairing.contragredient`: the curve with the contragredient local system.

## Main statements

* `BorderedFloer.CurvePairing.zpow_transposeUnit_inv`: its powers.
* `BorderedFloer.CurvePairing.isImage_contragredient`: it commutes with images.
-/

open Matrix

noncomputable section

namespace BorderedFloer.CurvePairing

/-- The curve with the contragredient local system. -/
abbrev contragredient (c : DecoratedCurve) : DecoratedCurve :=
  { c with monodromy := transposeUnit c.monodromy⁻¹ }

/-- A power of the transpose is the transpose of the power. -/
theorem transposeUnit_zpow {n : ℕ} (A : GL (Fin n) (ZMod 2)) (m : ℤ) :
    transposeUnit A ^ m = transposeUnit (A ^ m) := by
  induction m with
  | zero => exact Units.ext (by simp [transposeUnit])
  | succ m ih =>
    rw [zpow_add_one, zpow_add, zpow_one, ((Commute.refl A).zpow_left _).eq, ih]
    exact Units.ext (by simp [transposeUnit, Matrix.transpose_mul])
  | pred m ih =>
    rw [zpow_sub_one, zpow_sub_one, ((Commute.refl A).zpow_left _).inv_right.eq, ih]
    exact Units.ext (by
      change (A ^ (-(m : ℤ))).1ᵀ * (A⁻¹).1ᵀ = ((A⁻¹ * A ^ (-(m : ℤ)) : GL (Fin n) (ZMod 2))).1ᵀ
      rw [Units.val_mul, Matrix.transpose_mul])

/-- The powers of the contragredient local system. -/
theorem zpow_transposeUnit_inv {n : ℕ} (A : GL (Fin n) (ZMod 2)) (m : ℤ) :
    (transposeUnit A⁻¹ ^ m : GL (Fin n) (ZMod 2)).1 = ((A ^ (-m) : GL (Fin n) (ZMod 2)).1)ᵀ := by
  rw [transposeUnit_zpow, inv_zpow']
  rfl

/-- Curves in admissible position stay in it with contragredient local systems. -/
theorem isAdmissiblePair_contragredient {r r' : ℕ} {C : Fin r → DecoratedCurve}
    {C' : Fin r' → DecoratedCurve} (h : IsAdmissiblePair C C') :
    IsAdmissiblePair (fun a => contragredient (C a)) fun a => contragredient (C' a) :=
  h

/-- An isomorphism of local systems gives one of the contragredient local systems. -/
theorem exists_conj_contragredient {n n' : ℕ} {A : GL (Fin n) (ZMod 2)} {B : GL (Fin n') (ZMod 2)}
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n' → ZMod 2))
    (he : ∀ v, e (A.1.mulVec v) = B.1.mulVec (e v)) :
    ∃ e' : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n' → ZMod 2),
      ∀ v, e' ((transposeUnit A⁻¹).1.mulVec v) = (transposeUnit B⁻¹).1.mulVec (e' v) := by
  classical
  let P := LinearMap.toMatrix' e.toLinearMap
  let Q := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
    exact LinearMap.toMatrix'_id
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
    exact LinearMap.toMatrix'_id
  have hP : P * A.1 = B.1 * P := Matrix.toLin'.injective (LinearMap.ext fun v => by
    simpa [P, Matrix.toLin'_mul, LinearMap.toMatrix'_mulVec] using he v)
  have hQ : Qᵀ * (A⁻¹).1ᵀ = (B⁻¹).1ᵀ * Qᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
    refine congrArg Matrix.transpose ?_
    calc (A⁻¹).1 * Q = (A⁻¹).1 * Q * (B.1 * (B⁻¹).1) := by rw [Units.mul_inv, Matrix.mul_one]
      _ = (A⁻¹).1 * (Q * (B.1 * P) * Q) * (B⁻¹).1 := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul]
      _ = Q * (B⁻¹).1 := by
        rw [← hP, ← Matrix.mul_assoc Q P, hQP, Matrix.one_mul, ← Matrix.mul_assoc, Units.inv_mul,
          Matrix.one_mul]
  refine ⟨LinearEquiv.ofLinearMap (Matrix.toLin' Qᵀ) (Matrix.toLin' Pᵀ) ?_ ?_, fun v => ?_⟩
  · rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, hPQ, Matrix.transpose_one, Matrix.toLin'_one]
  · rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, hQP, Matrix.transpose_one, Matrix.toLin'_one]
  · change Qᵀ *ᵥ ((A⁻¹).1ᵀ *ᵥ v) = (B⁻¹).1ᵀ *ᵥ (Qᵀ *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ]

/-- The contragredient of an image is an image of the contragredient. -/
theorem isImage_contragredient {K : ℝ × ℝ → ℝ × ℝ} {c c' : DecoratedCurve}
    (h : c.IsImage K c') : (contragredient c).IsImage K (contragredient c') := by
  obtain ⟨ht, hK, e, ⟨hh, he⟩ | ⟨hh, he⟩⟩ := h
  · obtain ⟨e', he'⟩ := exists_conj_contragredient e he
    exact ⟨ht, hK, e', Or.inl ⟨hh, he'⟩⟩
  · obtain ⟨e', he'⟩ := exists_conj_contragredient (B := c'.monodromy⁻¹) e he
    refine ⟨ht, hK, e', Or.inr ⟨hh, fun v => ?_⟩⟩
    rw [he' v]
    exact congrArg (fun M => M *ᵥ e' v) (by simp [transposeUnit])

end BorderedFloer.CurvePairing
