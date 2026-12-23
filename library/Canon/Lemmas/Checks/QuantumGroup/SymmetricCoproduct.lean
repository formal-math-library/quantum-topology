/-
The symmetric coproduct of the h-adic quantum group, in the generators `E K^(-1/2)`, `K^(1/2) F`.
-/
import Canon.QuantumGroup.UhMultiplicativeRMatrix
import Canon.Lemmas.QuantumGroup.UhSl2Rep

/-!
# Generators with a symmetric coproduct

Let `UhB k C t` be the `h`-adic quantum group of a Cartan datum, with `K_i = e^{d_i t h H_i}`, and
`K_i^(1/2) = e^{d_i t h H_i / 2}`.  The elements `E_i K_i^(-1/2)`, `K_i^(1/2) F_i` and `H_i` satisfy
the same relations as `E_i`, `F_i` and `H_i`: there is an automorphism `θ` with these values.  The
coproduct `drinfeldJimboComul`, with `Δ E_i = E_i ⊗̂ K_i + 1 ⊗̂ E_i`, has the symmetric form
`Δ x = x ⊗̂ K_i^(1/2) + K_i^(-1/2) ⊗̂ x` on the first two.
-/

open PowerSeries QuantumGroup QuantumGroup.UhB

namespace Checks.SymmetricCoproduct

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t u : k⟦X⟧)

omit [Algebra ℚ k] in
/-- The exponent `X T s` is odd in `s`. -/
theorem cartanArg_smul_neg (n : ℕ) : cartanArg k (n • -u) = -cartanArg k (n • u) := by
  simp [cartanArg]

/-- The unit `e^{d_i u h H_i}` of `UhB k C t`. -/
noncomputable def cartanExp (i : I) : (UhB k C t)ˣ where
  val := cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k (C.d i • u)))
  inv := cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k (C.d i • -u)))
  val_inv := by
    rw [cartanArg_smul_neg, cartanEval_exp_mul_neg]
  inv_val := by
    rw [cartanArg_smul_neg, ← map_mul, mul_comm, map_mul, cartanEval_exp_mul_neg]

/-- `e^{-d_i u h H_i}` is the inverse of `e^{d_i u h H_i}`. -/
theorem cartanExp_neg (i : I) : cartanExp k C t (-u) i = (cartanExp k C t u i)⁻¹ :=
  Units.ext rfl

/-- The square of `e^{d_i u h H_i}` is `e^{2 d_i u h H_i}`. -/
theorem cartanExp_mul_self (i : I) :
    cartanExp k C t u i * cartanExp k C t u i = cartanExp k C t (u + u) i := by
  refine Units.ext ?_
  change cartanEval k _ _ * cartanEval k _ _ = cartanEval k _ _
  rw [← cartanEval_add_exp _ (Commute.refl _), ← two_smul ℕ (H k C t i), cartanEval_nsmul_exp,
    smul_comm, two_smul]

/-- `e^{d_i u h H_i} E_j = e^{d_i a_ij u h} E_j e^{d_i u h H_i}`. -/
theorem cartanExp_mul_E (i j : I) : (cartanExp k C t u i : UhB k C t) * E k C t j =
    (((q k u ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t j * cartanExp k C t u i) := by
  rw [q_pow_zpow_val]
  exact cartanEval_exp_mul_of_sub_eq_zsmul _ (H_mul_E_sub k C t i j)

/-- `e^{d_i u h H_i} F_j = e^{-d_i a_ij u h} F_j e^{d_i u h H_i}`. -/
theorem cartanExp_mul_F (i j : I) : (cartanExp k C t u i : UhB k C t) * F k C t j =
    (((q k u ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (F k C t j * cartanExp k C t u i) := by
  rw [q_pow_zpow_val]
  refine cartanEval_exp_mul_of_sub_eq_zsmul _ ?_
  rw [H_mul_F_sub, neg_smul]

/-- `e^{d_i u h H_i}` commutes with `H_j`. -/
theorem commute_cartanExp_H (i j : I) : Commute (cartanExp k C t u i : UhB k C t) (H k C t j) :=
  cartanEval_commute (H_mul_H k C t i j) _

/-- The elements `e^{d_i u h H_i}` commute with each other. -/
theorem commute_cartanExp (u' : k⟦X⟧) (i j : I) :
    Commute (cartanExp k C t u i : UhB k C t) (cartanExp k C t u' j) :=
  (cartanEval_commute (commute_cartanExp_H k C t u i j).symm _).symm

/-- `e^{d_i u h H_i}` commutes with `F_j E_j`. -/
theorem commute_cartanExp_F_mul_E (i j : I) :
    Commute (cartanExp k C t u i : UhB k C t) (F k C t j * E k C t j) := by
  rw [commute_iff_eq, ← mul_assoc, cartanExp_mul_F, smul_mul_assoc, mul_assoc, cartanExp_mul_E,
    mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_smul, mul_assoc]

/-- The elements `E_i e^{d_i u h H_i}`, `e^{-d_i u h H_i} F_i` and `H_i` satisfy the defining
relations of `UhB k C t`. -/
theorem shift_relations : ∀ r ∈ relators k t C,
    preEval k (fun i => E k C t i * (cartanExp k C t u i : UhB k C t))
      (fun i => (cartanExp k C t (-u) i : UhB k C t) * F k C t i) (H k C t) r = 0 := by
  refine preEval_eq_zero_of_relations _ _ _ (H_mul_H k C t) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
  · rw [mul_assoc, (commute_cartanExp_H k C t u j i).eq, ← mul_assoc, ← mul_assoc, ← sub_mul,
      H_mul_E_sub, smul_mul_assoc]
  · rw [← mul_assoc, ← (commute_cartanExp_H k C t (-u) j i).eq, mul_assoc, mul_assoc, ← mul_sub,
      H_mul_F_sub, mul_neg, mul_smul_comm]
  · rw [← cartan_eq_cartanEval, ← E_mul_F_sub]
    congr 1
    · rw [mul_assoc, ← mul_assoc _ _ (F k C t i), cartanExp_neg, Units.mul_inv, one_mul]
    · rw [mul_assoc, ← mul_assoc (F k C t i), ← (commute_cartanExp_F_mul_E k C t u i i).eq,
        ← mul_assoc, cartanExp_neg, Units.inv_mul, one_mul]
  · have h1 : E k C t i * (cartanExp k C t u i : UhB k C t) *
          ((cartanExp k C t (-u) j : UhB k C t) * F k C t j) =
        (((q k u ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (E k C t i * (cartanExp k C t (-u) j : UhB k C t) *
            (F k C t j * (cartanExp k C t u i : UhB k C t))) := by
      rw [mul_assoc, ← mul_assoc _ _ (F k C t j), (commute_cartanExp k C t u (-u) i j).eq,
        mul_assoc _ _ (F k C t j), cartanExp_mul_F, mul_smul_comm, mul_smul_comm, mul_assoc]
    have h2 : (cartanExp k C t (-u) j : UhB k C t) * F k C t j *
          (E k C t i * (cartanExp k C t u i : UhB k C t)) =
        (((q k (-u) ^ C.d j) ^ C.cartan j i : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (E k C t i * (cartanExp k C t (-u) j : UhB k C t) *
            (F k C t j * (cartanExp k C t u i : UhB k C t))) := by
      rw [mul_assoc, ← mul_assoc (F k C t j), ← E_mul_F_of_ne k C t hij, mul_assoc, ← mul_assoc,
        cartanExp_mul_E, smul_mul_assoc]
    rw [h1, h2, q_neg_eq, inv_pow, inv_zpow', zpow_neg, zpow_neg, q_pow_cartan_symm k C u i j]
  · refine qSerre_mul_right_eq_zero _ _ (cartanExp_mul_E k C t u i i) (cartanExp_mul_E k C t u i j)
      ?_ (commute_cartanExp k C t u u i j).eq (qSerre_E k C t hij)
    rw [cartanExp_mul_E, q_pow_cartan_symm k C u j i]
  · have e1 : ∀ l : I, (cartanExp k C t (-u) l : UhB k C t) * F k C t l = F k C t l *
        ((((q k (-u) ^ C.d l) ^ (-C.cartan l l) : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (cartanExp k C t (-u) l : UhB k C t)) := fun l => by
      rw [cartanExp_mul_F, mul_smul_comm]
    rw [e1, e1]
    refine qSerre_mul_right_eq_zero
      (a := (((q k (-u) ^ C.d i) ^ (-C.cartan i i) : (k⟦X⟧)ˣ) : k⟦X⟧))
      (b := (((q k (-u) ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧)) _ _ ?_ ?_ ?_ ?_
      (qSerre_F k C t hij)
    · rw [smul_mul_assoc, cartanExp_mul_F, mul_smul_comm]
    · rw [smul_mul_assoc, cartanExp_mul_F, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, cartanExp_mul_F, mul_smul_comm, smul_comm, zpow_neg,
        q_pow_cartan_symm k C (-u) j i, ← zpow_neg]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, (commute_cartanExp k C t (-u) (-u) i j).eq,
        mul_comm]

/-- The homomorphism from `UhB k C t` to itself with `E_i ↦ E_i e^{d_i u h H_i}`,
`F_i ↦ e^{-d_i u h H_i} F_i` and `H_i ↦ H_i`. -/
noncomputable def shift : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
  lift k C t (fun i => E k C t i * (cartanExp k C t u i : UhB k C t))
    (fun i => (cartanExp k C t (-u) i : UhB k C t) * F k C t i) (H k C t)
    (shift_relations k C t u)

/-- `shift` sends `E_i` to `E_i e^{d_i u h H_i}`. -/
theorem shift_E (i : I) :
    shift k C t u (E k C t i) = E k C t i * (cartanExp k C t u i : UhB k C t) :=
  lift_E _ _ _ _ i

/-- `shift` sends `F_i` to `e^{-d_i u h H_i} F_i`. -/
theorem shift_F (i : I) :
    shift k C t u (F k C t i) = (cartanExp k C t (-u) i : UhB k C t) * F k C t i :=
  lift_F _ _ _ _ i

/-- `shift` fixes `H_i`. -/
theorem shift_H (i : I) : shift k C t u (H k C t i) = H k C t i :=
  lift_H _ _ _ _ i

/-- The homomorphism `shift` fixes the exponentials of the `H_i`. -/
theorem shift_cartanExp (u' : k⟦X⟧) (i : I) :
    shift k C t u (cartanExp k C t u' i : UhB k C t) = cartanExp k C t u' i := by
  change shift k C t u (cartanEval k _ _) = cartanEval k _ _
  rw [map_cartanEval, shift_H]

/-- The homomorphisms `shift` at `u` and `-u` are inverse to each other. -/
theorem shift_comp_shift_neg :
    (shift k C t u).comp (shift k C t (-u)) = AlgHom.id k⟦X⟧ (UhB k C t) := by
  refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [AlgHom.comp_apply, shift_E, map_mul, shift_cartanExp, shift_E, mul_assoc, cartanExp_neg,
      Units.mul_inv, mul_one, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, shift_F, map_mul, shift_cartanExp, shift_F, ← mul_assoc, cartanExp_neg,
      cartanExp_neg, inv_inv, Units.mul_inv, one_mul, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, shift_H, shift_H, AlgHom.id_apply]

/-- The automorphism of `UhB k C t` with `E_i ↦ E_i e^{d_i u h H_i}`,
`F_i ↦ e^{-d_i u h H_i} F_i` and `H_i ↦ H_i`. -/
noncomputable def shiftEquiv : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t :=
  AlgEquiv.ofAlgHom (shift k C t u) (shift k C t (-u)) (shift_comp_shift_neg k C t u)
    (by simpa using shift_comp_shift_neg k C t (-u))

/-- The exponentials of the `H_i` are group-like for `drinfeldJimboComul`. -/
theorem comul_cartanExp (i : I) :
    drinfeldJimboComul k C t (cartanExp k C t u i : UhB k C t) =
      Hadic.tmul k (cartanExp k C t u i : UhB k C t) (cartanExp k C t u i : UhB k C t) := by
  rw [drinfeldJimboComul_eq, AlgHom.comp_apply]
  exact (congrArg _ (comul_cartanEval_exp k C t i (C.d i • u))).trans
    (Hadic.completedTensorComm_tmul ..)

/-- **The coproduct is symmetric in the generators `E_i K_i^(-1/2)`, `K_i^(1/2) F_i`.**  There are
units `M_i` with `M_i² = K_i` and an automorphism `θ` of `UhB k C t`, with
`θ E_i = E_i M_i⁻¹`, `θ F_i = M_i F_i` and `θ H_i = H_i`, such that the coproduct
`drinfeldJimboComul` sends each `x = θ E_i` and each `x = θ F_i` to `x ⊗̂ M_i + M_i⁻¹ ⊗̂ x`. -/
theorem exists_symmetric_generators :
    ∃ (M : I → (UhB k C t)ˣ) (θ : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t), ∀ i, M i * M i = K k C t i ∧
      θ (E k C t i) = E k C t i * ((M i)⁻¹ : (UhB k C t)ˣ) ∧
      θ (F k C t i) = (M i : UhB k C t) * F k C t i ∧ θ (H k C t i) = H k C t i ∧
      drinfeldJimboComul k C t (θ (E k C t i)) = Hadic.tmul k (θ (E k C t i)) (M i : UhB k C t) +
        Hadic.tmul k (((M i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (θ (E k C t i)) ∧
      drinfeldJimboComul k C t (θ (F k C t i)) = Hadic.tmul k (θ (F k C t i)) (M i : UhB k C t) +
        Hadic.tmul k (((M i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (θ (F k C t i)) := by
  let v : k⟦X⟧ := (2⁻¹ : ℚ) • t
  have hv : v + v = t := by
    rw [← two_smul ℚ v, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hK : ∀ i, cartanExp k C t v i * cartanExp k C t v i = K k C t i := fun i => by
    rw [cartanExp_mul_self, hv]
    exact Units.ext (K_eq_cartanEval k C t i).symm
  have hE : ∀ i, shiftEquiv k C t (-v) (E k C t i) =
      E k C t i * ((cartanExp k C t v i)⁻¹ : (UhB k C t)ˣ) := fun i => by
    rw [← cartanExp_neg]
    exact lift_E _ _ _ _ i
  have hF : ∀ i, shiftEquiv k C t (-v) (F k C t i) =
      (cartanExp k C t v i : UhB k C t) * F k C t i := fun i => by
    refine (lift_F _ _ _ _ i).trans ?_
    rw [neg_neg]
  refine ⟨cartanExp k C t v, shiftEquiv k C t (-v), fun i =>
    ⟨hK i, hE i, hF i, lift_H _ _ _ _ i, ?_, ?_⟩⟩
  · rw [hE, map_mul, ← cartanExp_neg, comul_cartanExp, drinfeldJimboComul, lift_E, add_mul,
      Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, one_mul, cartanExp_neg, ← hK, Units.val_mul,
      mul_assoc, Units.mul_inv, mul_one]
  · rw [hF, map_mul, comul_cartanExp, drinfeldJimboComul, lift_F, mul_add, Hadic.tmul_mul_tmul,
      Hadic.tmul_mul_tmul, mul_one, ← hK, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]

end Checks.SymmetricCoproduct
