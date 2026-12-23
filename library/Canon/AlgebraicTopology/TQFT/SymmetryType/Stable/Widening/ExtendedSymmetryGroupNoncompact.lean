import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable


open CliffordAlgebra Matrix

noncomputable section

namespace SymmetryType.WideningExtended

abbrev invTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

attribute [local instance] invTwo

abbrev Qn (n : ℕ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)

def e0 : Fin 1 → ℝ := fun _ => 1

theorem ιInv_ι {n : ℕ} (w : Fin n → ℝ) :
    ExteriorAlgebra.ιInv (equivExterior (Qn n) (ι (Qn n) w)) = w := by
  show ExteriorAlgebra.ιInv (changeForm changeForm.associated_neg_proof (ι (Qn n) w)) = w
  rw [changeForm_ι]; exact ExteriorAlgebra.ι_leftInverse w

theorem sign_of_mem (x : (CliffordAlgebra (Qn 1))ˣ) (hx : x ∈ pinPlus 1) :
    involute (x : CliffordAlgebra (Qn 1)) = x ∨ involute (x : CliffordAlgebra (Qn 1)) = -x :=
  (Subgroup.closure_le (signedUnits (Qn 1))).mpr (by
    rintro u (rfl | ⟨v, hv, -⟩)
    · exact Or.inl (by rw [Units.val_neg, Units.val_one, map_neg, map_one])
    · exact Or.inr (by rw [hv, involute_ι])) hx

theorem ι_e0_comm (x : CliffordAlgebra (Qn 1)) : ι (Qn 1) e0 * x = x * ι (Qn 1) e0 := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | ι v =>
    have hv : v = v 0 • e0 := funext fun k => by
      fin_cases k; simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, e0, smul_eq_mul, mul_one]
    rw [hv, map_smul, mul_smul_comm, smul_mul_assoc]
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

theorem cl1_comm (a b : CliffordAlgebra (Qn 1)) : a * b = b * a := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r b
  | ι v =>
    have hv : v = v 0 • e0 := funext fun k => by
      fin_cases k; simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, e0, smul_eq_mul, mul_one]
    rw [hv, map_smul, smul_mul_assoc, mul_smul_comm, ι_e0_comm]
  | mul a c ha hc => rw [mul_assoc, hc, ← mul_assoc, ha, mul_assoc]
  | add a c ha hc => rw [add_mul, mul_add, ha, hc]

theorem pinPlusCover_spin (z : spinOfPinPlus 1) : pinPlusCover 1 z = 1 := by
  have hz : involute (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) =
      ((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) := congrArg Units.val z.2
  refine Subtype.ext ?_
  ext i j
  change ExteriorAlgebra.ιInv (equivExterior (Qn 1)
    (involute (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) *
      ι (Qn 1) (Pi.single j 1) * ↑(((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ))⁻¹)) i = _
  rw [hz, cl1_comm _ (ι (Qn 1) _), mul_assoc, Units.mul_inv, mul_one, ιInv_ι]
  fin_cases i; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue, Pi.single_eq_same, OneMemClass.coe_one, one_apply_eq]

def minusOne : pinPlus 1 := ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩

theorem minusOne_mem_spinOfPinPlus : minusOne ∈ spinOfPinPlus 1 :=
  Units.ext (show involute (-1 : CliffordAlgebra (Qn 1)) = -1 by rw [map_neg, map_one])

def sgn : ℤˣ →* orthogonalGroup (Fin 1) ℝ where
  toFun ε := ⟨((ε : ℤ) : Matrix (Fin 1) (Fin 1) ℝ), by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [Units.val_one, Int.cast_one]; exact one_mem _
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mem_orthogonalGroup_iff]
      simp only [transpose_neg, transpose_one, mul_neg, mul_one, neg_neg]⟩
  map_one' := Subtype.ext (show (((1 : ℤˣ) : ℤ) : Matrix (Fin 1) (Fin 1) ℝ) = 1 by
    rw [Units.val_one, Int.cast_one])
  map_mul' a b := Subtype.ext (show (((a * b : ℤˣ) : ℤ) : Matrix (Fin 1) (Fin 1) ℝ) =
      ((a : ℤ) : Matrix (Fin 1) (Fin 1) ℝ) * ((b : ℤ) : Matrix (Fin 1) (Fin 1) ℝ) by
    rw [Units.val_mul, Int.cast_mul])

theorem sgn_neg_one :
    ((sgn (-1) : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) =
      1 - (2 : ℝ) • vecMulVec e0 e0 := by
  show (((-1 : ℤˣ) : ℤ) : Matrix (Fin 1) (Fin 1) ℝ) = _
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  ext i j
  fin_cases i; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue, Matrix.neg_apply, one_apply_eq, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, e0, mul_one, smul_eq_mul]
  norm_num

theorem extendedSymmetryGroup_int :
    Nonempty (ExtendedSymmetryGroup (1 : Multiplicative ℤ →* orthogonalGroup (Fin 1) ℝ)
      (ℤˣ × Multiplicative ℤ)) := by
  let f := Units.map (involute : CliffordAlgebra (Qn 1) →ₐ[ℝ] _).toMonoidHom
  have hs (u : pinPlus 1) : f u = u ∨ f u = -u :=
    (sign_of_mem _ u.2).imp Units.ext
      (fun h => Units.ext (by rw [Units.val_neg]; exact h))
  refine ⟨{ isTopologicalGroup := inferInstance
            j := MonoidHom.inr ℤˣ _
            isEmbedding_j := isEmbedding_prodMkRight (1 : ℤˣ)
            ρhat := (MonoidHom.fst _ _).prod (sgn.comp (MonoidHom.fst _ _))
            continuous_ρhat := continuous_fst.prodMk
              ((continuous_of_discreteTopology (f := sgn)).comp continuous_fst)
            ρhat_j := fun _ => Prod.ext rfl (map_one sgn)
            mem_range_j_iff := fun x =>
              ⟨by rintro ⟨h, rfl⟩; rfl, fun hx => ⟨x.2, Prod.ext hx.symm rfl⟩⟩
            γ := (-1, 1)
            γ_mul_self := Prod.ext (Int.units_mul_self _) (mul_one _)
            ρhat_γ := ⟨e0, by
              simp only [dotProduct, e0, mul_one, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, one_smul], rfl, sgn_neg_one⟩
            conj_ker := fun k _ => mul_inv_cancel_comm _ _
            spinLift := 1
            ρ_spinLift := fun z => (pinPlusCover_spin z).symm
            conj_pinPullback := fun ξ _ h x _ => ?_ }⟩
  let c : pinPlus 1 := ξ * x * ξ⁻¹ * x⁻¹
  have hc : c ∈ spinOfPinPlus 1 := by
    change f ((ξ * x * ξ⁻¹ * x⁻¹ : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) = _
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    rcases hs ξ with h1 | h1 <;> rcases hs x with h2 | h2 <;>
      simp only [h1, h2, neg_mul, mul_neg, inv_neg, neg_neg, Subgroup.coe_subtype, c,
        Subgroup.coe_mul, Subgroup.coe_inv]
  have hπ (z : spinOfPinPlus 1) :
      ((-1, 1) : ℤˣ × Multiplicative ℤ) * MonoidHom.inr ℤˣ _ h *
          ((-1, 1) : ℤˣ × Multiplicative ℤ)⁻¹ =
        MonoidHom.inr ℤˣ _ ((1 : spinOfPinPlus 1 →* Multiplicative ℤ) z * h) := by
    rw [mul_inv_cancel_comm, MonoidHom.one_apply, one_mul]
  rcases sign_of_mem _ x.2 with hx | hx
  · refine ⟨⟨c, hc⟩, ?_, hπ _⟩
    simp only [c, Subgroup.coe_mul, Units.val_mul, hx]
  · refine ⟨⟨minusOne * c, mul_mem minusOne_mem_spinOfPinPlus hc⟩, ?_, hπ _⟩
    simp only [c, minusOne, Subgroup.coe_mul, Units.val_mul, Units.val_neg, hx, neg_mul,
      mul_neg, one_mul]

theorem not_compactSpace : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  not_finite (Multiplicative ℤ)

end SymmetryType.WideningExtended
