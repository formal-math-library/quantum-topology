import Canon.Hopf.Integral
import Canon.Models.QuantumSl2.SmallCasimir
import Canon.Lemmas.Hopf.IntegralField
import Canon.Models.QuantumSl2.SmallRMatrix
import Canon.Models.QuantumSl2.SmallHexagon

/-!
# The left integral on the small quantum group of `sl₂`

The form reading off the coefficient of `F ^ (ℓ-1) K⁻¹ E ^ (ℓ-1)` is a left integral on
`u_q(sl₂)` for the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, and every left integral is a multiple of it.
-/

noncomputable section

open UqSl2 TensorProduct

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ] [IsSmallRoot q ℓ]

/-- The top form on a monomial `F ^ i K ^ n E ^ j`. -/
theorem topForm_monomial (hζ : IsPrimitiveRoot (q : k) ℓ) (i n j : ℕ) :
    topForm q hζ ((toSmall q ℓ (gen Gen.F)) ^ i * (toSmall q ℓ (gen Gen.K)) ^ n *
      (toSmall q ℓ (gen Gen.E)) ^ j) =
      if i = ℓ - 1 ∧ j = ℓ - 1 ∧ ((n : ZMod ℓ) + 1 = 0) then (ℓ : k) else 0 := by
  have hl : ℓ - 1 < ℓ := Nat.sub_lt (NeZero.pos ℓ) Nat.one_pos
  rw [← sum_rootExp_smul_weightIdem hζ, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, map_sum, map_smul, topForm, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have e : ∀ g : ZMod ℓ, ∑ h : ZMod ℓ, rootExp q h *
      weightCoeff hζ (ℓ - 1) h (ℓ - 1) ((toSmall q ℓ (gen Gen.F)) ^ i * weightIdem q g *
        (toSmall q ℓ (gen Gen.E)) ^ j) =
      if i = ℓ - 1 ∧ j = ℓ - 1 then rootExp q g else 0 := fun g => by
    rw [show (toSmall q ℓ (gen Gen.F)) ^ i * weightIdem q g * (toSmall q ℓ (gen Gen.E)) ^ j =
      weightMon q i g j from rfl,
      Fintype.sum_eq_single g fun h hh => by
        rw [weightCoeff_weightMon hζ hl hl, if_neg fun e => hh e.2.1.symm, mul_zero],
      weightCoeff_weightMon hζ hl hl]
    split_ifs <;> simp_all
  simp only [e, mul_ite, mul_zero, ← rootExp_add hζ.pow_eq_one]
  by_cases hij : i = ℓ - 1 ∧ j = ℓ - 1
  · simp only [hij, and_self, if_true, true_and]
    rw [Finset.sum_congr rfl fun h _ => show rootExp q ((n : ZMod ℓ) * h + h) =
      rootExp q (h * ((n : ZMod ℓ) + 1)) by congr 1; ring, sum_rootExp_mul hζ]
  · rw [if_neg fun e => hij ⟨e.1, e.2.1⟩]
    simp [if_neg hij]

omit [NeZero ℓ] in
/-- The coproduct of a power of `F`: the second legs are powers of `F`, the top one with first leg
a power of `K⁻¹`. -/
theorem exists_comul_F_pow (a : ℕ) :
    ∃ u : ℕ → SmallU q ℓ, u a = (toSmall q ℓ (gen Gen.Kinv)) ^ a ∧ Coalgebra.comul (R :=
      k) ((toSmall q ℓ (gen Gen.F)) ^ a) =
      ∑ i ∈ Finset.range (a + 1), u i ⊗ₜ[k] ((toSmall q ℓ (gen Gen.F)) ^ i) := by
  induction a with
  | zero => exact ⟨fun _ => 1, by simp, by simp [Algebra.TensorProduct.one_def]⟩
  | succ a ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨fun i => (if i ≤ a then (toSmall q ℓ (gen Gen.F)) * u i else 0) +
      (if 1 ≤ i then (toSmall q ℓ (gen Gen.Kinv)) * u (i - 1) else 0),
      by simp [hu, pow_succ'], ?_⟩
    rw [pow_succ', Bialgebra.comul_mul, SmallR.comul_F, he, Finset.mul_sum]
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ', add_tmul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (a + 1), if_neg (by omega), zero_tmul, add_zero]
      exact Finset.sum_congr rfl fun i hi => by
        rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    · rw [Finset.sum_range_succ' _ (a + 1), if_neg (by omega), zero_tmul, add_zero]
      simp

omit [NeZero ℓ] in
/-- The coproduct of a power of `E`: the second legs are monomials `K ^ (c-j) E ^ j`, the top one
with first leg `1`. -/
theorem exists_comul_E_pow (c : ℕ) :
    ∃ w : ℕ → SmallU q ℓ, w c = 1 ∧ Coalgebra.comul (R := k) ((toSmall q ℓ (gen Gen.E)) ^ c) =
      ∑ j ∈ Finset.range (c + 1), w j ⊗ₜ[k] ((toSmall q ℓ (gen Gen.K)) ^ (c - j) *
        (toSmall q ℓ (gen Gen.E)) ^ j) := by
  induction c with
  | zero => exact ⟨fun _ => 1, rfl, by simp [Algebra.TensorProduct.one_def]⟩
  | succ c ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨fun j => (if j ≤ c then UqSl2.qm q ^ j • (w j * (toSmall q ℓ (gen Gen.E))) else 0) +
      (if 1 ≤ j then w (j - 1) else 0), by simp [hw], ?_⟩
    rw [pow_succ, Bialgebra.comul_mul, SmallR.comul_E, he, Finset.sum_mul]
    simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, add_tmul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (c + 1), if_neg (by omega), zero_tmul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      have hEK : (toSmall q ℓ (gen Gen.E)) ^ j * (toSmall q ℓ (gen Gen.K)) =
        UqSl2.qm q ^ j • ((toSmall q ℓ (gen Gen.K)) * (toSmall q ℓ (gen Gen.E)) ^ j) := by
        simpa using SmallDrinfeld.E_pow_mul_K_pow (q := q) (ℓ := ℓ) j 1
      rw [if_pos hj, mul_assoc, hEK,
        mul_smul_comm, tmul_smul, smul_tmul', ← mul_assoc, ← pow_succ,
        show c - j + 1 = c + 1 - j by omega]
    · rw [Finset.sum_range_succ' _ (c + 1), if_neg (by omega), zero_tmul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_assoc, pow_succ]

/-- The top form is a left integral. -/
theorem isLeftIntegralOn_topForm (hζ : IsPrimitiveRoot (q : k) ℓ) :
    Hopf.IsLeftIntegralOn k (topForm q hζ) := by
  intro x
  set L : SmallU q ℓ →ₗ[k] SmallU q ℓ := (TensorProduct.rid k (SmallU q ℓ)).toLinearMap ∘ₗ
    (topForm q hζ).lTensor (SmallU q ℓ) ∘ₗ Coalgebra.comul with hL
  suffices L = (topForm q hζ).smulRight (1 : SmallU q ℓ) by
    simpa [hL] using LinearMap.congr_fun this x
  refine (smallPbwBasis q ℓ).ext fun ⟨a, b, c⟩ => ?_
  rw [smallPbwBasis_apply, map_mul (toSmall q ℓ), map_mul (toSmall q ℓ), map_pow (toSmall q ℓ),
    map_pow (toSmall q ℓ), map_pow (toSmall q ℓ), LinearMap.smulRight_apply,
    topForm_monomial hζ]
  obtain ⟨u, hu, hF⟩ := exists_comul_F_pow (q := q) (ℓ := ℓ) (a : ℕ)
  obtain ⟨w, hw, hE⟩ := exists_comul_E_pow (q := q) (ℓ := ℓ) (c : ℕ)
  simp only [hL, LinearMap.comp_apply, LinearEquiv.coe_coe, Bialgebra.comul_mul, hF, hE,
    SmallDrinfeld.comul_small_K_pow, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  have e : ∀ (i j : ℕ), topForm q hζ ((toSmall q ℓ (gen Gen.F)) ^ i *
    (toSmall q ℓ (gen Gen.K)) ^ b.val * ((toSmall q ℓ (gen Gen.K)) ^ ((c : ℕ) - j) *
    (toSmall q ℓ (gen Gen.E)) ^ j)) =
      if i = ℓ - 1 ∧ j = ℓ - 1 ∧ (((b.val + ((c : ℕ) - j) : ℕ) : ZMod ℓ) + 1 = 0)
      then (ℓ : k) else 0 := fun i j => by
    rw [← topForm_monomial hζ, ← mul_assoc, mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ i), ← pow_add]
  simp only [e]
  have ha := a.isLt
  have hc := c.isLt
  by_cases hac : (a : ℕ) = ℓ - 1 ∧ (c : ℕ) = ℓ - 1
  · rw [Finset.sum_eq_single (c : ℕ) (fun j hj hj' => Finset.sum_eq_zero fun i _ => by
        rw [if_neg (fun e => hj' (by omega)), zero_smul]) (by simp),
      Finset.sum_eq_single (a : ℕ) (fun i hi hi' => by
        rw [if_neg (fun e => hi' (by omega)), zero_smul]) (by simp), hu, hw, Nat.sub_self,
      add_zero, mul_one]
    simp only [hac, true_and, ZMod.natCast_zmod_val]
    split_ifs with hb
    · congr 1
      have hb' : b.val = ℓ - 1 := by
        refine eq_of_natCast_eq (Nat.sub_lt (NeZero.pos ℓ) Nat.one_pos)
          (by have := ZMod.val_lt b; omega) ?_
        rw [ZMod.natCast_zmod_val, Nat.cast_sub (NeZero.one_le), ZMod.natCast_self, Nat.cast_one,
          zero_sub]
        exact eq_neg_of_add_eq_zero_left hb
      rw [hb']
      exact SmallR.Kinv_pow_mul_K_pow _
    · simp
  · rw [if_neg fun e => hac ⟨e.1, e.2.1⟩, zero_smul]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi hj
    rw [if_neg fun e => hac ⟨by omega, by omega⟩, zero_smul]

/-- The top form is not zero. -/
theorem topForm_ne_zero (hζ : IsPrimitiveRoot (q : k) ℓ) :
    topForm q hζ ≠ (0 : SmallU q ℓ →ₗ[k] k) := by
  intro h
  have e := topForm_monomial hζ (ℓ - 1) (ℓ - 1) (ℓ - 1)
  rw [h, LinearMap.zero_apply, if_pos ⟨rfl, rfl, by
    rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one]; ring⟩] at e
  exact natCast_order_ne_zero hζ e.symm

/-- Every left integral is a multiple of the top form. -/
theorem exists_eq_smul_topForm (hζ : IsPrimitiveRoot (q : k) ℓ) {lam : SmallU q ℓ →ₗ[k] k}
    (hlam : Hopf.IsLeftIntegralOn k lam) : ∃ c : k, lam = c • topForm q hζ :=
  Hopf.IsLeftIntegralOn.exists_eq_smul (H := SmallU q ℓ) (isLeftIntegralOn_topForm hζ)
    (topForm_ne_zero hζ) hlam

end HenningsSmall
