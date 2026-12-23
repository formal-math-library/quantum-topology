/-
The coloured values of the unknot as polynomials in the framing variable.
-/
import Canon.Lemmas.LowDimensionalTopology.OoguriVafa.UnknotCauchy
import Canon.Lemmas.LowDimensionalTopology.UnknotRecursion.Recursion
import Canon.Lemmas.SkeinStructure.EllipticHall.DegreeTwist

/-!
# The hook and content formula in the framing variable

The value of the unknot coloured by a diagram `μ` is a Laurent polynomial in `a`, a product over
the cells of `μ`.

## Main definitions

* `BareCurves.hookContent`: the product over the cells.
* `BareCurves.unknotPart`: the symmetric functions at the positive and at the negative powers.

## Main results

* `BareCurves.eval₂_hookContent`: its value at a unit.
* `BareCurves.hookContent_eq_specializePowerSum`: it is the Schur function at the power sums
  `(a ^ k - a ^ (-k)) / (s ^ k - s ^ (-k))`.
* `BareCurves.hookContent_eq_sum`: it is a sum of products of symmetric functions, one for the
  positive and one for the negative powers of `a`.
* `BareCurves.hookContent_coeff_ne_zero`: the two lowest coefficients do not vanish.
-/

open Homfly.TorusKnot LaurentPolynomial SymmetricFunction

noncomputable section

namespace BareCurves

variable {K : Type*} [Field K]

/-- The value `H_μ` of the unknot, a Laurent polynomial in `a`. -/
def hookContent (s : Kˣ) (μ : YoungDiagram) : K[T;T⁻¹] :=
  ∏ c ∈ μ.cells, C ((s : K) ^ (μ.hookLength c) - (s : K)⁻¹ ^ (μ.hookLength c))⁻¹ *
    (C ((s ^ ((c.2 : ℤ) - c.1) : Kˣ) : K) * T 1 - C ((s ^ ((c.1 : ℤ) - c.2) : Kˣ) : K) * T (-1))

/-- A Laurent polynomial over an infinite field that vanishes at all units is zero. -/
theorem eq_zero_of_forall_eval₂ [Infinite K] {G : K[T;T⁻¹]}
    (h : ∀ L : Kˣ, eval₂ (RingHom.id K) L G = 0) : G = 0 := by
  obtain ⟨m, f, hf⟩ := G.exists_T_pow
  have hf0 : f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot f ?_
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun x hx => ?_
    have e := congrArg (eval₂ (RingHom.id K) (Units.mk0 x hx.2)) hf
    rw [eval₂_toLaurent, map_mul, h, zero_mul, Polynomial.eval₂_id] at e
    exact e
  rw [hf0, map_zero] at hf
  exact ((isUnit_T (m : ℤ)).mul_left_eq_zero).1 hf.symm

/-- At a unit it is the product of the quotients of brackets. -/
theorem eval₂_hookContent (s L : Kˣ) (μ : YoungDiagram) :
    eval₂ (RingHom.id K) L (hookContent s μ) = LowDimensionalTopology.hookContent s L μ := by
  rw [hookContent, map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [map_mul, map_sub, map_mul, map_mul, eval₂_C, eval₂_C, eval₂_C, eval₂_T, eval₂_T,
    RingHom.id_apply, RingHom.id_apply, RingHom.id_apply, bracket, bracket, mul_zpow, mul_zpow,
    ← zpow_mul, ← zpow_mul, ← Units.val_mul, ← Units.val_mul, div_eq_inv_mul, mul_one,
    mul_neg_one, mul_comm (L ^ (1 : ℤ)), mul_comm (L ^ (-1 : ℤ)), neg_sub]
  simp

variable [Algebra ℚ K] {s : Kˣ} (hs : ∀ m : ℤ, m ≠ 0 → s ^ m ≠ 1)

include hs in
/-- The value of the unknot is a specialised Schur function. -/
theorem hookContent_eq_specializePowerSum (μ : YoungDiagram) :
    hookContent s μ = specializePowerSum (fun k : ℕ =>
      C (bracket s k)⁻¹ * (T (k : ℤ) - T (-(k : ℤ)))) (schur ℚ μ) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  refine sub_eq_zero.1 (eq_zero_of_forall_eval₂ fun L => ?_)
  rw [map_sub, sub_eq_zero, ringHom_specializePowerSum, eval₂_hookContent]
  refine (specializePowerSum_schur_hookContent hs μ L).symm.trans
    (congrArg (fun p => specializePowerSum p (schur ℚ μ)) (funext fun k => ?_))
  rw [map_mul, map_sub, eval₂_C, eval₂_T, eval₂_T, RingHom.id_apply, ← bracket, div_eq_inv_mul]

variable (s) in
/-- The symmetric functions at the powers of `a`, for `c = 1` the positive ones, for `c = -1` the
negative ones: the complete functions of the sequence `c p_k / (s ^ k - s ^ (-k))`. -/
def unknotPart (c : K) (p : ℕ) : MvPolynomial ℕ K :=
  completeOfPowerSum (fun k => MvPolynomial.C (c * (bracket s k)⁻¹) * powerSum K k) p

include hs in
/-- **The identity of Cauchy, sorted by the powers of `a`.** -/
theorem hookContent_eq_sum (μ : YoungDiagram) :
    hookContent s μ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ.card,
      C ((schurBasis K).repr (unknotPart s 1 x.1 * unknotPart s (-1) x.2) μ) *
        T ((x.1 : ℤ) - x.2) := by
  classical
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  refine sub_eq_zero.1 (eq_zero_of_forall_eval₂ fun L => ?_)
  rw [map_sub, sub_eq_zero, hookContent_eq_specializePowerSum hs, ringHom_specializePowerSum,
    map_sum]
  simp only [map_mul, map_sub, eval₂_C, eval₂_T, RingHom.id_apply]
  set p : ℕ → K := fun k =>
    (bracket s k)⁻¹ * (((L ^ (k : ℤ) : Kˣ) : K) - ((L ^ (-(k : ℤ)) : Kˣ) : K)) with hp
  have h := sum_specializePowerSum_schur_mul (fun k => (MvPolynomial.C (p k) : MvPolynomial ℕ K))
    (powerSum K) μ.card
  have h1 : (fun k => (MvPolynomial.C (p k) : MvPolynomial ℕ K) * powerSum K k) = fun k : ℕ =>
      MvPolynomial.C (L : K) ^ k * (MvPolynomial.C (1 * (bracket s k)⁻¹) * powerSum K k) +
      MvPolynomial.C (L⁻¹ : K) ^ k * (MvPolynomial.C (-1 * (bracket s k)⁻¹) * powerSum K k) := by
    funext k
    rw [← map_pow, ← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add]
    congr 2
    simp only [hp, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    ring
  rw [h1, completeOfPowerSum_add] at h
  have h2 := congrArg (fun x => (schurBasis K).repr x μ) h
  simp only [map_sum, Finsupp.finsetSum_apply] at h2
  refine Eq.trans ?_ (h2.trans (Finset.sum_congr rfl fun x _ => ?_))
  · have h3 : ∀ ν : YoungDiagram, (schurBasis K).repr ((specializePowerSum fun k =>
        (MvPolynomial.C (p k) : MvPolynomial ℕ K)) (schur ℚ ν) *
          specializePowerSum (powerSum K) (schur ℚ ν)) μ =
        if ν = μ then specializePowerSum p (schur ℚ ν) else 0 := fun ν => by
      rw [← ringHom_specializePowerSum MvPolynomial.C,
        LowDimensionalTopology.OoguriVafa.specializePowerSum_powerSum_schur, ← MvPolynomial.smul_eq_C_mul,
        map_smul, ← schurBasis_apply K, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun ν _ => h3 ν, Finset.sum_ite_eq' _ μ, if_pos (by simp)]
  · rw [completeOfPowerSum_scale, completeOfPowerSum_scale, ← map_pow, ← map_pow,
      mul_mul_mul_comm, ← map_mul, ← MvPolynomial.smul_eq_C_mul, map_smul]
    simp only [Finsupp.smul_apply, smul_eq_mul, unknotPart]
    rw [mul_comm, zpow_sub]
    simp

omit [Algebra ℚ K] in
/-- The two lowest coefficients of a product of brackets. -/
theorem coeff_prod_cells {ι : Type*} (S : Finset ι) (α : ι → Kˣ) :
    (∀ m < -(S.card : ℤ), (∏ c ∈ S, (C (α c : K) * T 1 - C ((α c)⁻¹ : K) * T (-1))).coeff m = 0) ∧
    (∏ c ∈ S, (C (α c : K) * T 1 - C ((α c)⁻¹ : K) * T (-1))).coeff (-(S.card : ℤ)) =
      ∏ c ∈ S, -(α c : K)⁻¹ ∧
    (∏ c ∈ S, (C (α c : K) * T 1 - C ((α c)⁻¹ : K) * T (-1))).coeff (2 - (S.card : ℤ)) =
      -((∏ c ∈ S, -(α c : K)⁻¹) * ∑ c ∈ S, (α c : K) ^ 2) := by
  classical
  have hm : ∀ (a b : K) (Q : K[T;T⁻¹]) (m : ℤ), ((C a * T 1 - C b * T (-1)) * Q).coeff m =
      a * Q.coeff (m - 1) - b * Q.coeff (m + 1) := fun a b Q m => by
    rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← single_eq_C_mul_T,
      ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply,
      AddMonoidAlgebra.coeff_single_mul_apply]
    congr 3 <;> ring_nf
  induction S using Finset.induction_on with
  | empty =>
    have h1 : ∀ m : ℤ, (1 : K[T;T⁻¹]).coeff m = if m = 0 then 1 else 0 := fun m => by
      rw [← map_one C, C_apply]
    refine ⟨fun m hm => ?_, ?_, ?_⟩
    · simp only [Finset.card_empty] at hm
      simp only [Finset.prod_empty, h1]
      exact if_neg (by omega)
    · simp [h1]
    · simp [h1]
  | insert c S hc ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [Finset.prod_insert hc, Finset.sum_insert hc, Finset.card_insert_of_notMem hc, hm]
    refine ⟨fun m hm => ?_, ?_, ?_⟩
    · rw [h1 _ (by push_cast at hm; omega), h1 _ (by push_cast at hm; omega)]
      simp
    · rw [h1 _ (by push_cast; omega), show -((S.card + 1 : ℕ) : ℤ) + 1 = -S.card by push_cast; ring,
        h2]
      ring
    · rw [show 2 - ((S.card + 1 : ℕ) : ℤ) - 1 = -S.card by push_cast; ring,
        show 2 - ((S.card + 1 : ℕ) : ℤ) + 1 = 2 - S.card by push_cast; ring, h2, h3]
      field_simp
      ring

omit [Algebra ℚ K] in
/-- The lowest coefficient of the value of the unknot and the next one do not vanish. -/
theorem hookContent_coeff_ne_zero (hT : Transcendental ℤ (s : K)) {μ : YoungDiagram}
    (hμ : μ ≠ ⊥) : (hookContent s μ).coeff (-(μ.card : ℤ)) ≠ 0 ∧
      (hookContent s μ).coeff (2 - (μ.card : ℤ)) ≠ 0 := by
  have hs : ∀ m : ℤ, m ≠ 0 → s ^ m ≠ 1 := fun m => LowDimensionalTopology.zpow_ne_one_of_transcendental hT
  have hb : ∏ c ∈ μ.cells, ((s : K) ^ (μ.hookLength c) - (s : K)⁻¹ ^ (μ.hookLength c))⁻¹ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun c hc => inv_ne_zero ?_
    have h1 := bracket_ne_zero hs (m := μ.hookLength c) (by
      have h2 := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hc)
      have h3 := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hc)
      rw [YoungDiagram.hookLength]
      omega)
    rwa [bracket, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      ← inv_pow] at h1
  have hH : hookContent s μ = C (∏ c ∈ μ.cells,
      ((s : K) ^ (μ.hookLength c) - (s : K)⁻¹ ^ (μ.hookLength c))⁻¹) * ∏ c ∈ μ.cells,
        (C ((s ^ ((c.2 : ℤ) - c.1) : Kˣ) : K) * T 1 -
          C (((s ^ ((c.2 : ℤ) - c.1) : Kˣ) : K)⁻¹) * T (-1)) := by
    rw [hookContent, Finset.prod_mul_distrib, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Units.val_inv_eq_inv_val, ← zpow_neg, neg_sub]
  have hc : ∀ m, (hookContent s μ).coeff m = (∏ c ∈ μ.cells,
      ((s : K) ^ (μ.hookLength c) - (s : K)⁻¹ ^ (μ.hookLength c))⁻¹) * (∏ c ∈ μ.cells,
        (C ((s ^ ((c.2 : ℤ) - c.1) : Kˣ) : K) * T 1 -
          C (((s ^ ((c.2 : ℤ) - c.1) : Kˣ) : K)⁻¹) * T (-1))).coeff m := fun m => by
    rw [hH, ← smul_eq_C_mul]
    rfl
  obtain ⟨-, h2, h3⟩ := coeff_prod_cells μ.cells fun c => s ^ ((c.2 : ℤ) - c.1)
  have hp : ∏ c ∈ μ.cells, -(((s ^ ((c.2 : ℤ) - c.1) : Kˣ) : K))⁻¹ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c _ => neg_ne_zero.2 (inv_ne_zero (Units.ne_zero _))
  rw [hc, hc]
  refine ⟨mul_ne_zero hb (h2 ▸ hp), mul_ne_zero hb ?_⟩
  refine h3 ▸ neg_ne_zero.2 (mul_ne_zero hp ?_)
  have h4 := LowDimensionalTopology.contentPowerSum_ne_zero μ hT hμ
  rw [LowDimensionalTopology.contentPowerSum] at h4
  convert h4 using 2 with c
  rw [mul_comm, zpow_mul, ← Units.val_pow_eq_pow_val]
  rfl

variable (s) in
/-- The parts are homogeneous. -/
theorem isWeightedHomogeneous_unknotPart (c : K) (p : ℕ) :
    (unknotPart s c p).IsWeightedHomogeneous partWeight p := by
  have e : unknotPart s c p = MvPolynomial.aeval (fun j : ℕ =>
      MvPolynomial.C (c * (bracket s (j + 1 : ℕ))⁻¹) * powerSum K (j + 1))
      (completeOfPowerSum (fun j => (MvPolynomial.X (j - 1) : MvPolynomial ℕ ℚ)) p) := by
    rw [map_completeOfPowerSum]
    refine completeOfPowerSum_congr (fun j hj => ?_) _
    rw [MvPolynomial.aeval_X, Nat.sub_add_cancel hj]
  rw [e]
  exact isWeightedHomogeneous_aeval
    (fun j => (SkeinStructure.isWeightedHomogeneous_powerSum K _).C_mul _)
    (isWeightedHomogeneous_completeOfPowerSum p)

end BareCurves
