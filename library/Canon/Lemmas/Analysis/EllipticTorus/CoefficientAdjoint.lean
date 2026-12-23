/-
The adjoint of an operator of an integer order on coefficient families.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Canon.Lemmas.Analysis.EllipticTorus.OperatorOrder

/-!
# Adjoints on coefficient families

The Sobolev spaces of orders `s` and `-s` are paired by the sum of the inner products of the
coefficients.  An operator of order `d` has an adjoint of order `d` for this pairing, given by
one formula on all families, so that the adjoint of a smoothing operator is smoothing.

## Main definitions

* `EllipticTorus.coeffInner`: the pairing.
* `EllipticTorus.coeffAdjoint`: the adjoint operator.

## Main results

* `EllipticTorus.IsOfOrder.coeffInner_coeffAdjoint`: it is adjoint.
* `EllipticTorus.IsOfOrder.isOfOrder_coeffAdjoint`: it has the same order.
* `EllipticTorus.IsSmoothing.coeffAdjoint`: the adjoint of a smoothing operator is smoothing.
-/

open scoped ENNReal InnerProductSpace

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W]

/-- The sum of the inner products of the coefficients. -/
def coeffInner (c b : (ι → ℤ) → V) : ℂ := ∑' n, ⟪c n, b n⟫_ℂ

omit [InnerProductSpace ℂ V] in
/-- Norms in opposite orders bound the sum of the products. -/
theorem tsum_enorm_mul_le (s : ℤ) (c b : (ι → ℤ) → V) :
    ∑' n, ‖c n‖ₑ * ‖b n‖ₑ ≤ sobNorm s c * sobNorm (-s) b := by
  let _ : MeasurableSpace (ι → ℤ) := ⊤
  have : MeasurableSingletonClass (ι → ℤ) := ⟨fun _ => trivial⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (MeasureTheory.Measure.count (α := ι → ℤ))
    (Real.HolderConjugate.two_two) (f := fun n => ENNReal.ofReal (weight n ^ s) * ‖c n‖ₑ)
    (g := fun n => ENNReal.ofReal (weight n ^ (-s)) * ‖b n‖ₑ) measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable
  simp only [MeasureTheory.lintegral_count, Pi.mul_apply] at h
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) h
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (zpow_pos (weight_pos n) _).le,
    ← zpow_add₀ (weight_pos n).ne', add_neg_cancel, zpow_zero, ENNReal.ofReal_one, one_mul]

/-- The terms of the pairing of opposite orders are summable. -/
theorem summable_coeffInner {s : ℤ} {c b : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤)
    (hb : sobNorm (-s) b ≠ ⊤) : Summable fun n => ⟪c n, b n⟫_ℂ := by
  have h := ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hb) (tsum_enorm_mul_le s c b)
  refine Summable.of_norm_bounded (g := fun n => (‖c n‖ₑ * ‖b n‖ₑ).toReal)
    (ENNReal.summable_toReal h) fun n => ?_
  simpa [ENNReal.toReal_mul] using norm_inner_le_norm (𝕜 := ℂ) (c n) (b n)

/-- The pairing is bounded by norms of opposite orders. -/
theorem enorm_coeffInner_le (s : ℤ) (c b : (ι → ℤ) → V) :
    ‖coeffInner c b‖ₑ ≤ sobNorm s c * sobNorm (-s) b :=
  enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_le_tsum fun n => by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)).trans (tsum_enorm_mul_le s c b))

/-- The pairing is additive in the first family. -/
theorem coeffInner_add_left {s : ℤ} {c c' b : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤)
    (hc' : sobNorm s c' ≠ ⊤) (hb : sobNorm (-s) b ≠ ⊤) :
    coeffInner (c + c') b = coeffInner c b + coeffInner c' b := by
  simp only [coeffInner, Pi.add_apply, inner_add_left]
  exact (summable_coeffInner hc hb).tsum_add (summable_coeffInner hc' hb)

/-- The pairing is additive in the second family. -/
theorem coeffInner_add_right {s : ℤ} {c b b' : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤)
    (hb : sobNorm (-s) b ≠ ⊤) (hb' : sobNorm (-s) b' ≠ ⊤) :
    coeffInner c (b + b') = coeffInner c b + coeffInner c b' := by
  simp only [coeffInner, Pi.add_apply, inner_add_right]
  exact (summable_coeffInner hc hb).tsum_add (summable_coeffInner hc hb')

omit [Fintype ι] in
/-- The pairing is linear in the second family. -/
theorem coeffInner_smul_right (c b : (ι → ℤ) → V) (a : ℂ) :
    coeffInner c (a • b) = a * coeffInner c b := by
  simp only [coeffInner, Pi.smul_apply, inner_smul_right, tsum_mul_left]

/-- The pairing with a single mode is an entry. -/
theorem coeffInner_single_left [DecidableEq ι] (p : ι → ℤ) (v : V) (b : (ι → ℤ) → V) :
    coeffInner (Pi.single p v) b = ⟪v, b p⟫_ℂ := by
  rw [coeffInner, tsum_eq_single p fun n hn => by simp [hn], Pi.single_eq_same]

variable [DecidableEq ι] [FiniteDimensional ℂ V]

/-- The adjoint of an operator, through its values on the single modes of an orthonormal basis. -/
def coeffAdjoint (G : ((ι → ℤ) → V) → (ι → ℤ) → W) (b : (ι → ℤ) → W) (n : ι → ℤ) : V :=
  ∑ i, coeffInner (G (Pi.single n (stdOrthonormalBasis ℂ V i))) b • stdOrthonormalBasis ℂ V i

variable {G : ((ι → ℤ) → V) → (ι → ℤ) → W} {d : ℤ}

namespace IsOfOrder

/-- The entries of the adjoint. -/
theorem inner_coeffAdjoint (hG : IsOfOrder d G) {s : ℤ} {b : (ι → ℤ) → W}
    (hb : sobNorm (-s) b ≠ ⊤) (n : ι → ℤ) (v : V) :
    ⟪v, coeffAdjoint G b n⟫_ℂ = coeffInner (G (Pi.single n v)) b := by
  set e := stdOrthonormalBasis ℂ V
  have hfin : ∀ w, sobNorm s (G (Pi.single n w)) ≠ ⊤ := fun w =>
    hG.sobNorm_ne_top (sobNorm_single_ne_top _ _ _)
  have hexp : G (Pi.single n v) = ∑ i, ⟪e i, v⟫_ℂ • G (Pi.single n (e i)) := by
    calc G (Pi.single n v) = G (∑ i, ⟪e i, v⟫_ℂ • Pi.single n (e i)) := by
          refine congrArg G (funext fun m => ?_)
          rcases eq_or_ne m n with rfl | hm
          · simp [Finset.sum_apply, e.sum_repr']
          · simp [Finset.sum_apply, hm]
      _ = _ := by
          rw [hG.map_sum fun i _ => (hasFiniteOrder_single n (e i)).const_smul _]
          exact Finset.sum_congr rfl fun i _ => hG.map_smul _ _ (hasFiniteOrder_single _ _)
  rw [hexp, coeffInner]
  simp only [Finset.sum_apply, Pi.smul_apply, sum_inner, inner_smul_left, inner_conj_symm]
  rw [Summable.tsum_finsetSum fun i _ => (summable_coeffInner (hfin (e i)) hb).mul_left _,
    coeffAdjoint, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, tsum_mul_left, mul_comm, coeffInner]

/-- The adjoint is bounded. -/
theorem exists_bound_coeffAdjoint (hG : IsOfOrder d G) (s : ℤ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b : (ι → ℤ) → W, sobNorm (s + d) b ≠ ⊤ →
      sobNorm s (coeffAdjoint G b) ≤ C * sobNorm (s + d) b := by
  classical
  obtain ⟨C, hC, hbd⟩ := hG.exists_bound (-(s + d))
  rw [show -(s + d) + d = -s by ring] at hbd
  refine ⟨C, hC, fun b hb => ?_⟩
  set h := coeffAdjoint G b
  set f : (ι → ℤ) → ℝ≥0∞ := fun n => (ENNReal.ofReal (weight n ^ s) * ‖h n‖ₑ) ^ (2 : ℝ)
  suffices hF : ∀ F : Finset (ι → ℤ),
      (∑ n ∈ F, f n) ^ (1 / 2 : ℝ) ≤ C * sobNorm (s + d) b by
    rw [sobNorm, ellTwo, ENNReal.tsum_eq_iSup_sum]
    show (⨆ F : Finset (ι → ℤ), ∑ n ∈ F, f n) ^ (1 / 2 : ℝ) ≤ _
    rw [(ENNReal.orderIsoRpow (1 / 2 : ℝ) (by norm_num)).monotone.map_iSup_of_continuousAt
      ENNReal.continuous_rpow_const.continuousAt (by simp)]
    exact iSup_le hF
  intro F
  set A := (∑ n ∈ F, f n) ^ (1 / 2 : ℝ)
  -- the family dual to the adjoint on the finite set
  let c : (ι → ℤ) → V := ∑ n ∈ F, Pi.single n (((weight n ^ (2 * s) : ℝ) : ℂ) • h n)
  have hc : ∀ t, sobNorm t c ≠ ⊤ := fun t => ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.2 fun n _ => sobNorm_single_ne_top t n _) (sobNorm_sum_le F t _)
  have hcA : sobNorm (-s) c = A := by
    have hval : ∀ n, c n = if n ∈ F then ((weight n ^ (2 * s) : ℝ) : ℂ) • h n else 0 := fun n => by
      simp [c, Finset.sum_apply, Finset.sum_pi_single]
    rw [sobNorm, ellTwo, tsum_eq_sum (s := F) fun n hn => by simp [hval, hn]]
    refine congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun n hn => ?_)
    have hw := zpow_pos (weight_pos n) (2 * s)
    rw [hval, if_pos hn, enorm_smul, ← mul_assoc, ← ofReal_norm (((weight n ^ (2 * s) : ℝ) : ℂ)),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw,
      ← ENNReal.ofReal_mul (zpow_pos (weight_pos n) _).le, ← zpow_add₀ (weight_pos n).ne']
    norm_num [f]
    ring_nf
  have hpair : coeffInner (G c) b =
      ((∑ n ∈ F, weight n ^ (2 * s) * ‖h n‖ ^ 2 : ℝ) : ℂ) := by
    have hsum : G c = ∑ n ∈ F, G (Pi.single n (((weight n ^ (2 * s) : ℝ) : ℂ) • h n)) :=
      hG.map_sum fun n _ => hasFiniteOrder_single _ _
    rw [hsum, coeffInner]
    simp only [Finset.sum_apply, sum_inner]
    rw [Summable.tsum_finsetSum fun n _ =>
      summable_coeffInner (hG.sobNorm_ne_top (s := -(s + d)) (sobNorm_single_ne_top _ _ _))
        (by rwa [neg_neg]), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← coeffInner, ← hG.inner_coeffAdjoint (s := -(s + d)) (by rwa [neg_neg]),
      inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hAA : A * A ≤ C * A * sobNorm (s + d) b := by
    have hle := (enorm_coeffInner_le (-(s + d)) (G c) b).trans
      (mul_le_mul' (hbd c (hc _)) le_rfl)
    rw [hcA, neg_neg, hpair] at hle
    refine le_trans (le_of_eq ?_) hle
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg fun n _ => mul_nonneg (zpow_pos (weight_pos n) _).le (sq_nonneg _)),
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), add_halves, ENNReal.rpow_one,
      ENNReal.ofReal_sum_of_nonneg fun n _ =>
        mul_nonneg (zpow_pos (weight_pos n) _).le (sq_nonneg _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f]
    rw [ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (zpow_pos (weight_pos n) _).le,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← zpow_natCast, ← zpow_mul]
    norm_num [mul_comm]
  rcases eq_or_ne A 0 with h0 | h0
  · simp [h0]
  have hAtop : A ≠ ⊤ := hcA ▸ hc _
  have := ENNReal.mul_le_mul_iff_right h0 hAtop (b := A) (c := C * sobNorm (s + d) b)
  exact this.1 (hAA.trans_eq (by ring))

/-- The adjoint has the same order. -/
theorem isOfOrder_coeffAdjoint (hG : IsOfOrder d G) : IsOfOrder d (coeffAdjoint G) where
  map_add b b' := fun ⟨t, ht⟩ ⟨t', ht'⟩ => funext fun n => ext_inner_left ℂ fun v => by
    have h1 := ne_top_of_le_ne_top ht (sobNorm_mono (min_le_left t t') b)
    have h2 := ne_top_of_le_ne_top ht' (sobNorm_mono (min_le_right t t') b')
    have h12 := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (sobNorm_add_le _ b b')
    rw [← neg_neg (min t t')] at h1 h2 h12
    rw [Pi.add_apply, inner_add_right, hG.inner_coeffAdjoint h12, hG.inner_coeffAdjoint h1,
      hG.inner_coeffAdjoint h2,
      coeffInner_add_right (hG.sobNorm_ne_top (sobNorm_single_ne_top _ _ _)) h1 h2]
  map_smul a b _ := funext fun n => by
    simp only [coeffAdjoint, Pi.smul_apply, Finset.smul_sum, coeffInner_smul_right, smul_smul]
  exists_bound := hG.exists_bound_coeffAdjoint

/-- **The adjoint is adjoint** on families of opposite orders. -/
theorem coeffInner_coeffAdjoint [FiniteDimensional ℂ W] (hG : IsOfOrder d G) {s : ℤ}
    {c : (ι → ℤ) → V} {b : (ι → ℤ) → W} (hc : sobNorm (s + d) c ≠ ⊤)
    (hb : sobNorm (-s) b ≠ ⊤) : coeffInner (G c) b = coeffInner c (coeffAdjoint G b) := by
  obtain ⟨C, hC, hbd⟩ := hG.exists_bound s
  have hh : sobNorm (-(s + d)) (coeffAdjoint G b) ≠ ⊤ :=
    hG.isOfOrder_coeffAdjoint.sobNorm_ne_top (by rwa [neg_add_rev, neg_add_cancel_comm])
  let D : ((ι → ℤ) → V) → (ι → ℤ) → ℂ := fun c =>
    Pi.single 0 (coeffInner (G c) b - coeffInner c (coeffAdjoint G b))
  suffices hD : D c = 0 by
    have := congrFun hD 0
    simpa [D, sub_eq_zero] using this
  refine eq_zero_of_single (s := s + d) (t := 0)
    (C := C * sobNorm (-s) b + sobNorm (-(s + d)) (coeffAdjoint G b))
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC hb, hh⟩) (fun x y hx hy => ?_) (fun x hx => ?_)
    (fun p v => ?_) hc
  · simp only [D]
    rw [hG.map_add x y ⟨_, hx⟩ ⟨_, hy⟩, coeffInner_add_left (hG.sobNorm_ne_top hx)
      (hG.sobNorm_ne_top hy) hb, coeffInner_add_left hx hy hh, ← Pi.single_add]
    congr 1
    ring
  · rw [sobNorm, ellTwo, tsum_eq_single 0 fun m hm => by simp [D, hm]]
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    simp only [D, zpow_zero, ENNReal.ofReal_one, one_mul, Pi.single_eq_same]
    refine (enorm_sub_le).trans ?_
    rw [add_mul]
    refine add_le_add ((enorm_coeffInner_le s _ _).trans ?_)
      ((enorm_coeffInner_le (s + d) _ _).trans_eq (mul_comm _ _))
    rw [mul_right_comm]
    exact mul_le_mul' (hbd x hx) le_rfl
  · simp only [D]
    rw [coeffInner_single_left, hG.inner_coeffAdjoint hb, sub_self, Pi.single_zero]

end IsOfOrder

/-- The adjoint of a smoothing operator is smoothing. -/
theorem IsSmoothing.coeffAdjoint (hG : IsSmoothing G) :
    IsSmoothing (EllipticTorus.coeffAdjoint G) :=
  fun d => (hG d).isOfOrder_coeffAdjoint

end EllipticTorus
