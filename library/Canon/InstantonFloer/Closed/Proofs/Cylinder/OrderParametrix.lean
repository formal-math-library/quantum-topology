/-
A gain of one order inverse to a path of elliptic operators up to order zero.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.RegularKernel
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# A parametrix in the orders of a scale

For a symmetric operator `D` on smooth vectors the operators `(D² + 1)⁻¹` and `D (D² + 1)⁻¹` are
bounded by one in order zero.  If `D` controls one order, `|u|_(k+1) ≤ C (|D u|_k + |u|_k)`, they
gain one order, so along a path they are a continuous left inverse of `D` together with the
inclusion, compatible between the orders, and no spectral gap is needed.  For a solvable operator
`D² + 1` is surjective on smooth vectors, as the inverse of a shift makes it a positive operator.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_apply_apply_add_eq`: `T² + 1` is surjective.
* `FarTopology.InstantonClosed.Cylinder.exists_orderParametrix`: the continuous left inverse.
-/

open Set Module Filter Topology UniformSpace
open SpectralFlow (SolvableOperator)
open SpectralFlow.SolvableOperator
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

include hT in
/-- **`T² + 1` is surjective on smooth vectors**, those being the points in every order. -/
theorem exists_apply_apply_add_eq
    (hs : ∀ x : Completion S, (∀ n, x ∈ (hT.inclusion ^ n).range) → ∃ u : S, (u : Completion S) = x)
    (f : S) : ∃ u : S, T (T u) + u = f := by
  set c := hT.shiftConst
  set R := hT.inclusion
  set Q : Completion S →L[ℝ] Completion S :=
    ContinuousLinearMap.id ℝ _ + (2 * c) • R + (c ^ 2 + 1) • (R ∘L R) with hQ
  set B : Completion S →L[ℝ] Completion S →L[ℝ] ℝ := (innerSL ℝ).comp Q with hB
  have hQx : ∀ x, Q x = x + (2 * c) • R x + (c ^ 2 + 1) • R (R x) := fun x => rfl
  have hBx : ∀ x w, B x w = ⟪Q x, w⟫ := fun x w => rfl
  have hco : IsCoercive B := by
    refine ⟨1 / (2 * (c ^ 2 + 1)), by positivity, fun x => ?_⟩
    set y := R x
    have h1 : B x x = ‖x + c • y‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [hBx, hQx, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, inner_inclusion hT (R x) x, real_inner_self_eq_norm_sq,
        norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_comm x y]
      ring
    have h2 : ‖x‖ ≤ ‖x + c • y‖ + |c| * ‖y‖ := by
      have := norm_sub_le (x + c • y) (c • y)
      rwa [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at this
    have h3 : ‖x‖ ^ 2 ≤ 2 * (c ^ 2 + 1) * B x x := by
      have h4 := mul_self_le_mul_self (norm_nonneg x) h2
      nlinarith [two_mul_le_add_sq ‖x + c • y‖ (|c| * ‖y‖), sq_abs c, h1, h4,
        sq_nonneg (c * ‖x + c • y‖), sq_nonneg ‖y‖, sq_nonneg ‖x + c • y‖]
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨x, hx⟩ : ∃ x, Q x = R (R (f : Completion S)) := by
    set E := hco.continuousLinearEquivOfBilin
    refine ⟨E.symm (R (R (f : Completion S))), ext_inner_right ℝ fun w => ?_⟩
    rw [← hBx, ← IsCoercive.continuousLinearEquivOfBilin_apply hco, E.apply_symm_apply]
  have hxe : x = R (R (f : Completion S) - (2 * c) • x - (c ^ 2 + 1) • R x) := by
    rw [map_sub, map_sub, map_smul, map_smul, ← hx, hQx]
    abel
  have hall : ∀ n, x ∈ (R ^ n).range := by
    intro n
    induction n with
    | zero => exact ⟨x, rfl⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      have hzx : (R ^ n) z = x := hz
      have hpow : ∀ w, R ((R ^ n) w) = (R ^ (n + 1)) w := fun w => by
        rw [pow_succ', mul_apply_eq_comp]
      refine ⟨hT.embed n (hT.shiftEquiv.symm f) - (2 * c) • z - (c ^ 2 + 1) • R z, ?_⟩
      show (R ^ (n + 1)) _ = x
      have hf : (R ^ n) (hT.embed n (hT.shiftEquiv.symm f)) = R (f : Completion S) := by
        have h := hT.inclusion_pow_embed 0 n (hT.shiftEquiv.symm f)
        rw [Nat.zero_add, hT.embed_zero, ← hT.inclusion_coe] at h
        exact h
      have hR : (R ^ n) (R z) = R x := by
        rw [← mul_apply_eq_comp, ← pow_succ, ← hpow, hzx]
      rw [← hpow]
      simp only [map_sub, map_smul, hf, hzx, hR]
      conv_rhs => rw [hxe]
      simp only [map_sub, map_smul]
  obtain ⟨u, hu⟩ := hs x hall
  refine ⟨u, ?_⟩
  have h : u + (2 * c) • hT.shiftEquiv.symm u +
      (c ^ 2 + 1) • hT.shiftEquiv.symm (hT.shiftEquiv.symm u) =
        hT.shiftEquiv.symm (hT.shiftEquiv.symm f) := Completion.coe_injective S <| by
    rw [Completion.coe_add, Completion.coe_add, Completion.coe_smul, Completion.coe_smul,
      ← hT.inclusion_coe, ← hT.inclusion_coe, ← hT.inclusion_coe, hu, ← hT.inclusion_coe,
      ← hT.inclusion_coe, ← hx, hQx]
  have h' := congrArg (fun w => hT.shiftEquiv (hT.shiftEquiv w)) h
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply] at h'
  rw [← h']
  simp only [shiftEquiv_apply, map_sub, map_smul, smul_sub, smul_smul]
  module

variable {D : ℝ → End ℝ S} {As : ℕ → ℝ → Completion S →L[ℝ] Completion S}

/-- **The parametrix along a path.**  Let symmetric operators `D t` with `D t² + 1` surjective
control one order uniformly in the time and be continuous in the time from each order to the one
below.  Then two continuous bounded paths of gains of one order invert them up to the inclusion,
compatibly between the orders. -/
theorem exists_orderParametrix (hsymm : ∀ t u v, ⟪D t u, v⟫ = ⟪u, D t v⟫)
    (hsurj : ∀ t f, ∃ u, D t (D t u) + u = f)
    (hest : ∀ k, ∃ C, ∀ t u,
      ‖hT.embed (k + 1) u‖ ≤ C * (‖hT.embed k (D t u)‖ + ‖hT.embed k u‖))
    (hAs : ∀ k t u, As k t (hT.embed (k + 1) u) = hT.embed k (D t u))
    (hAc : ∀ k, Continuous (As k)) :
    ∃ P U : ℕ → ℝ → Completion S →L[ℝ] Completion S,
      (∀ k, IsBddSmooth 0 (P k) ∧ IsBddSmooth 0 (U k)) ∧
      (∀ k t x, hT.inclusion (P (k + 1) t x) = P k t (hT.inclusion x) ∧
        hT.inclusion (U (k + 1) t x) = U k t (hT.inclusion x)) ∧
      ∀ k t x, P k t (As k t x) + U k t (hT.inclusion x) = x := by
  -- the inverse on smooth vectors
  have hsq : ∀ t w, ‖D t (D t w) + w‖ ^ 2 =
      ‖D t (D t w)‖ ^ 2 + 2 * ‖D t w‖ ^ 2 + ‖w‖ ^ 2 := fun t w => by
    rw [norm_add_sq_real, hsymm, real_inner_self_eq_norm_sq]
  have hbij : ∀ t, Function.Bijective (D t ∘ₗ D t + LinearMap.id : End ℝ S) := fun t =>
    ⟨(injective_iff_map_eq_zero (D t ∘ₗ D t + LinearMap.id : End ℝ S)).2 fun w hw => by
      have hw' : D t (D t w) + w = 0 := hw
      have h := hsq t w
      rw [hw', norm_zero] at h
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg w, norm_nonneg (D t w)]),
      fun f => hsurj t f⟩
  set W : ℝ → S →ₗ[ℝ] S := fun t => (LinearEquiv.ofBijective _ (hbij t)).symm.toLinearMap with hW
  have hDW : ∀ t u, D t (D t (W t u)) + W t u = u := fun t u =>
    (LinearEquiv.ofBijective _ (hbij t)).apply_symm_apply u
  have hWD : ∀ t u, W t (D t (D t u) + u) = u := fun t u =>
    (LinearEquiv.ofBijective _ (hbij t)).symm_apply_apply u
  have hcomm : ∀ t u, D t (W t u) = W t (D t u) := fun t u => by
    conv_rhs => rw [← hDW t u]
    rw [map_add, hWD]
  -- the gain of one order
  choose C hC using hest
  have hbound : ∀ k, ∃ c, 0 ≤ c ∧ ∀ t u, ‖hT.embed k (W t u)‖ ≤ c * ‖hT.embed k u‖ ∧
      ‖hT.embed k (D t (W t u))‖ ≤ c * ‖hT.embed k u‖ := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, zero_le_one, fun t u => ?_⟩
      simp only [hT.norm_embed, pow_zero, one_mul, LinearEquiv.coe_one, id_eq]
      have h := hsq t (W t u)
      rw [hDW] at h
      constructor <;> nlinarith [norm_nonneg u, sq_nonneg ‖D t (D t (W t u))‖,
        sq_nonneg ‖D t (W t u)‖, sq_nonneg ‖W t u‖]
    | succ k ih =>
      obtain ⟨c, hc, hcb⟩ := ih
      obtain ⟨e, he, heb⟩ := hT.exists_norm_pow_le k.le_succ
      refine ⟨|C k| * (2 * c + 1) * e, by positivity, fun t u => ?_⟩
      obtain ⟨h1, h2⟩ := hcb t u
      have hu : ‖hT.embed k u‖ ≤ e * ‖hT.embed (k + 1) u‖ := by
        simpa only [hT.norm_embed] using heb u
      have h3 : ‖hT.embed k (D t (D t (W t u)))‖ ≤ (1 + c) * ‖hT.embed k u‖ := by
        rw [eq_sub_of_add_eq (hDW t u), map_sub]
        linarith [norm_sub_le (hT.embed k u) (hT.embed k (W t u))]
      constructor <;> refine ((hC k t _).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity))).trans ?_ <;> rw [mul_assoc (|C k| * (2 * c + 1)), mul_assoc] <;>
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _) <;>
        nlinarith [norm_nonneg (hT.embed (k + 1) u), norm_nonneg (hT.embed k u)]
  choose c hc hcb using hbound
  have hgain : ∀ k t u, ‖hT.embed (k + 1) (W t u)‖ ≤ |C k| * (2 * c k + 1) * ‖hT.embed k u‖ ∧
      ‖hT.embed (k + 1) (D t (W t u))‖ ≤ |C k| * (2 * c k + 1) * ‖hT.embed k u‖ := by
    intro k t u
    obtain ⟨h1, h2⟩ := hcb k t u
    have h3 : ‖hT.embed k (D t (D t (W t u)))‖ ≤ (1 + c k) * ‖hT.embed k u‖ := by
      rw [eq_sub_of_add_eq (hDW t u), map_sub]
      linarith [norm_sub_le (hT.embed k u) (hT.embed k (W t u))]
    constructor <;> refine ((hC k t _).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity))).trans ?_ <;> rw [mul_assoc] <;>
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _) <;>
      nlinarith [norm_nonneg (hT.embed k u)]
  have hUb : ∀ k t, hT.IsScaleBounded k (k + 1) (W t) := fun k t =>
    ⟨|C k| * (2 * c k + 1), fun u => by simpa only [← hT.norm_embed] using (hgain k t u).1⟩
  have hPb : ∀ k t, hT.IsScaleBounded k (k + 1) (D t ∘ₗ W t) := fun k t =>
    ⟨|C k| * (2 * c k + 1), fun u => by
      simpa only [← hT.norm_embed, LinearMap.comp_apply] using (hgain k t u).2⟩
  set P : ℕ → ℝ → Completion S →L[ℝ] Completion S := fun k t => scaleMap (hPb k t) with hP
  set U : ℕ → ℝ → Completion S →L[ℝ] Completion S := fun k t => scaleMap (hUb k t) with hU
  have hPe : ∀ k t u, P k t (hT.embed k u) = hT.embed (k + 1) (D t (W t u)) := fun k t u =>
    scaleMap_embed _ u
  have hUe : ∀ k t u, U k t (hT.embed k u) = hT.embed (k + 1) (W t u) := fun k t u =>
    scaleMap_embed _ u
  have hnorm : ∀ k t, ‖P k t‖ ≤ |C k| * (2 * c k + 1) ∧ ‖U k t‖ ≤ |C k| * (2 * c k + 1) := by
    intro k t
    have h0 : 0 ≤ |C k| * (2 * c k + 1) := by have := hc k; positivity
    constructor <;> refine ContinuousLinearMap.opNorm_le_bound _ h0 fun x => ?_ <;>
      refine (hT.denseRange_embed k).induction_on x
        (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
    · rw [hPe]
      exact (hgain k t u).2
    · rw [hUe]
      exact (hgain k t u).1
  -- the differences in time
  have hdiff : ∀ k t s,
      U k t - U k s =
          P k t ∘L (As k s - As k t) ∘L U k s + U k t ∘L (As k s - As k t) ∘L P k s ∧
        P k t - P k s =
          P k t ∘L (As k s - As k t) ∘L P k s - U k t ∘L (As k s - As k t) ∘L U k s := by
    intro k t s
    constructor <;> refine ext_embed (hT := hT) (m := k) fun u => ?_ <;>
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, hUe, hPe, hAs, ← map_sub,
        ← map_add] <;>
      refine congrArg (hT.embed (k + 1)) ?_
    · rw [hcomm t, ← map_add (W t)]
      calc W t u - W s u = W t (D s (D s (W s u)) + W s u) -
            W t (D t (D t (W s u)) + W s u) := by rw [hDW, hWD]
        _ = _ := by
          simp only [map_add, map_sub]
          abel
    · rw [hcomm t, hcomm t, ← map_sub (W t)]
      calc W t (D t u) - D s (W s u) = W t (D t (D s (D s (W s u)) + W s u)) -
            W t (D t (D t (D s (W s u))) + D s (W s u)) := by rw [hDW, hWD]
        _ = _ := by
          simp only [map_add, map_sub]
          abel
  refine ⟨P, U, fun k => ?_, fun k t x => ?_, fun k t x => ?_⟩
  · have hcont : ∀ F : ℝ → Completion S →L[ℝ] Completion S,
        (∀ t s, ‖F t - F s‖ ≤ 2 * (|C k| * (2 * c k + 1)) ^ 2 * ‖As k t - As k s‖) →
        Continuous F := fun F hF => continuous_iff_continuousAt.2 fun s => by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _)
        (fun t => hF t s) ?_)
      have h := ((tendsto_iff_norm_sub_tendsto_zero.1 ((hAc k).tendsto s)).const_mul
        (2 * (|C k| * (2 * c k + 1)) ^ 2))
      simpa using h
    have hpart : ∀ t s (X Y : Completion S →L[ℝ] Completion S),
        ‖X‖ ≤ |C k| * (2 * c k + 1) → ‖Y‖ ≤ |C k| * (2 * c k + 1) →
        ‖X ∘L (As k s - As k t) ∘L Y‖ ≤ (|C k| * (2 * c k + 1)) ^ 2 * ‖As k t - As k s‖ :=
      fun t s X Y hX hY => by
      refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hX
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hY
          (norm_nonneg _))) (norm_nonneg _) ((norm_nonneg _).trans hX))).trans (le_of_eq ?_)
      rw [norm_sub_rev]
      ring
    refine ⟨⟨hcont _ fun t s => ?_, _, fun t => (hnorm k t).1⟩,
      ⟨hcont _ fun t s => ?_, _, fun t => (hnorm k t).2⟩⟩
    · rw [(hdiff k t s).2]
      exact (norm_sub_le _ _).trans (by
        linarith [hpart t s _ _ (hnorm k t).1 (hnorm k s).1,
          hpart t s _ _ (hnorm k t).2 (hnorm k s).2])
    · rw [(hdiff k t s).1]
      exact (norm_add_le _ _).trans (by
        linarith [hpart t s _ _ (hnorm k t).1 (hnorm k s).2,
          hpart t s _ _ (hnorm k t).2 (hnorm k s).1])
  · constructor <;> refine (hT.denseRange_embed (k + 1)).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    · rw [hPe, hT.inclusion_embed, hT.inclusion_embed, hPe]
    · rw [hUe, hT.inclusion_embed, hT.inclusion_embed, hUe]
  · refine (hT.denseRange_embed (k + 1)).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    rw [hAs, hT.inclusion_embed, hPe, hUe, ← map_add, hcomm, ← map_add, hWD]

end FarTopology.InstantonClosed.Cylinder

end
