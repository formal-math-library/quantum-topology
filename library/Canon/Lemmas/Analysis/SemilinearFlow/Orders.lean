/-
Smooth families of solutions of semilinear equations gain orders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ClearWeights
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Families of solutions gain orders

Let `R` be a diagonal operator which gains one order, and let `N₀`, `N₁`, … be the forms which a
map takes in the orders `0`, `1`, …, where the map may depend on the parameter and the time.  A
family of solutions of `z' + D z + N₀ z = 0` which is smooth in the parameter and the time is smooth
in every order, since the equation gives `D z`.

## Main results

* `SemilinearFlow.exists_clm_diagonal`: bounded diagonal operators.
* `SemilinearFlow.exists_contDiffOn_order`: families in all orders.
-/

open Filter Topology Set
open FurtherProofs.InstantonKnot (eq_of_forall_inner_basis)
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

variable (b) in
/-- **Bounded diagonal operators.** -/
theorem exists_clm_diagonal {q : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hq : ∀ k, |q k| ≤ C) :
    ∃ Q : H →L[ℝ] H, ∀ k x, ⟪b k, Q x⟫ = q k * ⟪b k, x⟫ := by
  refine ⟨b.repr.symm.toContinuousLinearEquiv ∘L
    lp.mapCLM 2 (fun k => q k • ContinuousLinearMap.id ℝ ℝ) hC (fun k => ?_) ∘L
      b.repr.toContinuousLinearEquiv, fun k x => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hq k)
  · rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply]
    simp

variable {R : H →L[ℝ] H} {ρ : ι → ℝ} (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
  (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|)) {U : Set H} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {N : ℕ → E × ℝ → H → H}
  (hN : ∀ n, ContDiffOn ℝ ∞ (fun p : (E × ℝ) × H => N n p.1 p.2) {p | (R ^ n) p.2 ∈ U})
  (hNR : ∀ n p x, (R ^ n) (R x) ∈ U → R (N (n + 1) p x) = N n p (R x))
include hR hc hρ hN hNR

/-- **Families of solutions gain orders.** -/
theorem exists_contDiffOn_order {W : Set (E × ℝ)} (hW : IsOpen W) {z : E × ℝ → H}
    (hz : ContDiffOn ℝ ∞ z W) (hzU : ∀ p ∈ W, z p ∈ U)
    (h : ∀ k, ∀ p ∈ W, HasDerivAt (fun t => ⟪b k, z (p.1, t)⟫)
      (⟪b k, -N 0 p (z p)⟫ - lam k * ⟪b k, z p⟫) p.2) (n : ℕ) :
    ∃ z' : E × ℝ → H, ContDiffOn ℝ ∞ z' W ∧ ∀ p ∈ W, (R ^ n) (z' p) = z p := by
  have hρ0 (k : ι) : ρ k ≠ 0 := fun h0 => by
    have h1 := hρ k
    rw [h0, abs_zero, zero_mul] at h1
    exact hc.not_ge h1
  -- the inverse of `R`, as an operator of the solution and the value of the diagonal operator
  have hq (k : ι) : |(ρ k * (1 + lam k ^ 2))⁻¹| ≤ 2 / c ∧
      |(ρ k * (1 + lam k ^ 2))⁻¹ * lam k| ≤ 2 / c := by
    have h1 := abs_pos.2 (hρ0 k)
    have h2 : |ρ k * (1 + lam k ^ 2)| = |ρ k| * (1 + |lam k| ^ 2) := by
      rw [abs_mul, sq_abs, abs_of_pos (by positivity : 0 < 1 + lam k ^ 2)]
    have h3 := mul_le_mul_of_nonneg_left (hρ k) (abs_nonneg (lam k))
    rw [abs_mul, abs_inv, h2, inv_mul_eq_div, inv_eq_one_div]
    constructor <;> rw [div_le_div_iff₀ (by positivity) hc] <;>
      nlinarith [hρ k, sq_nonneg (|lam k| - 1), abs_nonneg (lam k)]
  obtain ⟨Q, hQ⟩ := exists_clm_diagonal b (by positivity) fun k => (hq k).1
  obtain ⟨Q', hQ'⟩ := exists_clm_diagonal b (by positivity) fun k => (hq k).2
  suffices h1 : ∃ z' : E × ℝ → H, ContDiffOn ℝ ∞ z' W ∧ (∀ p ∈ W, (R ^ n) (z' p) = z p) ∧
      ∀ k, ∀ p ∈ W, HasDerivAt (fun t => ⟪b k, z' (p.1, t)⟫)
        (⟪b k, -N n p (z' p)⟫ - lam k * ⟪b k, z' p⟫) p.2 by
    obtain ⟨z', h1, h2, -⟩ := h1
    exact ⟨z', h1, h2⟩
  induction n with
  | zero => exact ⟨z, hz, fun p _ => rfl, h⟩
  | succ n ih =>
    obtain ⟨w, hw, hwz, hws⟩ := ih
    have hwU (p) (hp : p ∈ W) : (R ^ n) (w p) ∈ U := by
      rw [hwz p hp]
      exact hzU p hp
    set p₁ : E × ℝ → H := fun p => -fderiv ℝ w p (0, 1) - N n p (w p) with hp₁
    have hp₁s : ContDiffOn ℝ ∞ p₁ W :=
      ((hw.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const).neg.sub
        ((hN n).comp (contDiffOn_id.prodMk hw) hwU)
    have h1 (k : ι) (p) (hp : p ∈ W) : ⟪b k, p₁ p⟫ = lam k * ⟪b k, w p⟫ := by
      have h2 := ((hw.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      have h3 : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : E), (1 : ℝ)) p.2 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have h4 := ((innerSL ℝ (b k)).hasFDerivAt.comp_hasDerivAt p.2
        (h2.comp_hasDerivAt p.2 h3)).unique (hws k p hp)
      rw [innerSL_apply_apply] at h4
      rw [hp₁, inner_sub_right, inner_neg_right, h4, inner_neg_right]
      ring
    set w' : E × ℝ → H := fun p => Q (w p) + Q' (p₁ p) with hw'
    have h2 (k : ι) (p) (hp : p ∈ W) : ⟪b k, w' p⟫ = (ρ k)⁻¹ * ⟪b k, w p⟫ := by
      have h3 := hρ0 k
      have h4 : 1 + lam k ^ 2 ≠ 0 := by positivity
      rw [hw', inner_add_right, hQ, hQ', h1 k p hp]
      field_simp
    have h3 (p) (hp : p ∈ W) : R (w' p) = w p := eq_of_forall_inner_basis (b := b) fun k => by
      rw [hR, h2 k p hp, mul_inv_cancel_left₀ (hρ0 k)]
    refine ⟨w', (Q.contDiff.comp_contDiffOn hw).add (Q'.contDiff.comp_contDiffOn hp₁s),
      fun p hp => ?_, fun k p hp => ?_⟩
    · rw [pow_succ, mul_apply_eq_comp, h3 p hp, hwz p hp]
    · have h4 : ∀ᶠ t in 𝓝 p.2, ⟪b k, w' (p.1, t)⟫ = (ρ k)⁻¹ * ⟪b k, w (p.1, t)⟫ := by
        have h5 : ContinuousAt (fun t : ℝ => (p.1, t)) p.2 := by fun_prop
        filter_upwards [h5.preimage_mem_nhds (hW.mem_nhds hp)] with t ht using h2 k _ ht
      refine (((hws k p hp).const_mul (ρ k)⁻¹).congr_of_eventuallyEq h4).congr_deriv ?_
      have h5 := hNR n p (w' p) (by rw [h3 p hp]; exact hwU p hp)
      rw [h3 p hp] at h5
      rw [h2 k p hp, inner_neg_right, inner_neg_right, ← h5, hR]
      field_simp [hρ0 k]

end SemilinearFlow
