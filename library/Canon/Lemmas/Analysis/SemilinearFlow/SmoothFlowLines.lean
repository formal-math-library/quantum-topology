/-
Flow lines of semilinear equations are smooth in every order.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GainOfOrder
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Regularity

/-!
# Flow lines in every order

Let `N n` be the map of a semilinear equation in the order `n` of a scale.  A flow line then lies in
every order, and the equation gives its derivatives in time.  All of them are bounded, as the flow
line stays in a compact set of each order.

## Main results

* `SemilinearFlow.isBddSmooth_comp_of_isCompact`: maps which are smooth on an open set.
* `SemilinearFlow.hasDerivAt_of_forall_inner`: derivatives from coefficients.
* `SemilinearFlow.IsFlowLine.exists_smooth_lift`: flow lines in every order.
-/

open Filter Topology Set
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth ext_inner)
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace SemilinearFlow

universe v

/-- **Composition**: a map which is smooth on an open set takes a bounded smooth path in a compact
part of the set to a bounded smooth path. -/
theorem isBddSmooth_comp_of_isCompact {X Z : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U K : Set X} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {Φ : X → Z} (hΦ : ContDiffOn ℝ ∞ Φ U) {p : ℝ → X} (hpK : ∀ t, p t ∈ K) {j : ℕ}
    (hp : IsBddSmooth j p) : IsBddSmooth j fun t => Φ (p t) := by
  have hb : ∃ C, ∀ t, ‖Φ (p t)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hΦ.continuousOn.mono hKU)
    exact ⟨C, fun t => hC _ (hpK t)⟩
  induction j generalizing Z with
  | zero => exact ⟨(hΦ.continuousOn.mono hKU).comp_continuous hp.continuous hpK, hb⟩
  | succ j ih =>
    obtain ⟨-, p', hd, hp'⟩ := id hp
    have hΦ' : ContDiffOn ℝ ∞ (fderiv ℝ Φ) U := hΦ.fderiv_of_isOpen hU (by simp)
    have hb' : ∃ C, ∀ t, ‖fderiv ℝ Φ (p t)‖ ≤ C := by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hΦ'.continuousOn.mono hKU)
      exact ⟨C, fun t => hC _ (hpK t)⟩
    exact ⟨hb, _, fun t => ((hΦ.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hKU (hpK t)))).hasFDerivAt.comp_hasDerivAt t (hd t),
      (ih hΦ' hp.of_succ hb').clmApply hp'⟩

variable {ι : Type*} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}

/-- A path has the derivative `g`, if its coefficients have those of `g` as their derivatives. -/
theorem hasDerivAt_of_forall_inner [CompleteSpace H] {y g : ℝ → H} (hg : Continuous g)
    (h : ∀ k t, HasDerivAt (fun s => ⟪b k, y s⟫) ⟪b k, g t⟫ t) (t : ℝ) : HasDerivAt y (g t) t := by
  let V : ℝ → H := fun s => y 0 + ∫ r in 0..s, g r
  have hV (s : ℝ) : HasDerivAt V (g s) s :=
    ((hg.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _
  have h1 : y = V := funext fun s => ext_inner (b := b) fun k => by
    have hd (r : ℝ) : HasDerivAt (fun r => ⟪b k, y r⟫ - ⟪b k, V r⟫) 0 r :=
      ((h k r).sub ((innerSL ℝ (b k)).hasFDerivAt.comp_hasDerivAt r (hV r))).congr_deriv
        (sub_self _)
    have h2 := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv)
      s 0
    simpa [V, sub_eq_zero] using h2
  rw [h1]
  exact hV t

/-- **Flow lines are smooth in every order.**  The orders are the images of the powers of a diagonal
operator `R`, and `N n` is the map of the equation in the order `n`. -/
theorem IsFlowLine.exists_smooth_lift [CompleteSpace H] {R M : H →L[ℝ] H} {ρ : ι → ℝ}
    (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|)) (hM : ∀ k x, ⟪b k, M x⟫ = lam k * ⟪b k, R x⟫)
    {U : Set H} (hU : IsOpen U) (hRU : ∀ x, R x ∈ U ↔ x ∈ U) {N : ℕ → H → H}
    (hN : ∀ n, ContDiffOn ℝ ∞ (N n) U) (hNR : ∀ n, ∀ x ∈ U, R (N (n + 1) x) = N n (R x))
    {x x' : H} {y : ℝ → H} (hy : IsFlowLine b lam (N 0) x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U)
    (hx' : x' ∈ U) (n : ℕ) :
    ∃ z ∈ U, ∃ z' ∈ U, ∃ w : ℝ → H, (R ^ n) z = x ∧ (R ^ n) z' = x' ∧ (∀ t, (R ^ n) (w t) = y t) ∧
      (∀ t, w t ∈ U) ∧ IsFlowLine b lam (N n) z z' w ∧ ∀ j, IsBddSmooth j w := by
  have hρ0 (k : ι) : ρ k ≠ 0 := fun h => by
    have h1 := hρ k
    rw [h, abs_zero, zero_mul] at h1
    exact h1.not_gt hc
  have hinj : Function.Injective R := fun a a' h => ext_inner (b := b) fun k =>
    mul_left_cancel₀ (hρ0 k) (by rw [← hR, ← hR, h])
  have hinj' (n : ℕ) : Function.Injective (R ^ n : H →L[ℝ] H) := by
    induction n with
    | zero => exact fun a a' h => h
    | succ n ih =>
      intro a a' h
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp] at h
      exact hinj (ih h)
  -- the flow line in every order
  have h1 (n : ℕ) : ∃ z ∈ U, ∃ z' ∈ U, ∃ w : ℝ → H, (R ^ n) z = x ∧ (R ^ n) z' = x' ∧
      (∀ t, (R ^ n) (w t) = y t) ∧ (∀ t, w t ∈ U) ∧ IsFlowLine b lam (N n) z z' w := by
    induction n with
    | zero => exact ⟨x, hx, x', hx', y, rfl, rfl, fun _ => rfl, hyU, hy⟩
    | succ n ih =>
      obtain ⟨z, hz, z', hz', w, h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨v, v', w₁, h6, h7, h8, h9⟩ := h5.exists_lift hR hc hρ hU (hN n)
        (fun a ha => hNR n a ((hRU a).1 ha)) h4 hz hz'
      refine ⟨v, (hRU v).1 (h6 ▸ hz), v', (hRU v').1 (h7 ▸ hz'), w₁, ?_, ?_, fun t => ?_,
        fun t => (hRU _).1 (h8 t ▸ h4 t), h9⟩
      · rw [pow_succ, mul_apply_eq_comp, h6, h1]
      · rw [pow_succ, mul_apply_eq_comp, h7, h2]
      · rw [pow_succ, mul_apply_eq_comp, h8, h3]
  -- its derivatives in time
  have h2 (j : ℕ) : ∀ n (w : ℝ → H), (∀ t, (R ^ n) (w t) = y t) → IsBddSmooth j w := by
    induction j with
    | zero =>
      intro n w hw
      obtain ⟨z, hz, z', hz', w', -, -, h3, h4, h5⟩ := h1 n
      obtain rfl : w = w' := funext fun t => hinj' n ((hw t).trans (h3 t).symm)
      obtain ⟨K, hKU, hK, hwK⟩ := h5.exists_isCompact h4 hz hz'
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
      exact ⟨h5.continuous, C, fun t => hC _ (hwK t)⟩
    | succ j ih =>
      intro n w hw
      obtain ⟨z, hz, z', hz', w', -, -, h3, h4, h5⟩ := h1 n
      obtain rfl : w = w' := funext fun t => hinj' n ((hw t).trans (h3 t).symm)
      obtain ⟨K, hKU, hK, hwK⟩ := h5.exists_isCompact h4 hz hz'
      obtain ⟨-, -, -, -, w₁, -, -, h6, -, -⟩ := h1 (n + 1)
      have h7 (t : ℝ) : R (w₁ t) = w t := hinj' n (by
        rw [← mul_apply_eq_comp, ← pow_succ, h6, hw])
      have h8 : IsBddSmooth j fun t => -N n (w t) - M (w₁ t) :=
        ((isBddSmooth_comp_of_isCompact hU hK hKU (hN n) hwK (ih n w hw)).map
          (-ContinuousLinearMap.id ℝ H)).sub ((ih (n + 1) w₁ h6).map M)
      exact ⟨(ih n w hw).exists_bound, _, hasDerivAt_of_forall_inner (b := b) h8.continuous
        fun k t => (h5.isSolution k t).congr_deriv (by rw [inner_sub_right, hM, h7]), h8⟩
  obtain ⟨z, hz, z', hz', w, h3, h4, h5, h6, h7⟩ := h1 n
  exact ⟨z, hz, z', hz', w, h3, h4, h5, h6, h7, fun j => h2 j n w h5⟩

end SemilinearFlow
