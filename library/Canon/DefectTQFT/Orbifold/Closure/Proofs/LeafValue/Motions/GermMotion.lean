/-
Straight germs at the coupons.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FrontMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.GraphMotion

/-!
# Straight germs at the coupons

The screens of finitely many crossings are read in the box by smooth maps with distinct centres.
A motion as near the identity as wanted, with its first derivatives, makes all of them affine
near their centres.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_germMotion`: the motion.
-/

open Set Filter Function Topology Metric RibbonGraphB FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Finitely many maps of space are made affine near the origin by one small motion**, supported
near their centres. -/
theorem eventually_exists_germMotion {ι : Type*} [Finite ι] {f : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ i, ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), ContDiffAt ℝ ∞ (f i) x)
    (hb : ∀ i, Bijective (fderiv ℝ (f i) 0)) (hinj : Function.Injective fun i => f i 0)
    {V : Set (ℝ × ℝ × ℝ)} (hV : ∀ i, V ∈ 𝓝 (f i 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ V ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x, ‖G t x - x‖ ≤ ε ∧
        ‖fderiv ℝ (G t) x - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤ ε) ∧
      (∀ t i, G t (f i 0) = f i 0) ∧
      ∀ i, ∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) r, G 1 (f i x) = f i 0 + fderiv ℝ (f i) 0 x := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  set q : ι → ℝ × ℝ × ℝ := fun i => (3 * ((e i : ℕ) : ℝ), 0, 0)
  have hq : ∀ i j x, ‖x - q i‖ < 1 → ‖x - q j‖ < 1 → i = j := fun i j x hi hj => by
    have h : ‖q i - q j‖ < 2 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (q i) x (q j), norm_sub_rev (q i) x]
    simp only [q, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_lt_iff,
      Real.norm_eq_abs, ← mul_sub, abs_mul, Nat.abs_ofNat] at h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (show |((e i : ℕ) : ℝ) - (e j : ℕ)| < 1 by linarith [h.1])
    have h₃ : (e i : ℕ) < (e j : ℕ) + 1 := by
      exact_mod_cast (show ((e i : ℕ) : ℝ) < ((e j : ℕ) : ℝ) + 1 by linarith)
    have h₄ : (e j : ℕ) < (e i : ℕ) + 1 := by
      exact_mod_cast (show ((e j : ℕ) : ℝ) < ((e i : ℕ) : ℝ) + 1 by linarith)
    exact e.injective (Fin.ext (by omega))
  set F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    if h : ∃ i, ‖x - q i‖ < 1 then f h.choose (x - q h.choose) else x with hF
  have hloc : ∀ i, ∀ x ∈ ball (q i) 1, F x = f i (x - q i) := fun i x hx => by
    have h : ∃ j, ‖x - q j‖ < 1 := ⟨i, mem_ball_iff_norm.1 hx⟩
    simp only [hF, dif_pos h, hq _ i x h.choose_spec (mem_ball_iff_norm.1 hx)]
  have hev : ∀ i, F =ᶠ[𝓝 (q i)] fun x => f i (x - q i) := fun i =>
    eventually_of_mem (ball_mem_nhds _ one_pos) (hloc i)
  have hcd : ∀ i, ∀ᶠ x in 𝓝 (q i), ContDiffAt ℝ ∞ F x := fun i => by
    have h0 : Tendsto (fun x => x - q i) (𝓝 (q i)) (𝓝 0) := by
      simpa using (show Continuous fun x => x - q i from continuous_id.sub continuous_const).tendsto
        (q i)
    filter_upwards [h0.eventually (hf i), ball_mem_nhds (q i) one_pos] with x hx hx'
    exact (hx.comp x (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hx') (hloc i))
  have hd : ∀ i, fderiv ℝ F (q i) = fderiv ℝ (f i) 0 := fun i => by
    rw [(hev i).fderiv_eq, fderiv_comp_sub, sub_self]
  have hF0 : ∀ i, F (q i) = f i 0 := fun i => by rw [(hev i).eq_of_nhds, sub_self]
  filter_upwards [eventually_exists_linearisedMotion hcd (fun i => by rw [hd]; exact hb i)
    (by simpa only [hF0] using hinj) (V := V) (fun i => by rw [hF0]; exact hV i) hε,
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
    with r ⟨G, K, hG, hKc, hK, h0, hid, hi, hdet, hsmall, hfix, haff⟩ (hr : r < 1)
  refine ⟨G, K, hG, hKc, hK, h0, hid, hi, hdet, hsmall, fun t i => by simpa [hF0] using hfix t i,
    fun i x hx => ?_⟩
  have hmem : x + q i ∈ closedBall (q i) r := by simpa [mem_closedBall_iff_norm] using hx
  have h := haff i (x + q i) hmem
  rwa [hloc i (x + q i) (closedBall_subset_ball hr hmem), add_sub_cancel_right, hd, hF0] at h

end FurtherProofs.Orbifold

end
