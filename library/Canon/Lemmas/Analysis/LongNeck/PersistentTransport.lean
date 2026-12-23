/-
Persistence of zeros of equations on varying spaces.
-/
import Canon.Lemmas.Analysis.LongNeck.PersistentWindows

/-!
# Persistence of zeros through identifications

Equations on varying Banach spaces, identified with fixed ones by isomorphisms bounded in both
directions, whose linear parts, read in the fixed spaces, tend to an isomorphism, have eventually
exactly one small zero, and the derivative there is bijective.

## Main results

* `LongNeck.eventually_exists_unique_nondegenerate_zero_of_equiv`: the zero.
-/

open Filter Topology

noncomputable section

namespace LongNeck

variable {α X Y : Type*} {l : Filter α} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {X' Y' : α → Type*} [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)]
  [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)]

/-- **A non-degenerate zero persists through bounded identifications** of varying spaces. -/
theorem eventually_exists_unique_nondegenerate_zero_of_equiv (Φ : ∀ n, X ≃L[ℝ] X' n)
    (S : ∀ n, Y' n ≃L[ℝ] Y) {a : ∀ n, Y' n} {L : ∀ n, X' n →L[ℝ] Y' n}
    {B : ∀ n, X' n →L[ℝ] X' n →L[ℝ] Y' n} {L₀ : X →L[ℝ] Y} {b C : ℝ}
    (hΦ : ∀ᶠ n in l, ∀ x, ‖Φ n x‖ ≤ C * ‖x‖) (hΦ' : ∀ᶠ n in l, ∀ x, ‖(Φ n).symm x‖ ≤ C * ‖x‖)
    (hS : ∀ᶠ n in l, ∀ y, ‖S n y‖ ≤ C * ‖y‖) (ha : Tendsto (fun n => ‖a n‖) l (𝓝 0))
    (hL : Tendsto (fun n => (S n : Y' n →L[ℝ] Y).comp ((L n).comp (Φ n : X →L[ℝ] X' n))) l (𝓝 L₀))
    (hbij : Function.Bijective L₀) (hB : ∀ᶠ n in l, ‖B n‖ ≤ b) :
    ∃ r > 0, ∀ r' > 0, r' ≤ r → ∀ᶠ n in l, ∃ y, ‖y‖ ≤ r' ∧ a n + L n y + B n y y = 0 ∧
      Function.Bijective (L n + B n y + (B n).flip y : X' n →L[ℝ] Y' n) ∧
        ∀ z, ‖z‖ ≤ r → a n + L n z + B n z z = 0 → z = y := by
  set K := max C 1
  have hK : 0 < K := lt_max_of_lt_right one_pos
  have hCK : ∀ {t : ℝ}, 0 ≤ t → C * t ≤ K * t := fun ht =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) ht
  -- the equations read in the fixed spaces
  set B₀ : α → X →L[ℝ] X →L[ℝ] Y := fun n =>
    (ContinuousLinearMap.compL ℝ X (Y' n) Y (S n : Y' n →L[ℝ] Y)).comp
      ((B n).bilinearComp (Φ n : X →L[ℝ] X' n) (Φ n : X →L[ℝ] X' n)) with hB₀
  have hB₀b : ∀ᶠ n in l, ‖B₀ n‖ ≤ K * |b| * K * K := by
    filter_upwards [hΦ, hS, hB] with n h1 h3 h4
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_
    calc ‖S n (B n (Φ n x) (Φ n y))‖ ≤ K * ‖B n (Φ n x) (Φ n y)‖ :=
          (h3 _).trans (hCK (norm_nonneg _))
      _ ≤ K * (|b| * (K * ‖x‖) * (K * ‖y‖)) := mul_le_mul_of_nonneg_left
          (((B n).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul (h4.trans (le_abs_self b))
            ((h1 x).trans (hCK (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _))
            ((h1 y).trans (hCK (norm_nonneg _))) (norm_nonneg _) (by positivity))) hK.le
      _ = K * |b| * K * K * ‖x‖ * ‖y‖ := by ring
  have ha₀ : Tendsto (fun n => S n (a n)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using ha.const_mul K)
    filter_upwards [hS] with n h3
    exact (h3 _).trans (hCK (norm_nonneg _))
  obtain ⟨r, hr, hzero⟩ := eventually_exists_unique_nondegenerate_zero ha₀ hL hbij hB₀b
  refine ⟨r / K, div_pos hr hK, fun r' hr' hle => ?_⟩
  have hle' : r' / K ≤ r := by
    refine le_trans ?_ (div_le_self hr.le (le_max_right C 1))
    exact (div_le_self hr'.le (le_max_right C 1)).trans hle
  filter_upwards [hzero (r' / K) (div_pos hr' hK) hle', hΦ, hΦ'] with n ⟨y, hy, hy0, hyb, hu⟩ h1 h2
  have heq : ∀ x, S n (a n) +
      ((S n : Y' n →L[ℝ] Y).comp ((L n).comp (Φ n : X →L[ℝ] X' n))) x + B₀ n x x =
        S n (a n + L n (Φ n x) + B n (Φ n x) (Φ n x)) := fun x => by
    simp [hB₀, map_add]
  refine ⟨Φ n y, ?_, ?_, ?_, fun z hz hz0 => ?_⟩
  · refine (h1 y).trans ((hCK (norm_nonneg _)).trans ?_)
    rwa [le_div_iff₀ hK, mul_comm] at hy
  · rw [heq] at hy0
    exact (S n).map_eq_zero_iff.1 hy0
  · have h3 : ∀ x, ((S n : Y' n →L[ℝ] Y).comp ((L n).comp (Φ n : X →L[ℝ] X' n)) + B₀ n y +
        (B₀ n).flip y) x =
          S n ((L n + B n (Φ n y) + (B n).flip (Φ n y)) (Φ n x)) := fun x => by
      simp [hB₀, map_add]
    refine (Function.Bijective.of_comp_iff' (S n).bijective _).1
      ((Function.Bijective.of_comp_iff _ (Φ n).bijective).1 ?_)
    exact (funext h3 ▸ hyb :)
  · refine ((Φ n).symm_apply_eq).1 (hu _ ?_ ?_)
    · refine (h2 z).trans ((hCK (norm_nonneg _)).trans ?_)
      rw [le_div_iff₀ hK, mul_comm] at hz
      exact hz
    · rw [heq, (Φ n).apply_symm_apply, hz0, map_zero]

end LongNeck
