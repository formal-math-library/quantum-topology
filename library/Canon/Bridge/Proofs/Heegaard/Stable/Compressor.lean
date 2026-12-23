/-
A radial diffeomorphism of space onto a ball, the identity on a smaller one.
-/
import Canon.Other.Proofs.Lemmas.Analysis.RadialScale
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# Compressing space into a ball

The radius is changed by the bounded push: radii up to `20` stay, all stay below `21`.

## Main results

* `Bridge.Stable.exists_compressor`: the map, a smooth injective local diffeomorphism.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Bridge.Stable

open Canon

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The new radius. -/
def compressedRadius (r : ℝ) : ℝ := 20 + 10 * boundedPush ((r - 20) / 10)

/-- Radii up to `20` stay. -/
theorem compressedRadius_eq_self {r : ℝ} (h : r ≤ 20) : compressedRadius r = r := by
  rw [compressedRadius, boundedPush_of_nonpos (by linarith)]
  ring

/-- The new radius increases with positive slope. -/
theorem hasDerivAt_compressedRadius (r : ℝ) :
    HasDerivAt compressedRadius (deriv boundedPush ((r - 20) / 10)) r := by
  refine ((((contDiff_boundedPush.differentiable (by simp) ((r - 20) / 10)).hasDerivAt.comp r
    (((hasDerivAt_id r).sub_const 20).div_const 10)).const_mul 10).const_add 20).congr_deriv ?_
  ring

/-- The new radius is positive with the radius and stays below `21`. -/
theorem compressedRadius_bounds {r : ℝ} :
    compressedRadius r < 21 ∧ (0 < r → 0 < compressedRadius r) := by
  refine ⟨by unfold compressedRadius; linarith [boundedPush_lt ((r - 20) / 10)], fun hr => ?_⟩
  rcases le_or_gt r 20 with h | h
  · rwa [compressedRadius_eq_self h]
  · have := boundedPush_pos (u := (r - 20) / 10) (by linarith)
    unfold compressedRadius; linarith

/-- Space is mapped diffeomorphically onto an open subset of the ball of radius `21` by a map
which multiplies each vector by a positive number and fixes the ball of radius `20`. -/
theorem exists_compressor :
    ∃ C : V → V, Injective C ∧ IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ C ∧ (∀ q, ‖C q‖ < 21) ∧
      (∀ q, ∃ k : ℝ, 0 < k ∧ C q = k • q) ∧ ∀ q, ‖q‖ ≤ 20 → C q = q := by
  set f := compressedRadius
  have hfd : ∀ r, 0 < deriv boundedPush ((r - 20) / 10) := fun r => deriv_boundedPush_pos _
  have hmono : StrictMono f := strictMono_of_hasDerivAt_pos hasDerivAt_compressedRadius hfd
  set C : V → V := fun q => (f ‖q‖ / ‖q‖) • q
  have hid : ∀ q, ‖q‖ ≤ 20 → C q = q := fun q hq => by
    rcases eq_or_ne q 0 with rfl | hne
    · simp [C]
    · simp [C, f, compressedRadius_eq_self hq, div_self (norm_ne_zero_iff.2 hne)]
  have hnorm : ∀ q, ‖C q‖ = f ‖q‖ := fun q => by
    rcases eq_or_ne q 0 with rfl | hne
    · simp [C, f, compressedRadius_eq_self]
    · have hp := norm_pos_iff.2 hne
      simp only [C, norm_smul]
      rw [Real.norm_of_nonneg (div_nonneg (compressedRadius_bounds.2 hp).le hp.le),
        div_mul_cancel₀ _ hp.ne']
  have hk : ∀ q, ∃ k : ℝ, 0 < k ∧ C q = k • q := fun q => by
    rcases eq_or_ne q 0 with rfl | hne
    · exact ⟨1, one_pos, by simp [C]⟩
    · exact ⟨_, div_pos (compressedRadius_bounds.2 (norm_pos_iff.2 hne)) (norm_pos_iff.2 hne), rfl⟩
  have hinj : Injective C := fun a b hab => by
    have hn : ‖a‖ = ‖b‖ := hmono.injective (by rw [← hnorm, ← hnorm, hab])
    rcases eq_or_ne b 0 with rfl | hb
    · simpa using hn
    · have hp := norm_pos_iff.2 hb
      simp only [C, hn] at hab
      exact smul_right_injective V (div_pos (compressedRadius_bounds.2 hp) hp).ne' hab
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul
    (contDiff_boundedPush.comp ((contDiff_id.sub contDiff_const).div_const 10)))
  have hnear : ∀ q : V, ‖q‖ < 20 → C =ᶠ[𝓝 q] id := fun q hq => by
    filter_upwards [(continuous_norm.tendsto q).eventually (eventually_lt_nhds hq)] with z hz
    exact hid z hz.le
  have hsm : ContDiff ℝ ∞ C := contDiff_iff_contDiffAt.2 fun q => by
    rcases eq_or_ne q 0 with rfl | hne
    · exact contDiffAt_id.congr_of_eventuallyEq (hnear 0 (by simp))
    · exact ((hf.contDiffAt.comp q (contDiffAt_norm ℝ hne)).div (contDiffAt_norm ℝ hne)
        (norm_ne_zero_iff.2 hne)).smul contDiffAt_id
  have hinjd : ∀ q, Injective (fderiv ℝ C q) := fun q => by
    rcases lt_or_ge ‖q‖ 20 with hq | hq
    · rw [(hnear q hq).fderiv_eq, fderiv_id]
      exact fun _ _ h => h
    have hne : q ≠ 0 := fun h => by rw [h, norm_zero] at hq; norm_num at hq
    set r := ‖q‖ with hr'
    have hr : 0 < r := by linarith
    have hn : HasFDerivAt (fun z : V => ‖z‖) (r⁻¹ • innerSL ℝ q) q := by
      have h := ((hasStrictFDerivAt_norm_sq q).hasFDerivAt).sqrt (pow_pos hr 2).ne'
      simp only [Real.sqrt_sq (norm_nonneg _)] at h
      refine h.congr_fderiv ?_
      ext z
      simp [r]
      field_simp
    set d := deriv boundedPush ((r - 20) / 10)
    have hφ : HasDerivAt (fun t => f t / t) ((d * r - f r * 1) / r ^ 2) r :=
      (hasDerivAt_compressedRadius r).div (hasDerivAt_id' r) hr.ne'
    have hd : HasFDerivAt C _ q :=
      (hφ.comp_hasFDerivAt_of_eq q hn rfl).smul (hasFDerivAt_id (𝕜 := ℝ) q)
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp at hv
    -- pair with `q`, then cancel
    have h1 := congrArg (fun z => ⟪q, z⟫) hv
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right,
      ← hr'] at h1
    have h2 : d * ⟪q, v⟫ = 0 := by
      field_simp at h1
      have h2 : r * (d * ⟪q, v⟫) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left hr.ne'
    have h3 : ⟪q, v⟫ = 0 := (mul_eq_zero.1 h2).resolve_left (hfd r).ne'
    rw [h3] at hv
    simp at hv
    rcases hv with (h | h) | h
    · exact absurd h (compressedRadius_bounds.2 hr).ne'
    · exact absurd h hne
    · exact h
  refine ⟨C, hinj, fun q => ?_, fun q => by rw [hnorm]; exact compressedRadius_bounds.1, hk, hid⟩
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hsm.contMDiff.contMDiffOn
    (mem_univ q) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨hinjd q, LinearMap.surjective_of_injective (f := (fderiv ℝ C q).toLinearMap) (hinjd q)⟩

end Bridge.Stable

end
