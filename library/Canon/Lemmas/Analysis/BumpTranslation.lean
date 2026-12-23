/-
A smooth family of diffeomorphisms of a finite-dimensional real vector space that translate a
small ball and are supported in a larger one.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Canon.Lemmas.Analysis.LipschitzPerturbation

/-!
# Bump translations

Let `E` be a finite-dimensional real normed space, `c` a point and `r > 0`.  The theorem
`BumpTranslation.exists_family` gives a radius `ε > 0` and a family `T v`, `v ∈ E`, of
homeomorphisms of `E` such that

* `(v, y) ↦ T v y` and `(v, y) ↦ (T v)⁻¹ y` are smooth maps `E × E → E`,
* every `T v` is the identity outside the ball of radius `2 r` about `c`,
* for `‖v‖ ≤ ε` the map `T v` is the translation by `v` on the closed ball of radius `r` about `c`,
* `T 0` is the identity.

The family is `T v y = y + ρ y • χ v`, where `ρ` is a bump function at `c` and `χ` a compactly
supported smooth map that is the identity near `0`, scaled so that `(v, y) ↦ ρ y • χ v` has
Lipschitz constant less than one on `E × E`.  The map `(v, y) ↦ (v, T v y)` is then a
Lipschitz-small perturbation of the identity of `E × E`, hence a diffeomorphism, and its inverse
gives the inverses of all the `T v` at once.
-/

open scoped ContDiff Topology NNReal
open Metric Set

namespace BumpTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth family of diffeomorphisms of a finite-dimensional real vector space, with smooth
family of inverses, which translate the closed ball of radius `r` about `c` by small vectors and
are the identity outside the ball of radius `2 r`. -/
theorem exists_family (c : E) {r : ℝ} (hr : 0 < r) :
    ∃ (ε : ℝ) (T : E → E ≃ₜ E), 0 < ε ∧
      ContDiff ℝ ∞ (fun p : E × E => T p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : E × E => (T p.1).symm p.2) ∧
      (∀ v y, y ∉ ball c (2 * r) → T v y = y) ∧
      (∀ v, ‖v‖ ≤ ε → ∀ y ∈ closedBall c r, T v y = y + v) ∧
      (∀ y, T 0 y = y) := by
  classical
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  let ρ : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  let ψ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  set U : E × E → E := fun p => (ρ p.2 * ψ p.1) • p.1 with hUdef
  have hU : ContDiff ℝ ∞ U :=
    ((ρ.contDiff.comp contDiff_snd).mul (ψ.contDiff.comp contDiff_fst)).smul contDiff_fst
  have hUc : HasCompactSupport U := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall (0 : E) 2).prod (isCompact_closedBall c (2 * r))) ?_
    intro p hp
    simp only [mem_prod, mem_closedBall, not_and_or, not_le] at hp
    rcases hp with hp | hp
    · have : ψ p.1 = 0 := ψ.zero_of_le_dist hp.le
      simp [hUdef, this]
    · have : ρ p.2 = 0 := ρ.zero_of_le_dist hp.le
      simp [hUdef, this]
  obtain ⟨K, hK⟩ := hU.lipschitzWith_of_hasCompactSupport hUc (by simp)
  set ε : ℝ := 1 / (2 * ((K : ℝ) + 1)) with hεdef
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hε : 0 < ε := by positivity
  have hεK : ε * K < 1 := by
    rw [hεdef, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  -- the perturbation of the identity of the product space
  set u : E × E → E × E := fun p => (0, ε • U p) with hudef
  have hu : ContDiff ℝ ∞ u := contDiff_const.prodMk (contDiff_const.smul hU)
  have huL : LipschitzWith ⟨ε * K, by positivity⟩ u := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have h1 : dist (u p) (u q) = ε * dist (U p) (U q) := by
      simp only [hudef, Prod.dist_eq, dist_self, dist_smul₀, Real.norm_eq_abs, abs_of_pos hε]
      exact max_eq_right (by positivity)
    rw [h1]
    have h2 := hK.dist_le_mul p q
    calc ε * dist (U p) (U q) ≤ ε * (K * dist p q) := by gcongr
      _ = (ε * K) * dist p q := by ring
  have hK1 : (⟨ε * K, by positivity⟩ : ℝ≥0) < 1 := by
    apply NNReal.coe_lt_coe.1
    exact hεK
  set Φ : (E × E) ≃ₜ (E × E) := LipschitzPerturbation.homeomorph u huL hK1 with hΦdef
  have hΦ : ∀ p, Φ p = p + u p := fun p => rfl
  have hΦs : ContDiff ℝ ∞ Φ.symm :=
    LipschitzPerturbation.contDiff_homeomorph_symm huL hK1 (by simp) hu
  have hΦc : ContDiff ℝ ∞ Φ := LipschitzPerturbation.contDiff_homeomorph huL hK1 hu
  have hfst : ∀ p, (Φ p).1 = p.1 := fun p => by simp [hΦ, hudef]
  have hsnd : ∀ p, (Φ p).2 = p.2 + ε • U p := fun p => by simp [hΦ, hudef]
  have hfst' : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    have := hfst (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  let T₀ : E → E ≃ₜ E := fun w =>
    { toFun := fun y => (Φ (w, y)).2
      invFun := fun y => (Φ.symm (w, y)).2
      left_inv := fun y => by
        have h : (w, (Φ (w, y)).2) = Φ (w, y) := Prod.ext (hfst (w, y)).symm rfl
        change (Φ.symm (w, (Φ (w, y)).2)).2 = y
        rw [h, Φ.symm_apply_apply]
      right_inv := fun y => by
        have h : (w, (Φ.symm (w, y)).2) = Φ.symm (w, y) := Prod.ext (hfst' (w, y)).symm rfl
        change (Φ (w, (Φ.symm (w, y)).2)).2 = y
        rw [h, Φ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hT₀ : ∀ w y, T₀ w y = y + ε • U (w, y) := fun w y => hsnd (w, y)
  refine ⟨ε, fun v => T₀ (ε⁻¹ • v), hε, ?_, ?_, ?_, ?_, ?_⟩
  · have : (fun p : E × E => T₀ (ε⁻¹ • p.1) p.2) =
        fun p : E × E => (Φ (ε⁻¹ • p.1, p.2)).2 := rfl
    rw [this]
    exact contDiff_snd.comp (hΦc.comp ((contDiff_const.smul contDiff_fst).prodMk contDiff_snd))
  · have : (fun p : E × E => (T₀ (ε⁻¹ • p.1)).symm p.2) =
        fun p : E × E => (Φ.symm (ε⁻¹ • p.1, p.2)).2 := rfl
    rw [this]
    exact contDiff_snd.comp (hΦs.comp ((contDiff_const.smul contDiff_fst).prodMk contDiff_snd))
  · intro v y hy
    have h1 : ρ y = 0 := ρ.zero_of_le_dist (by simpa [mem_ball, not_lt] using hy)
    rw [hT₀]
    simp [hUdef, h1]
  · intro v hv y hy
    have h1 : ρ y = 1 := ρ.one_of_mem_closedBall hy
    have h2 : ψ (ε⁻¹ • v) = 1 := by
      apply ψ.one_of_mem_closedBall
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε]
      rw [inv_mul_le_iff₀ hε]
      change ‖v‖ ≤ ε * 1
      rw [mul_one]
      exact hv
    rw [hT₀]
    simp only [hUdef, h1, h2, mul_one, one_smul]
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  · intro y
    rw [hT₀]
    simp [hUdef]

end BumpTranslation
