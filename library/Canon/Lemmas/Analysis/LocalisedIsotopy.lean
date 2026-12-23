/-
Isotopies with compact support which agree with a given map on a given ball and keep the sides
of a hyperplane.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Sign.Basic

/-!
# Maps realised by isotopies with compact support, relative to a hyperplane

A map `T` of a finite-dimensional normed space is *localised* relative to a linear functional
`ℓ` if, on every ball, it is the end of an isotopy with compact support which keeps the sign of
`ℓ`.  With `ℓ = 0` there is no condition on the sides.

## Main definitions and results

* `CompactFamily.IsLocalised ℓ T`: the notion.
* `CompactFamily.isLocalised_add_clm`: the maps `x ↦ x + L x` for `L ∘ L = κ • L` with `-1 < κ`
  and `L` preserving the kernel of `ℓ`; this covers shears and scalings along an axis.
* `CompactFamily.isLocalised_add_const`: translations along the kernel of `ℓ`.
* `CompactFamily.exists_isIsotopy_eq_germ`: a smooth map whose affine approximation at the
  origin is localised, and which preserves the kernel of `ℓ` near the origin, is near the origin
  the end of an isotopy with compact support keeping the sign of `ℓ`.
-/

open Set Filter Metric
open scoped Topology ContDiff NNReal

noncomputable section

namespace CompactFamily

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ℓ : F →L[ℝ] ℝ}

/-- On every ball the map `T` is the end of an isotopy with compact support which keeps the sign
of `ℓ`. -/
def IsLocalised (ℓ : F →L[ℝ] ℝ) (T : F → F) : Prop :=
  ∀ R : ℝ, ∃ C φ, IsIsotopy C φ ∧
    (∀ s x, SignType.sign (ℓ (φ s x)) = SignType.sign (ℓ x)) ∧ ∀ x, ‖x‖ ≤ R → φ 1 x = T x

/-- A localised map keeps the sign of `ℓ`. -/
theorem IsLocalised.sign_apply {T : F → F} (hT : IsLocalised ℓ T) (x : F) :
    SignType.sign (ℓ (T x)) = SignType.sign (ℓ x) := by
  obtain ⟨C, φ, -, hs, hφ⟩ := hT ‖x‖
  rw [← hφ x le_rfl, hs]

/-- The identity is localised. -/
theorem isLocalised_id (ℓ : F →L[ℝ] ℝ) : IsLocalised ℓ fun x => x := fun _ =>
  ⟨∅, fun _ p => p, isIsotopy_id, fun _ _ => rfl, fun _ _ => rfl⟩

variable [FiniteDimensional ℝ F]

/-- An isotopy and a radius give a radius for the image of the ball. -/
theorem IsIsotopy.exists_norm_apply_le {C : Set F} {φ : ℝ → F → F} (h : IsIsotopy C φ) (R : ℝ) :
    ∃ R', ∀ x, ‖x‖ ≤ R → ‖φ 1 x‖ ≤ R' := by
  obtain ⟨R', hR'⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    (h.contDiff_apply 1).continuous.continuousOn
  exact ⟨R', fun x hx => hR' x (mem_closedBall_zero_iff.2 hx)⟩

/-- The composite of two localised maps is localised. -/
theorem IsLocalised.comp {T T' : F → F} (hT : IsLocalised ℓ T) (hT' : IsLocalised ℓ T') :
    IsLocalised ℓ fun x => T (T' x) := fun R => by
  obtain ⟨C', φ', hφ', hs', he'⟩ := hT' R
  obtain ⟨R', hR'⟩ := hφ'.exists_norm_apply_le R
  obtain ⟨C, φ, hφ, hs, he⟩ := hT R'
  exact ⟨C ∪ C', _, hφ.comp hφ', fun s x => (hs s _).trans (hs' s x), fun x hx => by
    rw [he _ (hR' x hx), he' x hx]⟩

/-- The iterates of a localised map are localised. -/
theorem IsLocalised.iterate {T : F → F} (hT : IsLocalised ℓ T) (n : ℕ) :
    IsLocalised ℓ (T^[n]) := by
  induction n with
  | zero => exact isLocalised_id ℓ
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hT.comp ih

/-- A number added to another of larger size does not change the sign. -/
theorem sign_add_eq_sign_of_abs_le {a b c : ℝ} (hc : c < 1) (h : |b| ≤ c * |a|) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [abs_zero, mul_zero] at h
    rw [abs_nonpos_iff.1 h, add_zero]
  · have hb : |b| < |a| :=
      h.trans_lt (by simpa using mul_lt_mul_of_pos_right hc (abs_pos.2 ha))
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · rw [abs_of_neg ha'] at hb
      rw [sign_neg ha', sign_neg]
      linarith [le_abs_self b]
    · rw [abs_of_pos ha'] at hb
      rw [sign_pos ha', sign_pos]
      linarith [neg_abs_le b]

/-- A smooth family of displacements which vanishes at the parameter `0` gives, for small
parameters, isotopies with compact support which displace a given ball accordingly and keep the
sign of `ℓ`, provided the displacements do not move its kernel off itself. -/
theorem exists_isIsotopy_id_add {G : ℝ × F → F} (hG : ContDiff ℝ ∞ G) (h0 : ∀ x, G (0, x) = 0)
    {R : ℝ} (hℓ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x, ‖x‖ ≤ |R| + 2 → ℓ x = 0 → ℓ (G (ε, x)) = 0) :
    ∃ δ > 0, ∀ ε, |ε| < δ → ∃ C φ, IsIsotopy C φ ∧
      (∀ s x, SignType.sign (ℓ (φ s x)) = SignType.sign (ℓ x)) ∧
      ∀ x, ‖x‖ ≤ R → φ 1 x = x + G (ε, x) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let χ : ContDiffBump (0 : F) :=
    ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let g : ℝ × F → F := fun p => χ p.2 • G p
  have hg : ContDiff ℝ ∞ g := (χ.contDiff.comp contDiff_snd).smul hG
  have hg0 : ∀ x, g (0, x) = 0 := fun x => by simp [g, h0]
  have hgout : ∀ s x, |R| + 2 ≤ ‖x‖ → g (s, x) = 0 := fun s x hx => by
    simp [g, χ.zero_of_le_dist (x := x) (by simpa using hx)]
  obtain ⟨e, he⟩ : ∃ e : F, ℓ = 0 ∨ ℓ e = 1 := by
    rcases eq_or_ne ℓ 0 with h | h
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨x, hx⟩ : ∃ x, ℓ x ≠ 0 := by
        by_contra! hx
        exact h (ContinuousLinearMap.ext hx)
      exact ⟨(ℓ x)⁻¹ • x, Or.inr (by simp [hx])⟩
  set η : ℝ≥0 := (2 * (‖ℓ‖₊ * ‖e‖₊ + 1))⁻¹ with hηdef
  have hηR : (η : ℝ) = (2 * (‖ℓ‖ * ‖e‖ + 1))⁻¹ := by simp [hηdef]
  have hηpos : 0 < η := by positivity
  have hη2 : (η : ℝ) * (‖ℓ‖ * ‖e‖ + 1) ≤ 1 / 2 := by
    rw [hηR]
    field_simp
    exact le_rfl
  have hprod : 0 ≤ ‖ℓ‖ * ‖e‖ := by positivity
  have hη1 : η < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    nlinarith [η.coe_nonneg]
  obtain ⟨δ₁, hδ₁, hsmall⟩ := IsotopyExtension.exists_forall_nnnorm_fderiv_le hg hg0 hgout hηpos
  obtain ⟨δ₂, hδ₂, hker⟩ := Metric.eventually_nhds_iff.1 hℓ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε => ?_⟩
  let σ : ℝ → ℝ := fun s => Real.smoothTransition s * ε
  have hσ : ∀ s, |σ s| < min δ₁ δ₂ := fun s => by
    refine lt_of_le_of_lt ?_ hε
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact mul_le_of_le_one_left (abs_nonneg ε) (Real.smoothTransition.le_one s)
  have hgs : ∀ s, ContDiff ℝ ∞ fun x => g (σ s, x) := fun s =>
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ s x, ‖fderiv ℝ (fun y => g (σ s, y)) x‖₊ ≤ η := fun s =>
    hsmall _ (by simpa using (hσ s).trans_le (min_le_left δ₁ δ₂))
  have hlip : ∀ s, LipschitzWith η fun x => g (σ s, x) := fun s =>
    lipschitzWith_of_nnnorm_fderiv_le ((hgs s).differentiable (by simp)) (hd s)
  refine ⟨closedBall 0 (|R| + 2), fun s x => x + g (σ s, x),
    ⟨contDiff_snd.add (hg.comp (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const).prodMk contDiff_snd)), fun x => ?_, isCompact_closedBall _ _,
      fun s x hx => ?_, fun s => (LipschitzPerturbation.homeomorph _ (hlip s) hη1).bijective,
      fun s x => ?_⟩, fun s x => ?_, fun x hx => ?_⟩
  · simp [σ, Real.smoothTransition.zero_of_nonpos le_rfl, hg0]
  · rw [mem_closedBall_zero_iff, not_le] at hx
    rw [hgout _ _ hx.le, add_zero]
  · have h1 : HasFDerivAt (fun y => y + g (σ s, y))
        (ContinuousLinearMap.id ℝ F + fderiv ℝ (fun y => g (σ s, y)) x) x :=
      (hasFDerivAt_id x).add ((hgs s).differentiable (by simp) x).hasFDerivAt
    rw [h1.fderiv]
    exact LipschitzPerturbation.det_one_add_pos _
      (LipschitzPerturbation.norm_fderiv_lt_one (hlip s) hη1 x)
  · rcases he with hzero | he
    · simp [hzero]
    · have hy : ℓ (x - ℓ x • e) = 0 := by simp [he]
      have hgy : ℓ (g (σ s, x - ℓ x • e)) = 0 := by
        by_cases hn : ‖x - ℓ x • e‖ ≤ |R| + 2
        · have := hker (by simpa using (hσ s).trans_le (min_le_right δ₁ δ₂)) _ hn hy
          simp [g, this]
        · rw [hgout _ _ (not_le.1 hn).le, map_zero]
      have h2 : |ℓ (g (σ s, x))| ≤ η * (‖ℓ‖ * ‖e‖) * |ℓ x| := by
        calc |ℓ (g (σ s, x))| = ‖ℓ (g (σ s, x) - g (σ s, x - ℓ x • e))‖ := by
              rw [map_sub, hgy, sub_zero, Real.norm_eq_abs]
          _ ≤ ‖ℓ‖ * ‖g (σ s, x) - g (σ s, x - ℓ x • e)‖ := ℓ.le_opNorm _
          _ ≤ ‖ℓ‖ * (η * ‖x - (x - ℓ x • e)‖) :=
              mul_le_mul_of_nonneg_left ((hlip s).norm_sub_le _ _) (norm_nonneg _)
          _ = η * (‖ℓ‖ * ‖e‖) * |ℓ x| := by
              rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs]
              ring
      show SignType.sign (ℓ (x + g (σ s, x))) = _
      rw [map_add]
      exact sign_add_eq_sign_of_abs_le (by nlinarith [η.coe_nonneg]) h2
  · have hx' : χ x = 1 := χ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 (hx.trans ((le_abs_self R).trans (le_add_of_nonneg_right one_pos.le))))
    simp [σ, g, Real.smoothTransition.one_of_one_le le_rfl, hx']

omit [FiniteDimensional ℝ F] in
/-- A linear map which is the end of an isotopy on the unit ball is localised, by scaling. -/
theorem isLocalised_of_unit_ball (T : F →L[ℝ] F) {C : Set F} {φ : ℝ → F → F}
    (hφ : IsIsotopy C φ) (hs : ∀ s x, SignType.sign (ℓ (φ s x)) = SignType.sign (ℓ x))
    (he : ∀ x, ‖x‖ ≤ 1 → φ 1 x = T x) : IsLocalised ℓ T := fun R => by
  have hr : (0 : ℝ) < max R 1 := lt_max_of_lt_right one_pos
  let S : F ≃L[ℝ] F := ContinuousLinearEquiv.smulLeft (Units.mk0 (max R 1) hr.ne')
  have hS : ∀ x, S x = max R 1 • x := fun _ => rfl
  have hSs : ∀ x, S.symm x = (max R 1)⁻¹ • x := fun x => by
    rw [S.symm_apply_eq, hS, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  refine ⟨_, _, hφ.conj S, fun s x => ?_, fun x hx => ?_⟩
  · rw [hS, map_smul, smul_eq_mul, sign_mul, sign_pos hr, one_mul, hs, hSs, map_smul, smul_eq_mul,
      sign_mul, sign_pos (inv_pos.2 hr), one_mul]
  · rw [he, hS, hSs, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hSs, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
    exact hx.trans (le_max_left _ _)

/-- The map `x ↦ x + L x` is localised if `L ∘ L = κ • L` with `-1 < κ` and `L` preserves the
kernel of `ℓ`. -/
theorem isLocalised_add_clm (L : F →L[ℝ] F) {κ : ℝ} (hκ : 0 < 1 + κ)
    (hL : ∀ x, L (L x) = κ • L x) (hℓ : ∀ x, ℓ x = 0 → ℓ (L x) = 0) :
    IsLocalised ℓ fun x => x + L x := by
  obtain ⟨δ, hδ, hstep⟩ := exists_isIsotopy_id_add (ℓ := ℓ) (G := fun p => p.1 • L p.2) (R := 1)
    (contDiff_fst.smul (L.contDiff.comp contDiff_snd)) (fun x => by simp)
    (Eventually.of_forall fun ε x _ hx => by simp [hℓ x hx])
  have hsmall : ∀ t, |t| < δ → IsLocalised ℓ fun x => x + t • L x := fun t ht => by
    obtain ⟨C, φ, hφ, hs, he⟩ := hstep t ht
    exact isLocalised_of_unit_ball (ContinuousLinearMap.id ℝ F + t • L) hφ hs he
  -- the iterates
  have hiter : ∀ (t : ℝ) (c : ℕ → ℝ), c 0 = 0 → (∀ n, c (n + 1) = c n + t + κ * t * c n) →
      ∀ n x, (fun x => x + t • L x)^[n] x = x + c n • L x := by
    intro t c hc0 hc n x
    induction n with
    | zero => simp [hc0]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hc n]
      simp only [map_add, map_smul, hL, smul_add, smul_smul, add_smul]
      rw [show t * (c n * κ) = κ * t * c n by ring]
      abel
  suffices ∃ (t : ℝ) (N : ℕ) (c : ℕ → ℝ), |t| < δ ∧ c 0 = 0 ∧
      (∀ n, c (n + 1) = c n + t + κ * t * c n) ∧ c N = 1 by
    obtain ⟨t, N, c, ht, hc0, hc, hN⟩ := this
    have h := (hsmall t ht).iterate N
    rwa [show (fun x => x + t • L x)^[N] = fun x => x + L x from
      funext fun x => by rw [hiter t c hc0 hc N x, hN, one_smul]] at h
  rcases eq_or_ne κ 0 with rfl | hκ0
  · obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    have hNpos : (0 : ℝ) < N := (inv_pos.2 hδ).trans hN
    refine ⟨(N : ℝ)⁻¹, N, fun n => n * (N : ℝ)⁻¹, ?_, by simp, fun n => ?_,
      mul_inv_cancel₀ hNpos.ne'⟩
    · rw [abs_of_pos (inv_pos.2 hNpos)]
      exact inv_lt_of_inv_lt₀ hδ hN
    · simp only [Nat.cast_add, Nat.cast_one]
      ring
  · have hlim : Tendsto (fun N : ℕ => (Real.exp (Real.log (1 + κ) / N) - 1) / κ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => Real.log (1 + κ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h2 := ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
      simpa using h2.div_const κ
    obtain ⟨N, hN, hN1⟩ := ((tendsto_order.1 hlim.abs).2 δ (by simpa using hδ)
      |>.and (eventually_ge_atTop 1)).exists
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hN1
    refine ⟨_, N, fun n => (Real.exp (Real.log (1 + κ) / N) ^ n - 1) / κ, hN, by simp,
      fun n => ?_, ?_⟩
    · simp only [pow_succ]
      field_simp
      ring
    · simp only
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hN0, Real.exp_log hκ]
      field_simp
      ring

/-- A translation along the kernel of `ℓ` is localised. -/
theorem isLocalised_add_const {v : F} (hv : ℓ v = 0) : IsLocalised ℓ fun x => x + v := fun R => by
  obtain ⟨δ, hδ, hstep⟩ := exists_isIsotopy_id_add (ℓ := ℓ) (G := fun p => p.1 • v)
    (R := R + ‖v‖) (contDiff_fst.smul contDiff_const) (fun x => by simp)
    (Eventually.of_forall fun ε x _ _ => by simp [hv])
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  have hNpos : (0 : ℝ) < N := (inv_pos.2 hδ).trans hN
  obtain ⟨C₁, φ₁, hφ₁, hs₁, he₁⟩ := hstep (N : ℝ)⁻¹ (by
    rw [abs_of_pos (inv_pos.2 hNpos)]
    exact inv_lt_of_inv_lt₀ hδ hN)
  suffices ∀ n ≤ N, ∃ C φ, IsIsotopy C φ ∧
      (∀ s x, SignType.sign (ℓ (φ s x)) = SignType.sign (ℓ x)) ∧
      ∀ x, ‖x‖ ≤ R → φ 1 x = x + (n * (N : ℝ)⁻¹) • v by
    obtain ⟨C, φ, hφ, hs, he⟩ := this N le_rfl
    exact ⟨C, φ, hφ, hs, fun x hx => by rw [he x hx, mul_inv_cancel₀ hNpos.ne', one_smul]⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅, _, isIsotopy_id, fun _ _ => rfl, fun x _ => by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨C, φ, hφ, hs, he⟩ := ih (Nat.le_of_succ_le hn)
    refine ⟨_, _, hφ₁.comp hφ, fun s x => (hs₁ s _).trans (hs s x), fun x hx => ?_⟩
    have hle : ‖((n : ℝ) * (N : ℝ)⁻¹) • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (norm_nonneg v) ?_
      rw [← div_eq_mul_inv, div_le_one hNpos]
      exact_mod_cast Nat.le_of_succ_le hn
    rw [he x hx, he₁ _ ((norm_add_le _ _).trans (add_le_add hx hle))]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]
    abel

/-- **A germ as the end of an isotopy.**  A smooth map with invertible differential at the
origin, whose affine approximation there is localised and which preserves the kernel of `ℓ` near
the origin, is near the origin the end of an isotopy with compact support keeping the sign of
`ℓ`. -/
theorem exists_isIsotopy_eq_germ {Θ : F → F} (hΘ : ContDiff ℝ ∞ Θ)
    (hinj : Function.Injective (fderiv ℝ Θ 0))
    (haff : IsLocalised ℓ fun x => Θ 0 + fderiv ℝ Θ 0 x)
    (hline : ∀ᶠ x in 𝓝 (0 : F), ℓ x = 0 → ℓ (Θ x) = 0) :
    ∃ ρ > 0, ∃ C φ, IsIsotopy C φ ∧
      (∀ s x, SignType.sign (ℓ (φ s x)) = SignType.sign (ℓ x)) ∧
      ∀ x, ‖x‖ ≤ ρ → φ 1 x = Θ x := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let A : F ≃L[ℝ] F :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Θ 0).toLinearMap hinj).toContinuousLinearEquiv
  have hA : (A : F →L[ℝ] F) = fderiv ℝ Θ 0 := rfl
  let Θn : F → F := fun x => A.symm (Θ x - Θ 0)
  have hΘn : ContDiff ℝ ∞ Θn := A.symm.contDiff.comp (hΘ.sub contDiff_const)
  have hn0 : Θn 0 = 0 := by simp [Θn]
  have hnd : fderiv ℝ Θn 0 = ContinuousLinearMap.id ℝ F := by
    have h : HasFDerivAt Θn ((A.symm : F →L[ℝ] F).comp (fderiv ℝ Θ 0)) 0 :=
      A.symm.hasFDerivAt.comp 0 ((hΘ.differentiable (by simp) 0).hasFDerivAt.sub_const (Θ 0))
    rw [h.fderiv, ← hA]
    ext x
    simp
  have hback : ∀ x, Θ 0 + fderiv ℝ Θ 0 (Θn x) = Θ x := fun x => by
    show Θ 0 + fderiv ℝ Θ 0 (A.symm (Θ x - Θ 0)) = Θ x
    rw [← hA, ContinuousLinearEquiv.coe_coe, A.apply_symm_apply, add_sub_cancel]
  have hnline : ∀ᶠ x in 𝓝 (0 : F), ℓ x = 0 → ℓ (Θn x) = 0 := by
    filter_upwards [hline] with x hx hx0
    have := haff.sign_apply (Θn x)
    rw [hback, hx hx0, sign_zero] at this
    exact sign_eq_zero_iff.1 this.symm
  let G : ℝ × F → F := fun p => Hadamard.meanFDeriv Θn (p.1 • p.2) p.2 - p.2
  have hG : ContDiff ℝ ∞ G := (Hadamard.contDiff_meanFDeriv_smul_apply hΘn).sub contDiff_snd
  have hG0 : ∀ x, G (0, x) = 0 := fun x => by simp [G, Hadamard.meanFDeriv_zero, hnd]
  have hGℓ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x, ‖x‖ ≤ |(1 : ℝ)| + 2 → ℓ x = 0 → ℓ (G (ε, x)) = 0 := by
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hnline
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < d / 4 by positivity)] with ε hε
    intro x hx hx0
    rcases eq_or_ne ε 0 with rfl | hne
    · rw [hG0, map_zero]
    · have hεx : dist (ε • x) 0 < d := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hε
        rw [abs_one] at hx
        nlinarith [abs_nonneg ε, norm_nonneg x]
      have h := hball hεx (by simp [hx0])
      simp [G, Hadamard.meanFDeriv_smul_apply hΘn hn0 hne, h, hx0]
  obtain ⟨δ, hδ, hstep⟩ := exists_isIsotopy_id_add hG hG0 hGℓ
  have hε : (0 : ℝ) < δ / 2 := by positivity
  obtain ⟨C, φ, hφ, hs, he⟩ := hstep (δ / 2) (by rw [abs_of_pos hε]; linarith)
  let S : F ≃L[ℝ] F := ContinuousLinearEquiv.smulLeft (Units.mk0 (δ / 2) hε.ne')
  have hS : ∀ x, S x = (δ / 2) • x := fun _ => rfl
  have hSs : ∀ x, S.symm x = (δ / 2)⁻¹ • x := fun x => by
    rw [S.symm_apply_eq, hS, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  obtain ⟨R', hR'⟩ := (hφ.conj S).exists_norm_apply_le (δ / 2)
  obtain ⟨C', φ', hφ', hs', he'⟩ := haff R'
  refine ⟨δ / 2, hε, _, _, hφ'.comp (hφ.conj S), fun s x => ?_, fun x hx => ?_⟩
  · rw [hs', hS, map_smul, smul_eq_mul, sign_mul, sign_pos hε, one_mul, hs, hSs, map_smul,
      smul_eq_mul, sign_mul, sign_pos (inv_pos.2 hε), one_mul]
  · rw [he' _ (hR' x hx)]
    have hx1 : ‖(δ / 2)⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε, inv_mul_le_iff₀ hε, mul_one]
      exact hx
    have : S (φ 1 (S.symm x)) = Θn x := by
      rw [hSs, he _ hx1, hS]
      show (δ / 2) • ((δ / 2)⁻¹ • x
        + (Hadamard.meanFDeriv Θn ((δ / 2) • (δ / 2)⁻¹ • x) ((δ / 2)⁻¹ • x) - (δ / 2)⁻¹ • x)) = _
      rw [add_sub_cancel, Hadamard.meanFDeriv_smul_apply hΘn hn0 hε.ne', smul_smul,
        mul_inv_cancel₀ hε.ne', one_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    simp only [this, hback]

end CompactFamily
