/-
The a priori bound of the linearised equation at a constant strip at a transverse intersection
point, in frames.
-/
import Canon.Lemmas.FloerAnalysis.CR.TamedEstimate
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The linearised equation at a transverse intersection point

At a point where two totally real subspaces meet transversally the structures `J (s, t)` of a
family of nearly symmetric paths are only tamed by a form that vanishes on both subspaces.  In
frames `G (s, t)` that carry multiplication by `i` to `J (s, t)` and the real vectors into the two
subspaces on the two edges, the linearisation of the equation at the constant strip is
`u ↦ u_s + i u_t + S u` with `G S = G_s + J G_t`.  The bound of `ξ_s + J ξ_t` for `ξ = G u` bounds the `L^p` norm of `u` by a small
multiple of its `W^{1,p}` norm and a multiple of the equation; the estimate of the strip absorbs
the first.

## Main result

* `FloerAnalysis.exists_integral_rpow_le_frames`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis

/-- A power of the norm of a continuous map of compact support is integrable. -/
theorem integrableOn_norm_rpow {W : Type*} [NormedAddCommGroup W] {φ : ℝ × ℝ → W}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {p : ℝ} (hp : 0 < p) {Ω : Set (ℝ × ℝ)} :
    IntegrableOn (fun x => ‖φ x‖ ^ p) Ω :=
  ((hφ.norm.rpow_const fun _ => Or.inr hp.le).integrable_of_hasCompactSupport
    (hφc.comp_left (g := fun z => ‖z‖ ^ p) (by simp [Real.zero_rpow hp.ne']))).integrableOn

/-- The integral of a power of a norm that two norms bound. -/
theorem integral_rpow_le_of_norm_le {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] {f : ℝ × ℝ → A} {g : ℝ × ℝ → B} {h : ℝ × ℝ → C} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) (hh : Continuous h)
    (hhc : HasCompactSupport h) {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p)
    (hle : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ, ‖f x‖ ≤ a * ‖g x‖ + b * ‖h x‖) :
    ∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖f x‖ ^ p ≤
      2 ^ p * (a ^ p * (∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖g x‖ ^ p) +
        b ^ p * ∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖h x‖ ^ p) := by
  refine le_of_le_of_eq ?_ (show
      ∫ x in Icc (0 : ℝ) 1 ×ˢ univ, 2 ^ p * (a ^ p * ‖g x‖ ^ p + b ^ p * ‖h x‖ ^ p) = _ by
    rw [integral_const_mul, integral_add ((integrableOn_norm_rpow hg hgc hp).const_mul _)
      ((integrableOn_norm_rpow hh hhc hp).const_mul _), integral_const_mul, integral_const_mul])
  refine setIntegral_mono_on (integrableOn_norm_rpow hf hfc hp)
    ((((integrableOn_norm_rpow hg hgc hp).const_mul _).add
      ((integrableOn_norm_rpow hh hhc hp).const_mul _)).const_mul _)
    (measurableSet_Icc.prod .univ) fun x hx => ?_
  refine (Real.rpow_le_rpow (norm_nonneg _) (hle x hx) hp.le).trans
    ((add_rpow_le_two_rpow (by positivity) (by positivity) hp.le).trans_eq ?_)
  rw [Real.mul_rpow ha (norm_nonneg _), Real.mul_rpow hb (norm_nonneg _)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  {ω : E →L[ℝ] E →L[ℝ] ℝ} {F₀ F₁ : Submodule ℝ E} {J : ℝ × ℝ → E →L[ℝ] E} {M a m c : ℝ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] E} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

omit [FiniteDimensional ℝ E] in
/-- Frames injective on the unit interval are bounded below uniformly. -/
theorem exists_norm_le_frames {G : ℝ → (Fin d → ℂ) →L[ℝ] E} (hG : Continuous G)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (G s)) :
    ∃ m ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ m * ‖G s v‖ := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Fin d → ℂ) 1) :=
    isCompact_Icc.prod (isCompact_sphere _ _)
  have hcont : Continuous fun a : ℝ × (Fin d → ℂ) => ‖G a.1 a.2‖ :=
    ((hG.comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨μ, hμ, hle⟩ : ∃ μ > 0, ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Fin d → ℂ) 1,
      μ ≤ ‖G a.1 a.2‖ := by
    rcases (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Fin d → ℂ) 1).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, fun a ha => by simp [he] at ha⟩
    obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hn hcont.continuousOn
    refine ⟨_, norm_pos_iff.2 fun h => ?_, fun b hb => hmin hb⟩
    have : a.2 = 0 := hinj a.1 ha.1 (h.trans (map_zero (G a.1)).symm)
    simp [this] at ha
  refine ⟨μ⁻¹, by positivity, fun s hs v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h := hle (s, ‖v‖⁻¹ • v) ⟨hs, by simp [norm_smul, hv'.ne']⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hv'] at h
  rwa [← div_eq_inv_mul, le_div_iff₀ hμ, mul_comm]

/-- **The bound in frames.**  For `G S = G_s + J G_t` and frames, bounded with their derivatives and
their inverses, that carry `i` to tamed structures and the real vectors into two transverse isotropic
subspaces at the two edges, the integral of the power of the norm of `u` is at most a small multiple
of those of `u` and of its differential plus a multiple of that of `u_s + i u_t + S u`. -/
theorem exists_integral_rpow_le_frames (hω : ∀ v w, ω v w = -ω w v)
    (h₀ : ∀ v ∈ F₀, ∀ w ∈ F₀, ω v w = 0) (h₁ : ∀ v ∈ F₁, ∀ w ∈ F₁, ω v w = 0) (hF : F₀ ⊓ F₁ = ⊥)
    (hJ : Continuous J) (hM : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J x‖ ≤ M) (hc : 0 < c)
    (htame : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v))
    (hG : ContDiff ℝ 1 G)
    (hGb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖G x‖ ≤ a ∧ ‖fderiv ℝ G x‖ ≤ a)
    (hm : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, ‖v‖ ≤ m * ‖G x v‖) (hm0 : 0 ≤ m)
    (hJG : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, J x (G x v) = G x (Complex.I • v))
    (hG₀ : ∀ t, ∀ v : Fin d → ℂ, (∀ k, (v k).im = 0) → G (0, t) v ∈ F₀)
    (hG₁ : ∀ t, ∀ v : Fin d → ℂ, (∀ k, (v k).im = 0) → G (1, t) v ∈ F₁) (hS : Continuous S)
    (hGS : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v,
      G x (S x v) = fderiv ℝ G x (1, 0) v + J x (fderiv ℝ G x (0, 1) v))
    {p : ℝ} (hp : 2 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ u : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∀ t k, (u (0, t) k).im = 0 ∧ (u (1, t) k).im = 0) →
      ∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖u x‖ ^ p ≤
        ε * ((∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖u x‖ ^ p) +
          ∫ x in Icc (0 : ℝ) 1 ×ˢ univ, ‖fderiv ℝ u x‖ ^ p) +
        C * ∫ x in Icc (0 : ℝ) 1 ×ˢ univ,
          ‖fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) + S x (u x)‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hGb 0 ⟨by simp, trivial⟩).1
  set N : ℝ := m ^ p * (2 ^ p * (a ^ p + a ^ p)) + 1
  have hN : 0 < N := by positivity
  obtain ⟨C, hC, hmain⟩ := exists_integral_rpow_le_tamed hω h₀ h₁ hF hJ hM hc htame hp
    (show 0 < ε / N by positivity)
  set C' : ℝ := m ^ p * (C * (2 ^ p * a ^ p))
  refine ⟨C', by positivity, fun u hu huc hb => ?_⟩
  set Du : ℝ × ℝ → Fin d → ℂ := fun x =>
    fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) + S x (u x) with hDu
  set g : ℝ × ℝ → Fin d → ℂ := fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1)
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fderiv ℝ u) := huc.fderiv ℝ
  have hgc : Continuous g := by fun_prop
  have hgs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hdc.isCompact
    fun x hx => subset_tsupport _ fun h => hx (by simp [g, h])
  have hDc : Continuous Du := hgc.add (hS.clm_apply hu.continuous)
  have hDs : HasCompactSupport Du := hgs.add
    (HasCompactSupport.of_support_subset_isCompact huc.isCompact fun x hx =>
      subset_tsupport _ fun h => hx (by simp [h]))
  set Ω : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  set U := ∫ x in Ω, ‖u x‖ ^ p
  set U' := ∫ x in Ω, ‖fderiv ℝ u x‖ ^ p
  set D := ∫ x in Ω, ‖Du x‖ ^ p
  have hU : 0 ≤ U := integral_nonneg fun x => by positivity
  have hU' : 0 ≤ U' := integral_nonneg fun x => by positivity
  have hD : 0 ≤ D := integral_nonneg fun x => by positivity
  -- the section in the original coordinates
  set ξ : ℝ × ℝ → E := fun x => G x (u x) with hξdef
  have hξ : ContDiff ℝ 1 ξ := hG.clm_apply hu
  have hξc : HasCompactSupport ξ := HasCompactSupport.of_support_subset_isCompact huc.isCompact
    fun x hx => subset_tsupport _ fun h => hx (by simp [ξ, h])
  have hξd : ∀ x v, fderiv ℝ ξ x v = fderiv ℝ G x v (u x) + G x (fderiv ℝ u x v) := by
    intro x v
    rw [hξdef, ((hG.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp [add_comm]
  set Dξ : ℝ × ℝ → E := fun x => fderiv ℝ ξ x (1, 0) + J x (fderiv ℝ ξ x (0, 1))
  obtain ⟨hDξc, hDξs⟩ : Continuous Dξ ∧ HasCompactSupport Dξ :=
    continuous_hasCompactSupport_op hJ hξ hξc
  have hDξ : ∀ x ∈ Ω, Dξ x = G x (Du x) := by
    intro x hx
    simp only [Dξ, hξd, hDu, map_add, hJG x hx, hGS x hx]
    abel
  have h := hmain ξ hξ hξc (fun t => hG₀ t _ fun k => (hb t k).1)
    (fun t => hG₁ t _ fun k => (hb t k).2)
  have h1 : U ≤ m ^ p * ∫ x in Ω, ‖ξ x‖ ^ p := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_norm_rpow hu.continuous huc hp0)
      ((integrableOn_norm_rpow hξ.continuous hξc hp0).const_mul _)
      (measurableSet_Icc.prod .univ) fun x hx => ?_
    rw [← Real.mul_rpow hm0 (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hm x hx (u x)) hp0.le
  have h2 := integral_rpow_le_of_norm_le (hξ.continuous_fderiv one_ne_zero) (hξc.fderiv ℝ) hd hdc
    hu.continuous huc ha0 ha0 hp0 fun x hx => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [hξd, add_mul, add_comm (a * _ * _)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [mul_right_comm]
        exact ((fderiv ℝ G x v).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((fderiv ℝ G x).le_of_opNorm_le (hGb x hx).2 v) (norm_nonneg _))
      · rw [mul_assoc]
        exact ((G x).le_of_opNorm_le (hGb x hx).1 _).trans
          (mul_le_mul_of_nonneg_left ((fderiv ℝ u x).le_opNorm v) ha0)
  have h3 := integral_rpow_le_of_norm_le hDξc hDξs hDc hDs hu.continuous huc ha0
    (le_refl (0 : ℝ)) hp0 fun x hx => by
      rw [zero_mul, add_zero, hDξ x hx]
      exact (G x).le_of_opNorm_le (hGb x hx).1 _
  rw [Real.zero_rpow hp0.ne', zero_mul, add_zero] at h3
  have hap : 0 ≤ a ^ p := by positivity
  have hmp : 0 ≤ m ^ p := by positivity
  have h4 : m ^ p * (2 ^ p * (a ^ p * U' + a ^ p * U)) ≤ N * (U + U') := by
    calc m ^ p * (2 ^ p * (a ^ p * U' + a ^ p * U))
        ≤ m ^ p * (2 ^ p * (a ^ p * (U + U') + a ^ p * (U + U'))) := by
          gcongr <;> linarith
      _ = (N - 1) * (U + U') := by simp only [N]; ring
      _ ≤ N * (U + U') := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  calc U ≤ m ^ p * (ε / N * (∫ x in Ω, ‖fderiv ℝ ξ x‖ ^ p) +
        C * ∫ x in Ω, ‖Dξ x‖ ^ p) := h1.trans (mul_le_mul_of_nonneg_left h hmp)
    _ ≤ m ^ p * (ε / N * (2 ^ p * (a ^ p * U' + a ^ p * U)) +
        C * (2 ^ p * (a ^ p * D))) := by gcongr
    _ = ε / N * (m ^ p * (2 ^ p * (a ^ p * U' + a ^ p * U))) + C' * D := by
        simp only [C']; ring
    _ ≤ ε / N * (N * (U + U')) + C' * D :=
        add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity)) le_rfl
    _ = _ := by field_simp

end FloerAnalysis
