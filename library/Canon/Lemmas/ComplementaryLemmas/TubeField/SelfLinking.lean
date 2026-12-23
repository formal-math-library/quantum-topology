/-
The self-linking number of a framed link whose field is that of a tube.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Knot.FramedComponent
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Knot.SelfLinking

/-!
# Parallels of tubes and push-offs of framed links

A tube around a link in `ℝ³` has a field along each component, the velocity at which the curve
`s ↦ T i (t, s)` leaves the component.  The small push-offs of the component along this field can be
moved to the parallel `t ↦ T i (t, 1)` of the tube without crossing the component.  So the
self-linking number of the component with this field is its linking number with the parallel.

## Main definitions and results

* `ComplementaryLemmas.TubeField.framedLink`: the link with the field of a tube.
* `ComplementaryLemmas.TubeField.exists_pos_forall_linkingIntegral_pushoff`: the Gauss linking integral of
  a component with its small push-offs is that with the parallel.
* `ComplementaryLemmas.TubeField.isSelfLinkingNumber_component_iff`: the self-linking numbers.
-/

noncomputable section

open Knot Set Filter Topology
open scoped Manifold ContDiff

namespace ComplementaryLemmas.TubeField

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L) (i : Fin n)

/-! ### The velocity of the rays of a tube -/

/-- The velocity of the ray `s ↦ T i (t, s)` at the parameter `s`. -/
def velocity (t s : ℝ) : EuclideanSpace ℝ (Fin 3) := fderiv ℝ (T i) (t, (s : ℂ)) (0, 1)

/-- The velocity is jointly smooth. -/
theorem contDiff_velocity : ContDiff ℝ ∞ fun p : ℝ × ℝ => velocity T i p.1 p.2 :=
  (((T.contDiff_apply i).fderiv_right (m := ∞) (by simp)).comp
    (contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd))).clm_apply contDiff_const

/-- The velocity is the derivative of the ray. -/
theorem hasDerivAt_ray (t s : ℝ) :
    HasDerivAt (fun s : ℝ => T i (t, (s : ℂ))) (velocity T i t s) s :=
  ((T.contDiff_apply i).differentiable (by simp) (t, (s : ℂ))).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (Complex.ofRealCLM.hasDerivAt (x := s)))

/-- The velocity has the period of the component. -/
theorem velocity_add_two_pi (t s : ℝ) :
    velocity T i (t + 2 * Real.pi) s = velocity T i t s := by
  have h := hasDerivAt_ray T i (t + 2 * Real.pi) s
  simp only [T.periodic] at h
  exact h.unique (hasDerivAt_ray T i t s)

/-- The velocity of the component is the derivative of the tube in the first direction. -/
theorem deriv_eq_fderiv (t : ℝ) : deriv (L i) t = fderiv ℝ (T i) (t, 0) (1, 0) := by
  have h : HasDerivAt (fun t : ℝ => T i (t, 0)) (fderiv ℝ (T i) (t, 0) (1, 0)) t :=
    ((T.contDiff_apply i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
  simp only [T.core] at h
  exact h.deriv

/-- The rays leave the component in a direction that is not tangent to it. -/
theorem velocity_ne_smul (t c : ℝ) : velocity T i t 0 ≠ c • deriv (L i) t := by
  rw [deriv_eq_fderiv T i t, velocity, ← map_smul]
  intro h
  have hinj := T.mfderiv_injective i (t, 0)
  rw [Tube.mfderiv_eq_fderiv_of_euclidean] at hinj
  rw [Complex.ofReal_zero] at h
  have h1 := hinj h
  exact one_ne_zero (α := ℂ) (by simpa using congrArg Prod.snd h1)

/-- The link with the field of the tube: the field along the component `i` is the velocity at which
the rays `s ↦ T i (t, s)` leave the component. -/
def framedLink : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  .withFraming L (fun i t => velocity T i t 0)
    (fun i => (contDiff_velocity T i).comp (contDiff_id.prodMk contDiff_const))
    (fun i t => velocity_add_two_pi T i t 0) (velocity_ne_smul T)

/-! ### The mean velocity of the rays -/

/-- The mean velocity of the ray over the parameters from `0` to `u`. -/
def meanVelocity (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ s in (0 : ℝ)..1, velocity T i t (s * u)

/-- The mean velocity is jointly smooth. -/
theorem contDiff_meanVelocity : ContDiff ℝ ∞ fun p : ℝ × ℝ => meanVelocity T i p.1 p.2 :=
  contDiff_intervalIntegral_of_contDiff (ψ := fun (p : ℝ × ℝ) s => velocity T i p.2 (s * p.1))
    ((contDiff_velocity T i).comp (contDiff_fst.snd.prodMk (contDiff_snd.mul contDiff_fst.fst)))

/-- The mean velocity has the period of the component. -/
theorem periodic_meanVelocity (u : ℝ) : Function.Periodic (meanVelocity T i u) (2 * Real.pi) :=
  fun t => by simp only [meanVelocity, velocity_add_two_pi]

/-- The mean velocity over the parameter `0` is the field of the tube. -/
theorem meanVelocity_zero (t : ℝ) : meanVelocity T i 0 t = (framedLink T).framing i t := by
  simp only [meanVelocity, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  rfl

/-- The ray reaches the point of parameter `u` with its mean velocity. -/
theorem add_smul_meanVelocity (u t : ℝ) : L i t + u • meanVelocity T i u t = T i (t, (u : ℂ)) := by
  have hc : Continuous fun s : ℝ => velocity T i t (s * u) :=
    (contDiff_velocity T i).continuous.comp (by fun_prop : Continuous fun s : ℝ => (t, s * u))
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => T i (t, ((s * u : ℝ) : ℂ)))
      (u • velocity T i t (s * u)) s := fun s _ =>
    (hasDerivAt_ray T i t (s * u)).scomp (h := fun s : ℝ => s * u) s
      (by simpa using (hasDerivAt_id s).mul_const u)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.const_smul u).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at h
  rw [meanVelocity, h]
  simp [T.core]

/-- For small parameters the mean velocity is not tangent to the component. -/
theorem exists_pos_forall_linearIndependent : ∃ δ : ℝ, 0 < δ ∧ ∀ u t : ℝ, |u| ≤ δ →
    LinearIndependent ℝ ![deriv (L i) t, meanVelocity T i u t] := by
  have hL : Function.Periodic (deriv (L i)) (2 * Real.pi) :=
    NormalBand.periodic_deriv (L.periodic i)
  set G : ℝ × ℝ → (Fin 2 → EuclideanSpace ℝ (Fin 3)) := fun p =>
    ![deriv (L i) p.1, meanVelocity T i p.2 p.1] with hG
  have hGc : Continuous G := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact ((L.contDiff i).continuous_deriv (by simp)).comp continuous_fst
    · exact (contDiff_meanVelocity T i).continuous.comp (continuous_snd.prodMk continuous_fst)
  have hO : IsOpen (G ⁻¹' {f | LinearIndependent ℝ f}) :=
    isOpen_setOfPred_linearIndependent.preimage hGc
  have hsub : Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({0} : Set ℝ) ⊆
      G ⁻¹' {f | LinearIndependent ℝ f} := by
    rintro ⟨t, u⟩ ⟨-, hu⟩
    have hu0 : u = 0 := hu
    simp only [mem_preimage, mem_ofPred_eq, hG, hu0, meanVelocity_zero]
    exact (LinearIndependent.pair_iff' (L.deriv_ne_zero i t)).2
      fun a h => (framedLink T).not_tangent i t a h.symm
  obtain ⟨U, V, -, hVo, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hsub
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hVo 0 (hV rfl)
  refine ⟨δ / 2, by positivity, fun u t hu => ?_⟩
  have hmem : (toIcoMod Real.two_pi_pos 0 t, u) ∈ U ×ˢ V := by
    refine ⟨hU ?_, hδV ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith
  have h := hUV hmem
  simp only [mem_preimage, mem_ofPred_eq, hG] at h
  rwa [NormalBand.periodic_toIcoMod hL, NormalBand.periodic_toIcoMod (periodic_meanVelocity T i u)]
    at h

/-! ### Linking integrals -/

/-- The linking integral of a component with the points of its rays of the parameter `u` is the
same for all `u` between `0` and `1`. -/
theorem linkingIntegral_ray {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    linkingIntegral (L i) (fun t => T i (t, (ε : ℂ))) = linkingIntegral (L i) (T.parallel i 0) := by
  have hσ : ∀ u : ℝ, 0 < ε + Real.smoothTransition u * (1 - ε) := fun u =>
    add_pos_of_pos_of_nonneg h0
      (mul_nonneg (Real.smoothTransition.nonneg u) (sub_nonneg.2 h1))
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => ε + Real.smoothTransition p.1 * (1 - ε) :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => L i s)
    (g₂ := fun u t => T i (t, ((ε + Real.smoothTransition u * (1 - ε) : ℝ) : ℂ)))
    (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
    (((T.contDiff_apply i).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp hs))).of_le
      ENat.LEInfty.out)
    (fun _ => L.periodic i) (fun u t => T.periodic i t _)
    (fun u s t h => Complex.ofReal_ne_zero.2 (hσ u).ne'
      (T.injective ((T.core i s).trans h)).2.1.symm) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel, Complex.ofReal_one] at key
  exact key

/-- **The parallel is a push-off.**  The Gauss linking integral of a component with its small
push-offs along the field of a tube is its linking integral with the parallel of the tube. -/
theorem exists_pos_forall_linkingIntegral_pushoff : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    linkingIntegral (L i) ((framedLink T).pushoff i ε) =
      linkingIntegral (L i) (T.parallel i 0) := by
  obtain ⟨δ, hδ, hind⟩ := exists_pos_forall_linearIndependent T i
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (δ * p.1, p.2) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  obtain ⟨ε₀, hε₀, hband⟩ := NormalBand.exists_pos_band_family (n := 1)
    (c := fun _ _ => L i) (v := fun u _ => meanVelocity T i (δ * u)) Real.two_pi_pos
    (fun _ => ((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
    (fun _ => ((contDiff_meanVelocity T i).comp hs).of_le ENat.LEInfty.out)
    (fun _ _ => L.periodic i) (fun u _ => periodic_meanVelocity T i _)
    (fun _ _ j k s t h => ⟨Subsingleton.elim j k, (L.injective h).2⟩)
    (fun u hu _ t => hind _ t (by
      rw [abs_of_nonneg (mul_nonneg hδ.le hu.1)]
      exact mul_le_of_le_one_right hδ.le hu.2))
  refine ⟨min (min ε₀ δ) 1, by positivity, fun ε h0 hle => ?_⟩
  have hle₀ : ε ≤ ε₀ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hleδ : ε ≤ δ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle₁ : ε ≤ 1 := hle.trans (min_le_right _ _)
  rw [← linkingIntegral_ray T i h0 hle₁]
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (ε * Real.smoothTransition p.1, p.2) :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => L i s)
    (g₂ := fun u t => L i t + ε • meanVelocity T i (ε * Real.smoothTransition u) t)
    (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
    ((((L.contDiff i).comp contDiff_snd).add
      (((contDiff_meanVelocity T i).comp hσ).const_smul ε)).of_le ENat.LEInfty.out)
    (fun _ => L.periodic i)
    (fun u t => by simp only [L.periodic i t, periodic_meanVelocity T i _ t])
    (fun u s t h => by
      have hu : ε * Real.smoothTransition u / δ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (mul_nonneg h0.le (Real.smoothTransition.nonneg u)) hδ.le,
          (div_le_one hδ).2 ((mul_le_of_le_one_right h0.le
            (Real.smoothTransition.le_one u)).trans hleδ)⟩
      have h2 := (hband _ hu).1 0 0 s t 0 ε (by simpa using hε₀.le)
        (by rw [abs_of_pos h0]; exact hle₀)
        (by simpa [mul_div_cancel₀ _ hδ.ne'] using h)
      exact h0.ne h2.2.1) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, mul_zero, mul_one,
    add_smul_meanVelocity, meanVelocity_zero] at key
  exact key

/-- **Self-linking numbers and parallels.**  The self-linking number of a component, framed by the
field of a tube, is its linking number with the parallel of the tube. -/
theorem isSelfLinkingNumber_component_iff (z : ℤ) :
    ((framedLink T).component i).IsSelfLinkingNumber z ↔
      linkingIntegral (L i) (T.parallel i 0) = 4 * Real.pi * z := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_linkingIntegral_pushoff T i
  constructor
  · rintro ⟨ε₁, hε₁, h'⟩
    obtain ⟨P, hP0, hP1, hz⟩ := h' (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_right _ _)
    rw [← h _ (lt_min hε₀ hε₁) (min_le_left _ _), ← hz,
      ← P.linkingIntegral_eq_four_pi_mul_linkingNumber (by decide : (0 : Fin 2) ≠ 1), hP0, hP1]
    rfl
  · intro hz
    exact (framedLink T).exists_pos_forall_link_pushoff i hε₀ fun ε h0 h1 => (h ε h0 h1).trans hz

end ComplementaryLemmas.TubeField
