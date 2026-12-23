/-
Maps of a round annulus which fix its circles, and how often they turn it.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Rotation
import Canon.Lemmas.BordismPresentation.Markings.Complete.PantsChart
import Canon.Lemmas.ContinuousLog.Annulus

/-!
# The turns of a map of an annulus

A map of a round annulus of the plane which fixes its circles is `z ↦ z * exp (E z)`.  From the
outer circle to the inner one the exponent `E` changes by a whole number of turns.  Carried to a
space by a chart of the annulus, two such maps with the same number of turns are homotopic.

## Main results

* `AdditionalLemmas.Lego.exists_exponent`: the exponent and the number of turns.
* `AdditionalLemmas.Lego.homotopicRel_of_exponent`: the homotopy.
-/

open Set Metric Function Complex BordismPresentation.Markings
open BordismPresentation.Twist (annulus isCompact_annulus)

noncomputable section

namespace AdditionalLemmas.Lego

variable {a b : ℝ}

/-- **The turns of a map of an annulus** which fixes the circles. -/
theorem exists_exponent (ha : 0 < a) (hab : a < b) {T : ℂ → ℂ}
    (hT : ContinuousOn T (annulus 0 a b)) (h0 : ∀ z ∈ annulus 0 a b, T z ≠ 0)
    (hfix : ∀ z, ‖z‖ = a ∨ ‖z‖ = b → T z = z) :
    ∃ (E : ℂ → ℂ) (n : ℤ), ContinuousOn E (annulus 0 a b) ∧
      (∀ z ∈ annulus 0 a b, T z = z * exp (E z)) ∧
      (∀ z, ‖z‖ = a → E z = (n * (-2 * Real.pi) : ℝ) * I) ∧ ∀ z, ‖z‖ = b → E z = 0 := by
  have hK : closedBall (0 : ℂ) b \ ball 0 a = annulus 0 a b := by
    ext z
    simp [annulus, and_comm]
  have hz : ∀ z ∈ annulus 0 a b, z ≠ 0 := by
    rintro _ hz rfl
    simpa [ha.not_ge] using hz.1
  obtain ⟨d, φ, hφ, he⟩ := ContinuousLog.exists_zpow_hasLogOn_annulus (isCompact_closedBall 0 b)
    (convex_closedBall 0 b) ha (closedBall_subset_closedBall hab.le) (f := fun z => T z / z)
    (hK ▸ hT.div continuousOn_id hz) fun z h => div_ne_zero (h0 z (hK ▸ h)) (hz z (hK ▸ h))
  rw [hK] at hφ he
  beta_reduce at he
  have hsub : ∀ r, r = a ∨ r = b → sphere (0 : ℂ) r ⊆ annulus 0 a b := fun r hr z hz => by
    have h : ‖z - 0‖ = r := by rwa [sub_zero, ← mem_sphere_zero_iff_norm]
    rcases hr with rfl | rfl
    exacts [⟨h.ge, h.trans_le hab.le⟩, ⟨hab.le.trans h.ge, h.le⟩]
  have h1 : ∀ r, r = a ∨ r = b → ∀ z ∈ sphere (0 : ℂ) r, T z / z = 1 := fun r hr z hzr => by
    rw [hfix z (by rwa [← mem_sphere_zero_iff_norm.1 hzr] at hr)]
    exact div_self (hz z (hsub r hr hzr))
  have hd : -d = 0 := ContinuousLog.eq_zero_of_hasLogOn_zpow_sphere (ha.trans hab)
    ⟨φ, hφ.mono (hsub b (Or.inr rfl)), fun z hz => by
      rw [← he z (hsub b (Or.inr rfl) hz), h1 b (Or.inr rfl) z hz, one_mul]⟩
  have he' : ∀ z ∈ annulus 0 a b, T z / z = exp (φ z) := fun z hz => by
    rw [← he z hz, hd, zpow_zero, mul_one]
  have hm : ∀ r, r = a ∨ r = b → ∃ m : ℤ, ∀ z, ‖z‖ = r → φ z = m * (2 * Real.pi * I) := by
    intro r hr
    have hr0 : 0 ≤ r := by rcases hr with rfl | rfl <;> linarith
    obtain ⟨m, hm⟩ := ContinuousLog.exists_int_of_exp_eq
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) r)
      (hφ.mono (hsub r hr)) (continuousOn_const (c := 0)) (fun z hz => by
        rw [← he' z (hsub r hr hz), h1 r hr z hz, exp_zero])
      (x₀ := (r : ℂ)) (by simp [abs_of_nonneg hr0])
    exact ⟨m, fun z hz => by rw [hm z (mem_sphere_zero_iff_norm.2 hz), zero_add]⟩
  obtain ⟨m, hmb⟩ := hm b (Or.inr rfl)
  obtain ⟨m', hma⟩ := hm a (Or.inl rfl)
  refine ⟨fun z => φ z - m * (2 * Real.pi * I), m - m', hφ.sub continuousOn_const, fun z hzK => ?_,
    fun z h => ?_, fun z h => ?_⟩
  · rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one, ← he' z hzK, mul_div_cancel₀ _ (hz z hzK)]
  · beta_reduce
    rw [hma z h]
    push_cast
    ring
  · beta_reduce
    rw [hmb z h, sub_self]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ψ : ℂ → Y}

/-- **Maps with the same turns are homotopic.**  Two maps which move an annulus in a space by
exponents that agree on its circles are homotopic relative to the outside of the annulus. -/
theorem homotopicRel_of_exponent (hψ : ContinuousOn ψ (annulus 0 a b))
    (hi : InjOn ψ (annulus 0 a b)) (hopen : IsOpen (ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b}))
    {E F : ℂ → ℂ} (hE : ContinuousOn E (annulus 0 a b)) (hF : ContinuousOn F (annulus 0 a b))
    (hEF : ∀ z, ‖z‖ = a ∨ ‖z‖ = b → E z = F z)
    (hEK : ∀ z ∈ annulus 0 a b, z * exp (E z) ∈ annulus 0 a b)
    (hFK : ∀ z ∈ annulus 0 a b, z * exp (F z) ∈ annulus 0 a b) {f g : C(Y, Y)}
    (hf : ∀ z ∈ annulus 0 a b, f (ψ z) = ψ (z * exp (E z)))
    (hg : ∀ z ∈ annulus 0 a b, g (ψ z) = ψ (z * exp (F z)))
    (hfo : ∀ x, x ∉ ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} → f x = x)
    (hgo : ∀ x, x ∉ ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} → g x = x) :
    f.HomotopicRel g (ψ '' {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b})ᶜ := by
  classical
  set K := annulus 0 a b with hKdef
  set O : Set ℂ := {z | a < ‖z - 0‖ ∧ ‖z - 0‖ < b} with hO
  have hK : IsCompact K := isCompact_annulus 0 a b
  have hOK : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  let m : unitInterval × ℂ → ℂ := fun p => p.2 * exp ((1 - (p.1 : ℝ)) * E p.2 + (p.1 : ℝ) * F p.2)
  have hm : ContinuousOn m (univ ×ˢ K) := by
    have h1 := hE.comp continuousOn_snd (s := (univ : Set unitInterval) ×ˢ K) fun p hp => hp.2
    have h2 := hF.comp continuousOn_snd (s := (univ : Set unitInterval) ×ˢ K) fun p hp => hp.2
    have h3 : Continuous fun p : unitInterval × ℂ => ((p.1 : ℝ) : ℂ) := by fun_prop
    exact continuousOn_snd.mul (continuous_exp.comp_continuousOn
      (((continuous_const.sub h3).continuousOn.mul h1).add (h3.continuousOn.mul h2)))
  have hmK : ∀ u, ∀ z ∈ K, m (u, z) ∈ K := fun u z hz => by
    have hn : ∀ w : ℂ, ‖z * exp w - 0‖ = ‖z‖ * Real.exp w.re := fun w => by
      rw [sub_zero, norm_mul, norm_exp]
    have h1 := hEK z hz
    have h2 := hFK z hz
    simp only [K, annulus, mem_ofPred_eq, hn] at h1 h2
    have h3 : ((1 - (u : ℝ)) * E z + (u : ℝ) * F z).re =
        (1 - (u : ℝ)) * (E z).re + u * (F z).re := by simp
    have hmono : ∀ {s t : ℝ}, s ≤ t → ‖z‖ * Real.exp s ≤ ‖z‖ * Real.exp t := fun h =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (norm_nonneg z)
    show a ≤ ‖z * exp _ - 0‖ ∧ ‖z * exp _ - 0‖ ≤ b
    rw [hn, h3]
    have hu := u.2.1
    have hu' := u.2.2
    rcases le_total (E z).re (F z).re with h | h
    · exact ⟨h1.1.trans (hmono (by nlinarith)), (hmono (by nlinarith)).trans h2.2⟩
    · exact ⟨h2.1.trans (hmono (by nlinarith)), (hmono (by nlinarith)).trans h1.2⟩
  have hmend : ∀ u, ∀ z ∈ K, z ∉ O → m (u, z) = z * exp (E z) := fun u z hz hzO => by
    have h : ‖z‖ = a ∨ ‖z‖ = b := by
      rw [← sub_zero z]
      by_contra h
      push Not at h
      exact hzO ⟨hz.1.lt_of_ne' h.1, hz.2.lt_of_ne h.2⟩
    simp only [m, ← hEF z h]
    ring_nf
  let H : unitInterval × Y → Y := fun p =>
    if p.2 ∈ ψ '' K then ψ (m (p.1, invFunOn ψ K p.2)) else p.2
  have hH : ∀ u, ∀ z ∈ K, H (u, ψ z) = ψ (m (u, z)) := fun u z hz => by
    simp only [H, if_pos (mem_image_of_mem ψ hz), hi.leftInvOn_invFunOn hz]
  have hHo : ∀ u, ∀ x ∉ ψ '' O, H (u, x) = x := fun u x hx => by
    by_cases h : x ∈ ψ '' K
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hH u z hz, hmend u z hz fun h => hx (mem_image_of_mem ψ h), ← hf z hz, hfo _ hx]
    · exact if_neg h
  have hHc : Continuous H := by
    rw [← continuousOn_univ]
    refine (ContinuousOn.union_of_isClosed (s := univ ×ˢ (ψ '' K)) (t := univ ×ˢ (ψ '' O)ᶜ) ?_ ?_
      (isClosed_univ.prod (hK.image_of_continuousOn hψ).isClosed)
      (isClosed_univ.prod hopen.isClosed_compl)).mono fun p _ => ?_
    · rw [← image_id (univ : Set unitInterval), ← prodMap_image_prod]
      refine continuousOn_image_of_comp (isCompact_univ.prod hK) (continuousOn_id.prodMap hψ)
        ((hψ.comp hm fun p hp => hmK p.1 p.2 hp.2).congr fun p hp => ?_)
      exact hH p.1 p.2 hp.2
    · exact continuousOn_snd.congr fun p hp => hHo p.1 p.2 hp.2
    · by_cases h : p.2 ∈ ψ '' O
      exacts [Or.inl ⟨mem_univ _, image_mono hOK h⟩, Or.inr ⟨mem_univ _, h⟩]
  refine ⟨⟨⟨⟨H, hHc⟩, fun x => ?_, fun x => ?_⟩, fun u x hx => (hHo u x hx).trans (hfo x hx).symm⟩⟩
  · by_cases h : x ∈ ψ '' O
    · obtain ⟨z, hz, rfl⟩ := h
      refine (hH 0 z (hOK hz)).trans ((congrArg ψ ?_).trans (hf z (hOK hz)).symm)
      simp [m]
    · exact (hHo 0 x h).trans (hfo x h).symm
  · by_cases h : x ∈ ψ '' O
    · obtain ⟨z, hz, rfl⟩ := h
      refine (hH 1 z (hOK hz)).trans ((congrArg ψ ?_).trans (hg z (hOK hz)).symm)
      simp [m]
    · exact (hHo 1 x h).trans (hgo x h).symm

end AdditionalLemmas.Lego
