/-
Levels along a band with the parameter of the collar at the end rescaled.
-/
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.BandLevel

/-!
# Rescaled levels

The slope of a level along a band at the end is changed by a rescaling of the parameter of the
outgoing collar of the cylinder that is linear at the end and rests from a small parameter on.
Levels of one slope agree near the end.

## Main results

* `FieldTheoryResults.Orbifold.exists_rescale`: the rescaling and its inverse.
* `FieldTheoryResults.Orbifold.IsBandLevel.exists_rescaled`: the rescaled level.
* `FieldTheoryResults.Orbifold.IsBandLevel.eventually_eq`: levels of one slope agree near the end.
-/

open Set Filter Function
open scoped ContDiff Topology
open BordismB (collarProfile collarProfileInv)
open Canon.HandlebodyProfile (edge edge_pos)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **A rescaling** of the line: of factor `k` near zero, the identity from `ε` on, and the inverse
of it. -/
theorem exists_rescale {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    ∃ r f : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, 0 < deriv r t) ∧ (∀ᶠ t in 𝓝 0, r t = k * t) ∧
      (∀ t, ε ≤ t → r t = t) ∧ (∀ t, r (f t) = t) ∧ StrictMono f ∧
      ∀ t, ∃ d > (0 : ℝ), HasDerivAt f d t := by
  set K := max k 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  set a := ε / (8 * K) with ha
  have ha0 : 0 < a := by positivity
  have hKa : K * a = ε / 8 := by
    rw [ha]
    field_simp
  have hka : k * a ≤ ε / 8 := hKa ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le
  have h1a : a ≤ ε / 8 := hKa ▸ le_mul_of_one_le_left ha0.le (le_max_right _ _)
  let L : ℝ → ℝ := fun t => ε / 4 + t / 4
  have hL : ContDiff ℝ ∞ L := by fun_prop
  have hLd : ∀ t, 0 < deriv L t := fun t => by
    rw [show deriv L t = 1 / 4 from (((hasDerivAt_id t).div_const 4).const_add (ε / 4)).deriv]
    norm_num
  obtain ⟨p, hp, hpd, hpl, hpr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show a < 2 * a by linarith) (f₀ := fun t => k * t) (f₁ := L) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) (contDiff_const.mul contDiff_id).contDiffOn hL.contDiffOn
    (fun t _ => by
      rw [show deriv (fun t => k * t) t = k * 1 from ((hasDerivAt_id t).const_mul k).deriv]
      linarith)
    (fun t _ => hLd t) fun t ht => by
      simp only [L]
      nlinarith [ht.1, ht.2]
  obtain ⟨r, hr, hrd, hrl, hrr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show 3 * ε / 4 < ε by linarith) (f₀ := p) (f₁ := fun t => t) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) hp.contDiffOn contDiff_id.contDiffOn (fun t _ => hpd t)
    (fun t _ => by simp) fun t ht => by
      rw [hpr t (by linarith [ht.1])]
      simp only [L]
      linarith [ht.1]
  have hleft : ∀ t ≤ a, r t = k * t := fun t ht => (hrl t (by linarith)).trans (hpl t ht)
  have hsurj : Surjective r := hr.continuous.surjective
    (tendsto_id.congr' (eventually_atTop.2 ⟨ε, fun t ht => (hrr t ht).symm⟩))
    ((tendsto_id.const_mul_atBot hk).congr'
      (eventually_atBot.2 ⟨a, fun t ht => (hleft t ht).symm⟩))
  have hri : ∀ t, r (invFun r t) = t := fun t => MonotoneInterpolation.apply_invFun (hsurj t)
  refine ⟨r, invFun r, hr, hrd, (eventually_le_nhds ha0).mono hleft, hrr, hri,
    fun s t hst => ?_, fun t => ⟨(deriv r (invFun r t))⁻¹, inv_pos.2 (hrd _), ?_⟩⟩
  · exact (strictMono_of_deriv_pos hrd).lt_iff_lt.1 (by rwa [hri, hri])
  · have h := MonotoneInterpolation.hasDerivAt_invFun hr hrd (invFun r t)
    rwa [hri] at h

namespace IsBandLevel

variable {g : ℕ} {m : ℝ} {c : ℝ → ℝ}

/-- **The rescaled level**: of slope `m * k`, the given one up to the middle, and at the parameters
of the collar at the end the given one after a rescaling. -/
theorem exists_rescaled (hc : IsBandLevel g m c) {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    ∃ c' f : ℝ → ℝ, IsBandLevel g (m * k) c' ∧ StrictMono f ∧
      (∀ t, ∃ d > (0 : ℝ), HasDerivAt f d t) ∧ f 0 = 0 ∧ (∀ t, ε ≤ t → f t = t) ∧
      (∀ u, 0 ≤ u → c' (1 - collarProfile (f u)) = c (1 - collarProfile u)) ∧
      ∀ h ≤ 1 / 2, c' h = c h := by
  obtain ⟨r, f, hr, hrd, hr₀, hrε, hrf, hf, hfd⟩ := exists_rescale hk hε
  have hmono := strictMono_of_deriv_pos hrd
  have hr0 : r 0 = 0 := by simpa using hr₀.self_of_nhds
  have hnn : ∀ u, 0 ≤ u → 0 ≤ r u := fun u hu => hr0 ▸ hmono.monotone hu
  let q : ℝ → ℝ := fun h => 1 - collarProfile (r (collarProfileInv (1 - h)))
  let φ : ℝ → ℝ := fun h => if h ≤ 3 / 4 then h else q h
  have hq : ∀ h ∈ Ioc (1 / 2 : ℝ) (4 / 5), φ h = h := fun h hh => by
    simp only [φ]
    split_ifs with h34
    · rfl
    · have hU : ε ≤ collarProfileInv (1 - h) := by
        rw [collarProfileInv, le_div_iff₀ (by linarith [hh.1])]
        nlinarith [hh.1, hh.2]
      simp only [q]
      rw [hrε _ hU, BordismB.collarProfile_collarProfileInv (by linarith [hh.1])]
      ring
  have hid : ∀ h ≤ 4 / 5, φ h = h := fun h hh => by
    rcases le_or_gt h (1 / 2) with h2 | h2
    · simp only [φ, if_pos (show h ≤ 3 / 4 by linarith)]
    · exact hq h ⟨h2, hh⟩
  have hright : ∀ h, 3 / 4 < h → φ h = q h := fun h hh => if_neg (not_le.2 hh)
  have hφ : ∀ h ∈ Icc (0 : ℝ) 1,
      φ h ∈ Icc (0 : ℝ) 1 ∧ ContDiffAt ℝ ∞ φ h ∧ 0 < deriv φ h := fun h hh => by
    rcases lt_or_ge h (4 / 5) with h4 | h4
    · have e : φ =ᶠ[𝓝 h] id := by
        filter_upwards [Iio_mem_nhds h4] with s hs using hid s hs.le
      refine ⟨by rwa [e.self_of_nhds], contDiffAt_id.congr_of_eventuallyEq e, ?_⟩
      rw [e.deriv_eq]
      simp
    · have e : φ =ᶠ[𝓝 h] q := by
        filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < h by linarith)] with s hs using hright s hs
      set v := collarProfileInv (1 - h) with hv
      have h2 : 1 - 2 * (1 - h) ≠ 0 := by linarith
      have hv0 : 0 ≤ v := BordismB.collarProfileInv_nonneg (by linarith [hh.2]) (by linarith)
      have hden : 1 + 2 * r v ≠ 0 := by linarith [hnn v hv0]
      refine ⟨?_, ContDiffAt.congr_of_eventuallyEq ?_ e, ?_⟩
      · rw [e.self_of_nhds]
        exact ⟨by linarith [BordismB.collarProfile_lt_half (hnn v hv0)],
          by linarith [BordismB.collarProfile_nonneg (hnn v hv0)]⟩
      · refine contDiffAt_const.sub (ContDiffAt.comp (g := collarProfile) h ?_
          (hr.contDiffAt.comp h ?_))
        · show ContDiffAt ℝ ∞ (fun t : ℝ => t / (1 + 2 * t)) _
          fun_prop (disch := exact hden)
        · show ContDiffAt ℝ ∞ (fun t : ℝ => (1 - t) / (1 - 2 * (1 - t))) h
          fun_prop (disch := exact h2)
      · have d₁ : HasDerivAt (fun t : ℝ => collarProfileInv (1 - t))
            (-(1 / (1 - 2 * (1 - h)) ^ 2)) h := by
          refine (((hasDerivAt_id h).const_sub 1).div
            ((((hasDerivAt_id h).const_sub 1).const_mul 2).const_sub 1) h2).congr_deriv ?_
          simp only [id_eq]
          field_simp
          ring
        have d₂ : HasDerivAt collarProfile (1 / (1 + 2 * r v) ^ 2) (r v) := by
          refine ((hasDerivAt_id (r v)).div
            (((hasDerivAt_id (r v)).const_mul 2).const_add 1) hden).congr_deriv ?_
          simp only [id_eq]
          field_simp
          ring
        have d : HasDerivAt q (-(1 / (1 + 2 * r v) ^ 2 *
            (deriv r v * -(1 / (1 - 2 * (1 - h)) ^ 2)))) h :=
          (HasDerivAt.comp (h₂ := collarProfile) h d₂
            (show HasDerivAt (fun t => r (collarProfileInv (1 - t)))
              (deriv r v * -(1 / (1 - 2 * (1 - h)) ^ 2)) h from
              HasDerivAt.comp (h₂ := r) h (hr.differentiable (by simp) v).hasDerivAt
                d₁)).const_sub 1
        rw [e.deriv_eq, d.deriv]
        have h3 : 0 < 1 / (1 - 2 * (1 - h)) ^ 2 := by positivity
        have h4 : 0 < 1 / (1 + 2 * r v) ^ 2 := by positivity
        nlinarith [mul_pos h4 (mul_pos (hrd v) h3)]
  have hone : φ 1 = 1 := by
    rw [hright 1 (by norm_num)]
    simp [q, collarProfileInv, hr0, collarProfile]
  refine ⟨c ∘ φ, f, ⟨fun h hh => (hc.contDiffAt _ (hφ h hh).1).comp h (hφ h hh).2.1,
    fun h hh => ?_, ?_, ?_, ?_, ?_⟩, hf, hfd, hmono.injective (by rw [hrf, hr0]),
    fun t ht => hmono.injective (by rw [hrf, hrε t ht]), fun u hu => ?_,
    fun h hh => congrArg c (hid h (hh.trans (by norm_num)))⟩
  · rw [deriv_comp h ((hc.contDiffAt _ (hφ h hh).1).differentiableAt (by simp))
      ((hφ h hh).2.1.differentiableAt (by simp))]
    exact mul_neg_of_neg_of_pos (hc.deriv_neg _ (hφ h hh).1) (hφ h hh).2.2
  · simp [hid 0 (by norm_num), hc.zero]
  · simp [hone, hc.one]
  · filter_upwards [hc.bottom,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 4 / 5 by norm_num))] with h hh h4
    rw [comp_apply, hid h (le_of_lt h4), hh]
  · have hU : Tendsto (fun h : ℝ => collarProfileInv (1 - h)) (𝓝[≤] (1 : ℝ)) (𝓝 0) := by
      have h : ContinuousAt (fun h : ℝ => (1 - h) / (1 - 2 * (1 - h))) 1 := by
        fun_prop (disch := norm_num)
      simpa [collarProfileInv] using h.tendsto.mono_left nhdsWithin_le_nhds
    have hφ₁ : Tendsto φ (𝓝[≤] (1 : ℝ)) (𝓝[≤] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (hφ 1 (right_mem_Icc.2 zero_le_one)).2.1.continuousAt.tendsto
        rw [hone] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
          self_mem_nhdsWithin] with h h0 h1
        exact (hφ h ⟨le_of_lt h0, h1⟩).1.2
    filter_upwards [hφ₁.eventually hc.top, hU.eventually hr₀,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)),
      self_mem_nhdsWithin] with h hh hlin h34 h1
    rw [comp_apply, hh, hright h h34]
    have hv : 0 ≤ collarProfileInv (1 - h) :=
      BordismB.collarProfileInv_nonneg (by linarith [mem_Iic.1 h1]) (by linarith [mem_Ioi.1 h34])
    have hP := BordismB.collarProfileInv_collarProfile
      (show -(1 / 2) < r (collarProfileInv (1 - h)) by linarith [hnn _ hv])
    simp only [q] at hP ⊢
    rw [show (1 - (1 - collarProfile (r (collarProfileInv (1 - h))))) /
      (2 * (1 - collarProfile (r (collarProfileInv (1 - h)))) - 1) =
        collarProfileInv (collarProfile (r (collarProfileInv (1 - h)))) by
      simp only [collarProfileInv]; ring_nf, hP, hlin, collarProfileInv]
    ring_nf
  · rw [comp_apply]
    have hfu : 0 ≤ f u := by
      rw [← hmono.le_iff_le, hr0, hrf]
      exact hu
    rcases le_or_gt (1 - collarProfile (f u)) (3 / 4) with h | h
    · have hge : ε ≤ f u := by
        have : 1 / 4 ≤ collarProfile (f u) := by linarith
        rw [collarProfile, le_div_iff₀ (by linarith)] at this
        linarith
      have hu' : u = f u := (hrf u).symm.trans (hrε _ hge)
      rw [hid _ (h.trans (by norm_num)), ← hu']
    · rw [hright _ h]
      simp only [q]
      rw [sub_sub_cancel, BordismB.collarProfileInv_collarProfile (by linarith), hrf]

/-- **Levels of one slope agree near the end.** -/
theorem eventually_eq (hc : IsBandLevel g m c) {c' : ℝ → ℝ} (hc' : IsBandLevel g m c') :
    ∀ᶠ h in 𝓝[≤] (1 : ℝ), c h = c' h := by
  have hlt : ∀ {d : ℝ → ℝ}, IsBandLevel g m d → ∀ᶠ h in 𝓝[≤] (1 : ℝ), d h < edge := fun hd =>
    nhdsWithin_le_nhds (((hd.contDiffAt 1 (right_mem_Icc.2 zero_le_one)).continuousAt).eventually
      (Iio_mem_nhds (by rw [hd.one]; exact edge_pos)))
  filter_upwards [hc.top, hc'.top, hlt hc, hlt hc'] with h e e' hh hh'
  have := (Real.sqrt_inj (by linarith) (by linarith)).1 (e.trans e'.symm)
  linarith

end IsBandLevel

end FieldTheoryResults.Orbifold

end
