/-
A complex linear field on the strip with given edges and rotations at the ends.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeLinear

/-!
# Filling the strip

Two paths of invertible complex linear maps whose limits at each end differ by a rotation of
given speeds bound a field on the strip that tends to those rotations, the right one turned a
whole number of times.

## Main results

* `FloerAnalysis.Orientation.exists_fill`: the field.
-/

open Set HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The rotations with given speeds, as functions of `s`, are smooth. -/
theorem contDiffOn_rotation (θ : Fin d → ℝ) :
    ContDiffOn ℝ ∞ (fun s => TR.endRotation θ s) (Icc 0 1) :=
  (TR.contDiff_endRotation θ).contDiffOn

/-- Inverses of smooth fields of invertible maps are smooth. -/
theorem contDiffOn_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {A : E → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContDiffOn ℝ ∞ A S)
    (hu : ∀ x ∈ S, IsUnit (A x)) : ContDiffOn ℝ ∞ (fun x => Ring.inverse (A x)) S := fun x hx => by
  obtain ⟨u, hu⟩ := hu x hx
  have hd := u.contDiffAt_ringInverse (n := ∞)
  rw [hu] at hd
  exact hd.comp_contDiffWithinAt x (hA x hx)

/-- A function with a limit at an end is eventually near it. -/
theorem EndLimit.exists_norm_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : EndLimit f l σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ p ∈ HeegaardFloer.strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p - l p.1‖ ≤ ε := by
  obtain ⟨T, δ, C, -, -, -, hδ, -, hd⟩ := h.exists_bounds_ge 0
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Filter.Tendsto.eventually
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop hδ)).const_mul C)
    (gt_mem_nhds (show C * 0 < ε by simpa using hε)))
  refine ⟨max T M, fun p hp hpT => ?_⟩
  have h1 := hd (Transverse.endMap σ p) ⟨(Transverse.endMap_mem_strip σ hp).1,
    by rw [Transverse.endMap_apply]; exact (le_max_left _ _).trans hpT⟩
  rw [Transverse.endMap_endMap, endMap_fst] at h1
  refine h1.trans ?_
  simpa [neg_mul, Transverse.endMap_apply] using (hM _ ((le_max_right _ _).trans hpT)).le

/-- **Filling.** Paths `a`, `b` of invertible complex linear maps with limits `am`, `bm` and `ap`,
`bp` that differ by rotations of speeds `θm`, `θp` are the edges of such a field with the limits
`am` and `ap` rotated, the second speed shifted; it is constant in time near the ends if the
paths are. -/
theorem exists_fill {a b : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {am bm ap bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hat : ∀ p, a p = a (0, p.2))
    (hbt : ∀ p, b p = b (0, p.2))
    (hau : ∀ p, IsUnit (a p) ∧ Commute (a p) (Gauge.mulI d))
    (hbu : ∀ p, IsUnit (b p) ∧ Commute (b p) (Gauge.mulI d))
    (ham : EndLimit a (fun _ => am) (-1)) (hbm : EndLimit b (fun _ => bm) (-1))
    (hap : EndLimit a (fun _ => ap) 1) (hbp : EndLimit b (fun _ => bp) 1)
    (hamu : IsUnit am) (hapu : IsUnit ap)
    (hm : bm = am * TR.endRotation θm 1) (hp : bp = ap * TR.endRotation θp 1) :
    ∃ (k : ℤ) (W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContDiffOn ℝ ∞ W HeegaardFloer.strip ∧
      (∀ p ∈ HeegaardFloer.strip, IsUnit (W p) ∧ Commute (W p) (Gauge.mulI d)) ∧
      (∀ t, W (0, t) = a (0, t) ∧ W (1, t) = b (0, t)) ∧
      EndLimit W (fun s => am * TR.endRotation θm s) (-1) ∧
      EndLimit W (fun s => ap * TR.endRotation (shiftEnd k θp) s) 1 ∧
      ∀ R, (∀ t, (t ≤ -R → a (0, t) = am ∧ b (0, t) = bm) ∧
          (R ≤ t → a (0, t) = ap ∧ b (0, t) = bp)) →
        ∃ R', ∀ s t, (t ≤ -R' → W (s, t) = am * TR.endRotation θm s) ∧
          (R' ≤ t → W (s, t) = ap * TR.endRotation (shiftEnd k θp) s) := by
  -- the loop before turning
  set χ₁ : ℝ → ℝ := fun t => Real.smoothTransition ((t + 1) / 2) with hχ₁
  have hχ₁s : ContDiff ℝ ∞ χ₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hχ₁m : ∀ t, t ≤ -1 → χ₁ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ₁p : ∀ t, 1 ≤ t → χ₁ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set φ : ℝ → Fin d → ℝ := fun t => θm + χ₁ t • (θp - θm) with hφ
  have hφs : ContDiff ℝ ∞ φ := contDiff_const.add (hχ₁s.smul contDiff_const)
  set L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    Ring.inverse (a p) * b p * TR.endRotation (-φ p.2) 1 with hL
  have hLs : ContDiff ℝ ∞ L := by
    rw [← contDiffOn_univ] at ha hb ⊢
    exact ((contDiffOn_inverse ha fun p _ => (hau p).1).clm_comp hb).clm_comp
      (contDiff_endRotation' ((hφs.comp contDiff_snd).neg) contDiff_const).contDiffOn
  have hLu : ∀ p, IsUnit (L p) ∧ Commute (L p) (Gauge.mulI d) := fun p =>
    ⟨((hau p).1.ringInverse.mul (hbu p).1).mul (isUnit_endRotation _ _),
      ((commute_inverse (hau p).2 (hau p).1).mul_left (hbu p).2).mul_left
        (commute_endRotation _ _)⟩
  have hLt : ∀ p, L p = L (0, p.2) := fun p => by simp only [hL]; rw [hat p, hbt p]
  have hrot : ∀ θ : Fin d → ℝ, TR.endRotation θ 1 * TR.endRotation (-θ) 1 = 1 := fun θ => by
    rw [← endRotation_add, add_neg_cancel]
    ext v k
    simp
  have hLlim : ∀ (σ : ℤˣ) (α β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ), IsUnit α →
      β = α * TR.endRotation θ 1 → EndLimit a (fun _ => α) σ → EndLimit b (fun _ => β) σ →
      (∀ t, 1 ≤ ((σ : ℤ) : ℝ) * t → φ t = θ) → EndLimit L (fun _ => 1) σ := by
    intro σ α β θ hα hαβ h1 h2 hθ
    have h3 : EndLimit (fun p => TR.endRotation (-φ p.2) 1) (fun _ => TR.endRotation (-θ) 1) σ :=
      (EndLimit.const _ σ).congr (T₀ := 1) fun p _ hpT => by rw [hθ p.2 hpT]
    refine (((h1.inverse fun _ _ => hα).mul h2).mul h3).congr_limit fun s _ => ?_
    rw [hαβ, ← mul_assoc (Ring.inverse α), Ring.inverse_mul_cancel _ hα, one_mul, hrot]
  have hLm : EndLimit L (fun _ => 1) (-1) := hLlim (-1) am bm θm hamu hm ham hbm fun t ht => by
    simp [hφ, hχ₁m t (by simpa using (le_neg.1 (by simpa using ht)))]
  have hLp : EndLimit L (fun _ => 1) 1 := hLlim 1 ap bp θp hapu hp hap hbp fun t ht => by
    simp [hφ, hχ₁p t (by simpa using ht)]
  -- split off the part near one
  obtain ⟨T₁, hT₁⟩ := hLm.exists_norm_sub_le one_half_pos
  obtain ⟨T₂, hT₂⟩ := hLp.exists_norm_sub_le one_half_pos
  set T := max (max T₁ T₂) 1 with hTdef
  have hT0 : 0 ≤ T := zero_le_one.trans (le_max_right _ _)
  have hsmall : ∀ t, T ≤ |t| → ‖L (0, t) - 1‖ ≤ 1 / 2 := fun t ht => by
    rcases le_abs.1 ht with h | h
    · exact hT₂ (0, t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
        (by simpa using ((le_max_right _ _).trans (le_max_left _ _)).trans h)
    · exact hT₁ (0, t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
        (by simpa using ((le_max_left _ _).trans (le_max_left _ _)).trans h)
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition (t - T) + Real.smoothTransition (-t - T) with hρ
  have hρs : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).add
      (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const))
  have hρ0 : ∀ t, ¬ T ≤ |t| → ρ t = 0 := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 ht)
    simp [hρ, Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t - T ≤ 0 by linarith)]
  have hρ1 : ∀ t, T + 1 ≤ |t| → ρ t = 1 := fun t ht => by
    rcases le_abs.1 ht with h | h
    · simp [hρ, Real.smoothTransition.one_of_one_le (show 1 ≤ t - T by linarith),
        Real.smoothTransition.zero_of_nonpos (show -t - T ≤ 0 by linarith)]
    · simp [hρ, Real.smoothTransition.one_of_one_le (show 1 ≤ -t - T by linarith),
        Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith)]
  have hρ01 : ∀ t, |ρ t| ≤ 1 := fun t => by
    rw [abs_le]
    have a0 := Real.smoothTransition.nonneg (t - T)
    have b0 := Real.smoothTransition.nonneg (-t - T)
    rcases le_total t 0 with h | h
    · simp only [hρ, Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith)]
      exact ⟨by linarith, by linarith [Real.smoothTransition.le_one (-t - T)]⟩
    · simp only [hρ, Real.smoothTransition.zero_of_nonpos (show -t - T ≤ 0 by linarith)]
      exact ⟨by linarith, by linarith [Real.smoothTransition.le_one (t - T)]⟩
  -- `N (s, t)` joins one to `L` where `L` is near one
  set N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    1 + (p.1 * ρ p.2) • (L (0, p.2) - 1) with hN
  have hNs : ContDiff ℝ ∞ N := contDiff_const.add ((contDiff_fst.mul (hρs.comp contDiff_snd)).smul
    ((hLs.comp (contDiff_const.prodMk contDiff_snd)).sub contDiff_const))
  have hNu : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → IsUnit (N p) := fun p hp => by
    have hn : ‖(p.1 * ρ p.2) • (L (0, p.2) - 1)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp.1]
      by_cases ht : T ≤ |p.2|
      · exact (mul_le_mul (mul_le_one₀ hp.2 (abs_nonneg _) (hρ01 _)) (hsmall _ ht) (norm_nonneg _)
          zero_le_one).trans_lt (by norm_num)
      · simp [hρ0 _ ht]
    have := (Units.oneSub (-((p.1 * ρ p.2) • (L (0, p.2) - 1))) (by rwa [norm_neg])).isUnit
    rwa [Units.val_oneSub, sub_neg_eq_add] at this
  have hNI : ∀ p, Commute (N p) (Gauge.mulI d) := fun p =>
    (Commute.one_left _).add_left (commute_smul ((hLu _).2.sub_left (Commute.one_left _)) _)
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set L₀ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun t => Ring.inverse (N (1, t)) * L (0, t)
    with hL₀
  have hL₀s : ContDiff ℝ ∞ L₀ := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_inverse (hNs.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun t _ => hNu (1, t) h1mem).clm_comp
        (hLs.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hL₀1 : ∀ t, T + 1 ≤ |t| → L₀ t = 1 := fun t ht => by
    have hN1 : N (1, t) = L (0, t) := by simp [hN, hρ1 t ht]
    rw [hL₀]
    dsimp only
    rw [hN1, Ring.inverse_mul_cancel _ (hLu _).1]
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t + (T + 1)) / (2 * (T + 1))) with hχdef
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hχm : ∀ t, t ≤ -(T + 1) → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχp : ∀ t, T + 1 ≤ t → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  obtain ⟨m, P, hPs, hP, hP0, hP1, hPo⟩ := exists_loop_homotopy (L := L₀) (T := T + 1) hL₀s
    (fun t => (hNu (1, t) h1mem).ringInverse.mul (hLu _).1)
    (fun t => (commute_inverse (hNI _) (hNu (1, t) h1mem)).mul_left (hLu _).2) hL₀1 hχs hχm hχp
  set W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    a p * N p * P p * TR.endRotation (φ p.2 + χ p.2 • shiftEnd m 0) p.1 with hW
  have hNfar : ∀ (σ : ℤˣ), EndLimit L (fun _ => 1) σ → EndLimit N (fun _ => 1) σ := fun σ hσ => by
    have h1 : EndLimit (fun p : ℝ × ℝ => 1 + p.1 • (L p - 1)) (fun _ => 1) σ :=
      ((((EndLimit.of_fst (l := fun s : ℝ => s) contDiffOn_id σ).prodMk hσ).comp_contDiff
        (Φ := fun q : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => 1 + q.1 • (q.2 - 1))
        (contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))))).congr_limit
          fun s _ => by simp
    refine h1.congr (T₀ := T + 1) fun p _ hpT => ?_
    have habs : T + 1 ≤ |p.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hpT
      · exact hpT.trans (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    simp only [hN, hρ1 _ habs, mul_one, ← hLt p]
  have hend : ∀ (σ : ℤˣ) (α : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      EndLimit a (fun _ => α) σ → EndLimit L (fun _ => 1) σ →
      (∀ t, T + 1 ≤ ((σ : ℤ) : ℝ) * t → φ t + χ t • shiftEnd m 0 = θ) →
      EndLimit W (fun s => α * TR.endRotation θ s) σ := by
    intro σ α θ hα hLσ hθ
    have hP' : EndLimit P (fun _ => 1) σ := (EndLimit.const _ σ).congr (T₀ := T + 1) fun p _ hpT =>
      hPo p.1 p.2 (by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hpT
        · exact hpT.trans (le_abs_self _)
        · exact le_trans (by linarith) (neg_le_abs _))
    have hR : EndLimit (fun p : ℝ × ℝ => TR.endRotation (φ p.2 + χ p.2 • shiftEnd m 0) p.1)
        (fun s => TR.endRotation θ s) σ :=
      (EndLimit.of_fst (contDiffOn_rotation θ) σ).congr (T₀ := T + 1) fun p _ hpT => by
        rw [hθ p.2 hpT]
    exact (((hα.mul (hNfar σ hLσ)).mul hP').mul hR).congr_limit fun s _ => by simp
  have hθm : ∀ t, t ≤ -(T + 1) → φ t + χ t • shiftEnd m 0 = θm := fun t ht => by
    simp [hφ, hχ₁m t (by linarith), hχm t ht]
  have hθp : ∀ t, T + 1 ≤ t → φ t + χ t • shiftEnd m 0 = shiftEnd m θp := fun t ht => by
    rw [shiftEnd_eq_add m θp]
    simp [hφ, hχ₁p t (by linarith), hχp t ht]
  refine ⟨m, W, ((ha.clm_comp hNs).clm_comp hPs).contDiffOn.clm_comp
    (contDiff_endRotation' ((hφs.comp contDiff_snd).add ((hχs.comp contDiff_snd).smul
      contDiff_const)) contDiff_fst).contDiffOn, fun p hp' =>
      ⟨(((hau p).1.mul (hNu p hp'.1)).mul (hP p).1).mul (isUnit_endRotation _ _),
        (((hau p).2.mul_left (hNI p)).mul_left (hP p).2).mul_left (commute_endRotation _ _)⟩,
    fun t => ⟨?_, ?_⟩, hend (-1) am θm ham hLm fun t ht => hθm t (by simp at ht; linarith),
    hend 1 ap _ hap hLp fun t ht => hθp t (by simpa using ht), fun R hR => ⟨max R (T + 1),
      fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩⟩
  · have h0 : (0 : ℝ) • (L (0, t) - 1) = 0 := zero_smul ℝ (L (0, t) - 1)
    simp [hW, hN, hP0, TR.endRotation_zero, h0]
  · simp only [hW, hP1, hL₀]
    rw [hat (1, t), ← mul_assoc, mul_assoc (a (0, t)),
      ← mul_assoc (N (1, t)) (Ring.inverse (N (1, t))),
      Ring.mul_inverse_cancel _ (hNu (1, t) h1mem),
      one_mul]
    simp only [hL, mul_assoc]
    rw [← endRotation_add (χ t • shiftEnd (-m) 0),
      show χ t • shiftEnd (-m) 0 + (φ t + χ t • shiftEnd m 0) = φ t by
        funext i
        simp only [shiftEnd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring]
    have h0 : TR.endRotation (-φ t) 1 * TR.endRotation (φ t) 1 = 1 := by
      have := hrot (-φ t)
      rwa [neg_neg] at this
    rw [h0, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ (hau _).1, one_mul]
  all_goals
    have habs : T + 1 ≤ |t| := by
      first
        | exact (le_max_right R _).trans (ht.trans (le_abs_self t))
        | exact (le_max_right R _).trans (le_trans (by linarith) (neg_le_abs t))
  · have h1 := (hR t).1 (ht.trans (neg_le_neg (le_max_left _ _)))
    have hL1 : L (0, t) = 1 := by
      simp only [hL, h1.1, h1.2, hm]
      rw [← mul_assoc (Ring.inverse am), Ring.inverse_mul_cancel _ hamu, one_mul,
        show φ t = θm by simp [hφ, hχ₁m t (by linarith [le_max_right R (T + 1)])], hrot]
    simp only [hW, hN, hPo s t habs, hL1, hρ1 t habs,
      hθm t (by linarith [le_max_right R (T + 1)])]
    rw [hat (s, t), h1.1]
    simp
  · have h1 := (hR t).2 ((le_max_left _ _).trans ht)
    have hL1 : L (0, t) = 1 := by
      simp only [hL, h1.1, h1.2, hp]
      rw [← mul_assoc (Ring.inverse ap), Ring.inverse_mul_cancel _ hapu, one_mul,
        show φ t = θp by simp [hφ, hχ₁p t (by linarith [le_max_right R (T + 1)])], hrot]
    simp only [hW, hN, hPo s t habs, hL1, hρ1 t habs,
      hθp t (by linarith [le_max_right R (T + 1)])]
    rw [hat (s, t), h1.1]
    simp

end FloerAnalysis.Orientation
