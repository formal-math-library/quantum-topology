/-
A turn of the disc by a third, corrected in the three caps over an inscribed triangle.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation.Lower

/-!
# Turning a disc with prescribed values on three arcs

The disc of radius `2` is turned by a third of a full turn.  Before the turn, each of the three
caps cut off by the inscribed equilateral triangle with lowest vertex `-2i` is deformed, fixing
its chord, so that two given points of its arc reach two other given points.

## Main results

* `BordismPresentation.GenusZero.exists_capTwist`: the deformation of one cap.
* `BordismPresentation.GenusZero.exists_discTurn`: the corrected turn.
-/

open Set Metric

noncomputable section

namespace BordismPresentation.GenusZero

/-- The point of the upper half of the circle of radius `2` with real part `u`. -/
def arcPoint (u : ℝ) : ℂ :=
  ⟨u, outerArc u⟩

/-- The point of the cap above height `1` at relative height `t` over `u`. -/
def capPoint (p : ℝ × ℝ) : ℂ :=
  ⟨p.1, 1 + p.2 * (outerArc p.1 - 1)⟩

/-- A primitive third root of unity. -/
def omega : ℂ :=
  ⟨-1 / 2, √3 / 2⟩

/-- The square of the primitive third root of unity. -/
def omegaSq : ℂ :=
  ⟨-1 / 2, -(√3 / 2)⟩

theorem omega_mul_omegaSq : omega * omegaSq = 1 ∧ omegaSq * omega = 1 := by
  have h := sqrt_three_bounds.2.2
  constructor <;> apply Complex.ext <;> simp [omega, omegaSq] <;> nlinarith

theorem norm_omega : ‖omega‖ = 1 ∧ ‖omegaSq‖ = 1 := by
  have h := sqrt_three_bounds.2.2
  constructor <;> rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] <;>
    simp [omega, omegaSq] <;> nlinarith

theorem omega_sq : omega * omega = omegaSq ∧ omegaSq * omegaSq = omega := by
  have h := sqrt_three_bounds.2.2
  constructor <;> apply Complex.ext <;> simp [omega, omegaSq] <;> nlinarith

theorem one_le_outerArc {u : ℝ} (hu : u ∈ Icc (-√3) √3) : 1 ≤ outerArc u := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  rw [le_outerArc_iff zero_le_one (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
  nlinarith [hu.1, hu.2]

theorem norm_arcPoint {u : ℝ} (hu : |u| ≤ 2) : ‖arcPoint u‖ = 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  rw [show (arcPoint u).re * (arcPoint u).re + (arcPoint u).im * (arcPoint u).im = 2 ^ 2 by
    have := outerArc_sq hu
    simp only [arcPoint]
    nlinarith, Real.sqrt_sq (by norm_num)]

theorem capPoint_one (u : ℝ) : capPoint (u, 1) = arcPoint u := by
  simp [capPoint, arcPoint]

theorem capPoint_image :
    capPoint '' (Icc (-√3) √3 ×ˢ Icc (0 : ℝ) 1) = {z | z ∈ closedBall (0 : ℂ) 2 ∧ 1 ≤ z.im} := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  ext z
  constructor
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have hf := one_le_outerArc hu
    have hu2 : |u| ≤ 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have him : 1 ≤ 1 + t * (outerArc u - 1) := by nlinarith [ht.1]
    refine ⟨?_, him⟩
    rw [mem_closedBall, dist_zero_right, Complex.norm_def, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [Complex.normSq_apply]
    have hle : 1 + t * (outerArc u - 1) ≤ outerArc u := by nlinarith [ht.2]
    have := (le_outerArc_iff (by linarith) hu2).1 hle
    simp only [capPoint]
    nlinarith
  · rintro ⟨hz, him⟩
    rw [mem_closedBall, dist_zero_right] at hz
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    have hr : z.re ∈ Icc (-√3) √3 := abs_le.1 (abs_le_of_sq_le_sq
      (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; nlinarith [norm_nonneg z]) (by linarith))
    have hf := one_le_outerArc hr
    have hle : z.im ≤ outerArc z.re :=
      (le_outerArc_iff (by linarith) ((Complex.abs_re_le_norm z).trans hz)).2
        (by nlinarith [norm_nonneg z])
    refine ⟨(z.re, (z.im - 1) / (outerArc z.re - 1)), ⟨hr, ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_le_one_of_le₀ (by linarith) (by linarith)
    · apply Complex.ext
      · rfl
      · simp only [capPoint]
        rcases eq_or_lt_of_le hf with he | he
        · rw [← he]; linarith
        · rw [div_mul_cancel₀ _ (by linarith)]; ring

theorem capPoint_eq_iff {p q : ℝ × ℝ} (hp : p.1 ∈ Icc (-√3) √3) :
    capPoint p = capPoint q ↔ p.1 = q.1 ∧ (p.1 = -√3 ∨ p.1 = √3 ∨ p.2 = q.2) := by
  have h3 := sqrt_three_bounds
  constructor
  · intro h
    obtain ⟨e, he⟩ := Complex.ext_iff.1 h
    simp only [capPoint] at e he
    refine ⟨e, ?_⟩
    rw [← e] at he
    have : p.2 * (outerArc p.1 - 1) = q.2 * (outerArc p.1 - 1) := by linarith
    rcases mul_eq_mul_right_iff.1 this with h' | h'
    · exact Or.inr (Or.inr h')
    · have hu : p.1 ^ 2 = 3 := by
        have hu2 : |p.1| ≤ 2 :=
          abs_le.2 ⟨by linarith [hp.1, h3.2.1], by linarith [hp.2, h3.2.1]⟩
        have := outerArc_sq hu2
        rw [sub_eq_zero.1 h'] at this
        linarith
      rcases eq_or_eq_neg_of_sq_eq_sq p.1 √3 (by rw [hu, Real.sq_sqrt (by norm_num)]) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  · rintro ⟨e, h⟩
    apply Complex.ext
    · exact e
    · simp only [capPoint, ← e]
      rcases h with h | h | h
      · have : outerArc p.1 = 1 := by
          rw [h, outerArc, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
        rw [this]; ring
      · have : outerArc p.1 = 1 := by
          rw [h, outerArc, Real.sq_sqrt (by norm_num)]; norm_num
        rw [this]; ring
      · rw [h]

/-- A homeomorphism of the disc of radius `2` onto itself which carries its circle onto itself. -/
def IsDiscMap (B : ℂ → ℂ) : Prop :=
  ContinuousOn B (closedBall 0 2) ∧ BijOn B (closedBall 0 2) (closedBall 0 2) ∧
    BijOn B (sphere 0 2) (sphere 0 2)

theorem IsDiscMap.comp {B C : ℂ → ℂ} (hB : IsDiscMap B) (hC : IsDiscMap C) :
    IsDiscMap (B ∘ C) :=
  ⟨hB.1.comp hC.1 hC.2.1.mapsTo, hB.2.1.comp hC.2.1, hB.2.2.comp hC.2.2⟩

theorem isDiscMap_mul {w : ℂ} (hw : ‖w‖ = 1) : IsDiscMap (w * ·) := by
  have h0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; norm_num)
  refine ⟨by fun_prop, ⟨fun z hz => ?_, (mul_right_injective₀ h0).injOn, fun z hz => ?_⟩,
    ⟨fun z hz => ?_, (mul_right_injective₀ h0).injOn, fun z hz => ?_⟩⟩
  · simpa [hw] using hz
  · exact ⟨z / w, by simpa [hw] using hz, mul_div_cancel₀ z h0⟩
  · simpa [hw] using hz
  · exact ⟨z / w, by simpa [hw] using hz, mul_div_cancel₀ z h0⟩

/-- **The deformation of one cap.**  For an increasing map `τ` of the interval of the real parts
of the cap onto itself there is a homeomorphism of the disc which fixes the points below height
`1` and, on the arc of the cap, is `τ` in real parts. -/
theorem exists_capTwist {τ : ℝ → ℝ} (hτ : Continuous τ)
    (hmono : StrictMonoOn τ (Icc (-√3) √3)) (hl : τ (-√3) = -√3) (hr : τ √3 = √3) :
    ∃ B : ℂ → ℂ, IsDiscMap B ∧ (∀ z ∈ closedBall (0 : ℂ) 2, z.im ≤ 1 → B z = z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 2, 1 ≤ z.im → 1 ≤ (B z).im) ∧
      ∀ u ∈ Icc (-√3) √3, B (arcPoint u) = arcPoint (τ u) := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  have hneg : (-√3) ≤ √3 := by linarith
  set K : Set (ℝ × ℝ) := Icc (-√3) √3 ×ˢ Icc (0 : ℝ) 1 with hK
  set D : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 2 ∧ 1 ≤ z.im} with hD
  set v : ℝ × ℝ → ℝ × ℝ := fun p => ((1 - p.2) * p.1 + p.2 * τ p.1, p.2) with hv
  have hτI : ∀ u ∈ Icc (-√3) √3, τ u ∈ Icc (-√3) √3 := fun u hu =>
    ⟨hl.symm.le.trans (hmono.monotoneOn ⟨le_rfl, hneg⟩ hu hu.1),
      (hmono.monotoneOn hu ⟨hneg, le_rfl⟩ hu.2).trans hr.le⟩
  have hvm : ∀ {u u' t : ℝ}, u ∈ Icc (-√3) √3 → u' ∈ Icc (-√3) √3 → t ∈ Icc (0 : ℝ) 1 →
      u < u' → (1 - t) * u + t * τ u < (1 - t) * u' + t * τ u' := by
    intro u u' t hu hu' ht h
    have := hmono hu hu' h
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; linarith
    · nlinarith [ht.2]
  have hvi : ∀ {u u' t : ℝ}, u ∈ Icc (-√3) √3 → u' ∈ Icc (-√3) √3 → t ∈ Icc (0 : ℝ) 1 →
      ((1 - t) * u + t * τ u = (1 - t) * u' + t * τ u' ↔ u = u') := by
    intro u u' t hu hu' ht
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (hvm hu hu' ht h').ne h
    · exact (hvm hu' hu ht h').ne' h
  have hvK : v '' K = K := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have := hτI u hu
      refine ⟨⟨?_, ?_⟩, ht⟩ <;> simp only [hv] <;>
        nlinarith [hu.1, hu.2, ht.1, ht.2, this.1, this.2]
    · rintro ⟨w, t⟩ ⟨hw, ht⟩
      have hc : Continuous fun u => (1 - t) * u + t * τ u := by fun_prop
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc hneg hc.continuousOn
        (show w ∈ Icc ((1 - t) * -√3 + t * τ (-√3)) ((1 - t) * √3 + t * τ √3) by
          rw [hl, hr]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      exact ⟨(u, t), ⟨hu, ht⟩, by simp only [hv]; exact Prod.ext he rfl⟩
  have hcP : Continuous capPoint := by
    have := continuous_outerArc
    have hc : Continuous fun p : ℝ × ℝ =>
        (p.1 : ℂ) + ((1 + p.2 * (outerArc p.1 - 1) : ℝ) : ℂ) * Complex.I := by fun_prop
    refine hc.congr fun p => ?_
    apply Complex.ext <;> simp [capPoint]
  have hvc : Continuous v := by simp only [hv]; fun_prop
  have hiff : ∀ p ∈ K, ∀ q ∈ K, capPoint p = capPoint q ↔ capPoint (v p) = capPoint (v q) := by
    rintro ⟨u, t⟩ hp ⟨u', t'⟩ hq
    rw [capPoint_eq_iff hp.1, capPoint_eq_iff (hvK.subset (mem_image_of_mem v hp)).1]
    simp only [hv]
    constructor
    · rintro ⟨rfl, h | h | h⟩
      · subst h; rw [hl]; exact ⟨by ring, Or.inl (by ring)⟩
      · subst h; rw [hr]; exact ⟨by ring, Or.inr (Or.inl (by ring))⟩
      · subst h; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · rintro ⟨e, h | h | h⟩
      · have a : u = -√3 := (hvi hp.1 ⟨le_rfl, hneg⟩ hp.2).1 (by rw [h, hl]; ring)
        have b : u' = -√3 := (hvi hq.1 ⟨le_rfl, hneg⟩ hq.2).1 (by rw [← e, h, hl]; ring)
        exact ⟨a.trans b.symm, Or.inl a⟩
      · have a : u = √3 := (hvi hp.1 ⟨hneg, le_rfl⟩ hp.2).1 (by rw [h, hr]; ring)
        have b : u' = √3 := (hvi hq.1 ⟨hneg, le_rfl⟩ hq.2).1 (by rw [← e, h, hr]; ring)
        exact ⟨a.trans b.symm, Or.inr (Or.inl a)⟩
      · subst h; exact ⟨(hvi hp.1 hq.1 hp.2).1 e, Or.inr (Or.inr rfl)⟩
  obtain ⟨F, hFc, hFi, hFim, hF⟩ := exists_map_of_fibres (isCompact_Icc.prod isCompact_Icc)
    hcP.continuousOn (hcP.comp hvc).continuousOn hiff
  simp only [Function.comp_apply] at hF
  have himK : capPoint '' K = D := capPoint_image
  rw [himK] at hFc hFi hFim
  rw [image_comp, hvK, himK] at hFim
  classical
  set B : ℂ → ℂ := fun z => if 1 ≤ z.im then F z else z with hB
  have hfix : ∀ z ∈ closedBall (0 : ℂ) 2, z.im ≤ 1 → B z = z := by
    intro z hz hle
    simp only [hB]
    split_ifs with h
    · have hi := le_antisymm hle h
      have hzD : z ∈ D := ⟨hz, h⟩
      rw [← himK] at hzD
      obtain ⟨⟨u, t⟩, hp, rfl⟩ := hzD
      have ht : capPoint (u, t) = capPoint (u, 0) := by
        apply Complex.ext
        · rfl
        · exact hi.trans (by simp [capPoint])
      rw [ht, hF (u, 0) ⟨hp.1, le_rfl, zero_le_one⟩]
      simp [hv]
    · rfl
  have hup : ∀ z, 1 ≤ z.im → B z = F z := fun z h => if_pos h
  have hmem : ∀ z ∈ D, F z ∈ D := fun z hz => hFim.subset (mem_image_of_mem F hz)
  have himB : ∀ z ∈ closedBall (0 : ℂ) 2, 1 ≤ z.im → 1 ≤ (B z).im := fun z hz h => by
    rw [hup z h]; exact (hmem z ⟨hz, h⟩).2
  have hcont : ContinuousOn B (closedBall 0 2) := by
    have hcov : closedBall (0 : ℂ) 2 = D ∪ {z | z ∈ closedBall (0 : ℂ) 2 ∧ z.im ≤ 1} := by
      ext z
      simp only [hD, mem_union, mem_ofPred_eq]
      constructor
      · exact fun h => (le_total 1 z.im).imp (⟨h, ·⟩) (⟨h, ·⟩)
      · rintro (h | h) <;> exact h.1
    rw [hcov]
    refine (hFc.congr fun z hz => hup z hz.2).union_of_isClosed
      (continuousOn_id.congr fun z hz => hfix z hz.1 hz.2)
      (isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im))
      (isClosed_closedBall.inter (isClosed_le Complex.continuous_im continuous_const))
  have hbij : BijOn B (closedBall 0 2) (closedBall 0 2) := by
    refine ⟨fun z hz => ?_, fun z hz w hw he => ?_, fun z hz => ?_⟩
    · rcases le_total 1 z.im with h | h
      · rw [hup z h]; exact (hmem z ⟨hz, h⟩).1
      · rw [hfix z hz h]; exact hz
    · rcases le_total 1 z.im with h | h <;> rcases le_total 1 w.im with h' | h'
      · rw [hup z h, hup w h'] at he; exact hFi ⟨hz, h⟩ ⟨hw, h'⟩ he
      · rw [hfix w hw h'] at he
        have hw1 : w.im = 1 := le_antisymm h' (he ▸ himB z hz h)
        rw [hup z h] at he
        have : F w = w := by rw [← hup w hw1.ge]; exact hfix w hw h'
        exact hFi ⟨hz, h⟩ ⟨hw, hw1.ge⟩ (he.trans this.symm)
      · rw [hfix z hz h] at he
        have hz1 : z.im = 1 := le_antisymm h (he.symm ▸ himB w hw h')
        rw [hup w h'] at he
        have : F z = z := by rw [← hup z hz1.ge]; exact hfix z hz h
        exact hFi ⟨hz, hz1.ge⟩ ⟨hw, h'⟩ (this.trans he)
      · rwa [hfix z hz h, hfix w hw h'] at he
    · rcases le_total 1 z.im with h | h
      · obtain ⟨w, hw, he⟩ := hFim.symm.subset ⟨hz, h⟩
        exact ⟨w, hw.1, (hup w hw.2).trans he⟩
      · exact ⟨z, hz, hfix z hz h⟩
  have harc : ∀ u ∈ Icc (-√3) √3, B (arcPoint u) = arcPoint (τ u) := by
    intro u hu
    rw [hup _ (one_le_outerArc hu), ← capPoint_one, hF (u, 1) ⟨hu, zero_le_one, le_rfl⟩,
      ← capPoint_one]
    simp [hv]
  have hsph : ∀ z ∈ sphere (0 : ℂ) 2, 1 ≤ z.im → ∃ u ∈ Icc (-√3) √3, z = arcPoint u := by
    intro z hz h
    have hzD : z ∈ D := ⟨sphere_subset_closedBall hz, h⟩
    rw [← himK] at hzD
    obtain ⟨⟨u, t⟩, hp, rfl⟩ := hzD
    refine ⟨u, hp.1, Complex.ext rfl ?_⟩
    have hn := mem_sphere_zero_iff_norm.1 hz
    have hsq := Complex.sq_norm (capPoint (u, t))
    rw [hn, Complex.normSq_apply] at hsq
    have hos := outerArc_sq (u := u) (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    simp only [capPoint, arcPoint] at hsq h ⊢
    nlinarith [outerArc_nonneg u]
  refine ⟨B, ⟨hcont, hbij, ⟨fun z hz => ?_, hbij.injOn.mono sphere_subset_closedBall,
    fun z hz => ?_⟩⟩, hfix, himB, harc⟩
  · rcases le_total 1 z.im with h | h
    · obtain ⟨u, hu, rfl⟩ := hsph z hz h
      rw [harc u hu, mem_sphere_zero_iff_norm]
      have := hτI u hu
      exact norm_arcPoint (abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩)
    · rwa [hfix z (sphere_subset_closedBall hz) h]
  · rcases le_total 1 z.im with h | h
    · obtain ⟨u, hu, rfl⟩ := hsph z hz h
      obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc hneg hτ.continuousOn
        (show u ∈ Icc (τ (-√3)) (τ √3) by rwa [hl, hr])
      exact ⟨arcPoint w, mem_sphere_zero_iff_norm.2
        (norm_arcPoint (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)), harc w hw⟩
    · exact ⟨z, hz, hfix z (sphere_subset_closedBall hz) h⟩

theorem im_omega_mul_le {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2) (h : 1 ≤ z.im) :
    (omega * z).im ≤ 1 ∧ (omegaSq * z).im ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := sqrt_three_bounds
  have hn : ‖z‖ ≤ 2 := by simpa using hz
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  have hr : |z.re| ≤ √3 := abs_le_of_sq_le_sq
    (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; nlinarith [norm_nonneg z]) (by linarith)
  obtain ⟨a, b⟩ := abs_le.1 hr
  constructor <;> simp [omega, omegaSq] <;> nlinarith

/-- **The corrected turn of the disc.** -/
theorem exists_discTurn {τ₀ τ₁ τ₂ : ℝ → ℝ}
    (h₀ : Continuous τ₀ ∧ StrictMonoOn τ₀ (Icc (-√3) √3) ∧ τ₀ (-√3) = -√3 ∧ τ₀ √3 = √3)
    (h₁ : Continuous τ₁ ∧ StrictMonoOn τ₁ (Icc (-√3) √3) ∧ τ₁ (-√3) = -√3 ∧ τ₁ √3 = √3)
    (h₂ : Continuous τ₂ ∧ StrictMonoOn τ₂ (Icc (-√3) √3) ∧ τ₂ (-√3) = -√3 ∧ τ₂ √3 = √3) :
    ∃ R : ℂ → ℂ, IsDiscMap R ∧
      (∀ z ∈ closedBall (0 : ℂ) 2, z.im ≤ 1 → (omega * z).im ≤ 1 → (omegaSq * z).im ≤ 1 →
        R z = omega * z) ∧
      ∀ u ∈ Icc (-√3) √3, R (arcPoint u) = omega * arcPoint (τ₀ u) ∧
        R (omega * arcPoint u) = omegaSq * arcPoint (τ₁ u) ∧
        R (omegaSq * arcPoint u) = arcPoint (τ₂ u) := by
  obtain ⟨B₀, d₀, f₀, -, a₀⟩ := exists_capTwist h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2
  obtain ⟨B₁, d₁, f₁, -, a₁⟩ := exists_capTwist h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
  obtain ⟨B₂, d₂, f₂, -, a₂⟩ := exists_capTwist h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
  obtain ⟨ho, ho'⟩ := omega_mul_omegaSq
  obtain ⟨hn, hn'⟩ := norm_omega
  obtain ⟨hs, hs'⟩ := omega_sq
  set R : ℂ → ℂ := (omega * ·) ∘ ((omegaSq * ·) ∘ B₂ ∘ (omega * ·)) ∘
    ((omega * ·) ∘ B₁ ∘ (omegaSq * ·)) ∘ B₀ with hR
  refine ⟨R, ?_, ?_, ?_⟩
  · exact (isDiscMap_mul hn).comp (((isDiscMap_mul hn').comp (d₂.comp (isDiscMap_mul hn))).comp
      (((isDiscMap_mul hn).comp (d₁.comp (isDiscMap_mul hn'))).comp d₀))
  · intro z hz a b c
    have hm : omega * z ∈ closedBall (0 : ℂ) 2 := (isDiscMap_mul hn).2.1.mapsTo hz
    have hm' : omegaSq * z ∈ closedBall (0 : ℂ) 2 := (isDiscMap_mul hn').2.1.mapsTo hz
    simp [hR, f₀ z hz a, f₁ _ hm' c, ← mul_assoc, ho, ho', f₂ _ hm b]
  · intro u hu
    have hmem : ∀ {τ : ℝ → ℝ}, StrictMonoOn τ (Icc (-√3) √3) → τ (-√3) = -√3 → τ √3 = √3 →
        τ u ∈ Icc (-√3) √3 := fun hm hl hr =>
      ⟨hl.symm.le.trans (hm.monotoneOn ⟨le_rfl, hu.1.trans hu.2⟩ hu hu.1),
        (hm.monotoneOn hu ⟨hu.1.trans hu.2, le_rfl⟩ hu.2).trans hr.le⟩
    have hball : ∀ v ∈ Icc (-√3) √3, arcPoint v ∈ closedBall (0 : ℂ) 2 := fun v hv => by
      obtain ⟨_, h2, _⟩ := sqrt_three_bounds
      rw [mem_closedBall, dist_zero_right, norm_arcPoint
        (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
    have rot : ∀ v ∈ Icc (-√3) √3, omega * arcPoint v ∈ closedBall (0 : ℂ) 2 ∧
        omegaSq * arcPoint v ∈ closedBall (0 : ℂ) 2 ∧ (omega * arcPoint v).im ≤ 1 ∧
        (omegaSq * arcPoint v).im ≤ 1 := fun v hv =>
      ⟨(isDiscMap_mul hn).2.1.mapsTo (hball v hv), (isDiscMap_mul hn').2.1.mapsTo (hball v hv),
        im_omega_mul_le (hball v hv) (one_le_outerArc hv)⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨p, p', q, q'⟩ := rot _ (hmem h₀.2.1 h₀.2.2.1 h₀.2.2.2)
      simp [hR, a₀ u hu, f₁ _ p' q', ← mul_assoc, ho, ho', f₂ _ p q]
    · obtain ⟨p, -, q, -⟩ := rot u hu
      obtain ⟨-, p', -, q'⟩ := rot _ (hmem h₁.2.1 h₁.2.2.1 h₁.2.2.2)
      simp [hR, f₀ _ p q, ← mul_assoc, ho', a₁ u hu, hs, f₂ _ p' q', ho]
    · obtain ⟨-, p', -, q'⟩ := rot u hu
      obtain ⟨p, -, q, -⟩ := rot u hu
      simp [hR, f₀ _ p' q', ← mul_assoc, hs', f₁ _ p q, hs, ho, a₂ u hu]

end BordismPresentation.GenusZero
