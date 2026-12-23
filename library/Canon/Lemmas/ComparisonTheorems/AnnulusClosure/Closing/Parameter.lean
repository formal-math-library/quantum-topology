/-
Parameters of arcs of a box that are proportional to the height near both ends.
-/
import Canon.Lemmas.Knot.TangleClosure.Interval
import Canon.Tangle.Framed

/-!
# Arcs with a uniform speed near their ends

## Main results

* `ComparisonTheorems.AnnulusClosure.exists_parameter`: an arc that is vertical near its ends runs there
  with any prescribed large speed, after a change of parameter.
* `ComparisonTheorems.AnnulusClosure.exists_extension`: a family of arcs with lines attached to both ends.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Filter Topology
open scoped ContDiff

/-- A change of parameter of the unit interval, smooth up to the ends. -/
structure IsParameter (φ : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ φ (Icc 0 1)
  mapsTo : MapsTo φ (Icc 0 1) (Icc 0 1)
  zero : φ 0 = 0
  one : φ 1 = 1
  deriv_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin φ (Icc 0 1) t
  surjOn : SurjOn φ (Icc 0 1) (Icc 0 1)

/-- A change of parameter of the unit interval is strictly increasing there. -/
theorem IsParameter.strictMonoOn {φ : ℝ → ℝ} (h : IsParameter φ) : StrictMonoOn φ (Icc 0 1) :=
  Knot.strictMonoOn_of_derivWithin_pos_Icc (h.contDiffOn.differentiableOn (by simp)) h.deriv_pos

/-- A change of parameter of the unit interval keeps the open interval. -/
theorem IsParameter.mem_Ioo {φ : ℝ → ℝ} (h : IsParameter φ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    φ t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := h.strictMonoOn ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht) ht.1
  have h1 := h.strictMonoOn (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ ht.2
  rw [h.zero] at h0
  rw [h.one] at h1
  exact ⟨h0, h1⟩

/-- **A parameter proportional to the height near both ends** of an arc that runs down from the top
of the unit box to its bottom and is vertical near both ends. -/
theorem exists_parameter {α : ℝ → ℝ × ℝ × ℝ} (hα : ContDiff ℝ ∞ α) {ε : ℝ} (hε : 0 < ε)
    (h0 : (α 0).2.2 = 1) (h1 : (α 1).2.2 = 0) (hI : ∀ t ∈ Icc (0 : ℝ) 1, (α t).2.2 ∈ Icc (0 : ℝ) 1)
    (hd0 : (deriv α 0).2.2 ≠ 0) (hd1 : (deriv α 1).2.2 ≠ 0) :
    ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → ∃ φ : ℝ → ℝ, IsParameter φ ∧ ∃ η > 0, η ≤ 1 / 4 ∧
      (∀ t ∈ Icc (0 : ℝ) η, φ t ∈ Icc 0 ε ∧ (α (φ t)).2.2 = 1 - K * t) ∧
      ∀ t ∈ Icc (1 - η) 1, φ t ∈ Icc (1 - ε) 1 ∧ (α (φ t)).2.2 = K * (1 - t) := by
  set h : ℝ → ℝ := fun t => 1 - (α t).2.2 with hh
  have hs : ContDiff ℝ ∞ h :=
    contDiff_const.sub (contDiff_snd.comp (contDiff_snd.comp hα))
  have hder : ∀ t, HasDerivAt h (-(deriv α t).2.2) t := fun t => by
    have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
        (hα.differentiable (by simp) t).hasDerivAt).const_sub 1
    exact h2
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin h (Icc 0 1) t = -(deriv α t).2.2 := fun t ht =>
    (hder t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have p0 : 0 < derivWithin h (Icc 0 1) 0 := by
    refine lt_of_le_of_ne ?_ (by rw [hw 0 m0]; exact (neg_ne_zero.2 hd0).symm)
    have hmin : IsMinOn h (Icc 0 1) 0 := fun t ht => by
      show h 0 ≤ h t
      simp only [hh, h0]
      linarith [(hI t ht).2]
    have h2 := hmin.localize.hasFDerivWithinAt_nonneg (hder 0).hasDerivWithinAt.hasFDerivWithinAt
      (y := 1) (mem_posTangentConeAt_of_segment_subset (by simp [segment_eq_Icc]))
    rw [hw 0 m0]
    simpa using h2
  have p1 : 0 < derivWithin h (Icc 0 1) 1 := by
    refine lt_of_le_of_ne ?_ (by rw [hw 1 m1]; exact (neg_ne_zero.2 hd1).symm)
    have hmax : IsMaxOn h (Icc 0 1) 1 := fun t ht => by
      show h t ≤ h 1
      simp only [hh, h1]
      linarith [(hI t ht).1]
    have h2 := hmax.localize.hasFDerivWithinAt_nonpos (hder 1).hasDerivWithinAt.hasFDerivWithinAt
      (y := -1) (mem_posTangentConeAt_of_segment_subset (by
        rw [segment_symm, segment_eq_Icc (by norm_num)]
        norm_num))
    rw [hw 1 m1]
    simpa using h2
  obtain ⟨K₀, -, hK⟩ := Knot.exists_height_reparam hs.contDiffOn (by simp [hh, h0])
    (by simp [hh, h1]) p0 p1
  refine ⟨K₀, fun K hK' => ?_⟩
  obtain ⟨φ, hφ, hm, hφ0, hφ1, hpos, hsurj, η, hη, hη4, hlo, hhi⟩ := hK K hK'
  obtain ⟨δ₀, hδ₀, hc₀⟩ := Metric.continuousWithinAt_iff.1 (hφ.continuousOn 0 m0) ε hε
  obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousWithinAt_iff.1 (hφ.continuousOn 1 m1) ε hε
  obtain ⟨η', hη', h2⟩ : ∃ η' > 0, η' ≤ η ∧ η' < δ₀ ∧ η' < δ₁ :=
    ⟨min η (min δ₀ δ₁ / 2), by positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith [min_le_left δ₀ δ₁, lt_min hδ₀ hδ₁]),
      (min_le_right _ _).trans_lt (by linarith [min_le_right δ₀ δ₁, lt_min hδ₀ hδ₁])⟩
  obtain ⟨h2, h3, h4⟩ := h2
  refine ⟨φ, ⟨hφ, hm, hφ0, hφ1, hpos, hsurj⟩, η', hη', h2.trans hη4, fun t ht => ?_, fun t ht => ?_⟩
  · have hI' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have h5 := hc₀ hI' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    rw [hφ0, Real.dist_eq, sub_zero, abs_of_nonneg (hm hI').1] at h5
    have h6 := hlo t ⟨ht.1, ht.2.trans h2⟩
    exact ⟨⟨(hm hI').1, h5.le⟩, by simp only [hh] at h6; linarith⟩
  · have hI' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h5 := hc₁ hI' (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
                           linarith [ht.1])
    rw [hφ1, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [(hm hI').2])] at h5
    have h6 := hhi t ⟨by linarith [ht.1], ht.2⟩
    exact ⟨⟨by linarith, (hm hI').2⟩, by simp only [hh] at h6; linarith⟩

/-- **A family of arcs with curves attached to both ends.** Near its ends the family agrees with two
curves, which carry it on. -/
theorem exists_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℝ → ℝ → E}
    (hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2) {φ : ℝ → ℝ} (hφ : IsParameter φ) {η : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) {a b : ℝ → E} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h0 : ∀ u, ∀ t ∈ Icc (0 : ℝ) η, A u (φ t) = a t)
    (h1 : ∀ u, ∀ t ∈ Icc (1 - η) 1, A u (φ t) = b t) :
    ∃ g : ℝ → ℝ → E, ContDiff ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2) ∧ (∀ u t, t < η → g u t = a t) ∧
      (∀ u t, 1 - η < t → g u t = b t) ∧ ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, g u t = A u (φ t) := by
  set g : ℝ → ℝ → E := fun u t => if t ≤ 0 then a t else if t < 1 then A u (φ t) else b t with hg
  have ga : ∀ u t, t < η → g u t = a t := fun u t ht => by
    rcases le_or_gt t 0 with h | h
    · simp only [hg, if_pos h]
    · simp only [hg, if_neg h.not_ge, if_pos (show t < 1 by linarith)]
      exact h0 u t ⟨h.le, ht.le⟩
  have gb : ∀ u t, 1 - η < t → g u t = b t := fun u t ht => by
    have h : ¬t ≤ 0 := by linarith
    rcases lt_or_ge t 1 with h' | h'
    · simp only [hg, if_neg h, if_pos h']
      exact h1 u t ⟨ht.le, h'.le⟩
    · simp only [hg, if_neg h, if_neg h'.not_gt]
  have gA : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, g u t = A u (φ t) := fun u t ht => by
    rcases lt_or_ge t η with h | h
    · rw [ga u t h, h0 u t ⟨ht.1, h.le⟩]
    · rcases lt_or_ge t 1 with h' | h'
      · simp only [hg, if_neg (show ¬t ≤ 0 by linarith), if_pos h']
      · rw [gb u t (by linarith), h1 u t ⟨by linarith, ht.2⟩]
  refine ⟨g, ?_, ga, gb, gA⟩
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u, t⟩
  have hsnd : ∀ {S : Set ℝ}, IsOpen S → t ∈ S → ∀ᶠ q : ℝ × ℝ in 𝓝 (u, t), q.2 ∈ S := fun hS ht =>
    continuousAt_snd.preimage_mem_nhds (hS.mem_nhds ht)
  rcases lt_or_ge t η with h | h
  · refine (ha.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hsnd isOpen_Iio h] with q hq using ga _ _ hq
  rcases lt_or_ge (1 - η) t with h' | h'
  · refine (hb.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hsnd isOpen_Ioi h'] with q hq using gb _ _ hq
  have hI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hφt : ContDiffAt ℝ ∞ φ t := hφ.contDiffOn.contDiffAt (Icc_mem_nhds hI.1 hI.2)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => A q.1 (φ q.2)) (u, t) :=
    hA.contDiffAt.comp (u, t) (contDiffAt_fst.prodMk (hφt.comp (u, t) contDiffAt_snd))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hsnd isOpen_Ioo hI] with q hq using gA _ _ (Ioo_subset_Icc_self hq)

end ComparisonTheorems.AnnulusClosure
