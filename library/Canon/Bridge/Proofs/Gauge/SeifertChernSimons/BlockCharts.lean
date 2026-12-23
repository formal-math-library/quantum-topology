import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Transition

/-!
# The three kinds of charts of Seifert blocks

The pants without the half tori, the cores and the shells of the three solid tori: open domains,
smoothness, positivity, the equalities of their points, and the covering of the manifold.

## Main results

* `Gauge.pantsDomain`, `Gauge.shellDomain`, `Gauge.coreDomain`, `Gauge.exists_mem_charts`.
* `Gauge.eq_fderiv_of_mfderiv_eq`: vectors with one image correspond by the change of coordinates.
-/

noncomputable section

open Set Filter Function Module Manifold3 Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology

namespace Gauge

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Canon.ManifoldOrientation (𝓡 3) N} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks (Manifold.Orientation.ofOther o) α β a b)

/-- The points of the three closed tori of radius `1/2`. -/
def halfTori : Set N :=
  ⋃ i, coreChart B i '' {t | ‖planeProj t‖ ≤ 1 / 2}

/-- The parameters of the pants off the half tori. -/
def pantsDomain : Set (Fin 3 → ℝ) :=
  {t | (blockChart (3 / 16) (3 / 8) t).2 ∈ domain ∧ pantsChart B t ∉ halfTori B}

/-- The parameters of the shells. -/
def shellDomain : Set (Fin 3 → ℝ) := {p | 0 < p 0 ∧ p 0 < 2}

/-- The parameters of the cores. -/
def coreDomain : Set (Fin 3 → ℝ) := {t | ‖planeProj t‖ < 1 / 4}

theorem isOpen_shellDomain : IsOpen shellDomain :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const)

theorem isOpen_coreDomain : IsOpen coreDomain :=
  isOpen_lt planeProj.continuous.norm continuous_const

theorem contMDiff_coreChart (i : Fin 3) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (coreChart B i) :=
  (B.contMDiff_torus i).comp (contDiff_blockChart _ _).contMDiff

theorem contMDiff_shellChart (i : Fin 3) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (shellChart B i) :=
  (contMDiff_coreChart B i).comp contDiff_polarChart.contMDiff

theorem contMDiffAt_pantsChart {t : Fin 3 → ℝ}
    (ht : (blockChart (3 / 16) (3 / 8) t).2 ∈ domain) :
    ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (pantsChart B) t :=
  (B.contMDiffOn_pants.contMDiffAt
    ((isOpen_univ.prod isOpen_domain).mem_nhds ⟨mem_univ _, ht⟩)).comp t
    (contDiff_blockChart _ _).contMDiff.contMDiffAt

theorem coreChart_add (i : Fin 3) (t : Fin 3 → ℝ) (n : ℤ) :
    coreChart B i (t + Pi.single 2 (n : ℝ)) = coreChart B i t := by
  refine (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, ?_, n, ?_⟩
  · simp [planeProj]
  · simp
    ring

theorem isClosed_halfTori [T2Space N] : IsClosed (halfTori B) := by
  have hK : IsCompact {t : Fin 3 → ℝ | ‖planeProj t‖ ≤ 1 / 2 ∧ t 2 ∈ Icc (0 : ℝ) 1} := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le planeProj.continuous.norm continuous_const).inter
        (isClosed_Icc.preimage (continuous_apply 2)))
      ((Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun t ht => ?_)
    obtain ⟨hz, h2⟩ := ht
    have hr := (Complex.abs_re_le_norm _).trans hz
    have hi := (Complex.abs_im_le_norm _).trans hz
    simp [planeProj] at hr hi
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j <;> simp [Real.norm_eq_abs, abs_le] at hr hi ⊢ <;>
      constructor <;> linarith [h2.1, h2.2]
  have he : halfTori B = ⋃ i, coreChart B i ''
      {t : Fin 3 → ℝ | ‖planeProj t‖ ≤ 1 / 2 ∧ t 2 ∈ Icc (0 : ℝ) 1} := by
    refine subset_antisymm (iUnion_mono fun i => ?_) (iUnion_mono fun i =>
      image_mono fun t h => h.1)
    rintro - ⟨t, ht, rfl⟩
    refine ⟨t + Pi.single 2 ((-⌊t 2⌋ : ℤ) : ℝ), ⟨?_, ?_⟩, coreChart_add B i t _⟩
    · simpa [planeProj] using ht
    · simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun i =>
    (hK.image (contMDiff_coreChart B i).continuous).isClosed

theorem isOpen_pantsDomain [T2Space N] : IsOpen (pantsDomain B) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have h := (isOpen_domain.preimage
    (continuous_snd.comp (contDiff_blockChart (3 / 16) (3 / 8)).continuous)).mem_nhds ht.1
  exact inter_mem h ((contMDiffAt_pantsChart B ht.1).continuousAt
    ((isClosed_halfTori B).isOpen_compl.mem_nhds ht.2))

theorem planeProj_ne_of_mem_domain {t : Fin 3 → ℝ}
    (ht : (blockChart (3 / 16) (3 / 8) t).2 ∈ domain) : planeProj t ≠ -2 ∧ planeProj t ≠ 2 := by
  constructor <;> intro h <;> refine ht.2 ?_ <;> simp [blockChart, h] <;> norm_num

theorem pantsChart_eq_iff {t t' : Fin 3 → ℝ}
    (ht : (blockChart (3 / 16) (3 / 8) t).2 ∈ domain)
    (ht' : (blockChart (3 / 16) (3 / 8) t').2 ∈ domain) :
    pantsChart B t = pantsChart B t' ↔ ∃ n : ℤ, t = t' + Pi.single 2 (n : ℝ) := by
  refine (B.pants_eq_iff _ _ _ _ ht ht').trans ⟨?_, ?_⟩
  · rintro ⟨hz, n, hn⟩
    have hz' : planeProj t = planeProj t' :=
      smul_right_injective ℂ (show (3 / 16 : ℝ) ≠ 0 by norm_num) (add_right_cancel hz)
    refine ⟨n, funext fun j => ?_⟩
    fin_cases j
    · simpa [planeProj] using congrArg Complex.re hz'
    · simpa [planeProj] using congrArg Complex.im hz'
    · simp
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      linarith
  · rintro ⟨n, rfl⟩
    refine ⟨?_, n, ?_⟩
    · simp [planeProj, blockChart]
    · simp
      ring

theorem coreChart_eq_iff {i j : Fin 3} {t t' : Fin 3 → ℝ} :
    coreChart B i t = coreChart B j t' ↔ i = j ∧ ∃ n : ℤ, t = t' + Pi.single 2 (n : ℝ) := by
  refine (B.torus_eq_iff _ _ _ _ _ _).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨hz, n, hn⟩
    have hz' : planeProj t = planeProj t' :=
      smul_right_injective ℂ (show (1 / 4 : ℝ) ≠ 0 by norm_num) (add_right_cancel hz)
    refine ⟨n, funext fun l => ?_⟩
    fin_cases l
    · simpa [planeProj] using congrArg Complex.re hz'
    · simpa [planeProj] using congrArg Complex.im hz'
    · simp
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      linarith
  · rintro ⟨n, rfl⟩
    refine ⟨?_, n, ?_⟩
    · simp [planeProj]
    · simp
      ring

theorem polarChart_add (p : Fin 3 → ℝ) (n₁ n₂ : ℤ) :
    polarChart (p + Pi.single 1 (n₁ : ℝ) + Pi.single 2 (n₂ : ℝ)) =
      polarChart p + Pi.single 2 (n₂ : ℝ) := by
  have h : 2 * Real.pi * (p 1 + n₁) = 2 * Real.pi * p 1 + n₁ * (2 * Real.pi) := by ring
  ext j
  fin_cases j <;>
    simp [polarChart, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem exists_of_polarChart_eq {p q : Fin 3 → ℝ} (hp : 0 < p 0) (hq : 0 < q 0) {n : ℤ}
    (h : polarChart p = polarChart q + Pi.single 2 (n : ℝ)) :
    ∃ n₁ : ℤ, p = q + Pi.single 1 (n₁ : ℝ) + Pi.single 2 (n : ℝ) := by
  have hz : planeProj (polarChart p) = planeProj (polarChart q) := by
    rw [h]
    simp [planeProj]
  have hr : p 0 = q 0 := by
    have := congrArg norm hz
    rwa [norm_planeProj_polarChart, norm_planeProj_polarChart, abs_of_pos hp, abs_of_pos hq] at this
  rw [planeProj_polarChart, planeProj_polarChart, hr] at hz
  obtain ⟨n₁, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (smul_right_injective ℂ hq.ne' hz)
  refine ⟨n₁, funext fun j => ?_⟩
  fin_cases j
  · simpa using hr
  · have := congrArg Complex.im hn
    simp at this ⊢
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    linarith
  · simpa [polarChart_two] using congrFun h 2

theorem shellChart_eq_iff {i j : Fin 3} {p q : Fin 3 → ℝ} (hp : 0 < p 0) (hq : 0 < q 0) :
    shellChart B i p = shellChart B j q ↔
      i = j ∧ ∃ n₁ n₂ : ℤ, p = q + Pi.single 1 (n₁ : ℝ) + Pi.single 2 (n₂ : ℝ) := by
  refine (coreChart_eq_iff B).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨n, hn⟩
    obtain ⟨n₁, h⟩ := exists_of_polarChart_eq hp hq hn
    exact ⟨n₁, n, h⟩
  · rintro ⟨n₁, n₂, rfl⟩
    exact ⟨n₂, polarChart_add q n₁ n₂⟩

/-- The three kinds of charts cover the manifold. -/
theorem exists_mem_charts (x : N) :
    (∃ t ∈ pantsDomain B, pantsChart B t = x) ∨
      (∃ i, ∃ p ∈ shellDomain, shellChart B i p = x) ∨
      ∃ i, ∃ t ∈ coreDomain, coreChart B i t = x := by
  have htori : ∀ (i : Fin 3) (t : Fin 3 → ℝ), ‖planeProj t‖ ≤ 1 / 2 →
      (∃ i', ∃ p ∈ shellDomain, shellChart B i' p = coreChart B i t) ∨
        ∃ i', ∃ t' ∈ coreDomain, coreChart B i' t' = coreChart B i t := by
    intro i t ht
    rcases eq_or_ne (planeProj t) 0 with h0 | h0
    · exact Or.inr ⟨i, t, by simp [coreDomain, h0], rfl⟩
    · obtain ⟨p, hp, hpt⟩ := exists_polarChart_eq h0
      refine Or.inl ⟨i, p, ⟨hp, ?_⟩, congrArg (coreChart B i) hpt⟩
      rw [← hpt, norm_planeProj_polarChart, abs_of_pos hp] at ht
      linarith
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · set t : Fin 3 → ℝ := ![((16 / 3 : ℝ) • (z - 3 / 8)).re, ((16 / 3 : ℝ) • (z - 3 / 8)).im,
      φ / (2 * Real.pi)]
    have ht : blockChart (3 / 16) (3 / 8) t = (φ, z) := by
      refine Prod.ext ?_ (Complex.ext ?_ ?_)
      · simp [blockChart, t]
        field_simp
      · simp [blockChart, t, planeProj]
        ring
      · simp [blockChart, t, planeProj]
        ring
    by_cases hK : pantsChart B t ∈ halfTori B
    · obtain ⟨i, s, hs, hsx⟩ := mem_iUnion.1 hK
      have e : coreChart B i s = B.pants (φ, z) := hsx.trans (by rw [pantsChart, ht])
      exact Or.inr (e ▸ htori i s hs)
    · exact Or.inl ⟨t, ⟨by rw [ht]; exact hz, hK⟩, by rw [pantsChart, ht]⟩
  · refine Or.inr (Or.inr ⟨i, ![0, 0, t / (2 * Real.pi)], by simp [coreDomain, planeProj], ?_⟩)
    rw [coreChart]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [blockChart]
      field_simp
    · simp [blockChart, planeProj]

theorem positive_pantsChart {t : Fin 3 → ℝ}
    (ht : (blockChart (3 / 16) (3 / 8) t).2 ∈ domain) :
    (∃ h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3,
      Canon.IsPositiveFrame (o.orient (pantsChart B t)) fun k =>
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (pantsChart B) t (Canon.coordinateVector (Fin.cast h k))) ∧
      Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (pantsChart B) t) :=
  isPositiveFrame_comp ((B.contMDiffOn_pants.contMDiffAt
      ((isOpen_univ.prod isOpen_domain).mem_nhds ⟨mem_univ _, ht⟩)).mdifferentiableAt (by simp))
    (B.preservesAt_pants _ ⟨mem_univ _, ht⟩) (hasFDerivAt_blockChart _ _ t).differentiableAt
    (by simp only [(hasFDerivAt_blockChart _ _ t).fderiv, det_blockLinear]; positivity)

theorem positive_coreChart (i : Fin 3) (t : Fin 3 → ℝ) :
    (∃ h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3,
      Canon.IsPositiveFrame (o.orient (coreChart B i t)) fun k =>
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (coreChart B i) t (Canon.coordinateVector (Fin.cast h k))) ∧
      Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (coreChart B i) t) :=
  isPositiveFrame_comp ((B.contMDiff_torus i).mdifferentiableAt (by simp))
    (B.preserves_torus i _) (hasFDerivAt_blockChart _ _ t).differentiableAt
    (by simp only [(hasFDerivAt_blockChart _ _ t).fderiv, det_blockLinear]; positivity)

theorem positive_shellChart (i : Fin 3) {p : Fin 3 → ℝ} (hp : 0 < p 0) :
    (∃ h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3,
      Canon.IsPositiveFrame (o.orient (shellChart B i p)) fun k =>
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (shellChart B i) p (Canon.coordinateVector (Fin.cast h k))) ∧
      Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (shellChart B i) p) := by
  have hd := contDiff_polarChart.differentiable (by simp) p
  have hc : HasFDerivAt (fun q => blockChart (1 / 4) 0 (polarChart q)) _ p :=
    (hasFDerivAt_blockChart _ _ _).comp p hd.hasFDerivAt
  refine isPositiveFrame_comp (g := B.torus i) (c := fun q => blockChart (1 / 4) 0 (polarChart q))
    ((B.contMDiff_torus i).mdifferentiableAt (by simp)) (B.preserves_torus i _)
    hc.differentiableAt ?_
  simp only [hc.fderiv, ContinuousLinearMap.comp_apply, det_polarChart]
  positivity

omit [IsManifold (𝓡 3) ∞ N] in
/-- Vectors with one image correspond by the change of coordinates. -/
theorem eq_fderiv_of_mfderiv_eq {g h : (Fin 3 → ℝ) → N} {T : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {t : Fin 3 → ℝ} (he : g =ᶠ[𝓝 t] h ∘ T) (hT : DifferentiableAt ℝ T t)
    (hh : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) h (T t))
    (hinj : Injective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) h (T t))) {v w : Fin 3 → ℝ}
    (hvw : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g t v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) h (T t) w) : w = fderiv ℝ T t v := by
  refine hinj (hvw.symm.trans ?_)
  have hd := ((hh.hasMFDerivAt.comp t hT.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq he).mfderiv
  exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) hd

end Gauge

end
