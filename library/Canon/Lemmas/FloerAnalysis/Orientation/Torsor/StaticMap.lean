/-
Smooth maps of the strip in a given class that stand still at both ends.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiscHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SmoothHomotopy

/-!
# Static maps in a class

A disc read on the compactified strip stands still at both ends after its time coordinate is
stretched from the middle.  Two sets with flat charts allow the result to be made smooth, so
every class of Whitney discs between them has a smooth map of the strip that is constant beyond
some time.

## Main results

* `FloerAnalysis.Orientation.exists_static_map`: the map.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter HeegaardFloer
open FloerAnalysis.GLUB (squarePoint squareTime squareTime_mem stripTime_squareTime)

noncomputable section

namespace FloerAnalysis.Orientation

/-- The time on the square, stretched from the middle by the factor `1 + ρ`. -/
def stretchTime (ρ : ℝ) (t : ℝ) : I :=
  projIcc 0 1 zero_le_one (1 / 2 + (1 + ρ) * (squareTime t - 1 / 2))

/-- The stretched time is continuous. -/
theorem continuous_stretchTime : Continuous fun q : ℝ × ℝ => stretchTime q.1 q.2 := by
  have h : Continuous squareTime :=
    continuous_const.div (by fun_prop) fun t => (by positivity : (1 + Real.exp _) ≠ (0 : ℝ))
  exact continuous_projIcc.comp (continuous_const.add
    ((continuous_const.add continuous_fst).mul ((h.comp continuous_snd).sub continuous_const)))

/-- Without stretching it is the time on the square. -/
theorem coe_stretchTime_zero (t : ℝ) : (stretchTime 0 t : ℝ) = squareTime t := by
  have h := squareTime_mem t
  rw [stretchTime, add_zero, one_mul, add_sub_cancel, projIcc_of_mem _ (Ioo_subset_Icc_self h)]

/-- The times on the square tend to one. -/
theorem tendsto_squareTime_atTop : Tendsto squareTime atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-(Real.pi * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  have h2 : Tendsto (fun t : ℝ => (1 + Real.exp (-(Real.pi * t)))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add h1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  exact h2.congr fun t => (one_div _).symm

/-- The times on the square tend to zero. -/
theorem tendsto_squareTime_atBot : Tendsto squareTime atBot (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 + Real.exp (-(Real.pi * t))) atBot atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot Real.pi_pos)))
  exact h1.inv_tendsto_atTop.congr fun t => (one_div _).symm

/-- Stretched fully, the time reaches the ends. -/
theorem exists_stretchTime_one :
    ∃ R : ℝ, ∀ t : ℝ, (t ≤ -R → stretchTime 1 t = 0) ∧ (R ≤ t → stretchTime 1 t = 1) := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (tendsto_squareTime_atBot.eventually_le_const
    (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨b, hb⟩ := eventually_atTop.1 (tendsto_squareTime_atTop.eventually_const_le
    (show (3 / 4 : ℝ) < 1 by norm_num))
  refine ⟨max (-a) b, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · exact projIcc_of_le_left _ (by linarith [ha t (by linarith [le_max_left (-a) b])])
  · exact projIcc_of_right_le _ (by linarith [hb t ((le_max_right _ _).trans ht)])

/-- Stretching moves the late times later and the early times earlier. -/
theorem stretchTime_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) :
    (1 / 2 ≤ squareTime t → squareTime t ≤ (stretchTime ρ t : ℝ)) ∧
      (squareTime t ≤ 1 / 2 → (stretchTime ρ t : ℝ) ≤ squareTime t) := by
  have h := squareTime_mem t
  simp only [stretchTime, coe_projIcc]
  exact ⟨fun ht => le_max_of_le_right (le_min h.2.le (by nlinarith)),
    fun ht => max_le h.1.le ((min_le_right _ _).trans (by nlinarith))⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [T2Space X]
  {Tα Tβ : Set X} {x y : X}

/-- **Static maps.** Between two sets with flat charts every class has a smooth map of the strip
that is constant beyond some time. -/
theorem exists_static_map (hfl : HasFlatCharts (d := d) Tα Tβ) (φ : WhitneyClass Tα Tβ x y) :
    ∃ (v : ℝ × ℝ → X) (R : ℝ), 0 ≤ R ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v HeegaardFloer.strip ∧
      (∀ t, v (1, t) ∈ Tα ∧ v (0, t) ∈ Tβ) ∧
      (∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R → v p = x) ∧
      (∀ p ∈ HeegaardFloer.strip, R ≤ p.2 → v p = y) ∧
      ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x y u),
        Quot.mk _ ⟨u, h⟩ = φ ∧
          ∀ p ∈ HeegaardFloer.strip, v p = diskExtension u (HeegaardFloer.stripPoint p) := by
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quot.exists_rep φ
  set f : I × I → X := fun q => u₀ (squarePoint q) with hfdef
  have hf : Continuous f := u₀.continuous.comp squarePoint.continuous
  have hf0 : ∀ s : I, f (0, s) = x := fun s => hu₀.1 _ (GLUB.coe_squarePoint_zero s)
  have hf1 : ∀ s : I, f (1, s) = y := fun s => hu₀.2.1 _ (GLUB.coe_squarePoint_one s)
  set H : ℝ → ℝ × ℝ → X := fun ρ p =>
    f (stretchTime ρ p.2, projIcc 0 1 zero_le_one p.1) with hHdef
  have hH : Continuous fun a : ℝ × ℝ × ℝ => H a.1 a.2 :=
    hf.comp ((continuous_stretchTime.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd))).prodMk
        (continuous_projIcc.comp (continuous_fst.comp continuous_snd)))
  have hedge : ∀ ρ t, H ρ (1, t) ∈ Tα ∧ H ρ (0, t) ∈ Tβ := fun ρ t => by
    simp only [hHdef, hfdef, projIcc_left, projIcc_right]
    exact ⟨hu₀.2.2.1 _ (GLUB.squarePoint_right _).1 (GLUB.squarePoint_right _).2,
      hu₀.2.2.2 _ (GLUB.squarePoint_left _).1 (GLUB.squarePoint_left _).2⟩
  have hnear : ∀ (c : I) (z : X), (∀ s, f (c, s) = z) → ∀ U ∈ 𝓝 z,
      ∀ᶠ τ in 𝓝 c, ∀ s, f (τ, s) ∈ U := fun c z hc U hU => by
    have h := (isCompact_univ (X := I)).eventually_forall_of_forall_eventually
      (x₀ := c) (P := fun τ s => f (τ, s) ∈ U) fun s _ =>
        hf.continuousAt.preimage_mem_nhds (by rw [hc s]; exact hU)
    exact h.mono fun τ hτ s => hτ s (mem_univ s)
  have hx : ∀ U ∈ 𝓝 x, ∃ R : ℝ, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ R,
      H ρ (s, t) ∈ U := fun U hU => by
    obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 (hnear 0 x hf0 U hU)
    obtain ⟨R, hR⟩ := eventually_atBot.1 (tendsto_squareTime_atBot.eventually_lt_const
      (lt_min hε one_half_pos))
    refine ⟨R, fun ρ hρ s _ t ht => hεU ?_ _⟩
    have h := (stretchTime_bounds hρ.1 t).2 ((hR t ht).le.trans (min_le_right _ _))
    rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg (stretchTime ρ t).2.1]
    exact h.trans_lt ((hR t ht).trans_le (min_le_left _ _))
  have hy : ∀ U ∈ 𝓝 y, ∃ R : ℝ, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R,
      H ρ (s, t) ∈ U := fun U hU => by
    obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 (hnear 1 y hf1 U hU)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (tendsto_squareTime_atTop.eventually_const_lt
      (show max (1 - ε) (1 / 2) < 1 from max_lt (by linarith) (by norm_num)))
    refine ⟨R, fun ρ hρ s _ t ht => hεU ?_ _⟩
    have h := (stretchTime_bounds hρ.1 t).1 ((le_max_right _ _).trans (hR t ht).le)
    rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_one, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (stretchTime ρ t).2.2)]
    linarith [(le_max_left (1 - ε) (1 / 2)).trans_lt (hR t ht)]
  have h0 : ∀ p ∈ HeegaardFloer.strip, H 0 p = stripForm u₀ p := fun p hp => by
    have hm := squareTime_mem p.2
    simp only [hHdef, hfdef, GLUB.apply_squarePoint hu₀, GLUB.squareExtend, coe_stretchTime_zero,
      if_neg hm.1.ne', if_neg hm.2.ne, stripTime_squareTime, projIcc_of_mem _ hp.1]
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨u₁, hu₁, hclass, hu₁H⟩ :=
    exists_disc_of_homotopy hH.continuousOn (fun ρ _ => hedge ρ) hx hy hu₀ h0 h1mem
  obtain ⟨R₀, hR₀⟩ := exists_stretchTime_one
  obtain ⟨G, R, hG, hG0, hG1, hGprop⟩ := exists_smooth_map (u := H 1) (R := R₀) hfl
    (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t => (hedge 1 t).1) (fun t => (hedge 1 t).2)
    (fun p _ ht => by show f _ = x; rw [(hR₀ p.2).1 ht]; exact hf0 _)
    (fun p _ ht => by show f _ = y; rw [(hR₀ p.2).2 ht]; exact hf1 _) isClosed_empty (K := ∅)
    fun p hp => hp.1.elim
  obtain ⟨u, hu, hclass', huG⟩ := exists_disc_of_homotopy (Tα := Tα) (Tβ := Tβ) (x := x) (y := y)
    hG (fun ρ hρ => (hGprop ρ hρ).1)
    (fun U hU => ⟨-R, fun ρ hρ s hs t ht => by
      rw [(hGprop ρ hρ).2.1 (s, t) ⟨hs, mem_univ _⟩ ht]; exact mem_of_mem_nhds hU⟩)
    (fun U hU => ⟨R, fun ρ hρ s hs t ht => by
      rw [(hGprop ρ hρ).2.2.1 (s, t) ⟨hs, mem_univ _⟩ ht]; exact mem_of_mem_nhds hU⟩)
    hu₁ (fun p hp => by rw [hG0 hp, hu₁H p hp, stripForm_eq_diskExtension]) h1mem
  obtain ⟨he, hneg, hpos, -⟩ := hGprop 1 h1mem
  exact ⟨G 1, max R 0, le_max_right _ _, hG1, he,
    fun p hp ht => hneg p hp (by linarith [le_max_left R 0]),
    fun p hp ht => hpos p hp ((le_max_left _ _).trans ht), u, hu, hclass'.trans hclass, huG⟩

end FloerAnalysis.Orientation
