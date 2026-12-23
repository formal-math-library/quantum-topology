/-
A solution of finite energy extends over an isolated puncture.
-/
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FloerAnalysis.REG.Interior
import Canon.Lemmas.FloerAnalysis.REG.Removal.Gluing
import Canon.Lemmas.FloerAnalysis.REG.Removal.Puncture

/-!
# Removal of an isolated singularity

A solution of finite energy on a punctured neighbourhood of a point of the closed strip extends
over the point.  The extension by the limit is continuous; in a chart it is smooth up to the edge
by regularity at the edge, applied to itself at a point of an edge and to its double at a point
inside, which is smooth off the puncture on the open half rectangle.

## Main results

* `FloerAnalysis.IsStripSolution.exists_isStripSolution_update`: the extension.
-/

open Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [IsManifold 𝓘(ℝ, E) ∞ X]
  {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : ι}
  {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {z₀ : ℝ × ℝ} {q : X} {φ : OpenPartialHomeomorph X E}

/-- In a chart at the limit the extension is continuous near the puncture, and is smooth and
solves the equation at the other points. -/
theorem IsStripSolution.exists_square_puncture (hJ : IsStructureFamily T₀ T₁ J) (hD : IsOpen D)
    (hz : z₀ ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) (hv : IsStripSolution T₀ T₁ (J i) (D \ {z₀}) v)
    (hlim : Tendsto v (𝓝[(D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ {z₀}] z₀) (𝓝 q))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (hq : q ∈ φ.source) :
    ∃ R > 0, closedBall (φ q) R ⊆ φ.target ∧ ∃ r > 0, r ≤ 1 ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist w z₀ ≤ r →
        w ∈ D ∧ Function.update v z₀ q w ∈ φ.source ∧
          φ (Function.update v z₀ q w) ∈ ball (φ q) R) ∧
      ContinuousOn (φ ∘ Function.update v z₀ q)
        (Icc (0 : ℝ) 1 ×ˢ univ ∩ closedBall z₀ r) ∧
      ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist w z₀ ≤ r → w ≠ z₀ →
        ContDiffAt ℝ ∞ (φ ∘ Function.update v z₀ q) w ∧
          fderiv ℝ (φ ∘ Function.update v z₀ q) w (1, 0) +
            chartCoeff φ (J i) (w, φ (Function.update v z₀ q w))
              (fderiv ℝ (φ ∘ Function.update v z₀ q) w (0, 1)) = 0 := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨R, hR, hRT⟩ :=
    nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds (φ.map_source hq))
  have hN : φ.source ∩ φ ⁻¹' ball (φ q) R ∈ 𝓝 q :=
    inter_mem (φ.open_source.mem_nhds hq)
      ((φ.continuousAt hq).preimage_mem_nhds (ball_mem_nhds _ hR))
  obtain ⟨r₁, hr₁, hr₁N⟩ := Metric.mem_nhdsWithin_iff.1 (hlim hN)
  obtain ⟨r₂, hr₂, hr₂D⟩ := Metric.isOpen_iff.1 hD z₀ hz.1
  set r := min (min r₁ r₂) 1 / 2 with hr
  have hrm := (min_le_left (min r₁ r₂) 1)
  have hr1 : r ≤ 1 := by linarith [min_le_right (min r₁ r₂) 1]
  have hr0 : 0 < r := by positivity
  have hrr₁ : r < r₁ := by linarith [min_le_left r₁ r₂]
  have hrr₂ : r < r₂ := by linarith [min_le_right r₁ r₂]
  have hmemD : ∀ w, dist w z₀ ≤ r → w ∈ D := fun w hw => hr₂D (hw.trans_lt hrr₂)
  have hmem : ∀ w ∈ S, dist w z₀ ≤ r → w ∈ D ∧ Function.update v z₀ q w ∈ φ.source ∧
      φ (Function.update v z₀ q w) ∈ ball (φ q) R := by
    intro w hwS hw
    refine ⟨hmemD w hw, ?_⟩
    rcases eq_or_ne w z₀ with rfl | hne
    · rw [Function.update_self]
      exact ⟨hq, mem_ball_self hR⟩
    · rw [Function.update_of_ne hne]
      exact hr₁N ⟨hw.trans_lt hrr₁, ⟨hmemD w hw, hwS⟩, hne⟩
  have hev : ∀ w, w ≠ z₀ → φ ∘ Function.update v z₀ q =ᶠ[𝓝 w] φ ∘ v := fun w hne => by
    filter_upwards [isOpen_ne.mem_nhds hne] with p hp
    simp [Function.update_of_ne hp]
  refine ⟨R, hR, hRT, r, hr0, hr1, hmem, ?_, ?_⟩
  · intro w hw
    have hw' := hmem w hw.1 hw.2
    refine ContinuousAt.comp_continuousWithinAt (φ.continuousAt hw'.2.1) ?_
    rcases eq_or_ne w z₀ with rfl | hne
    · exact (continuousWithinAt_update_same.2 hlim).mono fun p hp =>
        ⟨hmemD p hp.2, hp.1⟩
    · refine ((hv.contMDiffOn.continuousOn w ⟨⟨hw'.1, hne⟩, hw.1⟩).mono_of_mem_nhdsWithin
        ?_).congr_of_eventuallyEq ?_ (Function.update_of_ne hne _ _)
      · exact inter_mem (mem_nhdsWithin_of_mem_nhds (hv.isOpen.mem_nhds ⟨hw'.1, hne⟩))
          (mem_of_superset self_mem_nhdsWithin inter_subset_left)
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)] with p hp
        exact Function.update_of_ne hp _ _
  · intro w hw hd hne
    have hwS : w ∈ S := ⟨Ioo_subset_Icc_self hw.1, hw.2⟩
    have hnh : S ∈ 𝓝 w := Icc_prod_univ_mem_nhds hw
    obtain ⟨hwD, hsrc, -⟩ := hmem w hwS hd
    rw [Function.update_of_ne hne] at hsrc
    refine ⟨((hv.contDiffWithinAt_chart hφ ⟨hwD, hne⟩ hwS hsrc).contDiffAt hnh
      ).congr_of_eventuallyEq (hev w hne), ?_⟩
    rw [(hev w hne).fderiv_eq, Function.update_of_ne hne, ← fderivWithin_of_mem_nhds hnh]
    exact hv.fderivWithin_chart_equation hJ hφ ⟨hwD, hne⟩ hwS hsrc

/-- At a puncture on an edge the extension is smooth in a straightened chart at the limit. -/
theorem IsStripSolution.contDiffWithinAt_update_edge [FiniteDimensional ℝ E]
    (hJ : IsStructureFamily T₀ T₁ J) (hD : IsOpen D) (hz : z₀ ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ)
    (hv : IsStripSolution T₀ T₁ (J i) (D \ {z₀}) v)
    (hlim : Tendsto v (𝓝[(D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ {z₀}] z₀) (𝓝 q))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (hq : q ∈ φ.source) {L : Submodule ℝ E}
    {σ : ℝ} (hσ : z₀.1 = 0 ∧ σ = 1 ∨ z₀.1 = 1 ∧ σ = -1) (hqL : φ q ∈ L)
    (hedge : ∀ t, ((z₀.1, t) : ℝ × ℝ) ∈ D \ {z₀} → v (z₀.1, t) ∈ φ.source → φ (v (z₀.1, t)) ∈ L)
    (htr : ∀ y ∈ L, chartCoeff φ (J i) (z₀, φ q) y ∈ L → y = 0) :
    ContDiffWithinAt ℝ ∞ (φ ∘ Function.update v z₀ q) (Icc (0 : ℝ) 1 ×ˢ univ) z₀ := by
  classical
  obtain ⟨R, hR, hRT, r, hr, hr1, hmem, hcont, hint⟩ :=
    hv.exists_square_puncture hJ hD hz hlim hφ hq
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set u := φ ∘ Function.update v z₀ q with hu
  have hσ2 : σ * σ = 1 := by rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  set m := scaleMap σ 1 z₀ with hm
  have hm0 : m (0, 0) = z₀ := scaleMap_zero
  have hmS : ∀ ζ ∈ closedRect r r, m ζ ∈ S ∧ dist (m ζ) z₀ ≤ r := fun ζ hζ => by
    obtain ⟨⟨h0, h1⟩, h2⟩ := hζ
    have hd : dist (m ζ) z₀ ≤ r := by
      have := dist_scaleMap_le (c := z₀) hσabs zero_le_one ζ 0
      rw [scaleMap_zero, one_mul, dist_zero_right] at this
      exact this.trans (max_le (abs_le.2 ⟨by linarith, h1⟩) (abs_le.2 h2))
    refine ⟨⟨?_, mem_univ _⟩, hd⟩
    rcases hσ with ⟨hz0, rfl⟩ | ⟨hz0, rfl⟩
    · simp only [hm, scaleMap, hz0, mem_Icc]
      constructor <;> linarith
    · simp only [hm, scaleMap, hz0, mem_Icc]
      constructor <;> linarith
  have hmI : ∀ ζ ∈ openRect r r, m ζ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
      dist (m ζ) z₀ ≤ r ∧ m ζ ≠ z₀ := fun ζ hζ => by
    have hd := (hmS ζ (openRect_subset_closedRect hζ)).2
    obtain ⟨⟨h0, h1⟩, -⟩ := hζ
    refine ⟨⟨?_, mem_univ _⟩, hd, fun h => ?_⟩
    · rcases hσ with ⟨hz0, rfl⟩ | ⟨hz0, rfl⟩ <;>
        simp only [hm, scaleMap, hz0, mem_Ioo] <;> constructor <;> linarith
    · have h' := congrArg Prod.fst h
      simp only [hm, scaleMap] at h'
      rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith
  obtain ⟨M, hLM⟩ := L.exists_isCompl
  have hP : ∀ y, LinearMap.toContinuousLinearMap (M.projectionOnto L hLM.symm) y = 0 ↔ y ∈ L :=
    fun y => Submodule.projectionOnto_apply_eq_zero_iff hLM.symm
  set P := LinearMap.toContinuousLinearMap (M.projectionOnto L hLM.symm) with hPdef
  set A : (ℝ × ℝ) × E → E →L[ℝ] E := fun x => σ • chartCoeff φ (J i) (m x.1, x.2) with hA
  have hAd : ContDiffOn ℝ ∞ A (closedRect r r ×ˢ ball (φ q) R) :=
    (((hJ.bounded φ hφ (φ q) R hR hRT).1 i).comp
      ((contDiff_scaleMap.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun x hx => ⟨(hmS x.1 hx.1).1, ball_subset_closedBall hx.2⟩).const_smul σ
  have huc : ContinuousOn (u ∘ m) (closedRect r r) :=
    hcont.comp (contDiff_scaleMap (n := 0)).continuous.continuousOn fun ζ hζ => hmS ζ hζ
  have hud : ∀ ζ ∈ openRect r r, DifferentiableAt ℝ u (m ζ) := fun ζ hζ =>
    (hint _ (hmI ζ hζ).1 (hmI ζ hζ).2.1 (hmI ζ hζ).2.2).1.differentiableAt (by simp)
  obtain ⟨r', hr', hsm⟩ := exists_contDiffOn_closedRect (P := P) isOpen_ball hr hr
    (A := A) (B := 0) (u := u ∘ m) hAd contDiffOn_const
    (fun x hx y => by
      simp only [hA, smul_apply, map_smul, smul_smul, hσ2, one_smul]
      exact chartCoeff_sq hφ (hRT (ball_subset_closedBall hx.2))
        (hJ.sq_apply i _ (hmS x.1 hx.1).1 _) y)
    (fun y hy hAy => by
      simp only [hA, Function.comp_apply, hm0, hu, Function.update_self, smul_apply, map_smul,
        smul_eq_zero] at hAy
      refine htr y ((hP y).1 hy) ((hP _).1 (hAy.resolve_left ?_))
      rintro rfl
      simp at hσ2)
    huc (fun ζ hζ => (hmem _ (hmS ζ hζ).1 (hmS ζ hζ).2).2.2)
    (fun ζ hζ => ((hint _ (hmI ζ hζ).1 (hmI ζ hζ).2.1 (hmI ζ hζ).2.2).1.comp ζ
      contDiff_scaleMap.contDiffAt).contDiffWithinAt)
    (fun ζ hζ => fderiv_scaleMap_equation (hud ζ hζ)
      (hint _ (hmI ζ hζ).1 (hmI ζ hζ).2.1 (hmI ζ hζ).2.2).2)
    (fun t ht => by
      have hζ : ((0 : ℝ), t) ∈ closedRect r r := ⟨left_mem_Icc.2 hr.le, ht⟩
      obtain ⟨hwD, hsrc, -⟩ := hmem _ (hmS _ hζ).1 (hmS _ hζ).2
      refine (hP _).2 ?_
      rcases eq_or_ne (m (0, t)) z₀ with h | hne
      · simp only [Function.comp_apply, hu, h, Function.update_self]
        exact hqL
      · have hpt : m (0, t) = (z₀.1, z₀.2 + t) := by simp [hm, scaleMap]
        simp only [Function.comp_apply, hu, Function.update_of_ne hne]
        rw [Function.update_of_ne hne] at hsrc
        rw [hpt] at hwD hne hsrc ⊢
        exact hedge _ ⟨hwD, hne⟩ hsrc)
  set m' := scaleMap σ (1 : ℝ)⁻¹ (-(σ * z₀.1) / 1, -z₀.2 / 1) with hm'
  have hm' : MapsTo m' (S ∩ closedBall z₀ r') (closedRect r' r') := by
    rintro w ⟨⟨⟨h0, h1⟩, -⟩, hd⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hd
    rcases hσ with ⟨hz0, rfl⟩ | ⟨hz0, rfl⟩ <;> rw [hz0] at hd <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hm', scaleMap, hz0, inv_one, div_one] <;> linarith
  have h := (hsm.comp contDiff_scaleMap.contDiffOn hm').congr (f₁ := u) fun w _ => by
    simp only [Function.comp_apply, hm, scaleMap_scaleMap_inv hσ2 one_ne_zero]
  exact (h z₀ ⟨hz.2, mem_closedBall_self hr'.le⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr')))

/-- At a puncture inside the strip the extension is smooth in a chart at the limit and solves the
equation there. -/
theorem IsStripSolution.contDiffAt_update_interior [FiniteDimensional ℝ E]
    (hJ : IsStructureFamily T₀ T₁ J) (hD : IsOpen D) (hzD : z₀ ∈ D)
    (hz : z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hv : IsStripSolution T₀ T₁ (J i) (D \ {z₀}) v)
    (hlim : Tendsto v (𝓝[(D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ {z₀}] z₀) (𝓝 q))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (hq : q ∈ φ.source) :
    ContDiffAt ℝ ∞ (φ ∘ Function.update v z₀ q) z₀ ∧
      fderiv ℝ (φ ∘ Function.update v z₀ q) z₀ (1, 0) +
        chartCoeff φ (J i) (z₀, φ q)
          (fderiv ℝ (φ ∘ Function.update v z₀ q) z₀ (0, 1)) = 0 := by
  classical
  have hzS : z₀ ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  obtain ⟨R, hR, hRT, r₀, hr₀, -, hmem, hcont, hint⟩ :=
    hv.exists_square_puncture hJ hD ⟨hzD, hzS⟩ hlim hφ hq
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set u := φ ∘ Function.update v z₀ q with hu
  obtain ⟨r, hr, hrr₀, hr0, hr1⟩ : ∃ r > 0, r ≤ r₀ ∧ r < z₀.1 ∧ r < 1 - z₀.1 := by
    obtain ⟨⟨h0, h1⟩, -⟩ := hz
    refine ⟨min r₀ (min (z₀.1 / 2) ((1 - z₀.1) / 2)),
      lt_min hr₀ (lt_min (by linarith) (by linarith)), min_le_left _ _, ?_, ?_⟩ <;>
      linarith [min_le_right r₀ (min (z₀.1 / 2) ((1 - z₀.1) / 2)),
        min_le_left (z₀.1 / 2) ((1 - z₀.1) / 2), min_le_right (z₀.1 / 2) ((1 - z₀.1) / 2)]
  have hI : ∀ w, dist w z₀ ≤ r → w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw => by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hw
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, mem_univ _⟩
  have hIS : ∀ w, dist w z₀ ≤ r → w ∈ S := fun w hw =>
    ⟨Ioo_subset_Icc_self (hI w hw).1, mem_univ _⟩
  have hflip : ∀ {ζ : ℝ × ℝ}, ζ ∈ closedRect r r →
      dist (z₀ + ζ) z₀ ≤ r ∧ dist (z₀ + flipS ζ) z₀ ≤ r := fun {ζ} hζ => by
    have h : ‖ζ‖ ≤ r := max_le (abs_le.2 ⟨by linarith [hζ.1.1], hζ.1.2⟩) (abs_le.2 hζ.2)
    simpa [dist_eq_norm, norm_flipS_apply] using h
  have hne : ∀ {ζ : ℝ × ℝ}, ζ ∈ openRect r r → z₀ + ζ ≠ z₀ ∧ z₀ + flipS ζ ≠ z₀ := fun {ζ} hζ => by
    have h : 0 < ζ.1 := hζ.1.1
    constructor <;> intro he <;> have := congrArg Prod.fst he <;>
      simp [flipS_apply] at this <;> linarith
  have hC : ∀ w, dist w z₀ ≤ r → w ≠ z₀ → ContDiffAt ℝ ∞ u w ∧
      fderiv ℝ u w (1, 0) + chartCoeff φ (J i) (w, u w) (fderiv ℝ u w (0, 1)) = 0 :=
    fun w hw hw' => hint w (hI w hw) (hw.trans hrr₀) hw'
  have hin : ∀ w, dist w z₀ ≤ r → u w ∈ ball (φ q) R := fun w hw =>
    (hmem w (hIS w hw) (hw.trans hrr₀)).2.2
  have hcont' : ContinuousOn u (closedBall z₀ r) := hcont.mono fun w hw =>
    ⟨hIS w hw, le_trans (mem_closedBall.1 hw) hrr₀⟩
  set C : (ℝ × ℝ) × E → E →L[ℝ] E := chartCoeff φ (J i) with hCdef
  have hC₁ : ContDiffOn ℝ ∞ C ((S ×ˢ closedBall (φ q) R)) := (hJ.bounded φ hφ (φ q) R hR hRT).1 i
  set A : (ℝ × ℝ) × E × E → E × E →L[ℝ] E × E :=
    doubledCoeff (fun _ : Unit => C) ((), z₀) with hA
  have hAd : ContDiffOn ℝ ∞ A (closedRect r r ×ˢ (ball (φ q) R ×ˢ ball (φ q) R)) := by
    have h₁ : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × E × E => C (z₀ + x.1, x.2.1))
        (closedRect r r ×ˢ (ball (φ q) R ×ˢ ball (φ q) R)) :=
      hC₁.comp ((contDiff_const.add contDiff_fst).prodMk
        (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun x hx => ⟨hIS _ (hflip hx.1).1, ball_subset_closedBall hx.2.1⟩
    have h₂ : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × E × E => -C (z₀ + flipS x.1, x.2.2))
        (closedRect r r ×ˢ (ball (φ q) R ×ˢ ball (φ q) R)) :=
      (hC₁.comp ((contDiff_const.add (flipS.contDiff.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
        fun x hx => ⟨hIS _ (hflip hx.1).2, ball_subset_closedBall hx.2.2⟩).neg
    exact ((ContinuousLinearMap.prodMapL ℝ E E E E).contDiff.comp_contDiffOn (h₁.prodMk h₂)).congr
      fun x _ => by simp [hA, doubledCoeff]
  have hsq : ∀ x ∈ closedRect r r ×ˢ (ball (φ q) R ×ˢ ball (φ q) R), ∀ w, A x (A x w) = -w := by
    intro x hx w
    have h1 : C (z₀ + x.1, x.2.1) (C (z₀ + x.1, x.2.1) w.1) = -w.1 :=
      chartCoeff_sq hφ (hRT (ball_subset_closedBall hx.2.1))
        (hJ.sq_apply i _ (hIS _ (hflip hx.1).1) _) w.1
    have h2 : C (z₀ + flipS x.1, x.2.2) (C (z₀ + flipS x.1, x.2.2) w.2) = -w.2 :=
      chartCoeff_sq hφ (hRT (ball_subset_closedBall hx.2.2))
        (hJ.sq_apply i _ (hIS _ (hflip hx.1).2) _) w.2
    refine Prod.ext h1 ?_
    simpa [hA, doubledCoeff] using h2
  have hinj : ∀ w, (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) w = 0 →
      (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
        (A ((0, 0), doubledMap (fun _ : Unit => u) ((), z₀) (0, 0)) w) = 0 → w = 0 := by
    intro w h1 h2
    have hu0 : u z₀ = φ q := by simp [hu]
    have h0 : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := rfl
    simp only [hA, doubledCoeff, doubledMap, h0, map_zero, add_zero, hu0, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd, neg_apply,
      sub_neg_eq_add] at h1 h2
    rw [sub_eq_zero] at h1
    rw [← h1, ← two_smul ℝ, smul_eq_zero] at h2
    have h3 := congrArg (C (z₀, φ q)) (h2.resolve_left two_ne_zero)
    rw [chartCoeff_sq hφ (φ.map_source hq) (hJ.sq_apply i z₀ hzS _), map_zero, neg_eq_zero] at h3
    exact Prod.ext h3 (h1.symm.trans h3)
  have hderiv : ∀ ζ ∈ openRect r r, HasFDerivAt (doubledMap (fun _ : Unit => u) ((), z₀))
      ((fderiv ℝ u (z₀ + ζ)).prod ((fderiv ℝ u (z₀ + flipS ζ)).comp flipS)) ζ := fun ζ hζ => by
    have hf := hflip (openRect_subset_closedRect hζ)
    have h1 := hasFDerivAt_comp_translate (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (z := ζ) (c := z₀)
      (u := u) ((hC _ hf.1 (hne hζ).1).1.differentiableAt (by simp))
    have h2 := hasFDerivAt_comp_translate flipS (z := ζ) (c := z₀) (u := u)
      ((hC _ hf.2 (hne hζ).2).1.differentiableAt (by simp))
    exact HasFDerivAt.prodMk (by simpa using h1) h2
  obtain ⟨r', hr', hsm⟩ := exists_contDiffOn_closedRect
    (P := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
    (isOpen_ball.prod isOpen_ball) hr hr (A := A) (B := 0)
    (u := doubledMap (fun _ : Unit => u) ((), z₀)) hAd contDiffOn_const hsq hinj
    ((hcont'.comp (by fun_prop) fun ζ hζ => (hflip hζ).1).prodMk
      (hcont'.comp (by fun_prop) fun ζ hζ => (hflip hζ).2))
    (fun ζ hζ => ⟨hin _ (hflip hζ).1, hin _ (hflip hζ).2⟩)
    (fun ζ hζ => by
      have hf := hflip (openRect_subset_closedRect hζ)
      refine (ContDiffAt.prodMk
        ((hC _ hf.1 (hne hζ).1).1.comp ζ (contDiffAt_const.add contDiffAt_id))
        ((hC _ hf.2 (hne hζ).2).1.comp ζ
          (contDiffAt_const.add flipS.contDiff.contDiffAt))).contDiffWithinAt)
    (fun ζ hζ => by
      have hf := hflip (openRect_subset_closedRect hζ)
      have h1 := (hC _ hf.1 (hne hζ).1).2
      have h2 := (hC _ hf.2 (hne hζ).2).2
      have hf1 : flipS ((1, 0) : ℝ × ℝ) = -(1, 0) := by simp [flipS_apply]
      have hf2 : flipS ((0, 1) : ℝ × ℝ) = (0, 1) := by simp [flipS_apply]
      simp only [dirDeriv]
      rw [(hderiv ζ hζ).fderiv]
      simp only [hA, doubledCoeff, doubledMap, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
        Prod.mk_add_mk, neg_apply, hf1, hf2, map_neg, Pi.zero_apply]
      rw [← neg_add, h1, h2, neg_zero]
      rfl)
    (fun t _ => by simp [doubledMap, flipS_apply])
  set Q := ball z₀ (min r r') with hQ
  have hQr : ∀ w ∈ Q, dist w z₀ ≤ r := fun w hw =>
    (mem_ball.1 hw).le.trans (min_le_left _ _)
  have hcoord : ∀ w ∈ Q, |w.1 - z₀.1| ≤ r' ∧ |w.2 - z₀.2| ≤ r' := fun w hw => by
    have h := (mem_ball.1 hw).le.trans (min_le_right r r')
    rwa [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h
  have hQsm : ContDiffOn ℝ ∞ u Q := by
    refine contDiffOn_of_halves isOpen_ball (mem_ball_self (lt_min hr hr'))
      (fun w hw => (hC w (hQr w hw.1) hw.2).1.contDiffWithinAt) ?_ ?_
    · refine (contDiff_fst.comp_contDiffOn (hsm.comp
        (contDiff_id.sub (contDiff_const (c := z₀))).contDiffOn
        (s := Q ∩ Ici z₀.1 ×ˢ univ) fun w hw => ⟨⟨sub_nonneg.2 hw.2.1,
          (le_abs_self _).trans (hcoord w hw.1).1⟩, abs_le.1 (hcoord w hw.1).2⟩)).congr
        fun w _ => ?_
      simp [doubledMap]
    · refine (contDiff_snd.comp_contDiffOn (hsm.comp (flipS.contDiff.comp
        (contDiff_id.sub (contDiff_const (c := z₀)))).contDiffOn
          (s := Q ∩ Iic z₀.1 ×ˢ univ) fun w hw => ?_)
        ).congr fun w _ => ?_
      · obtain ⟨hw1, hw2⟩ := hcoord w hw.1
        have hle : w.1 ≤ z₀.1 := hw.2.1
        have hw1' := (abs_le.1 hw1).1
        have hw2' := abs_le.1 hw2
        simp only [Function.comp_apply, id, flipS_apply, Prod.fst_sub, Prod.snd_sub]
        exact ⟨⟨by linarith, by linarith⟩, hw2'⟩
      · have hfl : ∀ x : ℝ × ℝ, flipS (flipS x) = x := fun x => by
          ext <;> simp [flipS_apply]
        simp [doubledMap, hfl]
  have hQ0 : Q ∈ 𝓝 z₀ := ball_mem_nhds _ (lt_min hr hr')
  refine ⟨hQsm.contDiffAt hQ0, ?_⟩
  have hF : ContinuousAt (fun w => fderiv ℝ u w (1, 0) +
      C (w, u w) (fderiv ℝ u w (0, 1))) z₀ := by
    have hD1 := (hQsm.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt hQ0
    have hCc : ContinuousAt (fun w => C (w, u w)) z₀ := by
      refine ContinuousOn.continuousAt ?_ hQ0
      exact hC₁.continuousOn.comp (continuousOn_id.prodMk hQsm.continuousOn) fun w hw =>
        ⟨hIS w (hQr w hw), ball_subset_closedBall (hin w (hQr w hw))⟩
    exact (hD1.clm_apply continuousAt_const).add
      (hCc.clm_apply (hD1.clm_apply continuousAt_const))
  have hzero : ∀ᶠ w in 𝓝[≠] z₀, fderiv ℝ u w (1, 0) + C (w, u w) (fderiv ℝ u w (0, 1)) = 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hQ0, self_mem_nhdsWithin] with w hw hw'
    exact (hC w (hQr w hw) hw').2
  have h := tendsto_nhds_unique (hF.tendsto.mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ)))
    (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
  simpa [hu] using h

/-- **Removal of an isolated singularity.**  A solution on a punctured neighbourhood of a point of
the closed strip, with values in a compact set and finite energy near the point, extends over the
point. -/
theorem IsStripSolution.exists_isStripSolution_update [FiniteDimensional ℝ E]
    (hT : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J) (hD : IsOpen D)
    (hz : z₀ ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) (hv : IsStripSolution T₀ T₁ (J i) (D \ {z₀}) v)
    {K : Set X} (hK : IsCompact K)
    (hvK : ∀ w ∈ (D \ {z₀}) ∩ Icc (0 : ℝ) 1 ×ˢ univ, v w ∈ K) {r : ℝ} (hr : 0 < r)
    (hE : ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z₀ r,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≠ ⊤) :
    ∃ q, IsStripSolution T₀ T₁ (J i) D (Function.update v z₀ q) := by
  classical
  obtain ⟨q, hlim⟩ := hv.exists_tendsto_puncture hT hJ hD hz hK hvK hr hE
  refine ⟨q, ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set v' := Function.update v z₀ q with hv'
  have hev : ∀ w, w ≠ z₀ → v' =ᶠ[𝓝 w] v := fun w hne => by
    filter_upwards [isOpen_ne.mem_nhds hne] with p hp
    exact Function.update_of_ne hp _ _
  -- the value at a puncture on an edge
  have hqT : ∀ T : Set X, IsClosed T → (z₀.1 = 0 ∨ z₀.1 = 1) →
      (∀ t, ((z₀.1, t) : ℝ × ℝ) ∈ D \ {z₀} → v (z₀.1, t) ∈ T) → q ∈ T := by
    intro T hTc hz01 hvT
    have hγ : Tendsto (fun t => ((z₀.1, t) : ℝ × ℝ)) (𝓝[≠] z₀.2) (𝓝[(D ∩ S) \ {z₀}] z₀) := by
      have h : Tendsto (fun t => ((z₀.1, t) : ℝ × ℝ)) (𝓝[≠] z₀.2) (𝓝 z₀) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have hg : Continuous fun t : ℝ => ((z₀.1, t) : ℝ × ℝ) := by fun_prop
        exact hg.tendsto z₀.2
      refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
      filter_upwards [h.eventually (hD.mem_nhds hz.1), self_mem_nhdsWithin] with t ht ht'
      exact ⟨⟨ht, hz.2.1, mem_univ _⟩, fun he => ht' (congrArg Prod.snd he)⟩
    refine hTc.mem_of_tendsto (hlim.comp hγ) ?_
    filter_upwards [hγ.eventually self_mem_nhdsWithin] with t ht
    exact hvT t ⟨ht.1.1, ht.2⟩
  have hedge0 : z₀.1 = 0 → q ∈ T₀ := fun h => hqT T₀ hT.isClosed_zero (Or.inl h) fun t ht => by
    rw [h] at ht ⊢
    exact hv.edge_zero t ht
  have hedge1 : z₀.1 = 1 → q ∈ T₁ := fun h => hqT T₁ hT.isClosed_one (Or.inr h) fun t ht => by
    rw [h] at ht ⊢
    exact hv.edge_one t ht
  have hzeta : z₀ = (z₀.1, z₀.2) := rfl
  -- smoothness at the puncture, in some chart
  obtain ⟨φ, hφ, hqs, hsm⟩ : ∃ φ : OpenPartialHomeomorph X E,
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X ∧ q ∈ φ.source ∧
        ContDiffWithinAt ℝ ∞ (φ ∘ v') S z₀ := by
    obtain ⟨h0, h1⟩ := hz.2.1
    rcases eq_or_lt_of_le h0 with e0 | e0
    · have hq0 := hedge0 e0.symm
      obtain ⟨φ, L, hqs, -, hstr⟩ := hT.straight_zero q hq0
      obtain ⟨C, hC⟩ := hJ.totallyReal_zero φ L hstr {φ q}
        (singleton_subset_iff.2 (φ.map_source hqs)) isCompact_singleton
      refine ⟨φ, hstr.1, hqs, hv.contDiffWithinAt_update_edge hJ hD hz hlim hstr.1 hqs
        (Or.inl ⟨e0.symm, rfl⟩) ((hstr.2 q hqs).1 hq0) (fun t ht hs => ?_) ?_⟩
      · rw [← e0] at ht hs ⊢
        exact (hstr.2 _ hs).1 (hv.edge_zero t ht)
      · refine fun y => eq_zero_of_totallyReal_bound (C := C) ?_
        rw [hzeta, ← e0]
        exact hC i z₀.2 _ rfl ((hstr.2 q hqs).1 hq0)
    rcases eq_or_lt_of_le h1 with e1 | e1
    · have hq1 := hedge1 e1
      obtain ⟨φ, L, hqs, -, hstr⟩ := hT.straight_one q hq1
      obtain ⟨C, hC⟩ := hJ.totallyReal_one φ L hstr {φ q}
        (singleton_subset_iff.2 (φ.map_source hqs)) isCompact_singleton
      refine ⟨φ, hstr.1, hqs, hv.contDiffWithinAt_update_edge hJ hD hz hlim hstr.1 hqs
        (Or.inr ⟨e1, rfl⟩) ((hstr.2 q hqs).1 hq1) (fun t ht hs => ?_) ?_⟩
      · rw [e1] at ht hs ⊢
        exact (hstr.2 _ hs).1 (hv.edge_one t ht)
      · refine fun y => eq_zero_of_totallyReal_bound (C := C) ?_
        rw [hzeta, e1]
        exact hC i z₀.2 _ rfl ((hstr.2 q hqs).1 hq1)
    · exact ⟨chartAt E q, IsManifold.chart_mem_maximalAtlas q, mem_chart_source E q,
        (hv.contDiffAt_update_interior hJ hD hz.1 ⟨⟨e0, e1⟩, mem_univ _⟩ hlim
          (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source E q)).1.contDiffWithinAt⟩
  have hcont : ContinuousWithinAt v' (D ∩ S) z₀ := continuousWithinAt_update_same.2 hlim
  have hz0v : v' z₀ = q := Function.update_self _ _ _
  have hMz : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v' (D ∩ S) z₀ := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (φ.symm ∘ (φ ∘ v')) (D ∩ S) z₀ :=
      ContMDiffAt.comp_contMDiffWithinAt z₀
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source (hz0v.symm ▸ hqs :))))
        (contMDiffWithinAt_iff_contDiffWithinAt.2 (hsm.mono inter_subset_right))
    refine h1.congr_of_eventuallyEq ?_ (φ.left_inv (hz0v.symm ▸ hqs :)).symm
    filter_upwards [hcont.preimage_mem_nhdsWithin
      (φ.open_source.mem_nhds (hz0v.symm ▸ hqs :))] with w hw
    exact (φ.left_inv hw).symm
  refine ⟨hD, fun w hw => ?_, fun w hw => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases eq_or_ne w z₀ with rfl | hne
    · exact hMz
    · refine ((hv.contMDiffOn w ⟨⟨hw.1, hne⟩, hw.2⟩).mono_of_mem_nhdsWithin ?_
        ).congr_of_eventuallyEq (nhdsWithin_le_nhds (hev w hne)) (Function.update_of_ne hne _ _)
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (hv.isOpen.mem_nhds ⟨hw.1, hne⟩))
        (mem_of_superset self_mem_nhdsWithin inter_subset_right)
  · rcases eq_or_ne w z₀ with rfl | hne
    · obtain ⟨-, heq⟩ := hv.contDiffAt_update_interior hJ hD hw.1 hw.2 hlim
        (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source E q)
      refine equation_of_fderiv_comp (IsManifold.chart_mem_maximalAtlas q)
        ((hMz.contMDiffAt (inter_mem (hD.mem_nhds hw.1) (Icc_prod_univ_mem_nhds hw.2))
          ).mdifferentiableAt (by simp)) (by rw [hz0v]; exact mem_chart_source E q) ?_
      rw [hz0v]
      exact heq
    · have h := hv.equation w ⟨⟨hw.1, hne⟩, hw.2⟩
      have key : ∀ x : X, x = v w → ∀ d₁ d₂ : E,
          d₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v w (1, 0) →
          d₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v w (0, 1) → d₁ + (show E from J i w x d₂) = 0 := by
        rintro x rfl d₁ d₂ rfl rfl
        exact h
      have hd := (hev w hne).mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, E))
      exact key (v' w) (Function.update_of_ne hne _ _) _ _
        (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L (1, 0)) hd)
        (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L (0, 1)) hd)
  · rcases eq_or_ne ((0, t) : ℝ × ℝ) z₀ with he | hne
    · rw [hv', he, Function.update_self]
      exact hedge0 (congrArg Prod.fst he).symm
    · rw [hv', Function.update_of_ne hne]
      exact hv.edge_zero t ⟨ht, hne⟩
  · rcases eq_or_ne ((1, t) : ℝ × ℝ) z₀ with he | hne
    · rw [hv', he, Function.update_self]
      exact hedge1 (congrArg Prod.fst he).symm
    · rw [hv', Function.update_of_ne hne]
      exact hv.edge_one t ⟨ht, hne⟩

end FloerAnalysis
