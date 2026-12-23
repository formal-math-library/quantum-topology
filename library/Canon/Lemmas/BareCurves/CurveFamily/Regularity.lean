/-
Solutions of Cauchy-Riemann equations with parameters are smooth.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.SolutionFamily
import Canon.Lemmas.BareCurves.CurveFamily.Map
import Canon.Lemmas.FloerAnalysis.LP.HalfPlaneEstimate

/-!
# Families of solutions are smooth

A smooth family of solutions in the Banach space is a smooth family of functions on the surface.

## Main result

* `BareCurves.exists_contMDiffOn_inclusion`: families of solutions are smooth up to the boundary.
-/

open Filter MeasureTheory Metric Set SkeinCount
open HolomorphicDisc (IsSolutionFamily)
open scoped BoundedContinuousFunction Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace BareCurves

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : ℕ}

theorem discCoord_eq_coord {x : S} {t : ℂ} (ht : t ∈ patchSet x) (h0 : 0 ≤ t.re) :
    discCoord x t = coord x (patch x t) := by
  have h1 : discCoord x t ∈ region x := by
    rw [region, mem_preimage, planeCoord_symm_discCoord]
    exact patch_aux ht h0
  rw [← param_discCoord, coord_param h1]

/-- Each point has a half disc on which the cut-off function is one. -/
theorem exists_patchDisc [CompactSpace S] (p : S) : ∃ (x : Centre S) (K : Set ℂ),
    p ∈ (extChartAt (𝓡∂ 2) x.1).source ∧ IsOpen K ∧ K ⊆ patchSet x.1 ∧ patchInv x.1 p ∈ K ∧
      ∀ t ∈ K, 0 ≤ t.re → t ∈ discPiece x.1 ∧ bump x.1 (patch x.1 t) = 1 := by
  obtain ⟨x, hx, h1⟩ := (exists_centres S).choose_spec p
  have h2 : p ∈ tsupport (bump x) := subset_tsupport _ (by simp [h1.self_of_nhds])
  have h3 := patchInv_mem h2
  have h4 : ContinuousAt (patch x) (patchInv x p) :=
    (continuousOn_patch x).continuousAt ((isOpen_patchSet x).mem_nhds h3)
  have h5 := patch_patchInv ((bump x).tsupport_subset_extChartAt_source h2)
  have h6 : ∀ᶠ t in 𝓝 (patchInv x p), bump x (patch x t) = 1 := h4.eventually (by rwa [h5])
  obtain ⟨K, hK, hKo, hpK⟩ := _root_.eventually_nhds_iff.1
    (h6.and ((isOpen_patchSet x).mem_nhds h3))
  refine ⟨⟨x, hx⟩, K, (bump x).tsupport_subset_extChartAt_source h2, hKo, fun t ht => (hK t ht).2,
    hpK, fun t ht h0 => ⟨⟨patch x t, ?_, ?_⟩, (hK t ht).1⟩⟩
  · exact subset_tsupport _ (by
      rw [Function.mem_support, (hK t ht).1]
      exact one_ne_zero)
  · exact (discCoord_eq_coord (hK t ht).2 h0).symm

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {Q : Type} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {ρ r : ℝ} {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)} (h : IsCurveFamily ρ j J b)
  [CompactSpace S] {q : X → Q} {u : X → MapSpace S n} (hr : 0 < r) (hrρ : r ≤ ρ)
  (hq : ContDiffOn ℝ ∞ q (ball 0 r)) (hu : ContDiffOn ℝ ∞ u (ball 0 r)) (hq0 : q 0 = 0)
  (hu0 : u 0 = 0) (hs : ∀ x ∈ ball 0 r, (q x, u x) ∈ smallPairs S n Q ρ)
  (he : ∀ x ∈ ball 0 r, ∀ i : Centre S, discMap i j J b (q x, u x) = 0)
include h hr hrρ hq hu hq0 hu0 hs he

/-- The solutions in a half disc. -/
theorem isSolutionFamily_disc {σ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hσ : ∀ v : Fin n → ℂ, (∀ k, (v k).im = 0) → σ v = v) {x : Centre S} {K : Set ℂ} (hK : IsOpen K)
    (hKx : K ⊆ patchSet x.1)
    (hK1 : ∀ t ∈ K, 0 ≤ t.re → t ∈ discPiece x.1 ∧ bump x.1 (patch x.1 t) = 1) :
    IsSolutionFamily σ K r (fun y : X × ℂ × (Fin n → ℂ) => discSymbol x.1 j J b (q y.1, y.2))
      (fun y => discValue x.1 (u y)) fun y => discDeriv x (u y) where
  isOpen := hK
  subset_ball := hKx.trans inter_subset_left
  pos := hr
  contDiffOn_coefficient := (contDiffOn_discSymbol h x.1).comp ((hq.comp contDiffOn_fst fun y hy =>
    hy.1).prodMk contDiffOn_snd) fun y hy => ⟨mem_ball_zero_iff.2 (hs y.1 hy.1).1, hy.2.1,
      ball_subset_ball hrρ hy.2.2⟩
  coefficient_zero t ht h0 a := by
    rw [hq0, discSymbol, discCutoff_eq_one (hK1 t ht h0).1, one_smul]
    exact patchSymbol_zero h x.1 (hKx ht) h0 a 0
  contDiffOn_map := (discValue x.1).contDiff.comp_contDiffOn hu
  contDiffOn_deriv := (discDeriv x).contDiff.comp_contDiffOn hu
  map_zero := by simp only [hu0, map_zero]
  deriv_zero := by simp only [hu0, map_zero]
  isEdgeMap y _ := isEdgeMap_disc x hσ hK1 (u y)
  equation y hy := by
    filter_upwards [coeFn_discMap h x (hs y hy).1 (hs y hy).2,
      Lp.coeFn_zero (Fin n → ℂ) 4 (volume : Measure ℂ)] with t h1 h2 ht h0
    obtain ⟨h3, h4⟩ := hK1 t ht h0
    rw [he y hy, h2, indicator_of_mem h3, h4] at h1
    rw [discSymbol, discCutoff_eq_one h3, one_smul, discValue_apply, discCutoff_eq_one h3, one_smul]
    exact h1.symm

/-- The solutions are smooth near each point, and solve the equation inside. -/
theorem eventually_contMDiffAt_inclusion [CompleteSpace X] (p₀ : S) : ∀ᶠ z : X × S in 𝓝 (0, p₀),
    ContMDiffAt (𝓘(ℝ, X).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun z : X × S => inclusion S n (u z.1) z.2) z ∧ (z.2 ∈ (𝓡∂ 2).interior S → ∀ v,
        familyTerm (j (q z.1)) (J (q z.1)) (b (q z.1)) (inclusion S n (u z.1)) z.2 v = 0) := by
  obtain ⟨x, K, hp₀, hK, hKx, hpK, hK1⟩ := exists_patchDisc p₀
  obtain ⟨σ, hσn, hσI, hσ⟩ := FloerAnalysis.LP.exists_conj_pi n
  have hS := isSolutionFamily_disc h hr hrρ hq hu hq0 hu0 hs he (fun v hv => (hσ v).2 hv) hK hKx hK1
  obtain ⟨r₁, hr₁, hζ⟩ := hS.exists_contDiffOn hσn hσI hpK (patchInv_re_nonneg x.1 p₀)
  let V : Set S := (extChartAt (𝓡∂ 2) x.1).source ∩
    patchInv x.1 ⁻¹' (ball (patchInv x.1 p₀) r₁ ∩ K)
  have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (fun p hp => (contMDiffAt_patchInv hp).continuousAt.continuousWithinAt)
      (isOpen_extChartAt_source x.1) (isOpen_ball.inter hK)
  have hpV : p₀ ∈ V := ⟨hp₀, mem_ball_self hr₁, hpK⟩
  have hF (y : X) (p : S) (hp : p ∈ V) :
      inclusion S n (u y) p = discValue x.1 (u y) (patchInv x.1 p) := by
    rw [discValue_apply, discCutoff_eq_one (hK1 _ hp.2.2 (patchInv_re_nonneg _ _)).1, one_smul,
      patch_patchInv hp.1]
  have h2 : ContMDiffOn (𝓘(ℝ, X).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun z : X × S => inclusion S n (u z.1) z.2) (ball 0 r₁ ×ˢ V) := by
    refine (hζ.contMDiffOn.comp (f := fun z : X × S => (z.1, patchInv x.1 z.2)) (fun z hz =>
      ContMDiffWithinAt.prodMk_space contMDiffWithinAt_fst ((contMDiffAt_patchInv hz.2.1).comp z
        contMDiffAt_snd).contMDiffWithinAt) fun z hz =>
          ⟨hz.1, hz.2.2.1, patchInv_re_nonneg _ _⟩).congr fun z hz => hF z.1 z.2 hz.2
  have h3 (z : X × S) (hz : z ∈ ball 0 r₁ ×ˢ V) :=
    h2.contMDiffAt ((isOpen_ball.prod hV).mem_nhds hz)
  have h4 : ∀ᶠ z : X × S in 𝓝 (0, p₀), IsUnit (J (q z.1) (patch x.1 (patchInv x.1 z.2),
      inclusion S n (u z.1) z.2) + patchTurn x.1 (j (q z.1)) (patchInv x.1 z.2) 1 •
        ContinuousLinearMap.id ℝ (Fin n → ℂ)) := by
    have e0 : ContinuousAt (fun z : X × S => patchInv x.1 z.2) (0, p₀) :=
      ContinuousAt.comp (f := Prod.snd) (g := patchInv x.1) (contMDiffAt_patchInv hp₀).continuousAt
        continuousAt_snd
    have e1 : ContinuousAt (fun z : X × S => (q z.1, patchInv x.1 z.2, inclusion S n (u z.1) z.2))
        (0, p₀) := (ContinuousAt.comp (f := Prod.fst) (g := q)
      (hq.continuousOn.continuousAt (ball_mem_nhds _ hr)) continuousAt_fst).prodMk
        (e0.prodMk (h3 (0, p₀) ⟨mem_ball_self hr₁, hpV⟩).continuousAt)
    have e2 := e1.tendsto
    rw [hq0, hu0, map_zero] at e2
    exact (tendsto_nhdsWithin_iff.2 ⟨e2, .of_forall fun z => patchInv_re_nonneg _ _⟩).eventually
      (eventually_isUnit_patchTurn h x.1 (hKx hpK) (patchInv_re_nonneg x.1 p₀))
  have h5 : ∀ᶠ y in 𝓝 (0 : X), ‖inclusion S n (u y)‖ < r :=
    ((inclusion S n).continuous.continuousAt.comp (hu.continuousOn.continuousAt
      (ball_mem_nhds 0 hr))).norm.eventually_lt continuousAt_const (by simpa [hu0] using hr)
  filter_upwards [(isOpen_ball.prod hV).mem_nhds (x := ((0 : X), p₀)) ⟨mem_ball_self hr₁, hpV⟩,
    h4, continuousAt_fst.eventually h5,
    continuousAt_fst.preimage_mem_nhds (ball_mem_nhds (0 : X) hr)] with z hz e1 e2 e3
  refine ⟨h3 z hz, fun hi v => ?_⟩
  have ht := hKx hz.2.2.2
  have hzp := patch_patchInv hz.2.1
  have ht0 : 0 < (patchInv x.1 z.2).re := by
    refine lt_of_le_of_ne (patchInv_re_nonneg _ _) fun h0 => ?_
    have h6 := patch_mem_boundary ht h0.symm
    rw [hzp, ← ModelWithCorners.compl_interior] at h6
    exact h6 hi
  let U : Set ℂ := (ball (patchInv x.1 p₀) r₁ ∩ K) ∩ {t | 0 < t.re}
  have hU : IsOpen U :=
    (isOpen_ball.inter hK).inter (isOpen_lt continuous_const Complex.continuous_re)
  have h6 := hS.eq_zero_of_contDiffOn e3
    (fun t => mem_ball_zero_iff.2 (((discValue x.1 (u z.1)).norm_coe_le_norm t).trans_lt
      ((norm_discValue_le _ _).trans_lt e2))) hU (fun t ht => ⟨ht.1.2, le_of_lt ht.2⟩)
        (hζ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht =>
          ⟨hz.1, ht.1.1, (show 0 < t.re from ht.2).le⟩) ⟨hz.2.2, ht0⟩
  have h7 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (inclusion S n (u z.1))
      (patch x.1 (patchInv x.1 z.2)) := by
    rw [hzp]
    exact ((h3 z hz).comp z.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (inclusion S n (u z.1)) (patch x.1 (patchInv x.1 z.2))
  have h8 : fderiv ℝ (discValue x.1 (u z.1)) (patchInv x.1 z.2) =
      d ∘L patchVector x.1 (patchInv x.1 z.2) := by
    have h9 : HasFDerivAt (inclusion S n (u z.1) ∘ patch x.1)
        (d ∘L patchVector x.1 (patchInv x.1 z.2)) (patchInv x.1 z.2) :=
      (h7.hasMFDerivAt.comp _ (hasMFDerivAt_patch ht ht0)).hasFDerivAt
    refine (h9.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [eventually_discCutoff_eq_one (hK1 _ hz.2.2.2 ht0.le).1] with t h10
    rw [discValue_apply, h10, one_smul]
    rfl
  have h9 := hK1 _ hz.2.2.2 ht0.le
  rw [discSymbol, discCutoff_eq_one h9.1, one_smul, discValue_apply, discCutoff_eq_one h9.1,
    one_smul] at h6
  have h10 := familyTerm_eq_zero h x.1 ht ht0.le (mem_ball_zero_iff.2 (hs _ e3).1)
    (mem_ball_zero_iff.2 (((inclusion S n (u z.1)).norm_coe_le_norm _).trans_lt (hs _ e3).2)) (by
      rw [hzp] at e1 ⊢
      exact e1) rfl h8 h6 v
  rwa [hzp] at h10

/-- **Families of solutions are smooth.** -/
theorem exists_contMDiffOn_inclusion [CompleteSpace X] : ∃ r' > 0, r' ≤ r ∧
    ContMDiffOn (𝓘(ℝ, X).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun z : X × S => inclusion S n (u z.1) z.2) (ball 0 r' ×ˢ univ) ∧
    ∀ y ∈ ball (0 : X) r', ∀ p v,
      familyTerm (j (q y)) (J (q y)) (b (q y)) (inclusion S n (u y)) p v = 0 := by
  let P (y : X) (p : S) : Prop := ContMDiffAt (𝓘(ℝ, X).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
    (fun z : X × S => inclusion S n (u z.1) z.2) (y, p) ∧ (p ∈ (𝓡∂ 2).interior S → ∀ v,
      familyTerm (j (q y)) (J (q y)) (b (q y)) (inclusion S n (u y)) p v = 0)
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (isCompact_univ.eventually_forall_of_forall_eventually (P := P) fun p _ =>
      eventually_contMDiffAt_inclusion h hr hrρ hq hu hq0 hu0 hs he p)
  have h2 {y : X} (hy : y ∈ ball 0 (min r r₁)) (p : S) :=
    h1 y (ball_subset_ball (min_le_right _ _) hy) p (mem_univ p)
  refine ⟨min r r₁, lt_min hr hr₁, min_le_left _ _, fun z hz => (h2 hz.1 z.2).1.contMDiffWithinAt,
    fun y hy p v => ?_⟩
  have h3 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ (inclusion S n (u y)) := fun p =>
    (h2 hy p).1.comp p (contMDiffAt_const.prodMk contMDiffAt_id)
  have h4 := hs y (ball_subset_ball (min_le_left _ _) hy)
  have h5 := (contMDiff_familyTerm h (mem_ball_zero_iff.2 h4.1) h3 fun p => mem_ball_zero_iff.2
    (((inclusion S n (u y)).norm_coe_le_norm p).trans_lt h4.2)).continuous
  have h6 : Dense {w : TangentBundle (𝓡∂ 2) S | w.1 ∈ (𝓡∂ 2).interior S} :=
    ((𝓡∂ 2).dense_interior (M := S)).preimage (FiberBundle.isOpenMap_proj
      (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2) (M := S)))
  exact h6.induction (P := fun w : TangentBundle (𝓡∂ 2) S =>
    familyTerm (j (q y)) (J (q y)) (b (q y)) (inclusion S n (u y)) w.1 w.2 = 0)
      (fun w hw => (h2 hy w.1).2 hw w.2) (isClosed_eq h5 continuous_const) ⟨p, v⟩

end BareCurves
