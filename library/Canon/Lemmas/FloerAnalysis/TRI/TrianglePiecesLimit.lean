/-
Compactness of the pieces of the spaces of triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.SolutionLimit
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEquicontinuity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleOfCharts
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieces
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSubsequence
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Compactness of the pieces of triangles

For families `P n` over the triangle whose coefficients converge to those of `P'`, holomorphic
triangles of `P n` in the piece of level `K` subconverge uniformly on the closed disc to a
holomorphic triangle of `P'` in the same piece.  The bound on the gradient leaves little energy
in small discs away from the puncture, which gives bounds on all derivatives there, and the
bounds on the distances hold the three vertices.

## Main results

* `FloerAnalysis.IsPieceTriangle.lintegral_small`: little energy in small discs.
* `FloerAnalysis.exists_subseq_pieceTriangle`: compactness of a piece.
-/

open Set Filter Metric Complex MeasureTheory Topology
open HeegaardFloer (strip diskExtension stripMap stripInv)
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : X → W} {x y v : X} {K : ℝ}

/-- In a piece the gradient is at most `K / c` where the weight is at least `c`. -/
theorem IsPieceTriangle.norm_fderiv_le_div {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsPieceTriangle e x y v K u) (hK : 0 < K) {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (hcp : c ≤ punctureWeight p) :
    ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ K / c := by
  rw [le_div_iff₀ hc, mul_comm]
  refine (mul_le_mul_of_nonneg_right hcp (norm_nonneg _)).trans ((hu.norm_fderiv_le p hp).trans ?_)
  refine (mul_le_of_le_one_right (mul_nonneg hK.le
    (Real.rpow_nonneg (punctureWeight_pos hp.2).le _)) (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hK.le))).trans ?_
  exact mul_le_of_le_one_right hK.le (Real.rpow_le_one (punctureWeight_pos hp.2).le
    (punctureWeight_le_one p) (by positivity))

/-- The triangles of a piece have little energy in small discs inside a domain that misses the
puncture. -/
theorem IsPieceTriangle.lintegral_small {ι : Type*} {u : ι → C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ i, IsPieceTriangle e x y v K (u i)) (hK : 0 < K) {D : Set (ℝ × ℝ)}
    (hD : (0 : ℝ × ℝ) ∉ D) {η : ℝ} (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r, closedBall z δ ⊆ D →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm 1 (diskExtension (u i))) w‖ ^ 2) ≤
          ENNReal.ofReal η := by
  set c := min (δ / 2) 1 with hc
  have hc0 : 0 < c := lt_min (half_pos hδ) one_pos
  set G := K / c
  have hden : 0 < 4 * (G ^ 2 + 1) := by positivity
  set r := min c (η / (4 * (G ^ 2 + 1))) with hr
  refine ⟨r, lt_min hc0 (div_pos hη hden), fun i z hz s hs hzD => ?_⟩
  rcases lt_or_ge s 0 with hs0 | hs0
  · simp [closedBall_eq_empty.2 hs0]
  have hz0 : δ < ‖z‖ := not_le.1 fun h => hD (hzD (by
    rwa [mem_closedBall, dist_comm, dist_zero_right]))
  have hsc : s ≤ δ / 2 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hbound : ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z s,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm 1 (diskExtension (u i))) w‖ ^ 2) ≤
        ENNReal.ofReal (G ^ 2) := fun w hw => by
    have hwn : δ / 2 ≤ ‖w‖ := by
      have h1 := norm_le_norm_add_norm_sub' z w
      have h2 : ‖z - w‖ ≤ s := by rw [← dist_eq_norm]; exact mem_closedBall'.1 hw.2
      linarith
    have hwS : w ∈ triangleStrip :=
      ⟨⟨Ioo_subset_Icc_self hw.1.1, trivial⟩, fun h => by
        rw [mem_singleton_iff.1 h, norm_zero] at hwn; linarith⟩
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [← stripForm_eq_cornerForm, ← fderivWithin_of_mem_nhds (s := strip)
      (Icc_prod_univ_mem_nhds hw.1)]
    exact (hu i).norm_fderiv_le_div hK hc0 hwS (min_le_min_right 1 hwn)
  calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (G ^ 2) :=
        setLIntegral_mono measurable_const hbound
    _ = ENNReal.ofReal (G ^ 2) * volume (Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s) :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (G ^ 2) * volume (closedBall z.1 s ×ˢ closedBall z.2 s) := by
        gcongr
        rw [closedBall_prod_same]
        exact inter_subset_right
    _ = ENNReal.ofReal (G ^ 2 * ((2 * s) * (2 * s))) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
          Real.volume_closedBall, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_mul (sq_nonneg G)]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by
        have hs1 : s ≤ 1 := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
        have hsη : s * (4 * (G ^ 2 + 1)) ≤ η :=
          (le_div_iff₀ hden).1 (hs.trans (min_le_right _ _))
        have hss : s * s ≤ s := mul_le_of_le_one_right hs0 hs1
        calc G ^ 2 * ((2 * s) * (2 * s)) = 4 * G ^ 2 * (s * s) := by ring
          _ ≤ 4 * (G ^ 2 + 1) * s := by gcongr; linarith
          _ ≤ η := by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X] [FiniteDimensional ℝ W]
  {Tα Tβ Tγ : Set X}

/-- **Compactness of a piece.**  Holomorphic triangles of converging families in the piece of
level `K` have a subsequence that converges uniformly to a holomorphic triangle of the limit in
the same piece. -/
theorem exists_subseq_pieceTriangle (hup : IsStripTarget (E := E) Tγ Tα e)
    (hlow : IsStripTarget (E := E) Tβ Tα e) (hK : 0 < K)
    {P : ℕ → ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p}
    {P' : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p}
    (hP : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p),
      P n z p (P n z p w) = -w)
    (hP' : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p),
      P' z p (P' z p w) = -w)
    (hfamUp : IsLocalStructureFamily Tγ Tα upperDomain
      fun n (q : ℝ × ℝ) => P n (discChart 1 (q.1 + q.2 * I)))
    (hfamLow : IsLocalStructureFamily Tβ Tα lowerDomain
      fun n (q : ℝ × ℝ) => P n (discChart 1 (q.1 + q.2 * I)))
    (hlim : ∀ (p : X), ∀ z ∈ triangleStrip, ∀ c ∈ (chartAt E p).target,
      Tendsto (fun q : ℕ × E =>
          chartCoeff (chartAt E p) (fun w => P q.1 (discChart 1 (w.1 + w.2 * I))) (z, q.2))
        (atTop ×ˢ 𝓝 c)
        (𝓝 (chartCoeff (chartAt E p) (fun w => P' (discChart 1 (w.1 + w.2 * I))) (z, c))))
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hW : ∀ n, IsWhitneyTriangle Tα Tβ Tγ x y v (u n))
    (hsm : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension (u n)) puncturedTriangle)
    (heq : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension (u n)) z I =
      P n z (diskExtension (u n) z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension (u n)) z (1 : ℂ)))
    (hu : ∀ n, IsPieceTriangle e x y v K (u n)) :
    ∃ (ψ : ℕ → ℕ) (U : C(closedBall (0 : ℂ) 1, X)), StrictMono ψ ∧
      Tendsto (fun n => u (ψ n)) atTop (𝓝 U) ∧ IsWhitneyTriangle Tα Tβ Tγ x y v U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension U) puncturedTriangle ∧
      (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension U) z I =
        P' z (diskExtension U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension U) z (1 : ℂ))) ∧
      IsPieceTriangle e x y v K U := by
  classical
  have hec := hup.isClosedEmbedding.continuous
  let : MetricSpace X := hup.isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hdist : ∀ p q : X, dist p q = dist (e p) (e q) := fun _ _ => rfl
  set S : Set ℂ := {w | w.re ∈ Icc (0 : ℝ) 1}
  have hcoord : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ((p.1 : ℂ) + p.2 * I) ∈ S := fun p hp => by
    show ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1
    rw [re_coord]; exact hp.1
  have hmemT : ∀ w ∈ S, w ≠ 0 → (w.re, w.im) ∈ triangleStrip := fun w hw h0 =>
    ⟨⟨hw, trivial⟩, fun h => h0 (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))⟩
  have hup0 : (0 : ℝ × ℝ) ∉ upperDomain := by simp [upperDomain]
  have hlow0 : (0 : ℝ × ℝ) ∉ lowerDomain := by simp [lowerDomain]
  have hDT : ∀ {D : Set (ℝ × ℝ)}, (0 : ℝ × ℝ) ∉ D →
      D ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ triangleStrip := fun hD p hp =>
    ⟨hp.2, fun h => hD (mem_singleton_iff.1 h ▸ hp.1)⟩
  -- the solutions and their bounds in the two charts
  have hedge : ∀ n, (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → diskExtension (u n) z ∈ Tα) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → diskExtension (u n) z ∈ Tβ) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → diskExtension (u n) z ∈ Tγ := fun n => by
    refine ⟨fun z hz h => ?_, fun z hz h h' => ?_, fun z hz h h' => ?_⟩ <;>
      rw [StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2 hz.le)]
    exacts [(hW n).2.2.2.1 ⟨z, _⟩ hz h, (hW n).2.2.2.2.1 ⟨z, _⟩ hz h h',
      (hW n).2.2.2.2.2 ⟨z, _⟩ hz h h']
  have hsolUp := fun n =>
    isStripSolution_upper (hP n) (hsm n) (heq n) (hedge n).1 (hedge n).2.2
  have hsolLow := fun n =>
    isStripSolution_lower (hP n) (hsm n) (heq n) (hedge n).1 (hedge n).2.1
  choose! C₁ hC₁ using fun (r : ℝ) (hr : 0 < r) (k : ℕ) =>
    exists_deriv_bound_away hup hfamUp hsolUp
      (fun η hη δ hδ => IsPieceTriangle.lintegral_small hu hK hup0 hη hδ) hr k
  choose! C₂ hC₂ using fun (r : ℝ) (hr : 0 < r) (k : ℕ) =>
    exists_deriv_bound_away hlow hfamLow hsolLow
      (fun η hη δ hδ => IsPieceTriangle.lintegral_small hu hK hlow0 hη hδ) hr k
  -- a locally uniform limit off the vertices
  have hequi := equicontinuous_off_vertices hec hup.isClosedEmbedding.injective
    (u := u) (fun n => (stripForm_eq_cornerForm (u n) ▸
      (contDiffOn_comp_stripForm hup.contMDiff (hsm n)).differentiableOn (by simp)).mono
        (union_inter_distrib_right upperDomain lowerDomain _ ▸
          union_subset (hDT hup0) (hDT hlow0)))
    (fun r hr => exists_gradient_bound_away hC₁ hr)
    fun r hr => exists_gradient_bound_away hC₂ hr
  obtain ⟨φ, g, hφ, hg, hgu⟩ := exists_subseq_tendstoLocallyUniformly hequi
  set Ω : Set (closedBall (0 : ℂ) 1) := {z | (z : ℂ) ∉ triangleVertices}
  set G : closedBall (0 : ℂ) 1 → X := fun z => if h : z ∈ Ω then g ⟨z, h⟩ else x with hG
  have hGΩ : Ω.domRestrict G = g := funext fun z => by
    simp only [hG, Set.domRestrict_apply, dif_pos z.2]
    rfl
  have hGu : TendstoLocallyUniformlyOn (fun n => ⇑(u (φ n))) G atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    show TendstoLocallyUniformly _ (Ω.domRestrict G) atTop
    rw [hGΩ]
    exact hgu
  have hSball : ∀ w ∈ S, stripMap w ∈ closedBall (0 : ℂ) 1 := fun w hw =>
    mem_closedBall_zero_iff.2 (HeegaardFloer.norm_stripMap_le hw.1 hw.2)
  set f : ℂ → X := fun w =>
    if h : stripMap w ∈ closedBall (0 : ℂ) 1 then G ⟨_, h⟩ else x with hf
  have hfpt : ∀ w ∈ S, w ≠ 0 →
      Tendsto (fun n => diskExtension (u (φ n)) (stripMap w)) atTop (𝓝 (f w)) := fun w hw h0 => by
    simp only [hf, dif_pos (hSball w hw), StripDisc.diskExtension_apply (hSball w hw)]
    exact hGu.tendsto_at (stripMap_notMem_vertices hw h0)
  have hfc : ContinuousOn f (S \ {0}) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ w : ↥(S \ {0}), (⟨stripMap w, hSball _ w.2.1⟩ : closedBall (0 : ℂ) 1) ∈ Ω :=
      fun w => stripMap_notMem_vertices w.2.1 w.2.2
    have hc : Continuous fun w : ↥(S \ {0}) => stripMap w :=
      continuous_iff_continuousAt.2 fun w => (StripDisc.contDiffAt_stripMap (n := 0)
        (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero w.2.1.1 w.2.1.2)).continuousAt.comp
          continuous_subtype_val.continuousAt
    refine (hg.comp ((hc.subtype_mk fun w => hSball _ w.2.1).subtype_mk hmem)).congr fun w => ?_
    simp only [Set.domRestrict_apply, hf, dif_pos (hSball _ w.2.1), hG,
      dif_pos (hmem w)]
    rfl
  -- the bounds hold the three ends uniformly in the index
  have hform : ∀ n, ∀ w : ℂ, diskExtension (u n) (stripMap w) = stripForm (u n) (w.re, w.im) :=
    fun n w => by simp [stripForm]
  have hend : ∀ {l : Filter ℂ} {b : ℂ → ℝ} {c : X}, Tendsto b l (𝓝 0) →
      (∀ᶠ w in l, w ∈ S ∧ w ≠ 0 ∧
        ∀ n, dist (e (stripForm (u n) (w.re, w.im))) (e c) ≤ b w) →
      Tendsto f l (𝓝 c) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ w in l, ∀ n, dist c (diskExtension (u n) (stripMap w)) < ε := by
    intro l b c hb hbd
    refine ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) (hbd.mono fun w hw => ?_) hb), fun ε hε => ?_⟩
    · exact le_of_tendsto ((hfpt w hw.1 hw.2.1).dist tendsto_const_nhds)
        (Eventually.of_forall fun n => by rw [hdist, hform]; exact hw.2.2 (φ n))
    · filter_upwards [hbd, hb.eventually_lt_const hε] with w hw hw' n
      rw [dist_comm, hdist, hform]
      exact (hw.2.2 n).trans_lt hw'
  set lx := comap im atBot ⊓ 𝓟 S
  set lv := comap im atTop ⊓ 𝓟 S
  set ly := 𝓝[S \ {0}] (0 : ℂ)
  have him : Tendsto im lx atBot ∧ Tendsto im lv atTop :=
    ⟨tendsto_comap.mono_left inf_le_left, tendsto_comap.mono_left inf_le_left⟩
  have hne : ∀ w : ℂ, w.im ≠ 0 → w ≠ 0 := fun w h h0 => h (by simp [h0])
  have hexp : Tendsto (fun a : ℝ => K * Real.exp (a / K)) atBot (𝓝 0) := by
    simpa using
      (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const hK)).const_mul K
  obtain ⟨hfx, hnx⟩ := hend (l := lx) (c := x) (b := fun w => K * Real.exp (w.im / K))
    (hexp.comp him.1) (by
    filter_upwards [inf_le_right (a := comap im atBot) (mem_principal_self S),
      him.1.eventually (eventually_lt_atBot 0)] with w hw hw'
    exact ⟨hw, hne w hw'.ne, fun n => (hu n).dist_left_le _ (hmemT w hw (hne w hw'.ne)) hw'.le⟩)
  obtain ⟨hfv, hnv⟩ := hend (l := lv) (c := v) (b := fun w => K * Real.exp (-w.im / K))
    (hexp.comp (tendsto_neg_atTop_atBot.comp him.2)) (by
    filter_upwards [inf_le_right (a := comap im atTop) (mem_principal_self S),
      him.2.eventually (eventually_gt_atTop 0)] with w hw hw'
    exact ⟨hw, hne w hw'.ne', fun n => (hu n).dist_right_le _ (hmemT w hw (hne w hw'.ne')) hw'.le⟩)
  obtain ⟨hfy, hny⟩ := hend (l := ly) (c := y)
    (b := fun w => K * punctureWeight (w.re, w.im) ^ (1 / K)) (by
    have h : Continuous fun w : ℂ => K * punctureWeight (w.re, w.im) ^ (1 / K) :=
      continuous_const.mul (((continuous_re.prodMk continuous_im).norm.min continuous_const)
        |>.rpow_const fun _ => Or.inr (by positivity))
    simpa [punctureWeight, Real.zero_rpow, hK.ne'] using
      (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := S \ {0}))) (by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ⟨hw.1, hw.2, fun n => (hu n).dist_corner_le _ (hmemT w hw.1 hw.2)⟩)
  -- the limit map
  obtain ⟨U, hUx, hUy, hUv, hUf⟩ := exists_continuousMap_of_ends hfc hfx hfv hfy
  have hUpt : ∀ z : closedBall (0 : ℂ) 1,
      Tendsto (fun n => u (φ n) z) atTop (𝓝 (U z)) := by
    intro z
    by_cases h1 : (z : ℂ) = -I
    · simpa only [hUx z h1, fun n => (hW (φ n)).1 z h1] using tendsto_const_nhds
    by_cases h2 : (z : ℂ) = -1
    · simpa only [hUy z h2, fun n => (hW (φ n)).2.1 z h2] using tendsto_const_nhds
    by_cases h3 : (z : ℂ) = I
    · simpa only [hUv z h3, fun n => (hW (φ n)).2.2.1 z h3] using tendsto_const_nhds
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hrt := stripMap_stripInv_of_ne hz h1 h3
    have h := hfpt (stripInv z) (re_stripInv_mem hz h1 h3) fun h => h2 (by
      rw [← hrt, h, stripMap_zero_eq])
    rw [hUf z h1 h2 h3]
    simpa only [hrt, StripDisc.diskExtension_apply z.2] using h
  have hUp : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      Tendsto (fun n => stripForm (u (φ n)) p) atTop (𝓝 (stripForm U p)) := fun p hp => by
    simp only [stripForm, StripDisc.diskExtension_apply (hSball _ (hcoord p hp))]
    exact hUpt _
  -- uniform convergence
  have hU : Tendsto (fun n => u (φ n)) atTop (𝓝 U) := by
    refine ContinuousMap.tendsto_iff_tendstoUniformly.2 ?_
    refine tendstoUniformly_of_compl_finite U.continuous (P := Ωᶜ) ?_ (fun A hA hd => ?_)
      fun p hp o ho => ?_
    · refine (Finite.preimage Subtype.val_injective.injOn
        (toFinite ({-I, -1, I} : Set ℂ))).subset fun z hz => ?_
      exact not_not.1 hz
    · have hAΩ : A ⊆ Ω := fun z hz => not_not.1 (disjoint_left.1 hd hz)
      refine ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).1
        (hGu.mono hAΩ)).congr_right fun z hz => ?_
      exact tendsto_nhds_unique (hGu.tendsto_at (hAΩ hz)) (hUpt z)
    obtain ⟨ε, hε, ho'⟩ := Metric.mem_uniformity_dist.1 ho
    have hev : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1 \ {(p : ℂ)}] (p : ℂ),
        ∀ n, dist (U p) (diskExtension (u n) w) < ε := by
      have hother : ∀ b : ℂ, ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1 \ {(p : ℂ)}] (p : ℂ), w ≠ b :=
        fun b => by
        by_cases h : (p : ℂ) = b
        · filter_upwards [self_mem_nhdsWithin] with w hw using h ▸ hw.2
        · exact nhdsWithin_le_nhds (eventually_ne_nhds h)
      have hstrip : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1 \ {(p : ℂ)}] (p : ℂ),
          stripInv w ∈ S \ {0} ∧ stripMap (stripInv w) = w := by
        filter_upwards [self_mem_nhdsWithin, hother (-I), hother (-1), hother I] with w hw h1 h2 h3
        have hw' := mem_closedBall_zero_iff.1 hw.1
        refine ⟨⟨re_stripInv_mem hw' h1 h3, fun h => h2 ?_⟩, stripMap_stripInv_of_ne hw' h1 h3⟩
        rw [← stripMap_stripInv_of_ne hw' h1 h3, mem_singleton_iff.1 h, stripMap_zero_eq]
      have hS' : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1 \ {(p : ℂ)}] (p : ℂ), stripInv w ∈ S :=
        hstrip.mono fun w hw => hw.1.1
      have hgen : ∀ {l : Filter ℂ} {c : X},
          (∀ ε > (0 : ℝ), ∀ᶠ w in l, ∀ n, dist c (diskExtension (u n) (stripMap w)) < ε) →
          Tendsto stripInv (𝓝[closedBall (0 : ℂ) 1 \ {(p : ℂ)}] (p : ℂ)) l → U p = c →
          ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1 \ {(p : ℂ)}] (p : ℂ),
            ∀ n, dist (U p) (diskExtension (u n) w) < ε := by
        intro l c hl ht hc
        filter_upwards [ht.eventually (hl ε hε), hstrip] with w hw hw' n
        rw [hc]
        simpa only [hw'.2] using hw n
      rcases not_not.1 hp with h | h | h
      · refine hgen hnx (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 hS'⟩) (hUx p h)
        have ht := tendsto_stripInv_inv_mul_atBot one_ne_zero
        simp only [inv_one, one_mul] at ht
        rw [h]
        exact ht.mono_left (nhdsWithin_mono _ (sdiff_subset_compl _ _))
      · refine hgen hny (tendsto_nhdsWithin_iff.2 ⟨?_, hstrip.mono fun w hw => hw.1⟩) (hUy p h)
        have hmem : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 \ {-I, I} :=
          ⟨by simp, by simp [Complex.ext_iff]⟩
        have ht := (continuousOn_stripInv (-1) hmem).tendsto
        rw [← stripMap_zero_eq, stripInv_stripMap (by simp), stripMap_zero_eq] at ht
        rw [h]
        refine ht.mono_left (nhdsWithin_le_iff.2 ?_)
        rw [← h]
        filter_upwards [self_mem_nhdsWithin, hother (-I), hother I] with w hw h1 h3
        exact ⟨hw.1, by simp [h1, h3]⟩
      · refine hgen hnv (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 hS'⟩) (hUv p h)
        have ht := tendsto_stripInv_inv_mul_atTop one_ne_zero
        rw [h]
        simpa [Function.comp_def] using ht
    have hpm : ∀ n, u n p = U p := fun n => by
      rcases not_not.1 hp with h | h | h
      exacts [((hW n).1 p h).trans (hUx p h).symm, ((hW n).2.1 p h).trans (hUy p h).symm,
        ((hW n).2.2.1 p h).trans (hUv p h).symm]
    refine ⟨{z | ∀ n, dist (U p) (u n z) < ε}, ?_, Eventually.of_forall fun n z hz => ho' (hz _)⟩
    obtain ⟨O, hO, hOp⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hO] with z hz n
    by_cases hzp : z = p
    · simpa [hzp, hpm] using hε
    · simpa only [StripDisc.diskExtension_apply z.2] using
        hOp ⟨hz, z.2, fun h => hzp (Subtype.ext h)⟩ n
  -- the limit solves the equation
  have hmk : ∀ {T₀ T₁ : Set X} {D : Set (ℝ × ℝ)}, (0 : ℝ × ℝ) ∉ D →
      ∀ (T : IsStripTarget (E := E) T₀ T₁ e), IsOpen D →
      (∀ n, IsStripSolution T₀ T₁ (fun q => P n (discChart 1 (q.1 + q.2 * I))) D
        (cornerForm 1 (diskExtension (u n)))) → ∀ C : ℝ → ℕ → ℝ,
      (∀ r > (0 : ℝ), ∀ k, ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
        ‖iteratedFDerivWithin ℝ k (e ∘ cornerForm 1 (diskExtension (u n)))
          (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C r k) →
      IsStripSolution T₀ T₁ (fun q => P' (discChart 1 (q.1 + q.2 * I))) D
          (cornerForm 1 (diskExtension U)) ∧
        ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
          Tendsto (fun n => fderiv ℝ (e ∘ stripForm (u (φ n))) z) atTop
            (𝓝 (fderiv ℝ (e ∘ stripForm U) z)) := by
    intro T₀ T₁ D hD T hDo hsol C hC
    simp only [stripForm_eq_cornerForm]
    obtain ⟨h₁, -, h₂⟩ := isStripSolution_of_tendsto_bounded T
      (J := fun n q => P (φ n) (discChart 1 (q.1 + q.2 * I)))
      (v := fun n => cornerForm 1 (diskExtension (u (φ n))))
      (fun p z hz hzD c hc => (hlim p z (hDT hD ⟨hzD, hz⟩) c hc).comp
        ((hφ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd))
      hDo (fun n => hsol (φ n)) (fun r hr k n => hC r hr k (φ n))
      fun z hz => by simpa only [stripForm_eq_cornerForm] using hUp z hz.2
    exact ⟨h₁, h₂⟩
  obtain ⟨hSup, hder⟩ := hmk hup0 hup isOpen_upperDomain hsolUp C₁ hC₁
  obtain ⟨hSlow, -⟩ := hmk hlow0 hlow isOpen_lowerDomain hsolLow C₂ hC₂
  have hUsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension U) puncturedTriangle :=
    contMDiffOn_of_cornerForm hSup hSlow
  refine ⟨φ, U, hφ, hU, ⟨hUx, hUy, hUv,
    fun z hz h => hup.isClosed_one.mem_of_tendsto (hUpt z)
      (Eventually.of_forall fun n => (hW _).2.2.2.1 z hz h),
    fun z hz h h' => hlow.isClosed_zero.mem_of_tendsto (hUpt z)
      (Eventually.of_forall fun n => (hW _).2.2.2.2.1 z hz h h'),
    fun z hz h h' => hup.isClosed_zero.mem_of_tendsto (hUpt z)
      (Eventually.of_forall fun n => (hW _).2.2.2.2.2 z hz h h')⟩, hUsm,
    fun z hz => mfderiv_I_eq_of_cornerForm hP' hSup hz, ?_⟩
  -- the piece
  have hd : ∀ p ∈ triangleStrip, ∀ (c : X) (b : ℝ),
      (∀ n, dist (e (stripForm (u n) p)) (e c) ≤ b) → dist (e (stripForm U p)) (e c) ≤ b :=
    fun p hp c b h => le_of_tendsto
      (((hec.tendsto _).comp (hUp p hp.1)).dist tendsto_const_nhds)
      (Eventually.of_forall fun n => h _)
  refine ⟨fun p hp => ?_, fun p hp ht => hd p hp x _ fun n => (hu n).dist_left_le p hp ht,
    fun p hp ht => hd p hp v _ fun n => (hu n).dist_right_le p hp ht,
    fun p hp => hd p hp y _ fun n => (hu n).dist_corner_le p hp⟩
  set A : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ
  have hAT : A ⊆ triangleStrip := fun q hq => ⟨⟨Ioo_subset_Icc_self hq.1, trivial⟩,
    fun h => absurd (mem_singleton_iff.1 h ▸ hq.1.1 : (0 : ℝ) < (0 : ℝ × ℝ).1) (lt_irrefl _)⟩
  have hcl : p ∈ closure A := by
    rw [closure_prod_eq, closure_Ioo zero_lt_one.ne, closure_univ]
    exact ⟨hp.1.1, trivial⟩
  have hT : UniqueDiffOn ℝ triangleStrip :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter isClosed_singleton.isOpen_compl
  have heqd : EqOn (fderivWithin ℝ (e ∘ stripForm U) strip)
      (fderivWithin ℝ (e ∘ stripForm U) triangleStrip) triangleStrip :=
    fun q hq => (fderivWithin_inter (isClosed_singleton.isOpen_compl.mem_nhds hq.2)).symm
  have hweight : Continuous fun q : ℝ × ℝ => punctureWeight q :=
    continuous_norm.min continuous_const
  have hc1 : ContinuousOn (fun q => punctureWeight q * ‖fderivWithin ℝ (e ∘ stripForm U) strip q‖)
      triangleStrip :=
    hweight.continuousOn.mul (((contDiffOn_comp_stripForm hup.contMDiff hUsm).continuousOn_fderivWithin
      hT (by simp)).congr heqd).norm
  have hc2 : Continuous fun q : ℝ × ℝ =>
      K * punctureWeight q ^ (1 / K) * Real.exp (-|q.2| / K) :=
    (continuous_const.mul (hweight.rpow_const fun _ => Or.inr (by positivity))).mul
      (by fun_prop)
  refine ((hc1 p hp).mono hAT).closure_le hcl hc2.continuousWithinAt fun q hq => ?_
  rw [fderivWithin_of_mem_nhds (s := strip) (Icc_prod_univ_mem_nhds hq)]
  refine le_of_tendsto ((hder q ⟨Or.inl hq.1.1, hq⟩).norm.const_mul (punctureWeight q))
    (Eventually.of_forall fun n => ?_)
  rw [← fderivWithin_of_mem_nhds (s := strip) (Icc_prod_univ_mem_nhds hq)]
  exact (hu (φ n)).norm_fderiv_le q (hAT hq)

end FloerAnalysis
