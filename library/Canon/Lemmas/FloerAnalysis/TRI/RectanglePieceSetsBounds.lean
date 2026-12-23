/-
What the bounds of a piece of rectangles give uniformly in the rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFramedGauge
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePieceSets
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePieces
import Canon.Lemmas.FloerAnalysis.TRI.RectangleStrip
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSubsequence

/-!
# Uniform consequences of the bounds of a piece of rectangles

The gradient of a rectangle in a piece is bounded at each distance from the two punctures,
uniformly in the rectangle and in the height, so there is little energy in small discs there; and
rectangles of a piece are uniformly close to their vertices near the vertices of a limit height.

## Main results

* `FloerAnalysis.exists_gradient_bound_of_isPieceRectangle`: the gradient away from the punctures.
* `FloerAnalysis.IsPieceRectangle.lintegral_small`: little energy in small discs.
* `FloerAnalysis.exists_nhds_dist_vertex_lt`: uniform closeness to the vertices.
-/

open Set Filter Metric Complex MeasureTheory Topology
open HeegaardFloer (strip diskExtension stripMap stripInv stripMap_ne_neg_I)
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : X → W} {x y z v : X} {K : ℝ}

/-- The derivative of the coordinate at the origin is bounded on the compact sets of the strip
that miss it. -/
theorem exists_fderiv_cornerCoord_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, δ ≤ ‖q‖ →
      ‖fderiv ℝ cornerCoord q‖ ≤ L := by
  set A : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ {q | δ ≤ ‖q‖}
  have hA : IsCompact A :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const continuous_norm)
  have hAT : A ⊆ triangleStrip := fun q hq => ⟨⟨hq.1.1, trivial⟩, fun h0 => by
    have := hq.2
    rw [mem_ofPred_eq, mem_singleton_iff.1 h0, norm_zero] at this
    linarith⟩
  have hT : UniqueDiffOn ℝ triangleStrip :=
    TR.uniqueDiffOn_strip.inter isClosed_singleton.isOpen_compl
  obtain ⟨L, hL⟩ := hA.exists_bound_of_continuousOn
    ((contDiffOn_cornerCoord.continuousOn_fderivWithin hT (by simp)).mono hAT)
  refine ⟨max L 0, le_max_right _ _, fun q hq hn => ?_⟩
  have hmem : triangleStrip ∈ 𝓝 q := inter_mem (Icc_prod_univ_mem_nhds ⟨hq.1, mem_univ _⟩)
    (isClosed_singleton.isOpen_compl.mem_nhds fun h0 => by
      rw [mem_singleton_iff.1 h0, norm_zero] at hn
      linarith)
  rw [← fderivWithin_of_mem_nhds hmem]
  exact (hL q ⟨⟨Ioo_subset_Icc_self hq.1, hq.2⟩, hn⟩).trans (le_max_left _ _)

/-- **The gradient away from the punctures** of the rectangles of a piece is bounded at each
distance from the punctures, uniformly in the rectangle and its height. -/
theorem exists_gradient_bound_of_isPieceRectangle (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ℝ, ∀ (h : ℝ) (u : C(closedBall (0 : ℂ) 1, X)), 1 / 5 ≤ h →
      ContDiffOn ℝ ∞ (e ∘ stripForm u) (rectangleStrip h) → IsPieceRectangle e x y z v h K u →
      ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (∀ c ∈ ({0, h} : Finset ℝ), δ ≤ ‖w + (0, -c)‖) →
        ‖fderiv ℝ (e ∘ stripForm u) w‖ ≤ G := by
  obtain ⟨L, hL0, hL⟩ := exists_fderiv_cornerCoord_bound hδ
  refine ⟨max K (K * L), fun h u hh hsm hu w hw hfar => ?_⟩
  have hC : IsSpaced ({0, h} : Finset ℝ) := isSpaced_pair hh
  rw [rectangleStrip_eq] at hsm
  have hopen : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ) := fun p hp =>
    rectangleStrip_eq h ▸ (mem_rectangleStrip (s := p.1) (t := p.2)).2
      ⟨Ioo_subset_Icc_self hp.1, fun h0 => absurd h0 hp.1.1.ne'⟩
  have hwP := hopen w hw
  have hexp : ∀ {t : ℝ}, t ≤ 0 → K * Real.exp (t / K) ≤ K := fun {t} ht =>
    mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ht hK.le))
  by_cases hmain : ∀ c ∈ ({0, h} : Finset ℝ), 1 / 512 < cornerSize c (equivRealProdCLM.symm w)
  · rw [← fderivWithin_of_mem_nhds (s := strip) (Icc_prod_univ_mem_nhds hw)]
    refine ((hu.norm_fderiv_le w (rectangleStrip_eq h ▸ hwP) hmain).trans ?_).trans
      (le_max_left _ _)
    exact hexp (neg_nonpos.2 (abs_nonneg _))
  simp only [not_forall, not_lt, exists_prop] at hmain
  obtain ⟨c, hc, hsz⟩ := hmain
  set Y := holoMap (cornerMap c) w
  obtain ⟨hY1, hYe, -, -, -⟩ := Punctured.cornerMap_near hC hc hwP
  have hYdeep : Real.exp (2 * π * Y.2) ≤ 1 / 16 := hYe.trans_le (hsz.trans (by norm_num))
  have hY0 : Y.2 < 0 := neg_of_exp_le hYdeep
  have hq : w + (0, -c) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    refine ⟨by simpa using hw.1, ?_⟩
    have := abs_lt.1 (abs_sub_lt_of_cornerSize_lt (hsz.trans_lt (by norm_num)))
    simp [equivRealProdCLM_symm_apply] at this
    constructor <;> simp <;> linarith [this.1, this.2]
  have hqT : w + (0, -c) ∈ triangleStrip := ⟨⟨Ioo_subset_Icc_self hq.1, trivial⟩,
    fun h0 => hq.1.1.ne' (congrArg Prod.fst (mem_singleton_iff.1 h0))⟩
  -- the form in the coordinate at the puncture
  set g : ℝ × ℝ → W := fun q => e (stripForm u (holoMap (cornerInv c) q))
  have hYint : Y ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    refine ⟨?_, mem_univ _⟩
    have := mapsTo_cornerMap (c := c) (show equivRealProdCLM.symm w ∈ complexStrip by
      show (equivRealProdCLM.symm w).re ∈ Ioo (0 : ℝ) 1
      simpa [equivRealProdCLM_symm_apply] using hw.1)
    simpa [Y, holoMap, equivRealProdCLM_apply, complexStrip] using this
  have hinv := Punctured.cornerInv_mem hC hc (y := Y) ⟨hY1, trivial⟩
    (hYdeep.trans_lt (by norm_num))
  have hgd : DifferentiableAt ℝ g Y := by
    refine DifferentiableAt.comp (g := e ∘ stripForm u) Y ?_
      ((Punctured.contDiffAt_cornerInv (c := c) hY0 (n := ∞)).differentiableAt (by simp))
    rw [(Punctured.cornerMap_near hC hc hwP).2.2.2.1]
    exact ((hsm.contDiffWithinAt hwP).contDiffAt (mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw) hopen)).differentiableAt (by simp)
  have hκd : HasFDerivAt (holoMap (cornerMap c)) (fderiv ℝ cornerCoord (w + (0, -c))) w := by
    have h1 : DifferentiableAt ℝ cornerCoord (w + (0, -c)) :=
      ((contDiffOn_cornerCoord.contDiffWithinAt hqT).contDiffAt (inter_mem
        (Icc_prod_univ_mem_nhds ⟨hq.1, mem_univ _⟩)
        (isClosed_singleton.isOpen_compl.mem_nhds hqT.2))).differentiableAt (by simp)
    refine (hasFDerivAt_comp_add_right _ |>.2 h1.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun p => ?_)
    rw [← cornerCoordAt_eq]
    rfl
  have hf : HasFDerivAt (e ∘ stripForm u)
      ((fderiv ℝ g Y).comp (fderiv ℝ cornerCoord (w + (0, -c)))) w := by
    refine (hgd.hasFDerivAt.comp w hκd).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hw] with p hp
    simp only [Function.comp_apply, g]
    rw [(Punctured.cornerMap_near hC hc (hopen p hp)).2.2.2.1]
  rw [hf.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul ?_
    (hL _ hq (hfar c hc)) (norm_nonneg _) hK.le).trans (le_max_right _ _))
  rw [← fderivWithin_of_mem_nhds (s := strip) (Icc_prod_univ_mem_nhds hYint)]
  exact (hu.norm_fderiv_corner_le c hc Y ⟨hY1, trivial⟩ hYdeep).trans (hexp hY0.le)

/-- **Little energy in small discs.**  The rectangles of a piece have little energy in small discs
inside a domain that misses their punctures. -/
theorem IsPieceRectangle.lintegral_small {ι : Type*} {h : ι → ℝ}
    {u : ι → C(closedBall (0 : ℂ) 1, X)} (hh : ∀ i, 1 / 5 ≤ h i)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (e ∘ stripForm (u i)) (rectangleStrip (h i)))
    (hu : ∀ i, IsPieceRectangle e x y z v (h i) K (u i)) (hK : 0 < K) {D : Set (ℝ × ℝ)}
    (hD : ∀ i, (0 : ℝ × ℝ) ∉ D ∧ ((0, h i) : ℝ × ℝ) ∉ D) {η : ℝ} (hη : 0 < η) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r, closedBall z δ ⊆ D →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm 1 (diskExtension (u i))) w‖ ^ 2) ≤
          ENNReal.ofReal η := by
  obtain ⟨G, hG⟩ := exists_gradient_bound_of_isPieceRectangle (e := e) (x := x) (y := y) (z := z)
    (v := v) hK (half_pos hδ)
  have hden : 0 < 4 * (G ^ 2 + 1) := by positivity
  set r := min (min (δ / 2) 1) (η / (4 * (G ^ 2 + 1)))
  refine ⟨r, lt_min (lt_min (half_pos hδ) one_pos) (div_pos hη hden),
    fun i z hz s hs hzD => ?_⟩
  rcases lt_or_ge s 0 with hs0 | hs0
  · simp [closedBall_eq_empty.2 hs0]
  have hsδ : s ≤ δ / 2 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hbound : ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z s,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm 1 (diskExtension (u i))) w‖ ^ 2) ≤
        ENNReal.ofReal (G ^ 2) := fun w hw => by
    rw [← stripForm_eq_cornerForm]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (hG _ _ (hh i) (hsm i) (hu i) w hw.1 fun c hc => ?_) 2)
    have hp : ((0, c) : ℝ × ℝ) ∉ D := by
      rcases Finset.mem_insert.1 hc with rfl | hc'
      · exact (hD i).1
      · exact Finset.mem_singleton.1 hc' ▸ (hD i).2
    have hz0 : δ < dist ((0, c) : ℝ × ℝ) z := not_le.1 fun hd => hp (hzD hd)
    have := dist_triangle ((0, c) : ℝ × ℝ) w z
    have e1 : ‖w + (0, -c)‖ = dist ((0, c) : ℝ × ℝ) w := by
      rw [dist_comm, dist_eq_norm]
      congr 1
      ext <;> simp
      ring
    linarith [mem_closedBall.1 hw.2]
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
        calc G ^ 2 * ((2 * s) * (2 * s)) = 4 * G ^ 2 * (s * s) := by ring
          _ ≤ 4 * (G ^ 2 + 1) * s := by
            gcongr
            · linarith
            · exact mul_le_of_le_one_right hs0 hs1
          _ ≤ η := by linarith)

/-! ### Near the vertices -/

/-- A bound decaying into an end is small far out in it. -/
theorem exists_exp_bound_lt (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t ≤ -R, K * Real.exp (t / K) < ε := by
  have h : Tendsto (fun t : ℝ => K * Real.exp (t / K)) atBot (𝓝 0) := by
    simpa using
      (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const hK)).const_mul K
  obtain ⟨R, hR⟩ := eventually_atBot.1 (h.eventually_lt_const hε)
  exact ⟨max 1 (-R), le_max_left _ _, fun t ht => hR t (by linarith [le_max_right 1 (-R)])⟩

/-- The point of the strip of a point of the disc other than the ends, and the map there. -/
theorem stripForm_stripInv (u : C(closedBall (0 : ℂ) 1, X)) {ζ : closedBall (0 : ℂ) 1}
    (h₁ : (ζ : ℂ) ≠ -I) (h₂ : (ζ : ℂ) ≠ I) :
    stripForm u ((stripInv ζ).re, (stripInv ζ).im) = u ζ := by
  rw [stripForm, re_add_im, stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 ζ.2) h₁ h₂,
    StripDisc.diskExtension_apply ζ.2]

omit [NormedSpace ℝ W] in
/-- Near a vertex on the left side rectangles of a piece are uniformly close to its value. -/
theorem exists_nhds_dist_heightPoint_lt {h c : ℕ → ℝ} {c₀ : ℝ} {q : X}
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hh : ∀ n, 1 / 5 ≤ h n)
    (hc : Tendsto c atTop (𝓝 c₀)) (hcC : ∀ n, c n ∈ ({0, h n} : Finset ℝ)) (hK : 0 < K)
    (hval : ∀ n, u n (heightPoint (c n)) = q)
    (hb : ∀ n, ∀ w ∈ strip, Real.exp (2 * π * w.2) ≤ 1 / 16 →
      dist (e (stripForm (u n) (holoMap (cornerInv (c n)) w))) (e q) ≤ K * Real.exp (w.2 / K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ 𝓝 (heightPoint c₀), ∀ᶠ n in atTop, ∀ ζ ∈ O, dist (e (u n ζ)) (e q) < ε := by
  obtain ⟨R, hR1, hR⟩ := exists_exp_bound_lt hK hε
  obtain ⟨η, hη, hdeep⟩ := exists_corner_deep R
  set p : closedBall (0 : ℂ) 1 → ℝ × ℝ := fun ζ => ((stripInv ζ).re, (stripInv ζ).im)
  have hre : ((c₀ : ℂ) * I).re ∈ Icc (0 : ℝ) 1 := by simp
  have hne : (heightPoint c₀ : ℂ) ∉ ({-I, I} : Set ℂ) := by
    rintro (h' | h')
    · exact stripMap_ne_neg_I (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hre.1 hre.2) h'
    · exact stripMap_ne_I hre (mem_singleton_iff.1 h')
  set U : Set (closedBall (0 : ℂ) 1) := {ζ | (ζ : ℂ) ∉ ({-I, I} : Set ℂ)}
  have hU : U ∈ 𝓝 (heightPoint c₀) :=
    ((Set.toFinite ({-I, I} : Set ℂ)).isClosed.isOpen_compl.preimage
      continuous_subtype_val).mem_nhds hne
  have hp₀ : p (heightPoint c₀) = (0, c₀) := by
    show ((stripInv (stripMap (c₀ * I))).re, (stripInv (stripMap (c₀ * I))).im) = _
    rw [stripInv_stripMap hre]
    simp
  have hpc : Tendsto p (𝓝 (heightPoint c₀)) (𝓝 (0, c₀)) := by
    rw [← hp₀]
    refine (ContinuousWithinAt.continuousAt ?_ hU).tendsto
    exact (continuous_re.prodMk continuous_im).continuousAt.comp_continuousWithinAt
      (ContinuousWithinAt.comp (g := stripInv) (t := closedBall (0 : ℂ) 1 \ {-I, I})
        (continuousOn_stripInv _ ⟨(heightPoint c₀).2, hne⟩)
        continuous_subtype_val.continuousWithinAt fun ζ hζ => ⟨ζ.2, hζ⟩)
  set η' := min η (1 / 10) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  refine ⟨_, inter_mem (hpc.eventually (ball_mem_nhds _ (half_pos hη'0))) hU,
    (Metric.tendsto_nhds.1 hc (η' / 2) (half_pos hη'0)).mono fun n hn ζ hζ => ?_⟩
  obtain ⟨hζp, hζU⟩ := hζ
  simp only [U, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or] at hζU
  have hpS : p ζ ∈ strip :=
    ⟨re_stripInv_mem (mem_closedBall_zero_iff.1 ζ.2) hζU.1 hζU.2, mem_univ _⟩
  have hd : dist (p ζ) (0, c n) < η' := by
    refine (dist_triangle_right _ _ ((0 : ℝ), c₀)).trans_lt ?_
    have : dist ((0 : ℝ), c n) ((0 : ℝ), c₀) = dist (c n) c₀ := by simp [Prod.dist_eq]
    linarith [show dist (p ζ) (0, c₀) < η' / 2 from hζp]
  have hback : stripForm (u n) (p ζ) = u n ζ := stripForm_stripInv (u n) hζU.1 hζU.2
  by_cases hpun : p ζ = (0, c n)
  · have : ζ = heightPoint (c n) := Subtype.ext (by
      rw [← stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 ζ.2) hζU.1 hζU.2]
      show stripMap _ = stripMap _
      congr 1
      apply Complex.ext
      · simpa [p] using congrArg Prod.fst hpun
      · simpa [p] using congrArg Prod.snd hpun)
    rw [this, hval n, dist_self]
    exact hε
  have hpP : p ζ ∈ Punctured.puncturedStrip ({0, h n} : Finset ℝ) := by
    rw [← rectangleStrip_eq]
    have : ∀ c' ∈ ({0, h n} : Finset ℝ), p ζ ≠ (0, c') := fun c' hc' he => by
      have hne' : c' ≠ c n := fun h' => hpun (h' ▸ he)
      have h5 := isSpaced_pair (hh n) c' hc' (c n) (hcC n) hne'
      rw [he, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq] at hd
      linarith [min_le_right η (1 / 10)]
    exact ⟨hpS, fun h' => by
      rcases h' with h' | h'
      · exact this 0 (Finset.mem_insert_self _ _) h'
      · exact this (h n) (by simp) (mem_singleton_iff.1 h')⟩
  obtain ⟨hw1, -, -, hwi, -⟩ := Punctured.cornerMap_near (isSpaced_pair (hh n)) (hcC n) hpP
  have hT : p ζ + (0, -c n) ∈ triangleStrip := by
    refine ⟨⟨by simpa using hpS.1, trivial⟩, fun h0 => hpun ?_⟩
    rw [mem_singleton_iff, Prod.ext_iff] at h0
    obtain ⟨h1, h2⟩ := h0
    simp at h1 h2
    exact Prod.ext h1 (by linarith)
  have hlt : (holoMap (cornerMap (c n)) (p ζ)).2 < -R := by
    rw [← cornerCoordAt_eq]
    refine hdeep _ hT (lt_of_eq_of_lt ?_ (hd.trans_le (min_le_left _ _)))
    rw [dist_eq_norm]
    congr 1
    ext <;> simp
    ring
  have hdeep' : Real.exp (2 * π * (holoMap (cornerMap (c n)) (p ζ)).2) ≤ 1 / 16 := by
    refine (Real.exp_le_exp.2 (show _ ≤ -6 by nlinarith [Real.pi_gt_three])).trans ?_
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.exp_neg, ← Real.exp_one_pow, one_div]
    exact inv_anti₀ (by norm_num)
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6))
  have key := hb n _ ⟨hw1, trivial⟩ hdeep'
  rw [hwi, hback] at key
  exact key.trans_lt (hR _ hlt.le)

/-- **Near the vertices** rectangles of a piece of converging heights are uniformly close to
their values there. -/
theorem exists_nhds_dist_vertex_lt {h : ℕ → ℝ} {h₀ : ℝ} (hh : ∀ n, 1 / 5 ≤ h n)
    (hlim : Tendsto h atTop (𝓝 h₀)) (hK : 0 < K) {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hval : ∀ n k, u n (rectangleVertex (h n) k) = ![x, y, z, v] k)
    (hu : ∀ n, IsPieceRectangle e x y z v (h n) K (u n)) (k : Fin 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ 𝓝 (rectangleVertex h₀ k), ∀ᶠ n in atTop, ∀ ζ ∈ O,
      dist (e (u n ζ)) (e (![x, y, z, v] k)) < ε := by
  obtain ⟨R, hR1, hR⟩ := exists_exp_bound_lt hK hε
  have hends : ∀ (a : ℂ) (k : Fin 4) (F : Filter ℝ), (∀ b : ℝ, (rectangleVertex b k : ℂ) = a) →
      Tendsto (fun w => (stripInv w).im) (𝓝[closedBall (0 : ℂ) 1 \ {a}] a) F → (a = -I ∨ a = I) →
      (∀ᶠ t in F, ∀ n, ∀ p ∈ strip, p.2 = t →
        dist (e (stripForm (u n) p)) (e (![x, y, z, v] k)) < ε) →
      ∃ O ∈ 𝓝 (rectangleVertex h₀ k), ∀ᶠ n in atTop, ∀ ζ ∈ O,
        dist (e (u n ζ)) (e (![x, y, z, v] k)) < ε := by
    intro a k F hka ht ha hF
    obtain ⟨O, hO, hOp⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (ht.eventually hF)
    have hk0 : (rectangleVertex h₀ k : ℂ) = a := hka h₀
    have hopp : ∀ b : ℂ, b ≠ a → ∀ᶠ ζ : closedBall (0 : ℂ) 1 in 𝓝 (rectangleVertex h₀ k),
        (ζ : ℂ) ≠ b := fun b hb =>
      continuous_subtype_val.continuousAt.eventually (eventually_ne_nhds (hk0 ▸ Ne.symm hb))
    have hdiff : (-I : ℂ) ≠ I := fun h' => by
      have := congrArg Complex.im h'
      norm_num at this
    obtain ⟨b, hb, hab⟩ : ∃ b : ℂ, b ≠ a ∧ ({a, b} : Set ℂ) = {-I, I} := by
      rcases ha with rfl | rfl
      exacts [⟨I, hdiff.symm, rfl⟩, ⟨-I, hdiff, pair_comm _ _⟩]
    refine ⟨_, inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds (hk0 ▸ hO))
      (hopp b hb), Eventually.of_forall fun n ζ hζ => ?_⟩
    by_cases hζa : (ζ : ℂ) = a
    · rw [show ζ = rectangleVertex (h n) k from Subtype.ext (hζa.trans (hka _).symm), hval,
        dist_self]
      exact hε
    have hne : (ζ : ℂ) ∉ ({-I, I} : Set ℂ) := by
      rw [← hab]
      simp [hζa, show (ζ : ℂ) ≠ b from hζ.2]
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have := hOp (a := (ζ : ℂ)) ⟨hζ.1, ζ.2, hζa⟩ n ((stripInv ζ).re, (stripInv ζ).im)
      ⟨re_stripInv_mem (mem_closedBall_zero_iff.1 ζ.2) hne.1 hne.2, mem_univ _⟩ rfl
    rwa [stripForm_stripInv (u n) hne.1 hne.2] at this
  fin_cases k
  · have ht := tendsto_stripInv_inv_mul_atBot one_ne_zero
    simp only [inv_one, one_mul] at ht
    refine hends (-I) 0 atBot (fun b => by simp [rectangleVertex, endVertex])
      (ht.mono_left (nhdsWithin_mono _ fun w hw => hw.2)) (Or.inl rfl)
      ((eventually_le_atBot (-R)).mono fun t hle n p hp hpt => ?_)
    subst hpt
    refine ((hu n).dist_left_le p (mem_rectangleStrip.2 ⟨hp.1, fun _ => ⟨?_, ?_⟩⟩) ?_).trans_lt
      (hR _ hle) <;> linarith [hh n]
  · exact exists_nhds_dist_heightPoint_lt hh tendsto_const_nhds (fun n => by simp) hK
      (fun n => hval n 1) (fun n => (hu n).dist_first_le) hε
  · exact exists_nhds_dist_heightPoint_lt hh hlim (fun n => by simp) hK
      (fun n => hval n 2) (fun n => (hu n).dist_second_le) hε
  · have ht := tendsto_stripInv_inv_mul_atTop one_ne_zero
    simp only [inv_one, one_mul, norm_one] at ht
    obtain ⟨H, hH⟩ := hlim.bddAbove_range
    refine hends I 3 atTop (fun b => by simp [rectangleVertex, endVertex]) ht (Or.inr rfl)
      (((eventually_ge_atTop R).and (eventually_gt_atTop H)).mono fun t hle n p hp hpt => ?_)
    subst hpt
    have hn : h n < p.2 := (hH ⟨n, rfl⟩).trans_lt hle.2
    exact ((hu n).dist_right_le p (mem_rectangleStrip.2 ⟨hp.1, fun _ => ⟨by linarith [hh n],
      hn.ne'⟩⟩) (by linarith [hh n])).trans_lt (hR _ (by linarith [hle.1]))

end FloerAnalysis
