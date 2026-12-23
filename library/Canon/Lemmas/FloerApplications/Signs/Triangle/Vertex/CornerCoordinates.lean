/-
Lemmas only: coordinates along a triangle that are one smooth family of linear maps at its puncture.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIntertwiner
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoordinates
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedStructures

/-!
# Coordinates at the middle vertex of a triangle

The coordinate at the puncture extends smoothly around the punctured strip so that deep in the
band around the end it still has the inverse `cornerInv`.  Static coordinates along a triangle are
near the puncture a family of linear maps that is smooth in the abscissa of this coordinate on the
whole line, followed by the chart at the vertex, so that they continue along a strip.

## Main results

* `FarFloer.Signs.exists_extension_cornerPoint`: the coordinate and its inverse.
* `FarFloer.Signs.exists_coordinates_corner`: the coordinates.
-/

open Set Metric Filter Complex FloerAnalysis
open scoped Manifold ContDiff Topology Real
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FarFloer.Signs

/-- The coordinate at the puncture extends smoothly around the punctured strip and there, below
height zero in a wider band, undoes `cornerInv`. -/
theorem exists_extension_cornerPoint : ∃ (U : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ), IsOpen U ∧
    FloerAnalysis.triangleStrip ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧
    EqOn g cornerCoord FloerAnalysis.triangleStrip ∧
    ∀ w : ℝ × ℝ, w.1 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) → w.2 < 0 →
      holoMap (cornerInv 0) w ∈ U ∧ g (holoMap (cornerInv 0) w) = w := by
  set q : ℝ × ℝ → ℂ := fun p => -I * (cornerExp 0 (equivRealProdCLM.symm p) - 1) with hqdef
  set g : ℝ × ℝ → ℝ × ℝ := fun p => equivRealProdCLM (1 + I / π * (log (q p) + π / 2 * I))
    with hgdef
  have hc : ContDiff ℝ ∞ q :=
    contDiff_const.mul (((by unfold cornerExp; fun_prop :
      ContDiff ℂ ∞ (cornerExp 0)).restrict_scalars ℝ |>.comp
      equivRealProdCLM.symm.contDiff).sub contDiff_const)
  refine ⟨q ⁻¹' slitPlane, g, isOpen_slitPlane.preimage hc.continuous, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_, fun w hs ht => ?_⟩
  · obtain ⟨hre, hsz⟩ := equivRealProd_symm_mem hp
    rw [mem_preimage, mem_slitPlane_iff]
    have him : 0 ≤ (cornerExp 0 (equivRealProdCLM.symm p) - 1).im := by
      simpa using im_cornerExp_nonneg hre
    rcases him.lt_or_eq with h | h
    · exact Or.inl (by simpa [q] using h)
    · refine Or.inr fun h0 => hsz ?_
      have h1 : cornerExp 0 (equivRealProdCLM.symm p) - 1 = 0 := Complex.ext (by
        simp [q] at h0 ⊢
        exact sub_eq_zero.2 (le_antisymm (sub_nonneg.1 h0.ge) (sub_nonpos.1 h0.le))) h.symm
      simp [cornerSize, h1]
  · exact (equivRealProdCLM.contDiff.contDiffAt.comp p (contDiffAt_const.add
      (contDiffAt_const.mul ((((contDiffAt_log hp).restrict_scalars ℝ).comp p
        hc.contDiffAt).add contDiffAt_const)))).contDiffWithinAt
  · obtain ⟨hr, hs⟩ := equivRealProd_symm_mem hp
    simp only [cornerCoord, holoMap, g, q, cornerMap]
    rw [← log_eq_log_neg_I_mul (by simpa using im_cornerExp_nonneg hr)
      fun h => hs (by simp [cornerSize, h])]
  · set z := equivRealProdCLM.symm w with hz
    have hre : z.re = w.1 := by simp [hz, equivRealProdCLM_symm_apply]
    have him : z.im = w.2 := by simp [hz, equivRealProdCLM_symm_apply]
    set θ : ℂ := -(π * I * z) + π / 2 * I
    have hθre : θ.re = π * w.2 := by simp [θ, him]
    have hθim : θ.im = π * (1 / 2 - w.1) := by simp [θ, hre]; ring
    have hne : cexp (-(π * I * z)) ≠ 1 := fun h => by
      have h1 := congrArg (‖·‖) h
      simp [norm_exp, him] at h1
      exact ht.not_ge h1.ge
    have hlo : -π < θ.im := by rw [hθim]; nlinarith [Real.pi_pos, hs.2]
    have hhi : θ.im < π := by rw [hθim]; nlinarith [Real.pi_pos, hs.1]
    have hq : q (holoMap (cornerInv 0) w) = cexp θ := by
      simp only [q, holoMap, ContinuousLinearEquiv.symm_apply_apply, ← hz]
      rw [cornerExp_cornerInv hne, Complex.exp_add, exp_pi_div_two_mul_I]
      ring
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, hq, mem_slitPlane_iff_arg]
      refine ⟨fun h => ?_, Complex.exp_ne_zero θ⟩
      rw [← Complex.log_im, Complex.log_exp hlo hhi.le] at h
      exact hhi.ne h
    · simp only [g]
      rw [hq, Complex.log_exp hlo hhi.le]
      have : 1 + I / (π : ℂ) * (θ + π / 2 * I) = z := by
        simp only [θ]
        field_simp
        linear_combination (2 * (1 - z)) * I_mul_I
      rw [this, hz, ContinuousLinearEquiv.apply_symm_apply]

/-- Far down in the end at the puncture, and for every abscissa, the points are near it. -/
theorem exists_norm_cornerPoint_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ s : ℝ, ‖holoMap (cornerInv 0) (s, -T)‖ < ε := by
  set F : ℂ → ℂ := fun a => log (1 - a) / (π * I) with hF
  have hc : ContinuousAt F 0 :=
    ((continuousAt_const.sub continuousAt_id).clog (by simp [one_mem_slitPlane])).div_const _
  obtain ⟨η, hη, hsmall⟩ := Metric.continuousAt_iff.1
    (equivRealProdCLM.continuous.continuousAt.comp hc) ε hε
  refine ⟨max 1 (-Real.log η / π + 1), lt_max_of_lt_left one_pos, fun s => ?_⟩
  set T := max 1 (-Real.log η / π + 1)
  have hexp : ‖cexp (-(π * I * equivRealProdCLM.symm (s, -T)))‖ < η := by
    rw [norm_exp, ← Real.exp_log hη, Real.exp_lt_exp]
    simp [equivRealProdCLM_symm_apply]
    have h1 : -Real.log η / π < T :=
      (lt_add_one _).trans_le (le_max_right _ _)
    rw [div_lt_iff₀ Real.pi_pos] at h1
    linarith
  have h := hsmall (x := cexp (-(π * I * equivRealProdCLM.symm (s, -T))))
    (by simpa [dist_zero_right] using hexp)
  simpa [F, holoMap, cornerInv, dist_eq_norm] using h

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {T : Fin 3 → Set X} {vert : Fin 3 → X} {g : ℝ × ℝ → X}
  {e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)}
  {S : Fin 3 → Fin 3 → Submodule ℝ (Fin d → ℂ)}

/-- **Coordinates at the middle vertex.**  Near the puncture they are a family of injective
linear maps, smooth on the line, at the abscissa of an extension of the coordinate there, followed
by the chart; at the ends of the unit interval the family makes the two subspaces real. -/
theorem exists_coordinates_corner (h : IsTriangleData T vert g e S)
    {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContDiff ℝ ∞ A)
    (hAinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (A s))
    (hA₁ : MapsTo (A 1) (S 2 0) (realVectors d)) (hA₀ : MapsTo (A 0) (S 2 2) (realVectors d)) :
    ∃ Ω κ Γ F O R δ ε, IsTriangleCoordinates T g e Ω κ Γ F O R δ ε ∧
      ∃ (B : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (U : Set (ℝ × ℝ)) (g' : ℝ × ℝ → ℝ × ℝ) (η : ℝ),
        ContDiff ℝ ∞ B ∧ (∀ s, Function.Injective (B s)) ∧
        MapsTo (B 1) (S 1 1) (realVectors d) ∧ MapsTo (B 0) (S 1 2) (realVectors d) ∧
        0 < η ∧ IsOpen U ∧ FloerAnalysis.triangleStrip ⊆ U ∧ ContDiffOn ℝ ∞ g' U ∧
        EqOn g' cornerCoord FloerAnalysis.triangleStrip ∧
        ∀ p ∈ U ∩ ball 0 ε, (g' p).1 ∈ Ioo (-η) (1 + η) → Γ 1 p = B (g' p).1 := by
  by_contra hG
  obtain ⟨ι, _, c, w, C, R, ε, ha⟩ := exists_triangleAtlas h.continuousOn h.map_zero h.mem_edge
    h.tendsto_bottom h.tendsto_top h.flattened h.smooth_charts h.mem_source (S := S) h.chart_edge
  obtain ⟨U, κ₂, hU, hUs, hκ₂, hκe, hinv⟩ := exists_extension_cornerPoint
  set κ : ℝ × ℝ → ℝ := fun p => (κ₂ p).1
  have hκ : ∀ p ∈ FloerAnalysis.triangleStrip, κ p = (cornerCoord p).1 :=
    fun p hp => congrArg Prod.fst (hκe hp)
  have hside : ∀ t : ℝ, t ≠ 0 → ((0, t) : ℝ × ℝ) ∈ FloerAnalysis.triangleStrip := fun t ht =>
    ⟨⟨by simp, mem_univ _⟩, by simpa [Prod.ext_iff] using ht⟩
  obtain ⟨j, hj, hjγ⟩ := h.exists_corner_copy (a := 2) (by simp [oppositeEdge]) w
  have hcl := fun a (p : ℝ × ℝ) (hp : p ∈ closedEdge a) => h.mem_closedEdge a hp
  have hw1 : w (Sum.inr 1) 0 ≠ 0 := by
    rw [(ha.region 1 0 (mem_closedBall_self ha.eps_pos.le)).1]; exact one_ne_zero
  have hend : ∀ {a}, a ≠ oppositeEdge 2 → ∀ η ∈ edgeSubspace w
      (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) a,
        η (Sum.inr 2) ∈ S 2 a := fun hne η hη =>
    mem_edgeSubspace.1 hη _ (ha.exists_weight_ne_zero hne)
  obtain ⟨Λ, Ω, δ, εΛ, -, hΛ, -⟩ := exists_triangleFrame (κ := κ) hU hUs hκ₂.fst
    (fun t ht => by rw [hκ _ (hside t ht.ne)]; exact cornerCoord_fst_lower ht)
    (fun t ht => by rw [hκ _ (hside t ht.ne')]; exact cornerCoord_fst_upper ht)
    (N := GLUA.tangentProjector (Sum.elim c e) w g) (ha.contDiffOn_tangentProjector h.contMDiffOn)
    (fun p hp v => GLUA.tangentProjector_idem ha.smooth_charts ha.tsupport_subset ha.graph_mem
      ha.sum_eq_one hp v) ha.one_le_time ha.eps_pos
    (fun p hp hR => ha.tangentProjector_eq (k := 2) hp hR)
    (fun p hp hR => ha.tangentProjector_eq (k := 0) hp hR)
    (fun p hp hn => ha.tangentProjector_eq (k := 1) hp
      (mem_closedBall_zero_iff.2 hn.le))
    (fun t => ha.mapsTo_edgeSubspace hcl 0 (by simp [closedEdge]))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 1 (by simp [closedEdge, ht]))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 2 (by simp [closedEdge, ht]))
    (L := fun s => (A s).comp (ContinuousLinearMap.proj (Sum.inr 2)))
    (hA.clm_comp contDiff_const)
    (fun s hs v hv h0 => (eq_component hv).trans (by
      rw [show v (Sum.inr 2) = 0 from (map_eq_zero_iff _ (hAinj s hs)).1 h0, _root_.map_zero]))
    (fun η hη => hA₁ (hend (by simp [oppositeEdge]) η hη))
    (fun η hη => hA₀ (hend (by simp [oppositeEdge]) η hη)) hj hjγ
    (fun v hβ hγ hv => h.corner_eq_zero hw1 v hβ hγ hv)
  obtain ⟨F, O, hF⟩ := ha.exists_coordinates_of_frame
    (fun k a hne => h.le_finrank k a hne) hκ hΛ
  -- the frame on one level of the end at the puncture
  obtain ⟨T₀, hT₀, hsmall⟩ := exists_norm_cornerPoint_lt hΛ.eps_pos
  set γ : ℝ → ℝ × ℝ := fun s => holoMap (cornerInv 0) (s, -T₀)
  have hγ : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun s =>
    ContDiffAt.comp (g := holoMap (cornerInv 0)) (f := fun s : ℝ => (s, -T₀)) s
      (contDiffAt_cornerInv (neg_lt_zero.2 hT₀)) (contDiffAt_id.prodMk contDiffAt_const)
  have hγs : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ FloerAnalysis.triangleStrip ∧ γ s ∈ Ω ∧
      cornerCoord (γ s) = (s, -T₀) := fun s hs => by
    obtain ⟨h1, h2, -⟩ := cornerInv_point (w := (s, -T₀)) hs (neg_lt_zero.2 hT₀)
    exact ⟨h1, hΛ.subset_domain h1, h2⟩
  obtain ⟨δ₁, hδ₁, hsub⟩ := GLUA.exists_Ioo_subset
    ((hΛ.isOpen.preimage hγ.continuous).inter (isOpen_Ioo (a := -(1 / 2 : ℝ)) (b := 3 / 2)))
    fun s hs => ⟨(hγs s hs).2.1, lt_of_lt_of_le (by norm_num) hs.1, hs.2.trans_lt (by norm_num)⟩
  -- a clamp into the interval of smoothness
  set r : ℝ := 2 / δ₁ + 2
  set θ : ℝ → ℝ := fun s => 1 / 2 + δ₁ / 4 * GLUA.clampTime r ((s - 1 / 2) / (δ₁ / 4))
  have hr : 0 ≤ r := by positivity
  have hθs : ContDiff ℝ ∞ θ := contDiff_const.add (contDiff_const.mul
    ((GLUA.contDiff_clampTime r).comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hθid : ∀ s ∈ Ioo (-(δ₁ / 2)) (1 + δ₁ / 2), θ s = s := fun s hs => by
    have hle : |(s - 1 / 2) / (δ₁ / 4)| ≤ r := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < δ₁ / 4 from div_pos hδ₁ zero_lt_four),
        div_le_iff₀ (div_pos hδ₁ zero_lt_four : (0 : ℝ) < δ₁ / 4)]
      have : r * (δ₁ / 4) = 1 / 2 + δ₁ / 2 := by simp only [r]; field_simp; ring
      rw [this, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    simp only [θ, (GLUA.clampTime_eq hr).1 hle]
    field_simp
    exact add_sub_cancel _ _
  have hθmem : ∀ s, θ s ∈ Ioo (-δ₁) (1 + δ₁) := fun s => by
    obtain ⟨h1, h2, -, h4, -⟩ := GLUA.clampTime_eq (t := (s - 1 / 2) / (δ₁ / 4)) hr
    have hb : |GLUA.clampTime r ((s - 1 / 2) / (δ₁ / 4))| ≤ r + 1 := by
      rw [abs_le]
      rcases le_or_gt r ((s - 1 / 2) / (δ₁ / 4)) with hc | hc
      · constructor <;> linarith [(h2 hc).1, (h2 hc).2]
      rcases le_or_gt ((s - 1 / 2) / (δ₁ / 4)) (-r) with hc' | hc'
      · constructor <;> linarith [(h4 hc').1, (h4 hc').2]
      · rw [h1 (abs_le.2 ⟨hc'.le, hc.le⟩)]
        constructor <;> linarith
    have he : δ₁ / 4 * (r + 1) = 1 / 2 + 3 * δ₁ / 4 := by simp only [r]; field_simp; ring
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    constructor <;> simp only [θ] <;> nlinarith
  set B : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s =>
    (Λ (γ (θ s))).comp (vertexComponent 1)
  have hB₁ : B 1 = (Λ (γ 1)).comp (vertexComponent 1) := by
    simp only [B, hθid 1 ⟨by linarith, lt_add_of_pos_right _ (div_pos hδ₁ zero_lt_two)⟩]
  have hB₀ : B 0 = (Λ (γ 0)).comp (vertexComponent 1) := by
    simp only [B, hθid 0
        ⟨neg_lt_zero.2 (div_pos hδ₁ zero_lt_two), add_pos zero_lt_one (div_pos hδ₁ zero_lt_two)⟩]
  -- the two ends of the level are on the two halves of the left edge
  have hedge : ∀ s, s = 0 ∨ s = 1 → ∃ t : ℝ, γ s = (0, t) ∧ (s = 1 → t < 0) ∧ (s = 0 → 0 < t) := by
    intro s hs
    obtain ⟨hm, -, hc⟩ := hγs s (by rcases hs with rfl | rfl <;> simp)
    have h0 : (γ s).1 = 0 := by
      simp only [γ, holoMap, equivRealProdCLM_apply]
      rw [re_cornerInv_eq]
      have hlt : ‖cexp (-(π * I * equivRealProdCLM.symm (s, -T₀)))‖ < 1 := by
        rw [norm_exp, Real.exp_lt_one_iff]
        simp [equivRealProdCLM_symm_apply]
        exact mul_pos Real.pi_pos hT₀
      have him : (1 - cexp (-(π * I * equivRealProdCLM.symm (s, -T₀)))).im = 0 := by
        rw [sub_im, one_im, exp_im]
        rcases hs with rfl | rfl <;> simp [equivRealProdCLM_symm_apply]
      have hre := (re_le_norm (cexp (-(π * I * equivRealProdCLM.symm (s, -T₀))))).trans hlt.le
      rw [arg_eq_zero_iff.2 ⟨by simp only [sub_re, one_re]; exact sub_nonneg.2 hre, him⟩, zero_div]
    have ht : (γ s).2 ≠ 0 := fun h' => hm.2 (Prod.ext h0 h')
    refine ⟨(γ s).2, Prod.ext h0 rfl, fun hs1 => ?_, fun hs0 => ?_⟩
    · refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) ht
      have := cornerCoord_fst_upper hlt
      rw [show ((0, (γ s).2) : ℝ × ℝ) = γ s from Prod.ext h0.symm rfl, hc] at this
      simp [hs1] at this
    · refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) ht.symm
      have := cornerCoord_fst_lower hlt
      rw [show ((0, (γ s).2) : ℝ × ℝ) = γ s from Prod.ext h0.symm rfl, hc] at this
      simp [hs0] at this
  refine hG ⟨Ω, κ, _, F, O, _, δ, _, hF, B, U, κ₂, δ₁ / 2, ?_, fun s => ?_, fun u hu => ?_,
    fun u hu => ?_, half_pos hδ₁, hU, hUs, hκ₂, hκe, fun p hp hs => ?_⟩
  · refine ContDiff.clm_comp (contDiff_iff_contDiffAt.2 fun s => ?_) contDiff_const
    exact (hΛ.contDiffOn.contDiffAt (hΛ.isOpen.mem_nhds (hsub (hθmem s)).1)).comp s
      (hγ.comp hθs).contDiffAt
  · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    simpa [vertexComponent] using congrFun (hΛ.injective_zero _ (hsmall (θ s)) _
      (endProjection_component _ u) hu) (Sum.inr 1)
  · obtain ⟨t, ht, hneg, -⟩ := hedge 1 (Or.inr rfl)
    rw [hB₁, ht]
    exact hΛ.mapsTo_lower t (hneg rfl) (component_mem_edgeSubspace hu)
  · obtain ⟨t, ht, -, hpos⟩ := hedge 0 (Or.inl rfl)
    rw [hB₀, ht]
    exact hΛ.mapsTo_upper t (hpos rfl) (component_mem_edgeSubspace hu)
  · have hs' : (κ₂ p).1 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) :=
      (hsub ⟨(neg_le_neg (half_le_self hδ₁.le)).trans_lt hs.1, hs.2.trans_le
          (add_le_add (by norm_num) (half_le_self hδ₁.le))⟩).2
    have hval : κ (γ (κ₂ p).1) = κ p := by
      simp only [κ, γ]
      rw [(hinv ((κ₂ p).1, -T₀) hs' (neg_lt_zero.2 hT₀)).2]
    show (Λ p).comp (vertexComponent 1) = B (κ₂ p).1
    simp only [B, hθid _ hs]
    rw [hΛ.static_zero p (γ (κ₂ p).1)
      ((mem_ball_zero_iff.1 hp.2).trans_le (min_le_right _ _)) (hsmall _) hval.symm]

end FarFloer.Signs

end
