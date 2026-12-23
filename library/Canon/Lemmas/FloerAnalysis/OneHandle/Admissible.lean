/-
Admissibility of the diagram of a one-handle.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.Diagram
import Canon.Lemmas.FloerAnalysis.Stab.Admissible

/-!
# Admissibility of the diagram of a one-handle

On the torus summand the two circles cut out two bigons and one further region, which holds the
disc of the sum.  Around the top the two bigons are opposite corners, so their multiplicities in
a periodic domain add up to twice that of the further region.  The further region is a region of
the old diagram, where an admissible diagram forces the multiplicity zero, so two multiplicities
without a negative one vanish.  Hence the diagram of the one-handle is admissible when the old
one is.

## Main results

* `FloerAnalysis.OneHandle.summandPoint_bigon_add`: the corner condition at the top.
* `FloerAnalysis.OneHandle.isAdmissible_oneHandleDiagram`: admissibility of the sum.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab BoundaryCoordinates HeegaardFloer AngleTorus Complex

/-- The point of the torus with the angles `θ` and `y`. -/
def summandPoint (θ y : ℝ) : AngleTorus := proj ((θ : ℂ) + (y : ℂ) * I)

/-- The two circles of the summand. -/
def summandCircles : Set AngleTorus := range torusLower ∪ range handleUpper

/-- A point of small second angle lies in the band. -/
theorem summandPoint_mem_core (θ : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    summandPoint θ y ∈ handleCore := by
  rw [summandPoint, proj_ofReal_add]
  exact ⟨y, abs_le.1 hy, rfl⟩

/-- A point with second angle just beyond the band is outside it. -/
theorem summandPoint_notMem_core (θ : ℝ) {y : ℝ} (hy : 1 < |y|) (hy' : |y| ≤ 2) :
    summandPoint θ y ∉ handleCore := by
  rw [summandPoint, proj_ofReal_add]
  rintro ⟨s, hs, he⟩
  have he' : Circle.exp s = Circle.exp y := he
  have hd : |y - s| < 2 * π := by
    have := abs_sub y s
    have := abs_le.2 hs
    linarith [Real.two_le_pi]
  have h0 := eq_zero_of_exp_eq_one (y := y - s) (by rw [Circle.exp_sub, he', div_self']) hd
  have h1 : |y| = |s| := by rw [sub_eq_zero.1 h0]
  linarith [abs_le.2 hs]

/-- A point is off the lower circle when its small second angle is not zero. -/
theorem summandPoint_notMem_lower (θ : ℝ) {y : ℝ} (hy : y ≠ 0) (hy' : |y| ≤ 1) :
    summandPoint θ y ∉ range torusLower := by
  rw [summandPoint, proj_ofReal_add]
  rintro ⟨t, ht⟩
  exact hy (eq_zero_of_exp_eq_one (congrArg Prod.snd ht).symm
    (by linarith [Real.two_le_pi]))

/-- A point is off the upper circle when its small second angle is not the height. -/
theorem summandPoint_notMem_upper {θ y : ℝ} (hy : y ≠ lensHeight θ) (hy' : |y| ≤ 1) :
    summandPoint θ y ∉ range handleUpper := by
  rw [summandPoint, proj_ofReal_add]
  rintro ⟨t, ht⟩
  obtain rfl : t = Circle.exp θ := congrArg Prod.fst ht
  have he : Circle.exp (lensHeight θ) = Circle.exp y := by
    have h := congrArg Prod.snd ht
    rw [lensHeight, ← Complex.exp_ofReal_mul_I_im θ, ← Circle.coe_exp]
    exact h
  refine hy (sub_eq_zero.1 (eq_zero_of_exp_eq_one (y := y - lensHeight θ) ?_ ?_))
  · rw [Circle.exp_sub, he, div_self']
  · have := abs_sub y (lensHeight θ)
    have := abs_lensHeight_le_one θ
    linarith [Real.two_le_pi]

/-- A point is off both circles when its small second angle is neither zero nor the height. -/
theorem summandPoint_notMem_circles {θ y : ℝ} (h0 : y ≠ 0) (h : y ≠ lensHeight θ)
    (hy' : |y| ≤ 1) : summandPoint θ y ∉ summandCircles :=
  fun hm => hm.elim (summandPoint_notMem_lower θ h0 hy') (summandPoint_notMem_upper h hy')

/-- The point depends continuously on the angles. -/
theorem continuous_summandPoint : Continuous fun q : ℝ × ℝ => summandPoint q.1 q.2 :=
  continuous_proj.comp (by fun_prop)

/-- Near zero the height is the angle. -/
theorem lensHeight_eq_self {t : ℝ} (ht : |t| ≤ 1 / 4) : lensHeight t = t := by
  simpa using lensHeight_int_mul_pi_add 0 ht

/-- The new circles miss the disc of the sum. -/
theorem summandCircles_disjoint_coord :
    Disjoint (torusCoordinates.coord 0).source (range torusLower) ∧
      Disjoint (torusCoordinates.coord 0).source (range handleUpper) :=
  ⟨disjoint_torusCoord_source_handleCore.mono_right
      (subset_union_left.trans circles_subset_handleCore),
    disjoint_torusCoord_source_handleCore.mono_right
      (subset_union_right.trans circles_subset_handleCore)⟩

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- The circles of one family of the sum, read on the old surface. -/
theorem mem_of_oldMap_mem {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus}
    (hc : (c.coord 0).target = ball 0 4)
    (hγ : Disjoint (c.coord 0).source (Manifold3.circleSet γ))
    (hδ : Disjoint (torusCoordinates.coord 0).source (range δ)) {x : D.Surface}
    (hx : x ∈ (oldMap c).source)
    (h : oldMap c x ∈ Manifold3.circleSet (modelCircles D c γ δ)) :
    x ∈ Manifold3.circleSet γ := by
  rw [Manifold3.circleSet, iUnion_range_modelCircles] at h
  rcases h with ⟨x', hx', he⟩ | h
  · refine (oldMap c).injOn ?_ hx he ▸ hx'
    rw [oldMap_source]
    exact notMem_small_disc c fun h => Set.disjoint_left.1 hγ h hx'
  · exact absurd h (oldMap_notMem_newMap_image c hx hδ hc)

/-- The circles of one family of the sum, read on the torus. -/
theorem mem_of_newMap_mem {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus}
    (hc : (c.coord 0).target = ball 0 4)
    (hγ : Disjoint (c.coord 0).source (Manifold3.circleSet γ))
    (hδ : Disjoint (torusCoordinates.coord 0).source (range δ)) {q : AngleTorus}
    (hq : q ∈ (newMap c).source)
    (h : newMap c q ∈ Manifold3.circleSet (modelCircles D c γ δ)) : q ∈ range δ := by
  rw [Manifold3.circleSet, iUnion_range_modelCircles] at h
  rcases h with ⟨x, hx, he⟩ | ⟨q', hq', he⟩
  · refine absurd hx fun hx => Set.disjoint_left.1 hγ
      (coord_of_oldMap_eq_newMap c ?_ hq he).1 hx
    rw [oldMap_source]
    exact notMem_small_disc c fun h => Set.disjoint_left.1 hγ h hx
  · refine (newMap c).injOn ?_ hq he ▸ hq'
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates fun h => Set.disjoint_left.1 hδ h hq'

/-- Near a point of the torus a periodic domain of the sum splits along the two new circles. -/
theorem exists_split_newMap {ψ : ModelSurface c → ℤ}
    (hψ : IsSplit (Manifold3.circleSet (oneHandleDiagram D c hc hdis).lower)
      (Manifold3.circleSet (oneHandleDiagram D c hc hdis).upper) ψ)
    {q : AngleTorus} (hq : q ∈ (newMap c).source) :
    ∃ U, IsOpen U ∧ q ∈ U ∧ ∃ f g : AngleTorus → ℤ,
      ContinuousOn f (U \ range torusLower) ∧ ContinuousOn g (U \ range handleUpper) ∧
        ∀ x ∈ U \ summandCircles, ψ (newMap c x) = f x + g x := by
  obtain ⟨hl, hu⟩ := summandCircles_disjoint_coord
  exact exists_split_at (newMap c)
    (fun x hx h => mem_of_newMap_mem hc (hdis.mono_right fun _ h => Or.inl (Or.inl h)) hl hx h)
    (fun x hx h => mem_of_newMap_mem hc (hdis.mono_right fun _ h => Or.inl (Or.inr h)) hu hx h)
    hψ (fun _ _ => rfl) hq

/-- A periodic domain of the sum is constant on a connected part of the torus off the new
circles. -/
theorem newMap_value_eq {ψ : ModelSurface c → ℤ}
    (hψ : IsSplit (Manifold3.circleSet (oneHandleDiagram D c hc hdis).lower)
      (Manifold3.circleSet (oneHandleDiagram D c hc hdis).upper) ψ)
    {S : Set AngleTorus} (hS : IsPreconnected S)
    (hsub : S ⊆ (newMap c).source \ summandCircles) {x y : AngleTorus} (hx : x ∈ S)
    (hy : y ∈ S) : ψ (newMap c x) = ψ (newMap c y) := by
  refine eq_of_continuousOn_of_isPreconnected (f := ψ ∘ newMap c) ?_ hS hsub hx hy
  refine hψ.continuousOn.comp ((newMap c).continuousOn.mono sdiff_subset) fun q hq h => hq.2 ?_
  rcases h with h | h
  · exact Or.inl (mem_of_newMap_mem hc (hdis.mono_right fun _ h => Or.inl (Or.inl h))
      summandCircles_disjoint_coord.1 hq.1 h)
  · exact Or.inr (mem_of_newMap_mem hc (hdis.mono_right fun _ h => Or.inl (Or.inr h))
      summandCircles_disjoint_coord.2 hq.1 h)

/-- **The corner condition at the top**: close to the top, the values of a periodic domain in the
two bigons add up to the values above and below both circles. -/
theorem summandPoint_bigon_add {ψ : ModelSurface c → ℤ}
    (hψ : IsSplit (Manifold3.circleSet (oneHandleDiagram D c hc hdis).lower)
      (Manifold3.circleSet (oneHandleDiagram D c hc hdis).upper) ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧
      ψ (newMap c (summandPoint (2 * ε) ε)) + ψ (newMap c (summandPoint (-(2 * ε)) (-ε))) =
        ψ (newMap c (summandPoint 0 ε)) + ψ (newMap c (summandPoint 0 (-ε))) := by
  have hq : handleTop ∈ (newMap c).source :=
    handleCore_subset_source c hc (circles_subset_handleCore (Or.inl crossings_mem.1.1))
  obtain ⟨U, hU, htU, f, g, hf, hg, hfg⟩ := exists_split_newMap hψ hq
  have h00 : proj 0 = handleTop := by simp [proj, handleTop]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage continuous_proj) 0
    (show proj 0 ∈ U by rwa [h00])
  set R := min r (1 / 4)
  have hR0 : 0 < R := lt_min hr (by norm_num)
  have hRle : R ≤ 1 / 4 := min_le_right _ _
  refine ⟨R / 4, by linarith, by linarith, ?_⟩
  set ε := R / 4 with hε
  have hε0 : 0 < ε := by linarith
  have hcoe : ∀ t y : ℝ, summandPoint t y = proj ((t : ℂ) + (y : ℂ) * I) := fun _ _ => rfl
  have hpt : ∀ z : ℂ, proj z = summandPoint z.re z.im := fun z => by
    rw [hcoe, re_add_im]
  have hmem : ∀ t y : ℝ, |t| + |y| < R →
      ((t : ℂ) + (y : ℂ) * I) ∈ ball (0 : ℂ) R := fun t y h => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)) h
    simp
  have hside : ∀ (k : AngleTorus → ℤ) (T : Set AngleTorus) (L : ℂ →L[ℝ] ℝ),
      ContinuousOn k (U \ T) →
      (∀ z ∈ ball (0 : ℂ) R, proj z ∈ T → L z = 0) →
      ∀ a b : ℂ, a ∈ ball (0 : ℂ) R → b ∈ ball (0 : ℂ) R → 0 < L a * L b →
        k (proj a) = k (proj b) := by
    intro k T L hk hT a b ha hb hab
    set V := ball (0 : ℂ) R ∩ {w | 0 < L w * L a}
    have hconv : Convex ℝ V := (convex_ball _ _).inter
      (convex_halfSpace_gt (f := fun w => L w * L a)
        ⟨fun x y => by simp [add_mul],
          fun x y => by rw [L.map_smul, smul_mul_assoc, smul_eq_mul]⟩ 0)
    have ha0 : L a ≠ 0 := fun h0 => by simp [h0] at hab
    refine eq_of_continuousOn_of_isPreconnected hk
      (hconv.isPreconnected.image proj continuous_proj.continuousOn) ?_
      (mem_image_of_mem _ ⟨ha, mul_self_pos.2 ha0⟩)
      (mem_image_of_mem _ ⟨hb, by simpa [mul_comm] using hab⟩)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hball (ball_subset_ball (min_le_left _ _) hw.1), fun hwT => ?_⟩
    have := hw.2
    simp [hT w hw.1 hwT] at this
  have hbd : ∀ z ∈ ball (0 : ℂ) R, |z.re| < 1 / 4 ∧ |z.im| < 1 / 4 := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    exact ⟨by linarith [Complex.abs_re_le_norm z], by linarith [Complex.abs_im_le_norm z]⟩
  have hA : ∀ z ∈ ball (0 : ℂ) R, proj z ∈ range torusLower → imCLM z = 0 := fun z hz h => by
    by_contra hne
    rw [hpt] at h
    exact summandPoint_notMem_lower z.re (y := z.im) hne (by linarith [(hbd z hz).2]) h
  have hB : ∀ z ∈ ball (0 : ℂ) R, proj z ∈ range handleUpper → (imCLM - reCLM) z = 0 :=
    fun z hz h => by
      by_contra hne
      rw [hpt] at h
      refine summandPoint_notMem_upper ?_ (by linarith [(hbd z hz).2]) h
      rw [lensHeight_eq_self (hbd z hz).1.le]
      exact fun he => hne (by simp [he])
  have habs : |ε| = ε := abs_of_pos hε0
  have habs2 : |2 * ε| = 2 * ε := abs_of_pos (by linarith)
  have hval : ∀ t y : ℝ, |t| + |y| < R → y ≠ 0 → y ≠ t →
      ψ (newMap c (summandPoint t y)) = f (summandPoint t y) + g (summandPoint t y) := by
    intro t y h hy0 hyt
    obtain ⟨ht, hy⟩ : |t| < 1 / 4 ∧ |y| < 1 / 4 := by
      constructor <;> linarith [abs_nonneg t, abs_nonneg y]
    refine hfg _ ⟨hball (ball_subset_ball (min_le_left _ _) (hmem t y h)),
      summandPoint_notMem_circles hy0 ?_ (by linarith)⟩
    rwa [lensHeight_eq_self ht.le]
  have h1 : |2 * ε| + |ε| < R := by rw [habs, habs2]; linarith
  have h2 : |-(2 * ε)| + |-ε| < R := by rw [abs_neg, abs_neg]; exact h1
  have h3 : |(0 : ℝ)| + |ε| < R := by rw [abs_zero, habs]; linarith
  have h4 : |(0 : ℝ)| + |-ε| < R := by rw [abs_neg]; exact h3
  rw [hval _ _ h1 hε0.ne' (by linarith), hval _ _ h2 (by linarith) (by linarith),
    hval _ _ h3 hε0.ne' hε0.ne', hval _ _ h4 (by linarith) (by linarith)]
  have e1 := hside f _ imCLM hf hA _ _ (hmem _ _ h1) (hmem _ _ h3) (by simp [hε0])
  have e2 := hside f _ imCLM hf hA _ _ (hmem _ _ h2) (hmem _ _ h4) (by simp [hε0])
  have e3 := hside g _ (imCLM - reCLM) hg hB _ _ (hmem _ _ h1) (hmem _ _ h4)
    (by simp; nlinarith)
  have e4 := hside g _ (imCLM - reCLM) hg hB _ _ (hmem _ _ h2) (hmem _ _ h3)
    (by simp; nlinarith)
  simp only [← hcoe] at e1 e2 e3 e4
  linarith

/-- Outside the band a periodic domain of the sum takes the value of the neck. -/
theorem newMap_value_notMem_core {ψ : ModelSurface c → ℤ}
    (hψ : IsSplit (Manifold3.circleSet (oneHandleDiagram D c hc hdis).lower)
      (Manifold3.circleSet (oneHandleDiagram D c hc hdis).upper) ψ)
    {x y : AngleTorus} (hx : x ∈ (newMap c).source) (hy : y ∈ (newMap c).source)
    (hxK : x ∉ handleCore) (hyK : y ∉ handleCore) : ψ (newMap c x) = ψ (newMap c y) := by
  have hsrc : (newMap c).source = ((torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4))ᶜ :=
    newMap_source c hc
  rw [hsrc] at hx hy
  refine newMap_value_eq hψ (isPreconnected_sdiff_disc (torusCoordinates.coord 0)
    torusCoordinates_target (by norm_num) (by norm_num) isCompact_handleCore.isClosed.isOpen_compl
    isPreconnected_compl_handleCore
    fun _ h => Set.disjoint_left.1 disjoint_torusCoord_source_handleCore h) ?_
    ⟨hxK, hx⟩ ⟨hyK, hy⟩
  exact fun q hq => ⟨hsrc ▸ hq.2, fun h => hq.1 (circles_subset_handleCore h)⟩

/-- **Periodic domains without negative values on the torus summand.**  One that vanishes on the
neck vanishes on all of the summand. -/
theorem newMap_value_eq_zero {ψ : ModelSurface c → ℤ}
    (hψ : IsSplit (Manifold3.circleSet (oneHandleDiagram D c hc hdis).lower)
      (Manifold3.circleSet (oneHandleDiagram D c hc hdis).upper) ψ)
    (hpos : ∀ q ∈ (newMap c).source \ summandCircles, 0 ≤ ψ (newMap c q))
    {y₀ : AngleTorus} (hy₀ : y₀ ∈ (newMap c).source) (hy₀K : y₀ ∉ handleCore)
    (hzero : ψ (newMap c y₀) = 0) {q : AngleTorus} (hq : q ∈ (newMap c).source \ summandCircles) :
    ψ (newMap c q) = 0 := by
  have hmem : ∀ {θ s : ℝ}, s ≠ 0 → s ≠ lensHeight θ → |s| ≤ 1 →
      summandPoint θ s ∈ (newMap c).source \ summandCircles := fun h0 h hs =>
    ⟨handleCore_subset_source c hc (summandPoint_mem_core _ hs),
      summandPoint_notMem_circles h0 h hs⟩
  have houter : ∀ (θ : ℝ) (S : Set ℝ) (s e : ℝ), IsPreconnected S → s ∈ S → e ∈ S →
      (∀ t ∈ S, t ≠ 0 ∧ t ≠ lensHeight θ ∧ |t| ≤ 1) →
      e ∈ closure {t : ℝ | 1 < |t| ∧ |t| ≤ 2} → ψ (newMap c (summandPoint θ s)) = 0 := by
    intro θ S s e hS hs he hgood hcl
    have hcont : Continuous (summandPoint θ) :=
      continuous_summandPoint.comp (continuous_const.prodMk continuous_id)
    rw [newMap_value_eq hψ (hS.image (summandPoint θ) hcont.continuousOn)
      (image_subset_iff.2 fun t ht =>
        hmem (hgood t ht).1 (hgood t ht).2.1 (hgood t ht).2.2)
      (mem_image_of_mem _ hs) (mem_image_of_mem _ he)]
    have hO : IsOpen ((newMap c).source \ summandCircles) :=
      (newMap c).open_source.sdiff ((isCompact_range
        (AngleTorus.continuous_mk continuous_id continuous_const)).union
          (isCompact_range continuous_handleUpper)).isClosed
    have hqO := hmem (hgood e he).1 (hgood e he).2.1 (hgood e he).2.2
    have := ChartedSpace.locallyConnectedSpace ℂ AngleTorus
    have hC := hO.connectedComponentIn (x := summandPoint θ e)
    obtain ⟨t, htC, ht1, ht2⟩ := mem_closure_iff_nhds.1 hcl _
      (hcont.continuousAt.preimage_mem_nhds (hC.mem_nhds (mem_connectedComponentIn hqO)))
    have htK := summandPoint_notMem_core θ ht1 ht2
    rw [newMap_value_eq hψ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn hqO) htC, ← hzero]
    exact newMap_value_notMem_core hψ (connectedComponentIn_subset _ _ htC).1 hy₀ htK hy₀K
  have hcl : ∀ e : ℝ, |e| = 1 → e ∈ closure {t : ℝ | 1 < |t| ∧ |t| ≤ 2} := fun e he => by
    refine mem_closure_of_tendsto (f := fun n : ℕ => e * (1 + 1 / ((n : ℝ) + 1)))
      (b := atTop) ?_ (Eventually.of_forall fun n => ?_)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)).const_mul e
    · have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [n.cast_nonneg (α := ℝ)]
      have hp : 0 < 1 + 1 / ((n : ℝ) + 1) := by linarith
      rw [mem_ofPred_eq, abs_mul, he, one_mul, abs_of_pos hp]
      exact ⟨by linarith, by linarith⟩
  have hup : ∀ θ s : ℝ, 0 < s → lensHeight θ < s → s ≤ 1 →
      ψ (newMap c (summandPoint θ s)) = 0 := fun θ s h0 h h1 =>
    houter θ (Icc s 1) s 1 isPreconnected_Icc (left_mem_Icc.2 h1) (right_mem_Icc.2 h1)
      (fun t ht => ⟨(h0.trans_le ht.1).ne', (h.trans_le ht.1).ne',
        abs_le.2 ⟨by linarith [ht.1], ht.2⟩⟩) (hcl 1 abs_one)
  have hdown : ∀ θ s : ℝ, s < 0 → s < lensHeight θ → -1 ≤ s →
      ψ (newMap c (summandPoint θ s)) = 0 := fun θ s h0 h h1 =>
    houter θ (Icc (-1) s) s (-1) isPreconnected_Icc (right_mem_Icc.2 h1) (left_mem_Icc.2 h1)
      (fun t ht => ⟨(ht.2.trans_lt h0).ne, (ht.2.trans_lt h).ne,
        abs_le.2 ⟨ht.1, by linarith [ht.2]⟩⟩) (hcl (-1) (by simp))
  -- the bigon over an interval on which the height has no zero
  have hbigon : ∀ a b : ℝ, (∀ t ∈ Ioo a b, lensHeight t ≠ 0) →
      ∀ t ∈ Ioo a b, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo a b, ∀ u' ∈ Ioo (0 : ℝ) 1,
        ψ (newMap c (summandPoint t (u * lensHeight t))) =
          ψ (newMap c (summandPoint t' (u' * lensHeight t'))) := by
    intro a b hne t ht u hu t' ht' u' hu'
    have hF : Continuous fun q : ℝ × ℝ => summandPoint q.1 (q.2 * lensHeight q.1) :=
      continuous_summandPoint.comp (continuous_fst.prodMk
        (continuous_snd.mul (contDiff_lensHeight.continuous.comp continuous_fst)))
    refine newMap_value_eq hψ
      ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hF.continuousOn)
      (image_subset_iff.2 fun q hq => ?_) (mem_image_of_mem _ (mk_mem_prod ht hu))
      (mem_image_of_mem _ (mk_mem_prod ht' hu'))
    have hh := hne q.1 hq.1
    refine hmem (mul_ne_zero hq.2.1.ne' hh) (fun he => hq.2.2.ne ?_) ?_
    · exact mul_right_cancel₀ hh (he.trans (one_mul _).symm)
    · rw [abs_mul, abs_of_pos hq.2.1]
      exact mul_le_one₀ hq.2.2.le (abs_nonneg _) (abs_lensHeight_le_one _)
  obtain ⟨ε, hε, hε', hsum⟩ := summandPoint_bigon_add hψ
  have hh1 : lensHeight (2 * ε) = 2 * ε :=
    lensHeight_eq_self (by rw [abs_of_pos] <;> linarith)
  have hh2 : lensHeight (-(2 * ε)) = -(2 * ε) := by rw [lensHeight_neg, hh1]
  have hh0 : lensHeight 0 = 0 := lensHeight_eq_self (by simp)
  rw [hup 0 ε hε (by rw [hh0]; exact hε) (by linarith),
    hdown 0 (-ε) (by linarith) (by rw [hh0]; linarith) (by linarith)] at hsum
  have ha := hpos _ (hmem (θ := 2 * ε) hε.ne' (by rw [hh1]; linarith)
    (by rw [abs_of_pos hε]; linarith))
  have hb := hpos _ (hmem (θ := -(2 * ε)) (neg_ne_zero.2 hε.ne') (by rw [hh2]; linarith)
    (by rw [abs_neg, abs_of_pos hε]; linarith))
  -- every point of the band
  by_cases hK : q ∈ handleCore
  swap
  · rw [← hzero]
    exact newMap_value_notMem_core hψ hq.1 hy₀ hK hy₀K
  obtain ⟨y, hy, hye⟩ := hK
  set θ := (q.1 : ℂ).arg with hθ
  have hqe : q = summandPoint θ y := by
    rw [summandPoint, proj_ofReal_add, hθ, Circle.exp_arg, hye]
    rfl
  rw [hqe]
  have hy0 : y ≠ 0 := fun h => hq.2 (Or.inl ⟨Circle.exp θ, by
    rw [hqe, h, summandPoint, proj_ofReal_add, Circle.exp_zero]; rfl⟩)
  have hyh : y ≠ lensHeight θ := fun h => hq.2 (Or.inr ⟨Circle.exp θ, by
    rw [hqe, h, handleUpper_exp]; rfl⟩)
  have hθm : -π < θ ∧ θ ≤ π := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  rcases lt_or_gt_of_ne hy0 with hyn | hyp
  · rcases lt_or_gt_of_ne hyh with h | h
    · exact hdown θ y hyn h hy.1
    · have hθn : θ < 0 := by
        by_contra hge
        rcases (Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hge) hθm.2).lt_or_eq with hs | hs
        · exact absurd (profile_pos hs) (by rw [lensHeight] at h; linarith)
        · rw [lensHeight_eq_zero_iff.2 hs.symm] at h
          linarith
      have hne : ∀ t ∈ Ioo (-π) 0, lensHeight t ≠ 0 := fun t ht hz =>
        (Real.sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1).ne (lensHeight_eq_zero_iff.1 hz)
      have hneg : lensHeight θ < 0 := h.trans hyn
      have := hbigon (-π) 0 hne θ ⟨hθm.1, hθn⟩ (y / lensHeight θ)
        ⟨div_pos_of_neg_of_neg hyn hneg, (div_lt_one_of_neg hneg).2 h⟩
        (-(2 * ε)) ⟨by linarith [Real.two_le_pi], by linarith⟩ (1 / 2) (by norm_num)
      rw [div_mul_cancel₀ _ hneg.ne, hh2, show (1 / 2 : ℝ) * -(2 * ε) = -ε by ring] at this
      rw [this]
      linarith
  · rcases lt_or_gt_of_ne hyh with h | h
    · have hθp : 0 < θ ∧ θ < π := by
        have hs : 0 < Real.sin θ := by
          by_contra hle
          rcases (not_lt.1 hle).lt_or_eq with hs | hs
          · have := profile_pos (neg_pos.2 hs)
            rw [profile_neg] at this
            rw [lensHeight] at h
            linarith
          · rw [lensHeight_eq_zero_iff.2 hs] at h
            linarith
        refine ⟨?_, lt_of_le_of_ne hθm.2 fun he => ?_⟩
        · by_contra hle
          exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hle) hθm.1.le)
            (not_le.2 hs)
        · rw [he, Real.sin_pi] at hs
          exact lt_irrefl _ hs
      have hne : ∀ t ∈ Ioo (0 : ℝ) π, lensHeight t ≠ 0 := fun t ht hz =>
        (Real.sin_pos_of_mem_Ioo ht).ne' (lensHeight_eq_zero_iff.1 hz)
      have hposh : 0 < lensHeight θ := hyp.trans h
      have := hbigon 0 π hne θ hθp (y / lensHeight θ)
        ⟨div_pos hyp hposh, (div_lt_one hposh).2 h⟩
        (2 * ε) ⟨by linarith, by linarith [Real.two_le_pi]⟩ (1 / 2) (by norm_num)
      rw [div_mul_cancel₀ _ hposh.ne', hh1, show (1 / 2 : ℝ) * (2 * ε) = ε by ring] at this
      rw [this]
      linarith
    · exact hup θ y hyp h hy.2

/-- **The diagram of a one-handle is admissible** when the old diagram is. -/
theorem isAdmissible_oneHandleDiagram (hD : D.IsAdmissible) :
    (oneHandleDiagram D c hc hdis).IsAdmissible := by
  classical
  intro ψ hψ hpos
  have : LocallyConnectedSpace (oneHandleDiagram D c hc hdis).Surface :=
    ChartedSpace.locallyConnectedSpace ℂ (ModelSurface c)
  have hsplit := isSplit_of_isPeriodicDomain
    (isClosed_iUnion_of_finite fun i => ((oneHandleDiagram D c hc hdis).isClosed_circles i).1)
    (isClosed_iUnion_of_finite fun i => ((oneHandleDiagram D c hc hdis).isClosed_circles i).2)
    (fun _ => (oneHandleDiagram D c hc hdis).exists_isCrossingChart) hψ
  obtain ⟨hdl, hdu⟩ : Disjoint (c.coord 0).source (Manifold3.circleSet D.lower) ∧
      Disjoint (c.coord 0).source (Manifold3.circleSet D.upper) :=
    ⟨hdis.mono_right fun _ h => Or.inl (Or.inl h), hdis.mono_right fun _ h => Or.inl (Or.inr h)⟩
  obtain ⟨htl, htu⟩ := summandCircles_disjoint_coord
  have hold : ∀ x ∈ (oldMap c).source,
      x ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      oldMap c x ∈ univ \ (Manifold3.circleSet (oneHandleDiagram D c hc hdis).lower ∪
        Manifold3.circleSet (oneHandleDiagram D c hc hdis).upper) := fun x hx hxc =>
    ⟨mem_univ _, fun h => hxc (h.imp (mem_of_oldMap_mem hc hdl htl hx)
      (mem_of_oldMap_mem hc hdu htu hx))⟩
  have h1 : (1 : ℂ) ∈ (c.coord 0).target := by rw [hc]; simp
  set x₀ := (c.coord 0).symm 1
  have hx₀c : x₀ ∈ (c.coord 0).source := (c.coord 0).map_target h1
  have hx₀ : x₀ ∈ (oldMap c).source := by
    rw [oldMap_source]
    rintro ⟨v, hv, he⟩
    rw [(c.coord 0).symm.injOn
      (show v ∈ (c.coord 0).target by rw [hc]; exact closedBall_subset_ball (by norm_num) hv) h1 he,
      mem_closedBall_zero_iff, norm_one] at hv
    norm_num at hv
  have hcontOld : ContinuousOn (ψ ∘ oldMap c)
      ((c.coord 0).source \ (c.coord 0).symm '' closedBall 0 (1 / 4)) := by
    refine hsplit.continuousOn.comp
      ((oldMap c).continuousOn.mono fun x hx => by rw [oldMap_source]; exact hx.2) fun x hx => ?_
    refine (hold x (by rw [oldMap_source]; exact hx.2) fun h => ?_).2
    exact h.elim (Set.disjoint_left.1 hdl hx.1) (Set.disjoint_left.1 hdu hx.1)
  have hconst : ∀ x ∈ (c.coord 0).source, x ∈ (oldMap c).source →
      ψ (oldMap c x) = ψ (oldMap c x₀) := by
    intro x hxc hx
    refine eq_of_continuousOn_of_isPreconnected hcontOld (isPreconnected_sdiff_disc (c.coord 0) hc
      (by norm_num) (by norm_num) (c.coord 0).open_source ?_ Subset.rfl) Subset.rfl
      ⟨hxc, by rw [oldMap_source] at hx; exact hx⟩ ⟨hx₀c, by rw [oldMap_source] at hx₀; exact hx₀⟩
    rw [← (c.coord 0).symm_image_target_eq_source, hc]
    exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)
  set φ : D.Surface → ℤ := fun x =>
    if x ∈ (oldMap c).source then ψ (oldMap c x) else ψ (oldMap c x₀) with hφdef
  have hφsplit : IsSplit (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper) φ := by
    intro p
    by_cases hp : p ∈ (c.coord 0).source
    · refine ⟨(c.coord 0).source, (c.coord 0).open_source, hp, fun _ => ψ (oldMap c x₀), 0,
        continuousOn_const, continuousOn_const, fun x hx => ?_⟩
      simp only [hφdef, Pi.zero_apply, add_zero]
      split_ifs with hxs
      exacts [hconst x hx.1 hxs, rfl]
    · refine exists_split_at (oldMap c) (fun x hx => mem_of_oldMap_mem hc hdl htl hx)
        (fun x hx => mem_of_oldMap_mem hc hdu htu hx) hsplit (fun x hx => if_pos hx) ?_
      rw [oldMap_source]
      exact notMem_small_disc c hp
  have hw : ∀ m, D.w m ∈ (oldMap c).source := fun m => by
    rw [oldMap_source]
    exact notMem_small_disc c fun h => Set.disjoint_left.1 hdis h (Or.inr ⟨m, rfl⟩)
  have hzero := hD φ (isPeriodicDomain_of_isSplit hφsplit (by
      rintro _ ⟨m, rfl⟩
      rw [hφdef]
      simp only [if_pos (hw m)]
      exact hψ.2.1 _ ⟨m, rfl⟩))
    fun x hx => by
      rw [hφdef]
      dsimp only
      split_ifs with hxs
      · exact hpos _ (hold x hxs hx.2)
      · exact hpos _ (hold x₀ hx₀
          fun h => h.elim (Set.disjoint_left.1 hdl hx₀c) (Set.disjoint_left.1 hdu hx₀c))
  have holdzero : ∀ x ∈ (oldMap c).source,
      x ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper → ψ (oldMap c x) = 0 :=
    fun x hx hxc => (if_pos hx).symm.trans (hzero x ⟨mem_univ _, hxc⟩)
  intro p hp
  rcases mem_oldMap_target_or c p with h | h
  · have hx := (oldMap c).map_target h
    rw [← (oldMap c).right_inv h]
    refine holdzero _ hx fun hc' => hp.2 ?_
    rw [← (oldMap c).right_inv h]
    exact hc'.imp
      (fun hm => (iUnion_range_modelCircles D c D.lower torusLower).ge
        (Or.inl (mem_image_of_mem _ hm)))
      (fun hm => (iUnion_range_modelCircles D c D.upper handleUpper).ge
        (Or.inl (mem_image_of_mem _ hm)))
  · have hnt := oldMap_mem_newMap_target c hx₀ hx₀c
    set y₀ := (newMap c).symm (oldMap c x₀)
    have hy₀ : y₀ ∈ (newMap c).source := (newMap c).map_target hnt
    have hy₀e : oldMap c x₀ = newMap c y₀ := ((newMap c).right_inv hnt).symm
    rw [← (newMap c).right_inv h]
    refine newMap_value_eq_zero hsplit (fun q hq => hpos _ ⟨mem_univ _, ?_⟩) hy₀
      (fun hk => Set.disjoint_left.1 disjoint_torusCoord_source_handleCore
        (coord_of_oldMap_eq_newMap c hx₀ hy₀ hy₀e).2.2.1 hk)
      (hy₀e ▸ holdzero x₀ hx₀
        fun h => h.elim (Set.disjoint_left.1 hdl hx₀c) (Set.disjoint_left.1 hdu hx₀c))
      ⟨(newMap c).map_target h, fun hm => hp.2 ?_⟩
    · exact fun hm => hq.2 (hm.imp (mem_of_newMap_mem hc hdl htl hq.1)
        (mem_of_newMap_mem hc hdu htu hq.1))
    · rw [← (newMap c).right_inv h]
      exact hm.imp
        (fun hm => (iUnion_range_modelCircles D c D.lower torusLower).ge
          (Or.inr (mem_image_of_mem _ hm)))
        (fun hm => (iUnion_range_modelCircles D c D.upper handleUpper).ge
          (Or.inr (mem_image_of_mem _ hm)))

end FloerAnalysis.OneHandle

end
