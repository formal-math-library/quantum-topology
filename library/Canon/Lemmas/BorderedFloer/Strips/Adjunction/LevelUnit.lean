/-
The incidence at two points near two heights of the edge re = 1.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LevelLogs
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.TwoPoint

/-!
# The incidence near two heights

Near the points of two heights of the right edge the incidence at two points is a product: the
differences, in the chart at the puncture, of the sheets through it, times a function that has no
zeros on the circle and, when the heights coincide, on the diagonal.

## Main results

* `BorderedFloer.Strips.Adjunction.eventually_levelDisc`: the coordinate near a height.
* `BorderedFloer.Strips.Adjunction.eventually_exists_unit`: the factorisation.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The points of the closed disc within `δ` of the point at the height `T` of the right edge. -/
def levelDisc (T δ : ℝ) : Set ℂ :=
  closedBall (circlePoint (edgeAngle T)) δ ∩ closedBall 0 1

/-- A property near the point of a height in the disc holds on small discs there. -/
theorem eventually_forall_levelDisc {T : ℝ} {p : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] circlePoint (edgeAngle T), p z) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ levelDisc T δ, p z := by
  obtain ⟨ε, hε, hp⟩ := Metric.mem_nhdsWithin_iff.1 h
  filter_upwards [(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with δ hδ z hz
  exact hp ⟨closedBall_subset_ball hδ hz.1, hz.2⟩

/-- Near the point of a height the coordinate is small and the real part positive. -/
theorem eventually_levelCoord (T : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] circlePoint (edgeAngle T),
      0 < z.re ∧ z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} ∧
        levelCoord T z ∈ halfDisc r := by
  set z₀ := circlePoint (edgeAngle T)
  have hz₀ : z₀ ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} :=
    circlePoint_mem_disc (edgeAngle_spec T).1
  have hre : 0 < z₀.re := re_circlePoint (edgeAngle T) ▸
    Real.cos_pos_of_mem_Ioo (edgeAngle_spec T).1
  have hev : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] z₀,
      z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (((Set.toFinite {-Complex.I, Complex.I}).isClosed).isOpen_compl.mem_nhds hz₀.2)] with z h1 h2
    exact ⟨h1, h2⟩
  have ht : Tendsto (levelCoord T) (𝓝[closedBall (0 : ℂ) 1] z₀) (𝓝 0) := by
    have h := (continuousOn_levelCoord T z₀ hz₀).tendsto
    rw [levelCoord_circlePoint, sub_self, Complex.ofReal_zero] at h
    exact h.mono_left (le_inf inf_le_left (le_principal_iff.2 hev))
  filter_upwards [hev, ht.eventually (ball_mem_nhds 0 hr), mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)] with z h1 h2 h3
  exact ⟨h3, h1, h2, im_levelCoord_nonneg T h1.1⟩

/-- On small discs the coordinate is small and the real part positive. -/
theorem eventually_levelDisc (T : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ levelDisc T δ, 0 < z.re ∧
      z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} ∧ levelCoord T z ∈ halfDisc r :=
  eventually_forall_levelDisc (eventually_levelCoord T hr)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {f : ℂ → SymmetricProductSpace H.Surface H.genus} {T R : ℝ}
  {P : Fin H.genus → ℂ → H.Surface} {C : Finset (Fin H.genus)}
  {ch : Fin H.genus → Fin (4 * k) × Fin (4 * k)} {g : Fin H.genus → ℂ → ℂ}

/-- The tuple over a point near the height is that of the sheets. -/
theorem IsLevel.eq_mk (h : IsLevel H f T R P C ch g) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I}) (hz' : levelCoord T z ∈ halfDisc R) :
    f z = SymmetricProductSpace.mk fun i => P i (levelCoord T z) := by
  rw [← h.values _ hz', eastPoint_levelCoord]
  simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  rw [stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 hz.1) hz.2.1 hz.2.2]

/-- At the point of the height the sheets tend to their values there. -/
theorem IsLevel.tendsto (h : IsLevel H f T R P C ch g) (i : Fin H.genus) :
    Tendsto (fun z => P i (levelCoord T z)) (𝓝[closedBall (0 : ℂ) 1] circlePoint (edgeAngle T))
      (𝓝 (P i 0)) := by
  have hev := eventually_levelCoord T h.radius.1
  refine ((h.continuous i 0 ⟨mem_ball_self h.radius.1, le_refl (0 : ℝ)⟩).tendsto).comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun z hz => hz.2.2⟩)
  have h0 := (continuousOn_levelCoord T _ (circlePoint_mem_disc (edgeAngle_spec T).1)).tendsto
  rw [levelCoord_circlePoint, sub_self, Complex.ofReal_zero] at h0
  exact h0.mono_left (le_inf inf_le_left (le_principal_iff.2 (hev.mono fun z hz => hz.2.1)))

variable {T' R' : ℝ} {Q : Fin H.genus → ℂ → H.Surface} {C' : Finset (Fin H.genus)}
  {ch' : Fin H.genus → Fin (4 * k) × Fin (4 * k)} {g' : Fin H.genus → ℂ → ℂ} {V : H.Surface → ℂ}

/-- Near two heights, small times move no sheet onto another at one point of the disc, unless both
go through the puncture. -/
theorem IsLevel.eventually_push_sheet_ne (h : IsLevel H f T R P C ch g) (hV : IsAngularField H V)
    {Φ : ℝ → H.Surface → H.Surface} (hΦ : IsPush Φ V) :
    ∀ᶠ x : ℂ × ℝ in 𝓝[closedBall (0 : ℂ) 1] circlePoint (edgeAngle T) ×ˢ 𝓝 0, x.2 ≠ 0 →
      ∀ i j, ¬(i ∈ C ∧ j ∈ C) → P i (levelCoord T x.1) ≠ Φ x.2 (P j (levelCoord T x.1)) := by
  suffices hh : ∀ i j, ¬(i ∈ C ∧ j ∈ C) →
      ∀ᶠ x : ℂ × ℝ in 𝓝[closedBall (0 : ℂ) 1] circlePoint (edgeAngle T) ×ˢ 𝓝 0, x.2 ≠ 0 →
        P i (levelCoord T x.1) ≠ Φ x.2 (P j (levelCoord T x.1)) by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 (hh i j)] with x hx hx0 i j hij
    exact hx i j hij hx0
  intro i j hij
  set F := 𝓝[closedBall (0 : ℂ) 1] circlePoint (edgeAngle T)
  rcases eq_or_ne i j with rfl | hne
  · have hi : i ∉ C := fun hi => hij ⟨hi, hi⟩
    obtain ⟨hα, hp⟩ := h.others i hi
    set q := P i 0
    set φ := chartAt ℂ q
    have hW : IsOpen {x : ℝ × H.Surface | x.2 ∈ φ.source ∧ Φ x.1 x.2 ∈ φ.source} :=
      (φ.open_source.preimage continuous_snd).inter (φ.open_source.preimage hΦ.continuous)
    have hmem : ((0 : ℝ), q) ∈ {x : ℝ × H.Surface | x.2 ∈ φ.source ∧ Φ x.1 x.2 ∈ φ.source} :=
      ⟨mem_chart_source ℂ q, by rw [hΦ.apply_zero]; exact mem_chart_source ℂ q⟩
    have hq : pushQuotient Φ V φ 0 q ≠ 0 := by
      rw [pushQuotient, if_pos rfl, component_chartAt]
      exact hV.ne_zero (Or.inl hα) hp
    have ht : Tendsto (fun x : ℂ × ℝ => (x.2, P i (levelCoord T x.1))) (F ×ˢ 𝓝 0)
        (𝓝 ((0 : ℝ), q)) := tendsto_snd.prodMk_nhds ((h.tendsto i).comp tendsto_fst)
    filter_upwards [ht.eventually (hW.mem_nhds hmem),
      ht.eventually (((continuousOn_pushQuotient hΦ (IsManifold.chart_mem_maximalAtlas q)
        ).continuousAt (hW.mem_nhds hmem)).eventually_ne hq)] with x hx1 hx2 hx0 he
    refine hx2 ?_
    rw [pushQuotient, if_neg hx0, ← he, sub_self, zero_div]
  · have hd : P i 0 ≠ P j 0 := by
      by_cases hi : i ∈ C
      · rw [h.puncture i hi]
        exact (h.others j fun hj => hij ⟨hi, hj⟩).2.symm
      · by_cases hj : j ∈ C
        · rw [h.puncture j hj]
          exact (h.others i hi).2
        · exact fun e => hne (h.injOn hi hj e)
    have ht : Tendsto (fun x : ℂ × ℝ =>
        (P i (levelCoord T x.1), Φ x.2 (P j (levelCoord T x.1)))) (F ×ˢ 𝓝 0)
        (𝓝 (P i 0, P j 0)) := by
      refine ((h.tendsto i).comp tendsto_fst).prodMk_nhds ?_
      have := (hΦ.continuous.tendsto ((0 : ℝ), P j 0)).comp
        (tendsto_snd.prodMk_nhds ((h.tendsto j).comp (tendsto_fst (f := F) (g := 𝓝 (0 : ℝ)))))
      simpa [Function.comp_def, hΦ.apply_zero] using this
    filter_upwards [ht.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hd)]
      with x hx _
    exact hx

/-- **The incidence near two heights.** -/
theorem eventually_exists_unit (Φ : RotatingPush H V) (hV : IsAngularField H V)
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → ∀ a ∈ points (f z), a ∈ H.alphaSet)
    (h : IsLevel H f T R P C ch g) (h' : IsLevel H f T' R' Q C' ch' g') :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ G, IsTwoPoint f Φ.map s G →
      ∃ U : ℂ × ℂ → ℂ, ContinuousOn U (levelDisc T δ ×ˢ levelDisc T' δ) ∧
        (∀ z ∈ levelDisc T δ, ∀ z' ∈ levelDisc T' δ, G (z, z') = U (z, z') *
          ∏ a ∈ C ×ˢ C', (sheetValue H T P a.1 z -
            spun Φ.profile s (sheetValue H T' Q a.2 z'))) ∧
        (∀ z ∈ levelDisc T δ, ∀ z' ∈ levelDisc T' δ, ‖z‖ = 1 → ‖z'‖ = 1 → U (z, z') ≠ 0) ∧
        (T' = T → Q = P → C' = C → ∀ z ∈ levelDisc T δ, U (z, z) ≠ 0) := by
  classical
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨φ, hφ, hsub⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
    (n := ω) (M := H.Surface) (F := range (fun i => P i 0) ∪ range (fun j => Q j 0))
    ((finite_range _).union (finite_range _))
  set F := 𝓝[closedBall (0 : ℂ) 1] circlePoint (edgeAngle T)
  set F' := 𝓝[closedBall (0 : ℂ) 1] circlePoint (edgeAngle T')
  -- the conditions at one point of each disc
  have h1 : ∀ᶠ z in F, (0 < z.re ∧ z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} ∧
      levelCoord T z ∈ halfDisc R) ∧ ∀ i, P i (levelCoord T z) ∈ φ.source ∧
        (i ∉ C → P i (levelCoord T z) ≠ H.puncture) :=
    (eventually_levelCoord T h.radius.1).and (eventually_all.2 fun i =>
      ((h.tendsto i).eventually (φ.open_source.mem_nhds (hsub (Or.inl ⟨i, rfl⟩)))).and
        (eventually_imp_distrib_left.2 fun hi =>
          (h.tendsto i).eventually (eventually_ne_nhds (h.others i hi).2)))
  have h2 : ∀ᶠ x : ℂ × ℝ in F' ×ˢ 𝓝 0, (0 < x.1.re ∧
      x.1 ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} ∧ levelCoord T' x.1 ∈ halfDisc R') ∧
      ∀ j, Φ.map x.2 (Q j (levelCoord T' x.1)) ∈ φ.source ∧
        (j ∉ C' → Q j (levelCoord T' x.1) ≠ H.puncture) ∧
        (j ∈ C' → ‖H.endChart (Q j (levelCoord T' x.1))‖ < Φ.radius) := by
    refine (tendsto_fst.eventually (eventually_levelCoord T' h'.radius.1)).and
      (eventually_all.2 fun j => ?_)
    have htj : Tendsto (fun x : ℂ × ℝ => Q j (levelCoord T' x.1)) (F' ×ˢ 𝓝 0) (𝓝 (Q j 0)) :=
      (h'.tendsto j).comp tendsto_fst
    have ht : Tendsto (fun x : ℂ × ℝ => Φ.map x.2 (Q j (levelCoord T' x.1))) (F' ×ˢ 𝓝 0)
        (𝓝 (Q j 0)) := by
      have := (Φ.isPush.continuous.tendsto ((0 : ℝ), Q j 0)).comp (tendsto_snd.prodMk_nhds htj)
      simpa [Function.comp_def, Φ.isPush.apply_zero] using this
    refine (ht.eventually (φ.open_source.mem_nhds (hsub (Or.inr ⟨j, rfl⟩)))).and
      ((eventually_imp_distrib_left.2 fun hj =>
        htj.eventually (eventually_ne_nhds (h'.others j hj).2)).and
      (eventually_imp_distrib_left.2 fun hj => ?_))
    have hc : ContinuousAt (fun q => ‖H.endChart q‖) (Q j 0) := by
      rw [h'.puncture j hj]
      exact (H.endChart.continuousAt hsrc).norm
    exact (hc.tendsto.comp htj).eventually
      (eventually_lt_nhds (by simp [h'.puncture j hj, hctr, Φ.radius_pos.1]))
  have hdiag := h.eventually_push_sheet_ne hV Φ.isPush
  obtain ⟨A', hA', S', hS', hp'⟩ := Filter.eventually_prod_iff.1 h2
  obtain ⟨A'', hA'', S'', hS'', hp''⟩ := Filter.eventually_prod_iff.1 hdiag
  filter_upwards [eventually_forall_levelDisc (h1.and hA''), eventually_forall_levelDisc hA']
    with δ hδ hδ'
  have hsep : ∀ᶠ s : ℝ in 𝓝 0, ∀ a ∈ H.alphaSet ×ˢ H.alphaSet, s ≠ 0 →
      a.1 = Φ.map s a.2 → a.1 = H.puncture ∧ a.2 = H.puncture := by
    have ht : Tendsto (fun s : ℝ => ((0 : ℝ), s)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    filter_upwards [ht.eventually (Φ.eventually_alpha_separated hV)] with s hs a ha hs0 he
    exact hs a ha (by simp) (Or.inr hs0) (by rwa [Φ.isPush.apply_zero])
  filter_upwards [hS'.filter_mono nhdsWithin_le_nhds, hS''.filter_mono nhdsWithin_le_nhds,
    hsep.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)]
    with s hs' hs'' hsα (hs0 : s ≠ 0) (hs1 : s ∈ Icc (-1 : ℝ) 1) G hG
  obtain ⟨σ, hσ, -, hGσ⟩ := hG
  set N := levelDisc T δ
  set N' := levelDisc T' δ
  set p : Fin H.genus → ℂ → H.Surface := fun i z => P i (levelCoord T z) with hp
  set q : Fin H.genus → ℂ → H.Surface := fun j z => Q j (levelCoord T' z) with hq
  have hN : ∀ z ∈ N, f z = mk (p · z) := fun z hz =>
    h.eq_mk (hδ z hz).1.1.2.1 (hδ z hz).1.1.2.2
  have hN' : ∀ z ∈ N', f z = mk (q · z) := fun z hz =>
    h'.eq_mk (hp' (hδ' z hz) hs').1.2.1 (hp' (hδ' z hz) hs').1.2.2
  have hrot : ∀ z ∈ N', ∀ j ∈ C', Φ.map s (q j z) ∈ H.endChart.source ∧
      H.endChart (Φ.map s (q j z)) = spun Φ.profile s (sheetValue H T' Q j z) := fun z hz j hj => by
    have hx := hp' (hδ' z hz) hs'
    have hmem := ((h'.log j hj).2.2.2 _ hx.1.2.2).1
    have hlt := (hx.2 j).2.2 hj
    have htg : spun Φ.profile s (H.endChart (q j z)) ∈ H.endChart.target := by
      rw [htgt, mem_ball_zero_iff]
      exact norm_spun_lt_one (abs_le.2 hs1) (hlt.trans Φ.radius_pos.2).le
    rw [Φ.rotates s (abs_le.2 hs1) _ hmem hlt]
    exact ⟨H.endChart.map_target htg, H.endChart.right_inv htg⟩
  have hdom : ∀ z ∈ N, ∀ z' ∈ N', (z, z') ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 ∧
      (z, z') ∈ chartDomain (fun a : ℂ × ℂ => f a.1) (fun a => map (Φ.map s) (f a.2)) ⟨φ, hφ⟩ :=
    fun z hz z' hz' => ⟨⟨hz.2, hz'.2⟩, fun x hx => by
      simp only [hN z hz, mem_points_mk] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ((hδ z hz).1.2 i).1, fun x hx => by
      simp only [hN' z' hz', map_mk, mem_points_mk, Function.comp_apply] at hx
      obtain ⟨j, rfl⟩ := hx
      exact ((hp' (hδ' z' hz') hs').2 j).1⟩
  set d : Fin H.genus × Fin H.genus → ℂ × ℂ → ℂ := fun a x =>
    φ (Φ.map s (q a.2 x.2)) - φ (p a.1 x.1) with hd
  set m : Fin H.genus × Fin H.genus → ℂ × ℂ → ℂ := fun a x =>
    -chartSlope H.endChart φ (p a.1 x.1) (Φ.map s (q a.2 x.2)) with hm
  refine ⟨fun x => σ ⟨φ, hφ⟩ x * (∏ a ∈ C ×ˢ C', m a x) * ∏ a ∈ (C ×ˢ C')ᶜ, d a x,
    ?_, fun z hz z' hz' => ?_, fun z hz z' hz' hz1 hz1' => ?_, ?_⟩
  · have hpc : ∀ i, ContinuousOn (fun x : ℂ × ℂ => p i x.1) (N ×ˢ N') := fun i =>
      ((h.continuous i).comp ((continuousOn_levelCoord T).mono fun z hz => (hδ z hz).1.1.2.1)
        fun z hz => (hδ z hz).1.1.2.2).comp continuous_fst.continuousOn fun x hx => hx.1
    have hqc : ∀ j, ContinuousOn (fun x : ℂ × ℂ => Φ.map s (q j x.2)) (N ×ˢ N') := fun j =>
      (Φ.isPush.continuous.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
        (((h'.continuous j).comp ((continuousOn_levelCoord T').mono fun z hz =>
          (hp' (hδ' z hz) hs').1.2.1) fun z hz => (hp' (hδ' z hz) hs').1.2.2).comp
            continuous_snd.continuousOn fun x hx => hx.2)
    have hσc : ContinuousOn (σ ⟨φ, hφ⟩) (N ×ˢ N') := fun x hx =>
      ((hσ _ x (hdom _ hx.1 _ hx.2).1 (hdom _ hx.1 _ hx.2).2).1).mono
        (prod_mono inter_subset_right inter_subset_right)
    refine (hσc.mul
      (continuousOn_finsetProd _ fun a ha => ?_)).mul (continuousOn_finsetProd _ fun a _ => ?_)
    · obtain ⟨ha1, ha2⟩ := Finset.mem_product.1 ha
      refine ((continuousOn_chartSlope (endChart_mem H) hφ).comp ((hpc a.1).prodMk (hqc a.2))
        fun x hx => ⟨⟨?_, ((hδ _ hx.1).1.2 a.1).1⟩,
          (hrot _ hx.2 _ ha2).1, ((hp' (hδ' _ hx.2) hs').2 a.2).1⟩).neg
      exact ((h.log _ ha1).2.2.2 _ (hδ _ hx.1).1.1.2.2).1
    · exact (φ.continuousOn.comp (hqc a.2) fun x hx => ((hp' (hδ' _ hx.2) hs').2 a.2).1).sub
        (φ.continuousOn.comp (hpc a.1) fun x hx => ((hδ _ hx.1).1.2 a.1).1)
  · have hres : resultant φ (f z) (map (Φ.map s) (f z')) = ∏ a, d a (z, z') := by
      rw [hN z hz, hN' z' hz', map_mk, resultant, pairProd_mk, ← Fintype.prod_prod_type']
      rfl
    rw [hGσ ⟨φ, hφ⟩ _ (hdom z hz z' hz').1 (hdom z hz z' hz').2]
    simp only
    rw [hres,
      ← Finset.prod_mul_prod_compl (C ×ˢ C') fun a => d a (z, z')]
    have hC : ∏ a ∈ C ×ˢ C', d a (z, z') = (∏ a ∈ C ×ˢ C', m a (z, z')) *
        ∏ a ∈ C ×ˢ C', (sheetValue H T P a.1 z -
          spun Φ.profile s (sheetValue H T' Q a.2 z')) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := Finset.mem_product.1 ha
      simp only [hd, hm]
      rw [sub_eq_chartSlope_mul (ψ := φ) ((h.log _ ha1).2.2.2 _ (hδ z hz).1.1.2.2).1
        (hrot z' hz' _ ha2).1, (hrot z' hz' _ ha2).2]
      simp only [sheetValue, hp]
      ring
    rw [hC]
    ring
  · refine mul_ne_zero (mul_ne_zero (hσ _ _ (hdom z hz z' hz').1 (hdom z hz z' hz').2).2
      (Finset.prod_ne_zero_iff.2 fun a ha => ?_)) (Finset.prod_ne_zero_iff.2 fun a ha => ?_)
    · obtain ⟨ha1, ha2⟩ := Finset.mem_product.1 ha
      exact neg_ne_zero.2 (chartSlope_ne_zero (endChart_mem H) hφ
        ((h.log _ ha1).2.2.2 _ (hδ z hz).1.1.2.2).1 ((hδ z hz).1.2 _).1 (hrot z' hz' _ ha2).1
          ((hp' (hδ' z' hz') hs').2 _).1)
    · have ha' : a.1 ∉ C ∨ a.2 ∉ C' := by
        rw [Finset.mem_compl, Finset.mem_product] at ha
        exact not_and_or.1 ha
      intro h0
      have heq := φ.injOn ((hp' (hδ' z' hz') hs').2 a.2).1 ((hδ z hz).1.2 a.1).1 (sub_eq_zero.1 h0)
      obtain ⟨e1, e2⟩ := hsα (p a.1 z, q a.2 z')
        ⟨hα z hz1 (hδ z hz).1.1.1.le _ (by rw [hN z hz]; exact mem_points_mk.2 ⟨_, rfl⟩),
          hα z' hz1' (hp' (hδ' z' hz') hs').1.1.le _
            (by rw [hN' z' hz']; exact mem_points_mk.2 ⟨_, rfl⟩)⟩ hs0 heq.symm
      exact ha'.elim (fun hh => ((hδ z hz).1.2 a.1).2 hh e1)
        fun hh => ((hp' (hδ' z' hz') hs').2 a.2).2.1 hh e2
  · intro eT eQ eC z hz
    subst eT eQ eC
    refine mul_ne_zero (mul_ne_zero (hσ _ _ (hdom z hz z hz).1 (hdom z hz z hz).2).2
      (Finset.prod_ne_zero_iff.2 fun a ha => ?_)) (Finset.prod_ne_zero_iff.2 fun a ha => ?_)
    · obtain ⟨ha1, ha2⟩ := Finset.mem_product.1 ha
      exact neg_ne_zero.2 (chartSlope_ne_zero (endChart_mem H) hφ
        ((h.log _ ha1).2.2.2 _ (hδ z hz).1.1.2.2).1 ((hδ z hz).1.2 _).1 (hrot z hz _ ha2).1
          ((hp' (hδ' z hz) hs').2 _).1)
    · intro h0
      exact hp'' (hδ z hz).2 hs'' hs0 a.1 a.2 (by simpa [Finset.mem_product] using ha)
        (φ.injOn ((hp' (hδ' z hz) hs').2 a.2).1 ((hδ z hz).1.2 a.1).1 (sub_eq_zero.1 h0)).symm

end BorderedFloer.Strips.Adjunction
