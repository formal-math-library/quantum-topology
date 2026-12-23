/-
Lemmas only: curves with a band or with a hole at a node.
-/
import Canon.Lemmas.BareCurves.AlongCharts
import Canon.Lemmas.BareCurves.Node.BandCurve
import Canon.Lemmas.BareCurves.Node.ChartInverse
import Canon.Lemmas.BareCurves.Node.HoleCurve
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainHits

/-!
# Opening a node

Let maps `path r` of the domain of a curve `u` tend to `u` off a node, where they have the form of a
neck. For small `r` they are the curves with a band, or with a hole, at the node.

## Main results

* `BareCurves.exists_band_of_path`: curves with a band.
* `BareCurves.exists_hole_of_path`: curves with a hole.
-/

open EuclideanHalfSpace Filter Function Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Double

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- An embedding of a part of the plane restricts to a smaller disc. -/
private theorem isOpenEmbedding_inter_ball {S : Type*} [TopologicalSpace S] {κ : ℂ → S}
    {D : Set ℂ} (h : IsOpenEmbedding fun a : D => κ a) (ρ : ℝ) :
    IsOpenEmbedding fun a : (D ∩ ball 0 ρ : Set ℂ) => κ a := by
  refine h.comp (f := inclusion inter_subset_left) ⟨.inclusion _, ?_⟩
  have h1 : range (inclusion (s := D ∩ ball 0 ρ) inter_subset_left) =
      Subtype.val ⁻¹' ball (0 : ℂ) ρ := by
    rw [range_inclusion]
    ext x
    simp
  exact h1 ▸ isOpen_ball.preimage continuous_subtype_val

private theorem exists_radius {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ ρ' ^ 2 ≤ ε := by
  refine ⟨min ρ √ε, lt_min hρ (Real.sqrt_pos.2 hε), min_le_left _ _, ?_⟩
  exact (pow_le_pow_left₀ (le_min hρ.le (Real.sqrt_nonneg ε)) (min_le_right _ _) 2).trans_eq
    (Real.sq_sqrt hε.le)

private theorem halfDisc_eq {ρ ρ' : ℝ} (hρ : ρ' ≤ ρ) : halfDisc ρ' = halfDisc ρ ∩ ball 0 ρ' := by
  ext a
  simp only [halfDisc, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨h.1, h.2.trans_le hρ⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- A parametrisation by a half disc restricts to smaller half discs. -/
private theorem isEdgeDisc_of_le {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {ρ ρ' : ℝ} {α : ℂ → S} (h : IsEdgeDisc ρ α)
    (hρ : ρ' ≤ ρ) : IsEdgeDisc ρ' α := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [halfDisc_eq hρ]
  exacts [isOpenEmbedding_inter_ball h.isOpenEmbedding ρ', h.contMDiffOn.mono inter_subset_left,
    fun a ha => h.mem_boundary_iff a ha.1]

/-- The conic is embedded. -/
private theorem eq_of_conic_eq {r : ℝ} {a b : ℂ}
    (h : (![a + r / a, -Complex.I * (a - r / a), 0] : Fin 3 → ℂ) =
      ![b + r / b, -Complex.I * (b - r / b), 0]) : a = b := by
  have h1 : a + r / a = b + r / b := congrFun h 0
  have h2 : -Complex.I * (a - r / a) = -Complex.I * (b - r / b) := congrFun h 1
  linear_combination (h1 + mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h2) / 2

/-- The two half discs form an open set. -/
private theorem isOpen_neck {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {ρ : ℝ} {α β : ℂ → S} (hα : IsEdgeDisc ρ α) (hβ : IsEdgeDisc ρ β) :
    IsOpen (α '' halfDisc ρ ∪ β '' halfDisc ρ) := by
  simpa using (hα.isOpen_image isOpen_univ).union (hβ.isOpen_image isOpen_univ)

/-- Of two glued points one lies outside the half discs of radius `√r`. -/
private theorem exists_far {S : Type*} {ρ r : ℝ} {α β : ℂ → S} (hβ : InjOn β (halfDisc ρ))
    (hαβ : Disjoint (α '' halfDisc ρ) (β '' halfDisc ρ)) (hr : 0 < r) {a : ℂ}
    (ha : a ∈ halfDisc ρ) (h : r < ρ * ‖a‖) (h' : ‖a‖ ^ 2 < r) :
    ∃ b ∈ halfDisc ρ, a * b = -r ∧ (∀ c ∈ halfDisc ρ, β b = α c → |r| ≤ ‖c‖ ^ 2) ∧
      ∀ c ∈ halfDisc ρ, β b = β c → |r| ≤ ‖c‖ ^ 2 := by
  obtain ⟨b, hb, h1, h2⟩ := exists_mul_eq hr ha h
  refine ⟨b, hb, h1, fun c hc h3 => absurd ⟨c, hc, h3.symm⟩
    (hαβ.notMem_of_mem_right ⟨b, hb, rfl⟩), fun c hc h3 => ?_⟩
  rw [← hβ hb hc h3, abs_of_pos hr]
  nlinarith [norm_nonneg a, norm_nonneg b]

section Near

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Maps near an immersion are injective near each point. -/
private theorem exists_forall_eq_of_apply_eq {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] {F : ℝ → S → N} {p : S}
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E') 1 (fun q : ℝ × S => F q.1 q.2) (0, p))
    (hi : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') (F 0) p)) :
    ∃ V ∈ 𝓝 ((0 : ℝ), p), ∀ q ∈ V, ∀ q' ∈ V, q.1 = q'.1 → F q.1 q.2 = F q'.1 q'.2 → q = q' := by
  have hd := (hF.mdifferentiableAt one_ne_zero).hasMFDerivAt
  set D : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E' :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E') (fun q : ℝ × S => F q.1 q.2) (0, p)
  have h0 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) 1
      (fun q : ℝ × S => (q.1, F q.1 q.2)) (0, p) := contMDiffAt_fst.prodMk hF
  have h1 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) ((0 : ℝ), p)).prodMk hd
  obtain ⟨V, hV, hVi⟩ := exists_mem_nhds_injOn_of_injective_mfderiv h0 (by
    rw [h1.mfderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h2 : v.1 = 0 := congrArg Prod.fst hv
    have h3 : D v = 0 := congrArg Prod.snd hv
    have h4 := hd.comp p ((mdifferentiableAt_const (c := (0 : ℝ))).prodMk
      (mdifferentiableAt_id (I := 𝓡∂ 2))).hasMFDerivAt
    have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) =>
      L v.2) (mfderiv_prod_right (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (x₀ := (0 : ℝ)) (y₀ := p))
    have h6 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' => L v.2) h4.mfderiv
    refine Prod.ext h2 ((injective_iff_map_eq_zero _).1 hi v.2 (h6.trans ?_))
    exact (congrArg D (h5.trans (Prod.ext h2.symm rfl))).trans h3)
  exact ⟨V, hV, fun q hq q' hq' h h' => hVi hq hq' (Prod.ext h h')⟩

/-- Maps near an immersion that is injective off the open set `N` are so, too. -/
private theorem eventually_eq_or_mem [CompactSpace S] [T2Space X] {w : ℝ → S → X}
    {A : ℝ → S → Prop} {N : Set S} (hN : IsOpen N)
    (hA : ∀ x, ∀ W ∈ 𝓝 (w 0 x), ∀ᶠ q in 𝓝 ((0 : ℝ), x), A q.1 q.2 → w q.1 q.2 ∈ W)
    (hs : ∀ x ∉ N, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => w q.1 q.2)
      (0, x) ∧ Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (w 0) x))
    (hu : ∀ x y, w 0 x = w 0 y → x = y ∨ x ∈ N ∧ y ∈ N) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x y, A r x → A r y → w r x = w r y → x = y ∨ x ∈ N ∧ y ∈ N := by
  have h1 := (isCompact_univ (X := S × S)).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun r z => A r z.1 → A r z.2 → w r z.1 = w r z.2 →
      z.1 = z.2 ∨ z.1 ∈ N ∧ z.2 ∈ N) fun z _ => by
    have hf : Tendsto (fun q : ℝ × S × S => (q.1, q.2.1)) (𝓝 (0, z)) (𝓝 (0, z.1)) :=
      Continuous.tendsto (by fun_prop) (0, z)
    have hg : Tendsto (fun q : ℝ × S × S => (q.1, q.2.2)) (𝓝 (0, z)) (𝓝 (0, z.2)) :=
      Continuous.tendsto (by fun_prop) (0, z)
    have hNN (h : z.1 ∈ N ∧ z.2 ∈ N) :
        ∀ᶠ q : ℝ × S × S in 𝓝 (0, z), q.2.1 ∈ N ∧ q.2.2 ∈ N :=
      continuousAt_snd.eventually_mem (s := N ×ˢ N) ((hN.prod hN).mem_nhds h)
    by_cases h : w 0 z.1 = w 0 z.2
    · rcases hu _ _ h with h | h
      · by_cases hz : z.1 ∈ N
        · exact (hNN ⟨hz, h ▸ hz⟩).mono fun q hq _ _ _ => .inr hq
        · obtain ⟨V, hV, hVi⟩ :=
            exists_forall_eq_of_apply_eq ((hs _ hz).1.of_le (by simp)) (hs _ hz).2
          filter_upwards [hf hV, hg (h ▸ hV)] with q hq hq' _ _ h1
          exact .inl (congrArg Prod.snd (hVi _ hq _ hq' rfl h1))
      · exact (hNN h).mono fun q hq _ _ _ => .inr hq
    · obtain ⟨W, W', hW, hW', hz, hz', hd⟩ := t2_separation h
      filter_upwards [hf.eventually (hA _ W (hW.mem_nhds hz)),
        hg.eventually (hA _ W' (hW'.mem_nhds hz'))] with q hq hq' h1 h2 h3
      exact absurd (h3 ▸ hq h1) (hd.notMem_of_mem_right (hq' h2))
  exact h1.mono fun r hr x y => hr (x, y) (mem_univ _)

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A small disc round `κ 0` stays away from the other points. -/
private theorem eventually_forall_ne [T2Space S] {κ : ℂ → S} {D : Set ℂ}
    (hκ : ContinuousOn κ D) (h0 : 0 ∈ D) {ρ : ℝ} (hρ : 0 < ρ) {x : S} (hx : x ≠ κ 0) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), x), ∀ a ∈ D, ρ * ‖a‖ ≤ q.1 → q.2 ≠ κ a := by
  obtain ⟨W, W', hW, hW', hxW, hκW, hd⟩ := t2_separation hx
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hκ 0 h0 (hW'.mem_nhds hκW))
  filter_upwards [continuousAt_snd.eventually_mem (hW.mem_nhds hxW),
    continuousAt_fst.eventually_mem (Iio_mem_nhds (mul_pos hρ hδ))] with q hq hq' a ha h2 h3
  refine hd.notMem_of_mem_left hq (h3 ▸ h1 ⟨mem_ball_zero_iff.2 ?_, ha⟩)
  exact lt_of_mul_lt_mul_left (h2.trans_lt hq') hρ.le

variable [BorderedRiemannSurface S]

/-- A function near the height over the boundary that is zero along the boundary is zero nowhere
else. -/
private theorem eventually_mem_boundary {F : ℝ → S → ℝ} {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) 1 (fun q : ℝ × S => F q.1 q.2) (0, p))
    (hF0 : ∀ᶠ q in 𝓝 p, F 0 q = (toComplex (chartAt (EuclideanHalfSpace 2) p q)).im)
    (hb : ∀ᶠ q in 𝓝 ((0 : ℝ), p), 0 < q.1 → q.2 ∈ (𝓡∂ 2).boundary S → F q.1 q.2 = 0) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), p), 0 < q.1 → F q.1 q.2 = 0 → q.2 ∈ (𝓡∂ 2).boundary S := by
  set c := chartAt (EuclideanHalfSpace 2) p
  have hc : c ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ p
  have hpc : p ∈ c.source := mem_chart_source _ p
  have hy : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (extChartAt (𝓡∂ 2) p) p :=
    contMDiffAt_extChartAt
  let π (k : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hA : Injective ((π 1).prod (π 0)) := fun v w h => by
    ext k
    fin_cases k
    exacts [congrArg Prod.snd h, congrArg Prod.fst h]
  obtain ⟨V, hV, hVi⟩ := exists_forall_eq_of_apply_eq
    (F := fun r q => (π 1 (extChartAt (𝓡∂ 2) p q), F r q)) (p := p) (ContMDiffAt.prodMk_space
      ((π 1).contMDiff.contMDiffAt.comp (0, p) (hy.comp (0, p) contMDiffAt_snd)) hF) (by
    have h1 : (fun q => (π 1 (extChartAt (𝓡∂ 2) p q), F 0 q)) =ᶠ[𝓝 p]
        (π 1).prod (π 0) ∘ extChartAt (𝓡∂ 2) p := hF0.mono fun q hq => Prod.ext rfl hq
    rw [h1.mfderiv_eq, mfderiv_comp p ((π 1).prod (π 0)).mdifferentiableAt
      (hy.mdifferentiableAt one_ne_zero), ContinuousLinearMap.mfderiv_eq]
    exact hA.comp (isInvertible_mfderiv_extChartAt (mem_extChartAt_source p)).injective)
  have h0 : (toComplex (c p)).im = 0 := (im_toComplex_eq_zero hc hpc).2 hp
  let g (q : ℝ × S) : ℝ × S := (q.1, c.symm (ofComplex ((toComplex (c q.2)).re : ℂ)))
  have h1 : ofComplex ((toComplex (c p)).re : ℂ) = c p := by
    rw [← ofComplex_toComplex (c p)]
    congr 1
    exact Complex.ext rfl h0.symm
  have h2 : ContinuousAt (fun q : ℝ × S => ofComplex ((toComplex (c q.2)).re : ℂ)) (0, p) :=
    (continuous_ofComplex.comp (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      continuous_toComplex))).continuousAt.comp ((c.continuousAt hpc).comp continuousAt_snd)
  have hg : ContinuousAt g (0, p) := continuousAt_fst.prodMk (ContinuousAt.comp (by
    rw [h1]
    exact c.continuousAt_symm (c.map_source hpc)) h2)
  have hg0 : g (0, p) = (0, p) := Prod.ext rfl ((congrArg c.symm h1).trans (c.left_inv hpc))
  rw [ContinuousAt, hg0] at hg
  filter_upwards [hV, hg hV, hg.eventually hb, h2.eventually_mem (c.open_target.mem_nhds (by
    rw [h1]
    exact c.map_source hpc)), continuousAt_snd.eventually_mem (c.open_source.mem_nhds hpc)]
    with q hq hq' hqb hqt hqs h3 h4
  have h5 : toComplex (c (g q).2) = (toComplex (c q.2)).re := by
    change toComplex (c (c.symm _)) = _
    rw [c.right_inv hqt, toComplex_ofComplex (by simp)]
  have h6 : (g q).2 ∈ (𝓡∂ 2).boundary S :=
    (im_toComplex_eq_zero hc (c.map_target hqt)).1 (by rw [h5]; simp)
  rw [hVi q hq (g q) hq' rfl (Prod.ext (congrArg Complex.re h5).symm (h4.trans (hqb h3 h6).symm))]
  exact h6

end Near

variable {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : BareMap (range i)}
  {time : ℝ → ℝ} {chart : ℝ → X → Fin 3 → ℂ} {region : Set (ℝ × X)} {ρ : ℝ}
  {path : ℝ → u.carrier → X}

/-- The points of a neck tend to the node. -/
private theorem eventually_mem_of_neck [IsManifold 𝓘(ℝ, E) ∞ X] (h : IsFlatChart J' i chart region)
    (hE : Module.finrank ℝ E = 6) {κ : ℂ → u.carrier} {D : Set ℂ}
    (hκ : IsOpenEmbedding fun a : D => κ a) (h0 : 0 ∈ D)
    (hp : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ a ∈ D, |r| ≤ ‖a‖ ^ 2 →
      (r, path r (κ a)) ∈ region ∧ ‖chart r (path r (κ a))‖ ≤ 2 * ‖a‖)
    {W : Set X} (hW : W ∈ 𝓝 (path 0 (κ 0))) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), κ 0), (∀ a ∈ D, q.2 = κ a → |q.1| ≤ ‖a‖ ^ 2) → path q.1 q.2 ∈ W := by
  have : Nonempty X := ⟨path 0 (κ 0)⟩
  obtain ⟨Z, ψ, hZ, hψ, -, h2⟩ := h.exists_inverse hE
  obtain ⟨h3, h4⟩ := hp.self_of_nhds 0 h0 (by simp)
  have h5 : chart 0 (path 0 (κ 0)) = 0 := by simpa using h4
  obtain ⟨h6, h7⟩ := h2 _ h3
  simp only [h5] at h6 h7
  have h8 : ContinuousAt (fun q : ℝ × (Fin 3 → ℂ) => ψ q.1 q.2) (0, 0) :=
    hψ.continuousOn.continuousAt (hZ.mem_nhds h6)
  obtain ⟨δ, hδ, h9⟩ := Metric.mem_nhds_iff.1 (h8.preimage_mem_nhds (t := W) (by rwa [h7]))
  have h10 : (fun a : D => κ a) '' {a | 2 * ‖(a : ℂ)‖ < δ} ∈ 𝓝 (κ 0) :=
    hκ.isOpenMap.image_mem_nhds (x := ⟨0, h0⟩) ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using hδ))
  filter_upwards [continuousAt_fst.eventually hp, continuousAt_snd.eventually_mem h10,
    continuousAt_fst.eventually_mem (ball_mem_nhds (0 : ℝ) hδ)] with q hq hqκ hqδ hqa
  obtain ⟨a, ha, (ha' : κ a = q.2)⟩ := hqκ
  obtain ⟨h11, h12⟩ := hq a a.2 (hqa a a.2 ha'.symm)
  have h13 : (q.1, chart q.1 (path q.1 (κ a))) ∈ ball (0 : ℝ × (Fin 3 → ℂ)) δ :=
    mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hqδ) (h12.trans_lt ha))
  have h14 : ψ q.1 (chart q.1 (path q.1 (κ a))) ∈ W := h9 h13
  have h15 : ψ q.1 (chart q.1 (path q.1 (κ a))) = path q.1 (κ a) := (h2 _ h11).2
  rwa [h15, ha'] at h14

section Band

variable {α β : ℂ → u.carrier} (hflat : IsFlatChart (fun r => J' (time r)) i chart region)
  (hpα : ∀ r ∈ ball 0 (ρ ^ 2), ∀ a ∈ halfDisc ρ, |r| ≤ ρ * ‖a‖ →
    (r, path r (α a)) ∈ region ∧ chart r (path r (α a)) = ![a, -r / a, 0])
  (hpβ : ∀ r ∈ ball 0 (ρ ^ 2), ∀ b ∈ halfDisc ρ, |r| ≤ ρ * ‖b‖ →
    (r, path r (β b)) ∈ region ∧ chart r (path r (β b)) = ![-r / b, b, 0])

include hflat hpα hpβ in
/-- Points of the two half discs have the same value if they are glued. -/
private theorem apply_eq_of_mul_eq {r : ℝ} (hr : r ∈ Ioo 0 (ρ ^ 2)) {a b : ℂ}
    (ha : a ∈ halfDisc ρ) (hb : b ∈ halfDisc ρ) (h : a * b = -r) :
    path r (α a) = path r (β b) := by
  have hr' : r ∈ ball 0 (ρ ^ 2) := by simpa [abs_of_pos hr.1] using hr.2
  have h0 : ‖a‖ * ‖b‖ = r := by
    rw [← norm_mul, h, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have ha0 : a ≠ 0 := fun h1 => by simp [h1, hr.1.ne] at h0
  have hb0 : b ≠ 0 := fun h1 => by simp [h1, hr.1.ne] at h0
  obtain ⟨h1, h2⟩ := hpα r hr' a ha (by
    rw [abs_of_pos hr.1, ← h0, mul_comm]
    exact mul_le_mul_of_nonneg_right hb.2.le (norm_nonneg a))
  obtain ⟨h3, h4⟩ := hpβ r hr' b hb (by
    rw [abs_of_pos hr.1, ← h0]
    exact mul_le_mul_of_nonneg_right ha.2.le (norm_nonneg b))
  refine hflat.injOn r h1 h3 ?_
  rw [h2, h4, ← h, mul_div_cancel_left₀ _ ha0, mul_div_cancel_right₀ _ hb0]

include hpα hpβ in
/-- Near the node the curve is a part of a hyperbola. -/
private theorem mem_or_glued_of_neck {r : ℝ} (hr : r ∈ Ioo 0 (ρ ^ 2)) {x y : u.carrier}
    (hx : x ∈ offDiscs ρ r α β) (hy : y ∈ offDiscs ρ r α β)
    (hxN : x ∈ α '' halfDisc ρ ∪ β '' halfDisc ρ) (hyN : y ∈ α '' halfDisc ρ ∪ β '' halfDisc ρ)
    (h : path r x = path r y) :
    x = y ∨ ∃ a ∈ halfDisc ρ, ∃ b ∈ halfDisc ρ, a * b = -r ∧ s(x, y) = s(α a, β b) := by
  have hr' : r ∈ ball 0 (ρ ^ 2) := by simpa [abs_of_pos hr.1] using hr.2
  have hL {a : ℂ} (ha : a ∈ halfDisc ρ) (hx : α a ∈ offDiscs ρ r α β) :
      a ≠ 0 ∧ chart r (path r (α a)) = ![a, -r / a, 0] := by
    have h1 : r < ρ * ‖a‖ := not_le.1 fun h1 => (hx a ha h1).1 rfl
    exact ⟨fun h0 => by simp [h0, hr.1.not_gt] at h1, (hpα r hr' a ha (by
      rw [abs_of_pos hr.1]
      exact h1.le)).2⟩
  have hR {a : ℂ} (ha : a ∈ halfDisc ρ) (hx : β a ∈ offDiscs ρ r α β) :
      a ≠ 0 ∧ chart r (path r (β a)) = ![-r / a, a, 0] := by
    have h1 : r < ρ * ‖a‖ := not_le.1 fun h1 => (hx a ha h1).2 rfl
    exact ⟨fun h0 => by simp [h0, hr.1.not_gt] at h1, (hpβ r hr' a ha (by
      rw [abs_of_pos hr.1]
      exact h1.le)).2⟩
  have h0 := congrArg (chart r) h
  rcases hxN with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hyN with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [(hL ha hx).2, (hL hb hy).2] at h0
    exact .inl (congrArg α (congrFun h0 0))
  · rw [(hL ha hx).2, (hR hb hy).2] at h0
    exact .inr ⟨a, ha, b, hb, (eq_div_iff (hR hb hy).1).1 (congrFun h0 0), rfl⟩
  · rw [(hR ha hx).2, (hL hb hy).2] at h0
    exact .inr ⟨b, hb, a, ha,
      (mul_comm b a).trans ((eq_div_iff (hL hb hy).1).1 (congrFun h0 1)), Sym2.eq_swap⟩
  · rw [(hR ha hx).2, (hR hb hy).2] at h0
    exact .inl (congrArg β (congrFun h0 1))

include hflat hpα hpβ in
/-- In the neck only boundary points lie on the threefold. -/
private theorem mem_boundary_of_neck (hα : IsEdgeDisc ρ α) (hβ : IsEdgeDisc ρ β) {r : ℝ}
    (hr : r ∈ Ioo 0 (ρ ^ 2)) {x : u.carrier} (hx : x ∈ offDiscs ρ r α β)
    (hxN : x ∈ α '' halfDisc ρ ∪ β '' halfDisc ρ)
    (h : path r x ∈ range i) : x ∈ (𝓡∂ 2).boundary u.carrier := by
  have hr' : r ∈ ball 0 (ρ ^ 2) := by simpa [abs_of_pos hr.1] using hr.2
  rcases hxN with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have h1 := hpα r hr' a ha (by
      rw [abs_of_pos hr.1]
      exact (not_le.1 fun h1 => (hx a ha h1).1 rfl).le)
    have h2 := (hflat.mem_range_iff _ h1.1).1 h 0
    rw [h1.2] at h2
    exact (hα.mem_boundary_iff a ha).2 h2
  · have h1 := hpβ r hr' a ha (by
      rw [abs_of_pos hr.1]
      exact (not_le.1 fun h1 => (hx a ha h1).2 rfl).le)
    have h2 := (hflat.mem_range_iff _ h1.1).1 h 1
    rw [h1.2] at h2
    exact (hβ.mem_boundary_iff a ha).2 h2

include hflat hpα hpβ in
/-- Only glued points have the same value. -/
private theorem eventually_forall_eq_or_glued [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    (hE : Module.finrank ℝ E = 6) (hρ : 0 < ρ) (hα : IsEdgeDisc ρ α) (hβ : IsEdgeDisc ρ β)
    (hαβ : Disjoint (α '' halfDisc ρ) (β '' halfDisc ρ)) (hp : path 0 = u.toFun)
    (hps : ∀ x, x ≠ α 0 → x ≠ β 0 → ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × u.carrier => path q.1 q.2) (0, x))
    (hu : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (huu : ∀ x y, u.toFun x = u.toFun y ↔ x = y ∨ s(x, y) = s(α 0, β 0)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → ∀ x ∈ offDiscs ρ r α β, ∀ y ∈ offDiscs ρ r α β, path r x = path r y →
      x = y ∨ ∃ a ∈ halfDisc ρ, ∃ b ∈ halfDisc ρ, a * b = -r ∧ s(x, y) = s(α a, β b) := by
  have h0 : (0 : ℂ) ∈ halfDisc ρ := ⟨le_rfl, by simpa using hρ⟩
  set N := α '' halfDisc ρ ∪ β '' halfDisc ρ with hN
  have hαN : α 0 ∈ N := .inl ⟨0, h0, rfl⟩
  have hβN : β 0 ∈ N := .inr ⟨0, h0, rfl⟩
  have hαi : InjOn α (halfDisc ρ) := injOn_iff_injective.2 hα.isOpenEmbedding.injective
  have hβi : InjOn β (halfDisc ρ) := injOn_iff_injective.2 hβ.isOpenEmbedding.injective
  have hle {r : ℝ} {a : ℂ} (ha : a ∈ halfDisc ρ) (h : |r| ≤ ‖a‖ ^ 2) :
      |r| ≤ ρ * ‖a‖ ∧ ‖-r / a‖ ≤ 2 * ‖a‖ := by
    refine ⟨h.trans ?_, ?_⟩
    · rw [sq]
      exact mul_le_mul_of_nonneg_right ha.2.le (norm_nonneg a)
    · rw [norm_div, norm_neg, Complex.norm_real]
      refine div_le_of_le_mul₀ (norm_nonneg a) (by positivity) ?_
      rw [Real.norm_eq_abs]
      nlinarith [norm_nonneg a, sq_nonneg ‖a‖]
  let A (r : ℝ) (x : u.carrier) : Prop := (∀ a ∈ halfDisc ρ, x = α a → |r| ≤ ‖a‖ ^ 2) ∧
    ∀ a ∈ halfDisc ρ, x = β a → |r| ≤ ‖a‖ ^ 2
  have h1 := eventually_eq_or_mem (A := A) (isOpen_neck hα hβ) (fun x W hW => by
    by_cases hxα : x = α 0
    · subst hxα
      refine (eventually_mem_of_neck hflat hE hα.isOpenEmbedding h0 ?_ hW).mono
        fun q hq h => hq h.1
      filter_upwards [ball_mem_nhds (0 : ℝ) (by positivity : 0 < ρ ^ 2)] with r hr a ha h
      refine ⟨(hpα r hr a ha (hle ha h).1).1, ?_⟩
      rw [(hpα r hr a ha (hle ha h).1).2, pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      fin_cases k
      exacts [by simp; linarith [norm_nonneg a], (hle ha h).2, by simp]
    by_cases hxβ : x = β 0
    · subst hxβ
      refine (eventually_mem_of_neck hflat hE hβ.isOpenEmbedding h0 ?_ hW).mono
        fun q hq h => hq h.2
      filter_upwards [ball_mem_nhds (0 : ℝ) (by positivity : 0 < ρ ^ 2)] with r hr a ha h
      refine ⟨(hpβ r hr a ha (hle ha h).1).1, ?_⟩
      rw [(hpβ r hr a ha (hle ha h).1).2, pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      fin_cases k
      exacts [(hle ha h).2, by simp; linarith [norm_nonneg a], by simp]
    exact ((hps x hxα hxβ).continuousAt.eventually_mem hW).mono fun q hq _ => hq)
    (fun x hx => ⟨hps x (fun h => hx (h ▸ hαN)) fun h => hx (h ▸ hβN), hp ▸ hu x⟩) fun x y h => by
      rw [hp] at h
      refine ((huu x y).1 h).imp_right fun h => ?_
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hαN, hβN⟩, ⟨hβN, hαN⟩]
  filter_upwards [h1, Iio_mem_nhds (by positivity : 0 < ρ ^ 2)] with r hr hrρ h2 x hx y hy hxy
  have h3 {x} (hx : x ∈ offDiscs ρ r α β) : ∃ x', A r x' ∧ path r x' = path r x ∧
      (x' = x ∨ x ∈ N ∧ x' ∈ N) := by
    by_cases hA : A r x
    · exact ⟨x, hA, rfl, .inl rfl⟩
    simp only [A, not_and_or, not_forall, not_le, exists_prop] at hA
    rcases hA with ⟨a, ha, rfl, h⟩ | ⟨a, ha, rfl, h⟩ <;> rw [abs_of_pos h2] at h
    · obtain ⟨b, hb, h3, h4, h5⟩ := exists_far hβi hαβ h2 ha
        (not_le.1 fun h1 => (hx a ha h1).1 rfl) h
      exact ⟨β b, ⟨h4, h5⟩, (apply_eq_of_mul_eq hflat hpα hpβ ⟨h2, hrρ⟩ ha hb h3).symm,
        .inr ⟨.inl ⟨a, ha, rfl⟩, .inr ⟨b, hb, rfl⟩⟩⟩
    · obtain ⟨b, hb, h3, h4, h5⟩ := exists_far hαi hαβ.symm h2 ha
        (not_le.1 fun h1 => (hx a ha h1).2 rfl) h
      exact ⟨α b, ⟨h5, h4⟩, apply_eq_of_mul_eq hflat hpα hpβ ⟨h2, hrρ⟩ hb ha
        ((mul_comm b a).trans h3), .inr ⟨.inr ⟨a, ha, rfl⟩, .inl ⟨b, hb, rfl⟩⟩⟩
  obtain ⟨x', hx', h4, h5⟩ := h3 hx
  obtain ⟨y', hy', h6, h7⟩ := h3 hy
  by_cases h8 : x ∈ N ∧ y ∈ N
  · exact mem_or_glued_of_neck hpα hpβ ⟨h2, hrρ⟩ hx hy h8.1 h8.2 hxy
  · refine .inl ?_
    rcases hr x' y' hx' hy' (h4.trans (hxy.trans h6.symm)) with h9 | h9 <;>
      rcases h5 with rfl | h5 <;> rcases h7 with rfl | h7
    · exact h9
    · exact absurd ⟨h9 ▸ h7.2, h7.1⟩ h8
    · exact absurd ⟨h5.1, h9 ▸ h5.2⟩ h8
    · exact absurd ⟨h5.1, h7.1⟩ h8
    · exact absurd h9 h8
    · exact absurd ⟨h9.1, h7.1⟩ h8
    · exact absurd ⟨h5.1, h9.2⟩ h8
    · exact absurd ⟨h5.1, h7.1⟩ h8

end Band

section Hole

variable {δ : ℂ → u.carrier} (hflat : IsFlatChart (fun r => J' (time r)) i chart region)
  (hpδ : ∀ r ∈ ball 0 (ρ ^ 2), ∀ a ∈ ball 0 ρ, |r| ≤ ρ * ‖a‖ → (r, path r (δ a)) ∈ region ∧
    chart r (path r (δ a)) = ![a + r / a, -Complex.I * (a - r / a), 0])

include hflat hpδ

/-- In the neck the points on the threefold are those of a circle. -/
private theorem mem_range_iff_of_hole {r : ℝ} (hr : r ∈ Ioo 0 (ρ ^ 2)) {a : ℂ} (ha : a ∈ ball 0 ρ)
    (h : r ≤ ‖a‖ ^ 2) : path r (δ a) ∈ range i ↔ ‖a‖ ^ 2 = r := by
  have hr' : r ∈ ball 0 (ρ ^ 2) := by simpa [abs_of_pos hr.1] using hr.2
  have ha' : ‖a‖ < ρ := mem_ball_zero_iff.1 ha
  obtain ⟨h1, h2⟩ := hpδ r hr' a ha (by
    rw [abs_of_pos hr.1]
    nlinarith [norm_nonneg a])
  rw [hflat.mem_range_iff _ h1, h2, Fin.forall_fin_succ, Fin.forall_fin_two]
  have h3 : 0 < Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq]
    exact hr.1.trans_le h
  have h4 : (r / a : ℂ) = (r / Complex.normSq a : ℝ) * (starRingEnd ℂ) a := by
    rw [div_eq_mul_inv, Complex.inv_def]
    push_cast
    ring
  set k := r / Complex.normSq a
  have h5 : ‖a‖ ^ 2 = r ↔ k = 1 := by
    rw [← Complex.normSq_eq_norm_sq, div_eq_one_iff_eq h3.ne', eq_comm]
  have h6 : (a + r / a).im = (1 - k) * a.im := by
    rw [h4]
    simp
    ring
  have h7 : (-Complex.I * (a - r / a)).im = -((1 - k) * a.re) := by
    rw [h4]
    simp
    ring
  have h8 : (![a + r / a, -Complex.I * (a - r / a), 0] : Fin 3 → ℂ) (Fin.succ 1) = 0 := rfl
  rw [h8, h5]
  change (a + r / a).im = 0 ∧ (-Complex.I * (a - r / a)).im = 0 ∧ (0 : ℂ).im = 0 ↔ _
  rw [h6, h7, neg_eq_zero, mul_eq_zero, mul_eq_zero]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hk
  have h9 := sub_ne_zero.2 (Ne.symm hk)
  exact h3.ne' (by simp [Complex.normSq_apply, h.1.resolve_left h9, h.2.1.resolve_left h9])

/-- In the neck the curve is holomorphic. -/
private theorem mfderiv_I_of_hole (hδs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ δ (ball 0 ρ)) {r : ℝ}
    (hr : r ∈ Ioo 0 (ρ ^ 2)) {O : Set u.carrier} (hO : IsOpen O)
    (hp : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ (path r) O) {a : ℂ} (ha : a ∈ ball 0 ρ) (haO : δ a ∈ O)
    (har : r < ρ * ‖a‖) :
    (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => path r (δ a)) a Complex.I) =
      structureAt (J' (time r)) (path r (δ a))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => path r (δ a)) a (1 : ℂ)) := by
  have hr' : r ∈ ball 0 (ρ ^ 2) := by simpa [abs_of_pos hr.1] using hr.2
  have ha0 : a ≠ 0 := fun h0 => by simp [h0, hr.1.not_gt] at har
  have h1 := (hpδ r hr' a ha (by
    rw [abs_of_pos hr.1]
    exact har.le)).1
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => path r (δ a)) a :=
    ((hp.contMDiffAt (hO.mem_nhds haO)).comp a
      (hδs.contMDiffAt (isOpen_ball.mem_nhds ha))).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (chart r) (path r (δ a)) :=
    ((hflat.contMDiffOn.contMDiffAt (hflat.isOpen.mem_nhds h1)).comp (path r (δ a))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hc : DifferentiableAt ℂ
      (fun a : ℂ => (![a + r / a, -Complex.I * (a - r / a), 0] : Fin 3 → ℂ)) a := by
    refine differentiableAt_pi.2 fun k => ?_
    have h4 : DifferentiableAt ℂ (fun a : ℂ => (r / a : ℂ)) a :=
      (differentiableAt_const _).div differentiableAt_id ha0
    fin_cases k
    exacts [differentiableAt_id.add h4, (differentiableAt_id.sub h4).const_mul _,
      differentiableAt_const _]
  have h4 := (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.congr_of_eventuallyEq
    (f₁ := fun a => chart r (path r (δ a))) (by
      filter_upwards [isOpen_ball.mem_nhds ha, (isOpen_lt continuous_const
        (continuous_const.mul continuous_norm)).mem_nhds har] with b hb hb'
      exact (hpδ r hr' b hb (by
        rw [abs_of_pos hr.1]
        exact le_of_lt hb')).2)
  have h5 (v : ℂ) : (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (chart r) (path r (δ a))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => path r (δ a)) a v)) = v • deriv _ a :=
    DFunLike.congr_fun (hasMFDerivAt_unique (h3.hasMFDerivAt.comp a h2.hasMFDerivAt) h4) v
  refine hflat.injective_mfderiv _ h1 ((h5 _).trans (Eq.trans ?_
    (hflat.mfderiv_structure _ h1 _).symm))
  rw [h5, one_smul]

/-- Off the hole the curves are injective. -/
private theorem eventually_injOn_of_hole [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    (hE : Module.finrank ℝ E = 6) (hρ : 0 < ρ) (hδ : IsOpenEmbedding fun a : ball (0 : ℂ) ρ => δ a)
    (hp : path 0 = u.toFun) (hps : ∀ x, x ≠ δ 0 → ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × u.carrier => path q.1 q.2) (0, x))
    (hu : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) (hui : Injective u.toFun) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → InjOn (path r) (δ '' {a | ‖a‖ ^ 2 < r})ᶜ := by
  have h0 : (0 : ℂ) ∈ ball 0 ρ := mem_ball_self hρ
  have hN : IsOpen (δ '' ball 0 ρ) := by
    rw [image_eq_range]
    exact hδ.isOpen_range
  have hle {r : ℝ} {a : ℂ} (ha : a ∈ ball 0 ρ) (h : |r| ≤ ‖a‖ ^ 2) :
      |r| ≤ ρ * ‖a‖ ∧ ‖r / a‖ ≤ ‖a‖ := by
    rw [sq] at h
    refine ⟨h.trans (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 ha).le (norm_nonneg a)), ?_⟩
    rw [norm_div, Complex.norm_real]
    exact div_le_of_le_mul₀ (norm_nonneg a) (norm_nonneg a) h
  have h1 := eventually_eq_or_mem (A := fun r x => ∀ a ∈ ball 0 ρ, x = δ a → |r| ≤ ‖a‖ ^ 2) hN
    (fun x W hW => by
      by_cases hx : x = δ 0
      · subst hx
        refine eventually_mem_of_neck hflat hE hδ h0 ?_ hW
        filter_upwards [ball_mem_nhds (0 : ℝ) (by positivity : 0 < ρ ^ 2)] with r hr a ha h
        have h1 := norm_add_le a (r / a)
        have h2 := norm_sub_le a (r / a)
        refine ⟨(hpδ r hr a ha (hle ha h).1).1, ?_⟩
        rw [(hpδ r hr a ha (hle ha h).1).2, pi_norm_le_iff_of_nonneg (by positivity)]
        intro k
        fin_cases k
        exacts [by simpa using by linarith [(hle ha h).2],
          by simpa using by linarith [(hle ha h).2], by simp]
      · exact ((hps x hx).continuousAt.eventually_mem hW).mono fun q hq _ => hq)
    (fun x hx => ⟨hps x fun h => hx ⟨0, h0, h.symm⟩, hp ▸ hu x⟩)
    fun x y h => .inl (hui (by rwa [← hp]))
  filter_upwards [h1, Iio_mem_nhds (by positivity : 0 < ρ ^ 2)] with r hr hrρ h2 x hx y hy hxy
  have hA {a : ℂ} (hx : δ a ∉ δ '' {a | ‖a‖ ^ 2 < r}) : |r| ≤ ‖a‖ ^ 2 := by
    rw [abs_of_pos h2]
    exact not_lt.1 fun h => hx ⟨a, h, rfl⟩
  rcases hr x y (fun a _ h => hA (h ▸ hx)) (fun a _ h => hA (h ▸ hy)) hxy with
    h | ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩
  · exact h
  · have hr' : r ∈ ball 0 (ρ ^ 2) := by simpa [abs_of_pos h2] using hrρ
    have h3 := congrArg (chart r) hxy
    rw [(hpδ r hr' a ha (hle ha (hA hx)).1).2, (hpδ r hr' b hb (hle hb (hA hy)).1).2] at h3
    exact congrArg δ (eq_of_conic_eq h3)

end Hole

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- Maps near a curve `u` carry interior points off the threefold, unless `u` does not. -/
private theorem eventually_mem_boundary_of_mem (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hu : u.IsHolomorphic fun _ => J) {p : u.carrier}
    (hui : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hp : u.toFun p ∈ range i → p ∈ (𝓡∂ 2).boundary u.carrier) (hp0 : path 0 = u.toFun)
    (hps : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × u.carrier => path q.1 q.2) (0, p))
    (hb : ∀ᶠ q in 𝓝 ((0 : ℝ), p), 0 < q.1 → q.2 ∈ (𝓡∂ 2).boundary u.carrier →
      path q.1 q.2 ∈ range i) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), p), 0 < q.1 → path q.1 q.2 ∈ range i →
      q.2 ∈ (𝓡∂ 2).boundary u.carrier := by
  have h0 : path 0 p = u.toFun p := congrFun hp0 p
  by_cases hpb : p ∈ (𝓡∂ 2).boundary u.carrier
  · have hE : Module.finrank ℝ E = 6 := by rw [hi.2.1, finrank_euclideanSpace_fin]
    obtain ⟨e, hpe, he, -, heu, -, hei⟩ := exists_adapted_chart hE (hJ.comp_self _)
      ⟨isImmersion_of_injective_mfderiv (by simp) hi.1.contMDiff hi.1.injective_mfderiv,
        hi.1.isEmbedding⟩ hc (fun m _ v w h => hi.1.injective_mfderiv m (by
          rw [h, eq_zero_of_isLagrangianEmbedding hσ hi m w v h.symm, map_zero, map_zero]))
        hu.1 (hu.2 p) hui u.mapsTo_boundary hp
    have hes : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) ∞
        (fun q : ℝ × u.carrier => e (path q.1 q.2)) (0, p) :=
      (he.contMDiffAt (e.open_source.mem_nhds (h0 ▸ hpe))).comp (0, p) hps
    let ℓ : ℂ × (Fin 2 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (.fst ℝ ℂ (Fin 2 → ℂ))
    have hse := hps.continuousAt.eventually_mem (e.open_source.mem_nhds (h0 ▸ hpe))
    have h1 := eventually_mem_boundary (F := fun r q => ℓ (e (path r q))) hpb
      ((ℓ.contMDiff.contMDiffAt.comp (0, p) hes).of_le (by simp)) ?_ ?_
    · filter_upwards [h1, hse] with q hq hqe h2 h3
      refine hq h2 ?_
      have h4 := congrArg (fun z : ℂ × (Fin 2 → ℂ) => z.1) ((hei _ hqe).1 h3).2
      exact Complex.conj_eq_iff_im.1 h4
    · filter_upwards [heu] with q hq
      rw [hp0, hq]
      have h2 := (im_toComplex_eq_zero (chart_mem_atlas _ p) (mem_chart_source _ p)).2 hpb
      change (_ - _ : ℂ).im = _
      rw [Complex.sub_im, h2, sub_zero]
    · filter_upwards [hb, hse] with q hq hqe h2 h3
      have h4 := congrArg (fun z : ℂ × (Fin 2 → ℂ) => z.1) ((hei _ hqe).1 (hq h2 h3)).2
      exact Complex.conj_eq_iff_im.1 h4
  · have h1 := hps.continuousAt.eventually_mem (hc.isOpen_compl.mem_nhds
      (h0 ▸ fun h => hpb (hp h)))
    exact h1.mono fun q hq _ h => absurd h hq

/-- **Curves with a band.** Let maps of the domain of `u` tend to `u` off two boundary points, where
they are parts of the hyperbolas `x * y = -r`. They give the curves with a band at these points. -/
theorem exists_band_of_path [T2Space X] (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : ∀ᶠ t in 𝓝 t₀, IsAlmostComplexStructure (J' t))
    (hσ : σ.IsTamed (J' t₀)) (hρ : 0 < ρ) (ht : time 0 = t₀)
    (hts : ContDiffOn ℝ ∞ time (ball 0 (ρ ^ 2)))
    (hflat : IsFlatChart (fun r => J' (time r)) i chart region) {α β : ℂ → u.carrier}
    (hα : IsEdgeDisc ρ α) (hβ : IsEdgeDisc ρ β)
    (hαβ : Disjoint (α '' halfDisc ρ) (β '' halfDisc ρ)) (hp : path 0 = u.toFun)
    (hps : ∀ x, x ≠ α 0 → x ≠ β 0 → ∀ᶠ q in 𝓝 ((0 : ℝ), x),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => path q.1 q.2) q)
    (hpα : ∀ r ∈ ball 0 (ρ ^ 2), ∀ a ∈ halfDisc ρ, |r| ≤ ρ * ‖a‖ →
      (r, path r (α a)) ∈ region ∧ chart r (path r (α a)) = ![a, -r / a, 0])
    (hpβ : ∀ r ∈ ball 0 (ρ ^ 2), ∀ b ∈ halfDisc ρ, |r| ≤ ρ * ‖b‖ →
      (r, path r (β b)) ∈ region ∧ chart r (path r (β b)) = ![-r / b, b, 0])
    (hpr : ∀ r ∈ Ioo 0 (ρ ^ 2), IsCurveOn (J' (time r)) (range i) (path r) (offDiscs ρ r α β))
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (huJ : u.IsHolomorphic (fun _ => J' t₀))
    (hui : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i)
    (huu : ∀ x y, u.toFun x = u.toFun y ↔ x = y ∨ s(x, y) = s(α 0, β 0)) :
    ∃ B : Band J' i t₀ u, B.time = time ∧ B.chart = chart ∧ B.region = region ∧ B.left = α ∧
      B.right = β ∧ B.path = path ∧ B.radius ≤ ρ ∧
      ∀ r ∈ Ioo 0 (B.radius ^ 2), (B.curve r).IsHolomorphic (fun _ => J' (B.time r)) := by
  have hps' := fun x h h' => (hps x h h').self_of_nhds
  have htime : Tendsto time (𝓝 0) (𝓝 t₀) :=
    ht ▸ hts.continuousOn.continuousAt (ball_mem_nhds _ (by positivity))
  -- the interior points of the curves do not lie on the threefold
  have hint : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → ∀ x ∈ offDiscs ρ r α β, path r x ∈ range i →
      x ∈ (𝓡∂ 2).boundary u.carrier := by
    have h0 : (0 : ℂ) ∈ halfDisc ρ := ⟨le_rfl, by simpa using hρ⟩
    have hρ' : Iio (ρ ^ 2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    have h1 := (isCompact_univ (X := u.carrier)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun r x => 0 < r → x ∈ offDiscs ρ r α β → path r x ∈ range i →
        x ∈ (𝓡∂ 2).boundary u.carrier) fun x _ => by
      by_cases hx : x ∈ α '' halfDisc ρ ∪ β '' halfDisc ρ
      · filter_upwards [continuousAt_fst.eventually_mem hρ',
          continuousAt_snd.eventually_mem ((isOpen_neck hα hβ).mem_nhds hx)] with q hq hq' h1 h2 h3
        exact mem_boundary_of_neck hflat hpα hpβ hα hβ ⟨h1, hq⟩ h2 hq' h3
      · have hxα : x ≠ α 0 := fun h => hx (.inl ⟨0, h0, h.symm⟩)
        have hxβ : x ≠ β 0 := fun h => hx (.inr ⟨0, h0, h.symm⟩)
        have h1 := eventually_mem_boundary_of_mem hi hc hJ.self_of_nhds hσ huJ (hu x) (fun h => by
          by_contra h1
          exact hui x (by rwa [← (𝓡∂ 2).compl_boundary]) h) hp (hps' x hxα hxβ) (by
            filter_upwards [eventually_forall_ne hα.contMDiffOn.continuousOn h0 hρ hxα,
              eventually_forall_ne hβ.contMDiffOn.continuousOn h0 hρ hxβ,
              continuousAt_fst.eventually_mem hρ'] with q h1 h2 h3 h4 h5
            exact (hpr q.1 ⟨h4, h3⟩).mem q.2 (fun a ha h => ⟨h1 a ha h, h2 a ha h⟩) h5)
        exact h1.mono fun q hq h2 _ => hq h2
    exact h1.mono fun r hr h2 x hx => hr x (mem_univ x) h2 hx
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((htime.eventually hJ).and (hint.and
    (eventually_forall_eq_or_glued hflat hpα hpβ (by rw [hi.2.1, finrank_euclideanSpace_fin]) hρ hα
      hβ hαβ hp hps' hu huu)))
  obtain ⟨ρ', hρ', hρρ, hρε⟩ : ∃ ρ' > 0, ρ' ≤ ρ ∧ ρ' ^ 2 ≤ ε := by
    refine ⟨min ρ (min 1 ε), by positivity, min_le_left _ _, ?_⟩
    have h2 : min ρ (min 1 ε) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : min ρ (min 1 ε) ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
    have h4 : 0 < min ρ (min 1 ε) := by positivity
    nlinarith
  have hr1 {r : ℝ} (hr : r ∈ Ioo 0 (ρ' ^ 2)) : r ∈ Ioo 0 (ρ ^ 2) :=
    ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hρ'.le hρρ 2)⟩
  have hr2 {r : ℝ} (hr : r ∈ Ioo 0 (ρ' ^ 2)) : r ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hr.1.le]
    exact hr.2.trans_le hρε
  -- the smaller discs
  have hoff {r : ℝ} (hr : r ∈ Ioo 0 (ρ' ^ 2)) : offDiscs ρ' r α β ⊆ offDiscs ρ r α β :=
    fun x hx a ha h => hx a ⟨ha.1, lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right hρρ
      (norm_nonneg a)).trans h).trans_lt (hr.2.trans_eq (sq ρ'))) hρ'.le⟩
      ((mul_le_mul_of_nonneg_right hρρ (norm_nonneg a)).trans h)
  have hww {r : ℝ} (hr : r ∈ Ioo 0 (ρ' ^ 2)) {x y : u.carrier} (hx : x ∈ offDiscs ρ r α β)
      (hy : y ∈ offDiscs ρ r α β) : path r x = path r y ↔
        x = y ∨ ∃ a ∈ halfDisc ρ, ∃ b ∈ halfDisc ρ, a * b = -r ∧ s(x, y) = s(α a, β b) := by
    refine ⟨(h1 r (hr2 hr)).2.2 hr.1 x hx y hy, ?_⟩
    rintro (rfl | ⟨a, ha, b, hb, h2, h3⟩)
    · rfl
    · have h4 := apply_eq_of_mul_eq hflat hpα hpβ (hr1 hr) ha hb h2
      rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h4, h4.symm]
  have h2 (r : ℝ) : ∃ (v : BareMap (range i)) (f : u.carrier → v.carrier), r ∈ Ioo 0 (ρ' ^ 2) →
      v.IsHolomorphic (fun _ => J' (time r)) ∧ IsClean E v ∧
        ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ f (offDiscs ρ r α β) ∧ SurjOn f (offDiscs ρ r α β) univ ∧
          ∀ x ∈ offDiscs ρ r α β, v.toFun (f x) = path r x ∧
            (BorderedRiemannSurface.orientation u.carrier).PreservesAt
              (BorderedRiemannSurface.orientation v.carrier) f x := by
    by_cases hr : r ∈ Ioo 0 (ρ' ^ 2)
    · obtain ⟨v, f, h⟩ := exists_bandCurve (h1 r (hr2 hr)).1 hr.1 hρ (hr1 hr).2 hα hβ hαβ
        (hpr r (hr1 hr)) ((h1 r (hr2 hr)).2.1 hr.1) fun x hx y hy => hww hr hx hy
      exact ⟨v, f, fun _ => h⟩
    · exact ⟨u, id, fun h => absurd h hr⟩
  choose v f hv hvc hf hfs hvf using h2
  have hαi : InjOn α (halfDisc ρ) := injOn_iff_injective.2 hα.isOpenEmbedding.injective
  have hβi : InjOn β (halfDisc ρ) := injOn_iff_injective.2 hβ.isOpenEmbedding.injective
  have hle {r : ℝ} {a : ℂ} (h : |r| ≤ ρ' * ‖a‖) : |r| ≤ ρ * ‖a‖ :=
    h.trans (mul_le_mul_of_nonneg_right hρρ (norm_nonneg a))
  have hd {a : ℂ} (ha : a ∈ halfDisc ρ') : a ∈ halfDisc ρ := ⟨ha.1, ha.2.trans_le hρρ⟩
  have hb : ball (0 : ℝ) (ρ' ^ 2) ⊆ ball 0 (ρ ^ 2) :=
    ball_subset_ball (pow_le_pow_left₀ hρ'.le hρρ 2)
  -- glued points do not both lie in the small half discs
  have hfar {r : ℝ} (hr : r ∈ Ioo 0 (ρ' ^ 2)) {a b : ℂ} (ha : ‖a‖ < ρ') (h : ‖a‖ * ‖b‖ = r) :
      ¬ρ' * ‖b‖ ≤ r := by
    rw [not_le, ← h]
    exact mul_lt_mul_of_pos_right ha (pos_of_mul_pos_right (h ▸ hr.1) (norm_nonneg a))
  refine ⟨{time := time
           curve := v
           chart := chart
           region := region
           radius := ρ'
           left := α
           right := β
           path := path
           map := f
           radius_pos := hρ'
           time_zero := ht
           contDiffOn_time := hts.mono hb
           isFlatChart := hflat
           isEdgeDisc_left := isEdgeDisc_of_le hα hρρ
           isEdgeDisc_right := isEdgeDisc_of_le hβ hρρ
           disjoint := hαβ.mono (image_mono fun a => hd) (image_mono fun a => hd)
           path_zero := hp
           eventually_contMDiffAt_path := hps
           path_left := fun r hr a ha h => hpα r (hb hr) a (hd ha) (hle h)
           path_right := fun r hr a ha h => hpβ r (hb hr) a (hd ha) (hle h)
           isClean := hvc
           isEdgeHolomorphic := fun r hr => ⟨(hv r hr).1, fun p _ => (hv r hr).2 p⟩
           contMDiffOn_map := fun r hr => (hf r hr).mono (hoff hr)
           preservesAt_map := fun r hr x hx => (hvf r hr x (hoff hr hx)).2
           map_mem_boundary_iff := fun r hr x hx => ?_
           curve_map := fun r hr x hx => (hvf r hr x (hoff hr hx)).1
           surjOn_map := fun r hr z _ => ?_
           map_eq_map_iff := fun r hr x hx y hy => ?_},
    rfl, rfl, rfl, rfl, rfl, rfl, hρρ, hv⟩
  · have h2 := (hvf r hr x (hoff hr hx)).1
    refine ⟨fun h => (h1 r (hr2 hr)).2.1 hr.1 x (hoff hr hx)
      (h2 ▸ (v r).mapsTo_boundary h), fun h => ?_⟩
    by_contra h3
    rw [← mem_compl_iff, (𝓡∂ 2).compl_boundary] at h3
    exact (hvc r hr).2.2.2 _ h3 (h2 ▸ (hpr r (hr1 hr)).mem x (hoff hr hx) h)
  · obtain ⟨x, hx, rfl⟩ := hfs r hr (mem_univ z)
    by_cases hx' : x ∈ offDiscs ρ' r α β
    · exact ⟨x, hx', rfl⟩
    simp only [offDiscs, mem_ofPred_eq, not_forall, not_and_or, not_not] at hx'
    obtain ⟨a, ha, hra, rfl | rfl⟩ := hx'
    · obtain ⟨b, hb, h3, h4⟩ := exists_mul_eq hr.1 (hd ha)
        (not_le.1 fun h => (hx a (hd ha) h).1 rfl)
      have h5 : β b ∈ offDiscs ρ' r α β := fun c hc h => ⟨fun h5 => hαβ.notMem_of_mem_right
        ⟨b, hb, rfl⟩ ⟨c, hd hc, h5.symm⟩, fun h5 => hfar hr ha.2 h4 (hβi hb (hd hc) h5 ▸ h)⟩
      refine ⟨β b, h5, (hvc r hr).2.1 ?_⟩
      rw [(hvf r hr _ (hoff hr h5)).1, (hvf r hr _ hx).1]
      exact (apply_eq_of_mul_eq hflat hpα hpβ (hr1 hr) (hd ha) hb h3).symm
    · obtain ⟨b, hb, h3, h4⟩ := exists_mul_eq hr.1 (hd ha)
        (not_le.1 fun h => (hx a (hd ha) h).2 rfl)
      have h5 : α b ∈ offDiscs ρ' r α β := fun c hc h => ⟨fun h5 => hfar hr ha.2 h4
        (hαi hb (hd hc) h5 ▸ h), fun h5 => hαβ.notMem_of_mem_left ⟨b, hb, rfl⟩ ⟨c, hd hc, h5.symm⟩⟩
      refine ⟨α b, h5, (hvc r hr).2.1 ?_⟩
      rw [(hvf r hr _ (hoff hr h5)).1, (hvf r hr _ hx).1]
      exact apply_eq_of_mul_eq hflat hpα hpβ (hr1 hr) hb (hd ha) ((mul_comm b a).trans h3)
  · rw [← (hvc r hr).2.1.eq_iff, (hvf r hr _ (hoff hr hx)).1, (hvf r hr _ (hoff hr hy)).1,
      hww hr (hoff hr hx) (hoff hr hy)]
    refine or_congr_right ⟨?_, fun ⟨a, ha, b, hb, h⟩ => ⟨a, hd ha, b, hd hb, h⟩⟩
    rintro ⟨a, ha, b, hb, h2, h3⟩
    have h4 : ‖a‖ * ‖b‖ = r := by
      rw [← norm_mul, h2, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have h5 : α a ∈ offDiscs ρ' r α β ∧ β b ∈ offDiscs ρ' r α β := by
      rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hx, hy⟩, ⟨hy, hx⟩]
    have h6 {a b : ℂ} (h : ‖a‖ * ‖b‖ = r) (h' : ρ' ≤ ‖a‖) : ‖b‖ < ρ' ∧ ρ' * ‖b‖ ≤ r := by
      have h7 : ρ' * ‖b‖ ≤ r := h ▸ mul_le_mul_of_nonneg_right h' (norm_nonneg b)
      exact ⟨lt_of_mul_lt_mul_left (h7.trans_lt (hr.2.trans_eq (sq ρ'))) hρ'.le, h7⟩
    refine ⟨a, ⟨ha.1, not_le.1 fun h => ?_⟩, b, ⟨hb.1, not_le.1 fun h => ?_⟩, h2, h3⟩
    · exact (h5.2 b ⟨hb.1, (h6 h4 h).1⟩ (h6 h4 h).2).2 rfl
    · rw [mul_comm] at h4
      exact (h5.1 a ⟨ha.1, (h6 h4 h).1⟩ (h6 h4 h).2).1 rfl

/-- **Curves with a hole.** Let maps of the domain of `u` tend to `u` off an interior point, where
they are parts of the conics `x ^ 2 + y ^ 2 = 4 * r`. They give the curves with a hole there. -/
theorem exists_hole_of_path [T2Space X] (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : ∀ᶠ t in 𝓝 t₀, IsAlmostComplexStructure (J' t))
    (hσ : σ.IsTamed (J' t₀)) (hρ : 0 < ρ) (ht : time 0 = t₀)
    (hts : ContDiffOn ℝ ∞ time (ball 0 (ρ ^ 2)))
    (hflat : IsFlatChart (fun r => J' (time r)) i chart region) {δ : ℂ → u.carrier}
    (hδ : IsOpenEmbedding fun a : ball (0 : ℂ) ρ => δ a)
    (hδs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ δ (ball 0 ρ))
    (hδi : ∀ a ∈ ball 0 ρ, δ a ∈ (𝓡∂ 2).interior u.carrier) (hp : path 0 = u.toFun)
    (hps : ∀ x, x ≠ δ 0 → ∀ᶠ q in 𝓝 ((0 : ℝ), x),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => path q.1 q.2) q)
    (hpδ : ∀ r ∈ ball 0 (ρ ^ 2), ∀ a ∈ ball 0 ρ, |r| ≤ ρ * ‖a‖ → (r, path r (δ a)) ∈ region ∧
      chart r (path r (δ a)) = ![a + r / a, -Complex.I * (a - r / a), 0])
    (hpr : ∀ r ∈ Ioo 0 (ρ ^ 2),
      IsCurveOn (J' (time r)) (range i) (path r) (δ '' {a | ρ * ‖a‖ ≤ r})ᶜ)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (huJ : u.IsHolomorphic (fun _ => J' t₀)) (hui : Function.Injective u.toFun)
    (huL : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∈ range i ↔ p = δ 0) :
    ∃ B : Hole J' i t₀ u, B.time = time ∧ B.chart = chart ∧ B.region = region ∧ B.disc = δ ∧
      B.path = path ∧ B.radius ≤ ρ ∧
      ∀ r ∈ Ioo 0 (B.radius ^ 2), (B.curve r).IsHolomorphic (fun _ => J' (B.time r)) := by
  have hps' := fun x h => (hps x h).self_of_nhds
  have htime : Tendsto time (𝓝 0) (𝓝 t₀) :=
    ht ▸ hts.continuousOn.continuousAt (ball_mem_nhds _ (by positivity))
  -- the points on the threefold are those of the boundary and of a circle
  have hint : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → ∀ x ∉ δ '' {a | ‖a‖ ^ 2 < r}, path r x ∈ range i ↔
      x ∈ (𝓡∂ 2).boundary u.carrier ∪ δ '' {a | ‖a‖ ^ 2 = r} := by
    have h0 : (0 : ℂ) ∈ ball 0 ρ := mem_ball_self hρ
    have hρ' : Iio (ρ ^ 2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    have hN : IsOpen (δ '' ball 0 ρ) := by
      rw [image_eq_range]
      exact hδ.isOpen_range
    have hb {r : ℝ} (hr : r ∈ Ioo 0 (ρ ^ 2)) {a : ℂ} (ha : ρ * ‖a‖ ≤ r) :
        ‖a‖ < ρ ∧ ‖a‖ ^ 2 < r := by
      have h1 : ‖a‖ < ρ := lt_of_mul_lt_mul_left (ha.trans_lt (hr.2.trans_eq (sq ρ))) hρ.le
      refine ⟨h1, ?_⟩
      rcases (norm_nonneg a).eq_or_lt with h2 | h2
      · simpa [← h2] using hr.1
      · nlinarith
    have h1 := (isCompact_univ (X := u.carrier)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun r x => 0 < r → x ∉ δ '' {a | ‖a‖ ^ 2 < r} → path r x ∈ range i →
        x ∈ (𝓡∂ 2).boundary u.carrier ∪ δ '' {a | ‖a‖ ^ 2 = r}) fun x _ => by
      by_cases hx : x ∈ δ '' ball 0 ρ
      · filter_upwards [continuousAt_fst.eventually_mem hρ',
          continuousAt_snd.eventually_mem (hN.mem_nhds hx)] with q hq ⟨a, ha, ha'⟩ h1 h2 h3
        rw [← ha'] at h2 h3 ⊢
        exact .inr ⟨a, (mem_range_iff_of_hole hflat hpδ ⟨h1, hq⟩ ha
          (not_lt.1 fun h => h2 ⟨a, h, rfl⟩)).1 h3, rfl⟩
      · have hx0 : x ≠ δ 0 := fun h => hx ⟨0, h0, h.symm⟩
        have h1 := eventually_mem_boundary_of_mem hi hc hJ.self_of_nhds hσ huJ (hu x) (fun h => by
          by_contra h1
          rw [← mem_compl_iff, (𝓡∂ 2).compl_boundary] at h1
          exact hx0 ((huL x h1).1 h)) hp (hps' x hx0) (by
            filter_upwards [eventually_forall_ne hδs.continuousOn h0 hρ hx0,
              continuousAt_fst.eventually_mem hρ'] with q h1 h2 h3 h4
            exact (hpr q.1 ⟨h3, h2⟩).mem q.2 (fun ⟨a, ha, h⟩ => h1 a
              (mem_ball_zero_iff.2 (hb ⟨h3, h2⟩ ha).1) ha h.symm) h4)
        exact h1.mono fun q hq h2 _ h3 => .inl (hq h2 h3)
    filter_upwards [h1, hρ'] with r hr hrρ h2 x hx
    refine ⟨hr x (mem_univ x) h2 hx, ?_⟩
    rintro (h | ⟨a, ha, rfl⟩)
    · exact (hpr r ⟨h2, hrρ⟩).mem x (fun ⟨a, ha, h⟩ => hx ⟨a, (hb ⟨h2, hrρ⟩ ha).2, h⟩) h
    · have h3 : ‖a‖ ^ 2 = r := ha
      refine (mem_range_iff_of_hole hflat hpδ ⟨h2, hrρ⟩ (mem_ball_zero_iff.2 ?_) h3.ge).2 h3
      exact lt_of_pow_lt_pow_left₀ 2 hρ.le (h3.trans_lt hrρ)
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((htime.eventually hJ).and (hint.and
    (eventually_injOn_of_hole hflat hpδ (by rw [hi.2.1, finrank_euclideanSpace_fin]) hρ hδ hp hps'
      hu hui)))
  obtain ⟨ρ', hρ', hρρ, hρε⟩ := exists_radius hρ hε
  have hr1 {r : ℝ} (hr : r ∈ Ioo 0 (ρ' ^ 2)) : r ∈ Ioo 0 (ρ ^ 2) :=
    ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hρ'.le hρρ 2)⟩
  have hr2 {r : ℝ} (hr : r ∈ Ioo 0 (ρ' ^ 2)) : r ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hr.1.le]
    exact hr.2.trans_le hρε
  have h2 (r : ℝ) : ∃ (v : BareMap (range i)) (f : u.carrier → v.carrier), r ∈ Ioo 0 (ρ' ^ 2) →
      v.IsHolomorphic (fun _ => J' (time r)) ∧ IsClean E v ∧
        ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ f (δ '' {a | ‖a‖ ^ 2 < r})ᶜ ∧
        BijOn f (δ '' {a | ‖a‖ ^ 2 < r})ᶜ univ ∧
        (∀ x ∉ δ '' {a | ‖a‖ ^ 2 < r}, v.toFun (f x) = path r x) ∧
        ∀ x ∉ δ '' {a | ‖a‖ ^ 2 ≤ r}, (BorderedRiemannSurface.orientation u.carrier).PreservesAt
          (BorderedRiemannSurface.orientation v.carrier) f x := by
    by_cases hr : r ∈ Ioo 0 (ρ' ^ 2)
    · have hrρ := hr1 hr
      have hset (a : ℂ) : ρ * ‖a‖ ≤ r ↔ ‖a‖ ^ 2 ≤ r ^ 2 / ρ ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm, ← mul_pow,
          pow_le_pow_iff_left₀ (by positivity) hr.1.le two_ne_zero]
      have hK : IsClosed (δ '' {a | ρ * ‖a‖ ≤ r}) := by
        have h3 : {a : ℂ | ρ * ‖a‖ ≤ r} = closedBall 0 (r / ρ) := by
          ext a
          rw [mem_closedBall_zero_iff, le_div_iff₀ hρ, mul_comm]
          rfl
        rw [h3]
        refine ((isCompact_closedBall _ _).image_of_continuousOn
          (hδs.continuousOn.mono (closedBall_subset_ball ?_))).isClosed
        rw [div_lt_iff₀ hρ, ← sq]
        exact hrρ.2
      obtain ⟨v, f, h⟩ := exists_holeCurve (h1 r (hr2 hr)).1 hr.1 hρ hrρ.2 hδ hδs hδi
        (w := path r) (s := r ^ 2 / ρ ^ 2) (by
          rw [div_lt_iff₀ (by positivity), sq r]
          exact mul_lt_mul_of_pos_left hrρ.2 hr.1) (by
          simp only [← hset]
          exact hpr r hrρ) (fun a ha h => by
          rw [← not_le, ← hset, not_le] at h
          refine mfderiv_I_of_hole hflat hpδ hδs hrρ hK.isOpen_compl (hpr r hrρ).contMDiffOn ha ?_ h
          rintro ⟨b, hb, hab⟩
          have h3 : b ∈ ball 0 ρ := mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left
            ((show ρ * ‖b‖ ≤ r from hb).trans_lt (hrρ.2.trans_eq (sq ρ))) hρ.le)
          have h4 : b = a := injOn_iff_injective.2 hδ.injective h3 ha hab
          exact h.not_ge (h4 ▸ hb)) ((h1 r (hr2 hr)).2.1 hr.1) ((h1 r (hr2 hr)).2.2 hr.1)
      exact ⟨v, f, fun _ => h⟩
    · exact ⟨u, id, fun h => absurd h hr⟩
  choose v f hv hvc hf hfb hvf hfo using h2
  have hb : ball (0 : ℝ) (ρ' ^ 2) ⊆ ball 0 (ρ ^ 2) :=
    ball_subset_ball (pow_le_pow_left₀ hρ'.le hρρ 2)
  have hd : ball (0 : ℂ) ρ' ⊆ ball 0 ρ := ball_subset_ball hρρ
  refine ⟨{time := time
           curve := v
           chart := chart
           region := region
           radius := ρ'
           disc := δ
           path := path
           map := f
           radius_pos := hρ'
           time_zero := ht
           contDiffOn_time := hts.mono hb
           isFlatChart := hflat
           isOpenEmbedding_disc := inter_eq_right.2 hd ▸ isOpenEmbedding_inter_ball hδ ρ'
           contMDiffOn_disc := hδs.mono hd
           disc_mem_interior := fun a ha => hδi a (hd ha)
           path_zero := hp
           eventually_contMDiffAt_path := hps
           path_disc := fun r hr a ha h => hpδ r (hb hr) a (hd ha)
             (h.trans (mul_le_mul_of_nonneg_right hρρ (norm_nonneg a)))
           isClean := hvc
           isEdgeHolomorphic := fun r hr => ⟨(hv r hr).1, fun p _ => (hv r hr).2 p⟩
           contMDiffOn_map := hf
           preservesAt_map := hfo
           map_mem_boundary_iff := fun r hr x hx => ?_
           curve_map := hvf
           bijOn_map := hfb},
    rfl, rfl, rfl, rfl, rfl, hρρ, hv⟩
  rw [← (h1 r (hr2 hr)).2.1 hr.1 x hx, ← hvf r hr x hx]
  refine ⟨fun h => (v r).mapsTo_boundary h, fun h => ?_⟩
  by_contra h3
  rw [← mem_compl_iff, (𝓡∂ 2).compl_boundary] at h3
  exact (hvc r hr).2.2.2 _ h3 h

end BareCurves
