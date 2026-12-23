/-
A chart family along a triangle from static coordinates.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.ChartOfCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperators
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoordinates

/-!
# Chart families along a triangle

Static coordinates along a map of the punctured strip invert to a family defined on a tube of
uniform radius about the section `p ↦ F (p, g p)`, which is small near the vertices.  Moved by a
field that is real on the edges, vanishes near the vertices and is close to this section, it is a
chart family in which the map is a section with values as small as one likes.

## Main results

* `FloerAnalysis.IsTriangleCoordinates.exists_inverse`: the inverse family.
* `FloerAnalysis.IsTriangleCoordinates.exists_tube`: it contains a tube of uniform radius.
* `FloerAnalysis.IsTriangleCoordinates.exists_small`: the section is small near the vertices.
* `FloerAnalysis.IsTriangleCoordinates.exists_chart`: the chart families.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

/-- A point near a point of an open edge has the same abscissa if it lies on that edge. -/
theorem fst_eq_of_mem_openEdge {a : Fin 3} {p q : ℝ × ℝ} (hp : p ∈ openEdge a)
    (hq : q ∈ openEdge a) : q.1 = p.1 := by
  fin_cases a <;> simp [openEdge] at hp hq <;> simp [hp, hq]

/-- An open edge is open along the time. -/
theorem eventually_mem_openEdge {a : Fin 3} {p : ℝ × ℝ} (hp : p ∈ openEdge a) :
    ∀ᶠ t in 𝓝 p.2, ((p.1, t) : ℝ × ℝ) ∈ openEdge a := by
  obtain ⟨s, t⟩ := p
  fin_cases a <;> simp [openEdge] at hp ⊢
  · exact hp
  · exact ⟨hp.1, eventually_lt_nhds hp.2⟩
  · exact ⟨hp.1, eventually_gt_nhds hp.2⟩

/-- Off the origin the closed edges are the open ones. -/
theorem mem_openEdge_of_closedEdge {a : Fin 3} {p : ℝ × ℝ} (hp : p ∈ closedEdge a)
    (h0 : p ≠ 0) : p ∈ openEdge a := by
  obtain ⟨s, t⟩ := p
  fin_cases a <;> simp [closedEdge, openEdge] at hp h0 ⊢ <;> grind

/-- The closed edges are closed. -/
theorem isClosed_closedEdge (a : Fin 3) : IsClosed (closedEdge a) := by
  fin_cases a
  exacts [isClosed_singleton.prod isClosed_univ, isClosed_singleton.prod isClosed_Iic,
    isClosed_singleton.prod isClosed_Ici]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {T : Fin 3 → Set X} {vert : Fin 3 → X} {g : ℝ × ℝ → X}
  {e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)}
  {S : Fin 3 → Fin 3 → Submodule ℝ (Fin d → ℂ)} {Ω : Set (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ}
  {Γ : Fin 3 → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {F : (ℝ × ℝ) × X → Fin d → ℂ}
  {O : Set ((ℝ × ℝ) × X)} {R δ ε : ℝ}

namespace IsTriangleCoordinates

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a vertex the points of the narrower region have a compact set of representatives. -/
theorem exists_end_representatives (h : IsTriangleCoordinates T g e Ω κ Γ F O R δ ε) (k : Fin 3) :
    ∃ K, IsCompact K ∧ K ⊆ triangleEnd Ω R δ ε k ∧ ∀ p ∈ triangleEnd Ω R (δ / 2) ε k,
      (k = 1 → p ∈ triangleStrip) → ∃ q ∈ K, p ∈ triangleEnd Ω R δ ε k ∧ Γ k p = Γ k q := by
  have hδ := h.delta_pos
  have hε := h.eps_pos
  have hsub : Icc (-(δ / 2)) (1 + δ / 2) ⊆ Ioo (-δ) (1 + δ) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  fin_cases k
  · refine ⟨Icc (-(δ / 2)) (1 + δ / 2) ×ˢ {-(R + 1)}, isCompact_Icc.prod isCompact_singleton,
      fun q hq => ⟨hsub hq.1, show q.2 < -R by rw [hq.2]; linarith⟩, fun p hp _ => ?_⟩
    refine ⟨(p.1, -(R + 1)), ⟨Ioo_subset_Icc_self hp.1, rfl⟩,
      ⟨hsub (Ioo_subset_Icc_self hp.1), hp.2⟩, h.static_end 0 p ?_ _ ?_ rfl⟩
    · exact ⟨hsub (Ioo_subset_Icc_self hp.1), hp.2⟩
    · exact ⟨hsub (Ioo_subset_Icc_self hp.1), show -(R + 1) < -R by linarith⟩
  · set K : Set (ℝ × ℝ) :=
      ((Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) ∩ closedBall 0 (ε / 2)) \ ball 0 (ε / 4)
    have hK : K ⊆ triangleStrip := fun q hq => ⟨⟨hq.1.1.1, mem_univ _⟩, fun h0 => hq.2 (by
      rw [mem_singleton_iff.1 h0]; exact mem_ball_self (by linarith))⟩
    have hKe : K ⊆ triangleEnd Ω R δ ε 1 := fun q hq =>
      ⟨h.subset_domain (hK hq), closedBall_subset_ball (by linarith) hq.1.2⟩
    refine ⟨K, ((isCompact_Icc.prod isCompact_Icc).inter_right isClosed_closedBall).diff
      isOpen_ball, hKe, fun p hp hps => ?_⟩
    have hps' := hps rfl
    have hre : (cornerCoord p).1 ∈ Icc (0 : ℝ) 1 :=
      re_cornerMap_mem (c := 0) (equivRealProd_symm_mem hps').1
    obtain ⟨q, hq, hlow, hup, he⟩ := exists_cornerCoord_fst_eq (half_pos hε)
      (by linarith [h.eps_le]) hre
    have hqK : q ∈ K := by
      refine ⟨⟨⟨hq.1.1, abs_le.1 ((norm_snd_le q).trans (hup.trans ?_))⟩,
        mem_closedBall_zero_iff.2 hup⟩, fun hb => ?_⟩
      · linarith [h.eps_le]
      · rw [mem_ball_zero_iff] at hb; linarith
    refine ⟨q, hqK, hp, h.static_end 1 p hp q (hKe hqK) ?_⟩
    show κ p = κ q
    rw [h.abscissa p hps', h.abscissa q hq, he]
  · refine ⟨Icc (-(δ / 2)) (1 + δ / 2) ×ˢ {R + 1}, isCompact_Icc.prod isCompact_singleton,
      fun q hq => ⟨hsub hq.1, show R < q.2 by rw [hq.2]; linarith⟩, fun p hp _ => ?_⟩
    refine ⟨(p.1, R + 1), ⟨Ioo_subset_Icc_self hp.1, rfl⟩,
      ⟨hsub (Ioo_subset_Icc_self hp.1), hp.2⟩, h.static_end 2 p ?_ _ ?_ rfl⟩
    · exact ⟨hsub (Ioo_subset_Icc_self hp.1), hp.2⟩
    · exact ⟨hsub (Ioo_subset_Icc_self hp.1), show R < R + 1 by linarith⟩

variable [T2Space X]

omit [T2Space X] in
/-- Near a vertex the coordinates have invertible derivative. -/
theorem bijective_sliceDeriv_end (h : IsTriangleCoordinates T g e Ω κ Γ F O R δ ε)
    (he : GLUA.AreSmoothCharts e) {k : Fin 3} {p : ℝ × ℝ} (hp : p ∈ triangleEnd Ω R δ ε k)
    {z : X} (hz : z ∈ (e k).source) : Function.Bijective (GLUA.sliceDeriv F (p, z)) := by
  have hev : ((fun y => F (p, y)) ∘ (e k).symm) =ᶠ[𝓝 (e k z)] Γ k p := by
    filter_upwards [(e k).open_target.mem_nhds ((e k).map_source hz)] with b hb
    show F (p, (e k).symm b) = _
    rw [h.value_end k p hp _ ((e k).map_target hb), (e k).right_inv hb]
  have hd : GLUA.sliceDeriv F (p, z) = (Γ k p).comp (GLUA.coordDeriv (e k) z) :=
    GLUA.coordDeriv_eq_of_change he hz ((Γ k p).hasFDerivAt.congr_of_eventuallyEq hev)
  have hi : Function.Injective (GLUA.sliceDeriv F (p, z)) := by
    rw [hd]
    exact (h.injective_end k p hp).comp (GLUA.injective_mfderiv_chart he hz)
  exact ⟨hi, LinearMap.surjective_of_injective (f := (GLUA.sliceDeriv F (p, z)).toLinearMap) hi⟩

/-- **The inverse family.**  It is defined near the section and over all chart values at the
vertices, and near the section it is real exactly on the three sets over the edges. -/
theorem exists_inverse (h : IsTriangleCoordinates T g e Ω κ Γ F O R δ ε)
    (hd : IsTriangleData T vert g e S) :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W : Set ((ℝ × ℝ) × X)),
      IsOpen V ∧ IsOpen W ∧ W ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V ∧
      (∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2) ∧
      (∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2) ∧
      (∀ p ∈ triangleStrip, (p, g p) ∈ W) ∧
      (∀ k, ∀ p ∈ triangleEnd Ω R δ ε k, ∀ z ∈ (e k).source, (p, z) ∈ W) ∧
      ∀ a, ∀ p ∈ openEdge a, ∀ᶠ r in 𝓝 ((p, F (p, g p)) : (ℝ × ℝ) × (Fin d → ℂ)),
        r.1 ∈ openEdge a → (Φ r ∈ T a ↔ r.2 ∈ realVectors d) := by
  have : Nonempty X := ⟨g 0⟩
  -- the part away from the vertices
  set L : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) \ ball 0 (ε / 2)
  have hLs : L ⊆ triangleStrip := fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, fun h0 => hp.2 (by
    rw [mem_singleton_iff.1 h0]; exact mem_ball_self (half_pos h.eps_pos))⟩
  obtain ⟨Nm, hNm, hKNm, hNmO, hNmi, hNmb⟩ := GLUA.exists_isOpen_injOn h.isOpen h.contMDiffOn
    (K := (fun p => (p, g p)) '' L)
    (((isCompact_Icc.prod isCompact_Icc).diff isOpen_ball).image_of_continuousOn
      (continuousOn_id.prodMk (hd.contMDiffOn.continuousOn.mono hLs)))
    (by rintro _ ⟨p, hp, rfl⟩; exact (h.graph p (hLs hp)).1)
    (by rintro _ ⟨p, hp, rfl⟩; exact (h.graph p (hLs hp)).2)
    (by
      rintro _ ⟨p, -, rfl⟩ _ ⟨p', -, rfl⟩ hpp'
      obtain rfl : p = p' := congrArg Prod.fst hpp'
      rfl)
  set W : Set ((ℝ × ℝ) × X) :=
    Nm ∪ (O ∩ Prod.fst ⁻¹' ⋃ k, triangleEnd Ω R δ ε k) with hW
  have hWo : IsOpen W := hNm.union (h.isOpen.inter
    ((isOpen_iUnion fun k => isOpen_triangleEnd h.isOpen_domain R δ ε k).preimage continuous_fst))
  have hWO : W ⊆ O := union_subset hNmO inter_subset_left
  have hWi : InjOn (fun q => (q.1, F q)) W := by
    rintro ⟨p, z⟩ hz ⟨p', z'⟩ hz' hpp
    obtain ⟨rfl, hval⟩ := Prod.ext_iff.1 hpp
    by_cases hk : p ∈ ⋃ k, triangleEnd Ω R δ ε k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hk
      have h1 := (h.mem_end k p hk z).1 (hWO hz)
      have h2 := (h.mem_end k p hk z').1 (hWO hz')
      dsimp only at hval
      rw [h.value_end k p hk z h1, h.value_end k p hk z' h2] at hval
      exact Prod.ext rfl ((e k).injOn h1 h2 (h.injective_end k p hk hval))
    · exact hNmi (hz.resolve_right fun h' => hk h'.2) (hz'.resolve_right fun h' => hk h'.2) hpp
  have hWb : ∀ q ∈ W, Function.Bijective (GLUA.sliceDeriv F q) := by
    rintro ⟨p, z⟩ (hq | ⟨hq, hk⟩)
    · exact hNmb _ hq
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hk
      exact h.bijective_sliceDeriv_end hd.smooth_charts hk ((h.mem_end k p hk z).1 hq)
  obtain ⟨himg, Φ, hΦl, hΦs⟩ := GLUA.exists_fibreInverse h.contMDiffOn hWo hWO hWi hWb
  set V := (fun q => (q.1, F q)) '' W
  have hVo : IsOpen V := himg W subset_rfl hWo
  have hright : ∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2 := by
    rintro r ⟨q, hq, rfl⟩
    show (q.1, Φ (q.1, F q)) ∈ W ∧ F (q.1, Φ (q.1, F q)) = F q
    rw [hΦl q hq]
    exact ⟨hq, rfl⟩
  have hleft : ∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2 := fun q hq =>
    ⟨mem_image_of_mem _ hq, hΦl q hq⟩
  have hgW : ∀ p ∈ triangleStrip, (p, g p) ∈ W := by
    rintro p hp
    by_cases hk : p ∈ ⋃ k, triangleEnd Ω R δ ε k
    · exact Or.inr ⟨(h.graph p hp).1, hk⟩
    refine Or.inl (hKNm ⟨p, ⟨⟨hp.1.1, ?_, ?_⟩, fun hb => hk (mem_iUnion.2 ⟨1, ?_⟩)⟩, rfl⟩)
    · by_contra hlt
      exact hk (mem_iUnion.2 ⟨0, ⟨by linarith [hp.1.1.1, h.delta_pos],
        by linarith [hp.1.1.2, h.delta_pos]⟩, show p.2 < -R by linarith [not_le.1 hlt]⟩)
    · by_contra hlt
      exact hk (mem_iUnion.2 ⟨2, ⟨by linarith [hp.1.1.1, h.delta_pos],
        by linarith [hp.1.1.2, h.delta_pos]⟩, show R < p.2 by linarith [not_le.1 hlt]⟩)
    · exact ⟨h.subset_domain hp, ball_subset_ball (by linarith [h.eps_pos]) hb⟩
  refine ⟨Φ, V, W, hVo, hWo, hWO, hΦs, hright, hleft, hgW,
    fun k p hp z hz => Or.inr ⟨(h.mem_end k p hp z).2 hz, mem_iUnion.2 ⟨k, hp⟩⟩, fun a p hp => ?_⟩
  have hps := (openEdge_subset a hp).2
  obtain ⟨c, hc, hzc, hcT⟩ := hd.flattened a _ (hd.mem_edge a p hp)
  have hnear : ∀ᶠ b : ℝ × X in 𝓝 (p.2, g p),
      b.2 ∈ T a → F ((p.1, b.1), b.2) ∈ realVectors d := by
    filter_upwards [(continuous_fst.tendsto (p.2, g p)).eventually (eventually_mem_openEdge hp),
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd :
        Continuous fun b : ℝ × X => ((p.1, b.1), b.2)).continuousAt.preimage_mem_nhds
        (h.isOpen.mem_nhds (show ((p.1, p.2), g p) ∈ O from (h.graph p hps).1))] with b hb hbO hbT
    exact h.edge_mem a _ hb _ hbO hbT
  filter_upwards [GLUA.eventually_mem_iff_mem_realVectors hWo hVo (h.contMDiffOn.mono hWO) hΦs
    hleft hright (σ := p.1) (t₀ := p.2) (hgW p hps) (hd.mem_edge a p hp) hzc
    (contMDiffOn_of_mem_maximalAtlas hc) (contMDiffOn_symm_of_mem_maximalAtlas hc) hcT hnear]
    with r hr hra
  exact hr (fst_eq_of_mem_openEdge hp hra)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] in
/-- The section is small near the vertices, and lies there in the narrower regions. -/
theorem exists_small (h : IsTriangleCoordinates T g e Ω κ Γ F O R δ ε)
    (hd : IsTriangleData T vert g e S) {η : ℝ} (hη : 0 < η) :
    ∃ M > R, ∃ a ∈ Ioo 0 ε, ∀ p ∈ triangleStrip, ‖p‖ ≤ a ∨ M ≤ |p.2| →
      (∃ k, p ∈ triangleEnd Ω R (δ / 2) ε k) ∧ ‖F (p, g p)‖ < η := by
  have hδ := h.delta_pos
  -- the linear maps are bounded
  have hbound : ∀ k, ∃ B > 0, ∀ p ∈ triangleEnd Ω R (δ / 2) ε k, p ∈ triangleStrip →
      p ∈ triangleEnd Ω R δ ε k ∧ ‖Γ k p‖ ≤ B := fun k => by
    obtain ⟨K, hK, hKe, hrep⟩ := h.exists_end_representatives k
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((h.continuousOn_end k).mono hKe)
    refine ⟨max B 1, lt_max_of_lt_right one_pos, fun p hp hps => ?_⟩
    obtain ⟨q, hq, hpe, hΓ⟩ := hrep p hp fun _ => hps
    exact ⟨hpe, hΓ ▸ (hB q hq).trans (le_max_left _ _)⟩
  choose B hB0 hB using hbound
  set U : Fin 3 → Set X := fun k => (e k).source ∩ e k ⁻¹' ball 0 (η / B k)
  have hU : ∀ k, U k ∈ 𝓝 (vert k) := fun k =>
    ((e k).continuousOn.isOpen_inter_preimage (e k).open_source isOpen_ball).mem_nhds
      ⟨hd.mem_source k, by simp [hd.chart_zero k, hη, hB0 k]⟩
  obtain ⟨M₀, hM₀⟩ := hd.tendsto_bottom _ (hU 0)
  obtain ⟨M₂, hM₂⟩ := hd.tendsto_top _ (hU 2)
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hd.continuousOn 0 ⟨by simp, mem_univ _⟩).preimage_mem_nhdsWithin
      (show U 1 ∈ 𝓝 (g 0) by rw [hd.map_zero]; exact hU 1))
  refine ⟨max (R + 1) (max M₀ M₂), (lt_add_one R).trans_le (le_max_left _ _), min a ε / 2,
    ⟨by linarith [lt_min ha h.eps_pos], by linarith [min_le_right a ε, h.eps_pos]⟩,
    fun p hp hfar => ?_⟩
  obtain ⟨k, hk, hgk⟩ : ∃ k, p ∈ triangleEnd Ω R (δ / 2) ε k ∧ g p ∈ U k := by
    have hs : p.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) :=
      ⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩
    rcases hfar with hn | hn
    · refine ⟨1, ⟨h.subset_domain hp, mem_ball_zero_iff.2 ?_⟩,
        hball ⟨mem_ball_zero_iff.2 ?_, hp.1⟩⟩ <;>
        linarith [min_le_right a ε, min_le_left a ε, lt_min ha h.eps_pos]
    · rw [max_le_iff, max_le_iff] at hn
      rcases le_abs.1 (le_refl |p.2|) with ht | ht
      · exact ⟨2, ⟨hs, show R < p.2 by linarith [hn.1]⟩, hM₂ p hp.1 (by linarith [hn.2.2])⟩
      · exact ⟨0, ⟨hs, show p.2 < -R by linarith [hn.1]⟩, hM₀ p hp.1 (by linarith [hn.2.1])⟩
  refine ⟨⟨k, hk⟩, ?_⟩
  obtain ⟨hpe, hΓ⟩ := hB k p hk hp
  rw [h.value_end k p hpe _ hgk.1]
  refine ((Γ k p).le_of_opNorm_le hΓ _).trans_lt ?_
  rw [← lt_div_iff₀' (hB0 k)]
  exact mem_ball_zero_iff.1 hgk.2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] in
/-- Near a vertex the inverse family does not change along a common linear map. -/
theorem inverse_static (h : IsTriangleCoordinates T g e Ω κ Γ F O R δ ε)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    (hWO : W ⊆ O) (hright : ∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2)
    (hleft : ∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2)
    (hend : ∀ k, ∀ p ∈ triangleEnd Ω R δ ε k, ∀ z ∈ (e k).source, (p, z) ∈ W) {k : Fin 3}
    {p q : ℝ × ℝ} {v : Fin d → ℂ} (hp : p ∈ triangleEnd Ω R δ ε k)
    (hq : q ∈ triangleEnd Ω R δ ε k) (hΓ : Γ k p = Γ k q) (hv : (p, v) ∈ V) :
    (q, v) ∈ V ∧ Φ (p, v) = Φ (q, v) := by
  obtain ⟨hW, hF⟩ := hright _ hv
  have hz := (h.mem_end k p hp _).1 (hWO hW)
  obtain ⟨hV, hΦ⟩ := hleft _ (hend k q hq _ hz)
  have hFq : F (q, Φ (p, v)) = v := by
    rw [h.value_end k q hq _ hz, ← hΓ, ← h.value_end k p hp _ hz]; exact hF
  rw [hFq] at hV hΦ
  exact ⟨hV, hΦ.symm⟩

/-- **The tube.**  The inverse family is defined, and real exactly on the three sets over the
edges, on a tube of uniform radius about the section, and on a ball of this radius at the
vertices. -/
theorem exists_tube (h : IsTriangleCoordinates T g e Ω κ Γ F O R δ ε)
    (hd : IsTriangleData T vert g e S) :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W : Set ((ℝ × ℝ) × X)),
      IsOpen V ∧ IsOpen W ∧ W ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V ∧
      (∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2) ∧
      (∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2) ∧
      (∀ p ∈ triangleStrip, (p, g p) ∈ W) ∧
      (∀ k, ∀ p ∈ triangleEnd Ω R δ ε k, ∀ z ∈ (e k).source, (p, z) ∈ W) ∧
      ∃ ρ > 0, (∀ p ∈ triangleStrip, ∀ v ∈ closedBall (F (p, g p)) ρ, (p, v) ∈ V ∧
          ∀ a, p ∈ openEdge a → (Φ (p, v) ∈ T a ↔ v ∈ realVectors d)) ∧
        ∀ k, ∀ p ∈ triangleEnd Ω R (δ / 2) ε k, (k = 1 → p ∈ triangleStrip) →
          ∀ v ∈ closedBall (0 : Fin d → ℂ) ρ, (p, v) ∈ V := by
  obtain ⟨Φ, V, W, hVo, hWo, hWO, hΦs, hright, hleft, hgW, hend, hedge⟩ := h.exists_inverse hd
  -- balls of uniform radius at the vertices
  have hball : ∀ k, ∃ r > 0, ∀ p ∈ triangleEnd Ω R (δ / 2) ε k, (k = 1 → p ∈ triangleStrip) →
      p ∈ triangleEnd Ω R δ ε k ∧ ∀ v ∈ ball (0 : Fin d → ℂ) r, (p, v) ∈ V := fun k => by
    obtain ⟨K, hK, hKe, hrep⟩ := h.exists_end_representatives k
    obtain ⟨r, hr, hsub⟩ := (hK.prod (isCompact_singleton (x := (0 : Fin d → ℂ)))
      ).exists_thickening_subset_open hVo (fun q hq => by
        have hv := (hleft _ (hend k q.1 (hKe hq.1) _ (hd.mem_source k))).1
        rw [h.value_end k q.1 (hKe hq.1) _ (hd.mem_source k), hd.chart_zero, map_zero] at hv
        rw [← Prod.mk.eta (p := q), mem_singleton_iff.1 hq.2]
        exact hv)
    refine ⟨r, hr, fun p hp hps => ?_⟩
    obtain ⟨q, hq, hpe, hΓ⟩ := hrep p hp hps
    refine ⟨hpe, fun v hv => (h.inverse_static hWO hright hleft hend (hKe hq) hpe hΓ.symm
      (hsub (mem_thickening_iff.2 ⟨(q, 0), ⟨hq, rfl⟩, ?_⟩))).1⟩
    rw [Prod.dist_eq, dist_self]
    exact max_lt hr (mem_ball.1 hv)
  choose r hr hball using hball
  set r₀ := min (r 0) (min (r 1) (r 2))
  have hr₀ : 0 < r₀ := lt_min (hr 0) (lt_min (hr 1) (hr 2))
  have hr₀k : ∀ k, r₀ ≤ r k := fun k => by
    fin_cases k
    exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  obtain ⟨M, hM, a, ha, hsmall⟩ := h.exists_small hd (half_pos hr₀)
  -- the middle
  set Good : Set ((ℝ × ℝ) × (Fin d → ℂ)) := {b | b ∈ V ∧
    ∀ j, b.1 ∈ openEdge j → (Φ b ∈ T j ↔ b.2 ∈ realVectors d)}
  set L : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) \ ball 0 a
  have hLs : L ⊆ triangleStrip := fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, fun h0 => hp.2 (by
    rw [mem_singleton_iff.1 h0]; exact mem_ball_self ha.1)⟩
  have hgood : ∀ p ∈ triangleStrip, (p, F (p, g p)) ∈ interior Good := fun p hp => by
    refine mem_interior_iff_mem_nhds.2 ?_
    have hj : ∀ j, ∀ᶠ b : (ℝ × ℝ) × (Fin d → ℂ) in 𝓝 (p, F (p, g p)),
        b.1 ∈ openEdge j → (Φ b ∈ T j ↔ b.2 ∈ realVectors d) := fun j => by
      by_cases hpj : p ∈ openEdge j
      · exact hedge j p hpj
      · have hcl : p ∉ closedEdge j := fun hc =>
          hpj (mem_openEdge_of_closedEdge hc hp.2)
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          ((isClosed_closedEdge j).isOpen_compl.mem_nhds hcl)] with b hb hbj
        exact absurd (openEdge_subset j hbj).1 hb
    filter_upwards [hVo.mem_nhds (hleft _ (hgW p hp)).1, eventually_all.2 hj] with b hb hb'
    exact ⟨hb, hb'⟩
  obtain ⟨ρ, hρ, hsub⟩ := (((isCompact_Icc.prod isCompact_Icc).diff
    isOpen_ball).image_of_continuousOn (f := fun p => (p, F (p, g p))) (s := L)
    (continuousOn_id.prodMk (h.contMDiffOn.continuousOn.comp
      (continuousOn_id.prodMk (hd.contMDiffOn.continuousOn.mono hLs))
      fun p hp => (h.graph p (hLs hp)).1))).exists_thickening_subset_open
    (isOpen_interior (s := Good)) (by rintro _ ⟨p, hp, rfl⟩; exact hgood p (hLs hp))
  refine ⟨Φ, V, W, hVo, hWo, hWO, hΦs, hright, hleft, hgW, hend, min (ρ / 2) (r₀ / 4),
    by positivity, fun p hp v hv => ?_, fun k p hp hps v hv => (hball k p hp hps).2 v ?_⟩
  · rw [mem_closedBall, le_min_iff] at hv
    by_cases hfar : ‖p‖ ≤ a ∨ M ≤ |p.2|
    · obtain ⟨⟨k, hk⟩, hFlt⟩ := hsmall p hp hfar
      obtain ⟨hpe, hin⟩ := hball k p hk fun _ => hp
      have hnorm : ‖v‖ < r k := by
        linarith [norm_le_norm_add_norm_sub' v (F (p, g p)), dist_eq_norm v (F (p, g p)), hr₀k k]
      have hV := hin v (mem_ball_zero_iff.2 hnorm)
      refine ⟨hV, fun j hj => ?_⟩
      obtain ⟨hW, hFv⟩ := hright _ hV
      have hz := (h.mem_end k p hpe _).1 (hWO hW)
      rw [h.edge_end k j p ⟨hj, hpe⟩ _ hz, ← h.value_end k p hpe _ hz, hFv]
    · simp only [not_or, not_le] at hfar
      have := interior_subset (hsub (mem_thickening_iff.2 ⟨(p, F (p, g p)),
        ⟨p, ⟨⟨hp.1.1, abs_le.1 hfar.2.le⟩, fun hb => ?_⟩, rfl⟩, ?_⟩) :
          ((p, v) : (ℝ × ℝ) × (Fin d → ℂ)) ∈ interior Good)
      · exact this
      · linarith [mem_ball_zero_iff.1 hb]
      · rw [Prod.dist_eq, dist_self]
        exact max_lt hρ (by linarith [hv.1])
  · rw [mem_closedBall_zero_iff, le_min_iff] at hv
    exact mem_ball_zero_iff.2 (by linarith [hr₀k k, hv.2])

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] in
/-- The section, cut off near the origin, extends smoothly to the plane. -/
theorem exists_extension (h : IsTriangleCoordinates T g e Ω κ Γ F O R δ ε)
    (hd : IsTriangleData T vert g e S) {a : ℝ} (ha : 0 < a) :
    ∃ H : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ H ∧ H 0 = 0 ∧ ∀ p ∈ triangleStrip,
      H p = (1 - profile (a ^ 2) (4 * a ^ 2) (p.1 ^ 2 + p.2 ^ 2)) • F (p, g p) := by
  classical
  have hab : a ^ 2 < 4 * a ^ 2 := by nlinarith
  set f : ℝ × ℝ → Fin d → ℂ := fun p => if p = 0 then 0 else
    (1 - profile (a ^ 2) (4 * a ^ 2) (p.1 ^ 2 + p.2 ^ 2)) • F (p, g p) with hf
  have hF : ContDiffOn ℝ ∞ (fun p => F (p, g p)) triangleStrip :=
    contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn.comp (contMDiffOn_id.prodMk hd.contMDiffOn)
      fun p hp => (h.graph p hp).1)
  have hfs : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro p hp
    by_cases h0 : p = 0
    · subst h0
      refine (contDiffWithinAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq_of_mem ?_ hp
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [((continuous_fst.pow 2).add (continuous_snd.pow 2)).tendsto (0 : ℝ × ℝ)
        |>.eventually (eventually_lt_nhds (show ((0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) < a ^ 2 by
          simp [sq_pos_iff, ha.ne']))] with q hq
      simp [f, profile_of_le hab (show q.1 ^ 2 + q.2 ^ 2 ≤ a ^ 2 from hq.le)]
    · refine (((((contDiff_const (c := (1 : ℝ))).sub ((contDiff_profile (a ^ 2) (4 * a ^ 2)).comp
        ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).contDiffWithinAt).smul
        (hF p ⟨hp, h0⟩)).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)))).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with q hq
      simp [f, show q ≠ 0 from hq]
  obtain ⟨H, hH, hHe⟩ := TR.exists_extension_strip hfs
  refine ⟨H, hH, ?_, fun p hp => ?_⟩
  · rw [(hHe 0 ⟨by simp, mem_univ _⟩).1]
    simp [f]
  · rw [(hHe p hp.1).1]
    simp [f, show p ≠ 0 from hp.2]

/-- **Chart families along a triangle.**  For every small radius, every large time and every
narrow band there is a chart family in which `g` has values of norm at most a quarter of the
radius; beyond that time the band is the domain and the inverse is the coordinates. -/
theorem exists_chart (h : IsTriangleCoordinates T g e Ω κ Γ F O R δ ε)
    (hd : IsTriangleData T vert g e S) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∃ R₀ ≥ R, ∀ R' > R₀, ∀ δ' ∈ Ioc 0 (δ / 2),
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (W : Set ((ℝ × ℝ) × X)) (P : Set (ℝ × ℝ)),
        IsTriangleChart (T 0) (T 1) (T 2) (vert 0) (vert 1) (vert 2) Φ Ψ (P ×ˢ ball 0 ρ) W ρ R' ∧
          IsOpen P ∧ (∀ p : ℝ × ℝ, R' < |p.2| → (p ∈ P ↔ p.1 ∈ Ioo (-δ') (1 + δ'))) ∧
          (∀ q ∈ W, R' ≤ |q.1.2| → q ∈ O ∧ Ψ q = F q) ∧
          ∀ p ∈ triangleStrip, (p, g p) ∈ W ∧ ‖Ψ (p, g p)‖ ≤ ρ / 4 := by
  obtain ⟨Φ, V, W, hVo, hWo, hWO, hΦs, hright, hleft, hgW, hend, ρ₁, hρ₁, htube, hballs⟩ :=
    h.exists_tube hd
  refine ⟨ρ₁ / 2, half_pos hρ₁, fun ρ hρ => ?_⟩
  obtain ⟨M, hM, a, ha, hsmall⟩ := h.exists_small hd (show 0 < ρ / 4 by linarith [hρ.1])
  obtain ⟨H, hH, hH0, hHe⟩ := h.exists_extension hd (show 0 < a / 2 by linarith [ha.1])
  obtain ⟨Rc, hRc, hcorner⟩ := exists_corner_small (show 0 < a / 4 by linarith [ha.1])
  have hR := h.one_le_time
  refine ⟨max M Rc, hM.le.trans (le_max_left _ _), fun R' hR' δ' hδ' => ?_⟩
  have hR'M : M < R' ∧ Rc < R' := max_lt_iff.1 hR'
  have hR'R : R < R' := hM.trans hR'M.1
  let β : ContDiffBump (0 : ℝ) := ⟨max M Rc, R', by linarith [le_max_left M Rc], hR'⟩
  -- the field by which the family is moved
  set η : ℝ × ℝ → Fin d → ℂ := fun p => β p.2 • H p
  have hηs : ContDiff ℝ ∞ η := (β.contDiff.comp contDiff_snd).smul hH
  have hηfar : ∀ p : ℝ × ℝ, R' ≤ |p.2| → η p = 0 := fun p hp => by
    simp [η, β.zero_of_le_dist (show R' ≤ dist p.2 0 by simpa [Real.dist_eq] using hp)]
  set θ : ℝ × ℝ → ℝ := fun p => profile ((a / 2) ^ 2) (4 * (a / 2) ^ 2) (p.1 ^ 2 + p.2 ^ 2)
  have hab : (a / 2) ^ 2 < 4 * (a / 2) ^ 2 := by nlinarith [ha.1]
  have hηe : ∀ p ∈ triangleStrip, η p = (β p.2 * (1 - θ p)) • F (p, g p) := fun p hp => by
    simp only [η, hHe p hp, smul_smul, θ]
  have hclose : ∀ p ∈ triangleStrip, ‖η p - F (p, g p)‖ ≤ ρ / 4 := fun p hp => by
    rw [hηe p hp]
    by_cases hfar : ‖p‖ ≤ a ∨ M ≤ |p.2|
    · obtain ⟨h0, h1⟩ := profile_mem_Icc ((a / 2) ^ 2) (4 * (a / 2) ^ 2) (p.1 ^ 2 + p.2 ^ 2)
      have hc : |β p.2 * (1 - θ p) - 1| ≤ 1 := abs_le.2
        ⟨by nlinarith [β.nonneg' p.2, β.le_one (x := p.2)],
          by nlinarith [β.nonneg' p.2, β.le_one (x := p.2)]⟩
      rw [show (β p.2 * (1 - θ p)) • F (p, g p) - F (p, g p) =
        (β p.2 * (1 - θ p) - 1) • F (p, g p) by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hsmall p hp hfar).2.le
    · simp only [not_or, not_le] at hfar
      have hsq : 4 * (a / 2) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        have h1 := hfar.1
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
        rcases lt_max_iff.1 h1 with h1 | h1 <;>
          nlinarith [ha.1, sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2]
      rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2
        (le_trans hfar.2.le (le_max_left _ _))), show θ p = 0 from profile_of_ge hab hsq]
      simp only [sub_zero, mul_one, one_smul, sub_self, norm_zero]
      linarith [hρ.1]
  have hreal : ∀ j, ∀ p ∈ openEdge j, η p ∈ realVectors d := fun j p hp => by
    have hps := (openEdge_subset j hp).2
    rw [hηe p hps]
    exact (CR.realSubspace d).smul_mem _
      (h.edge_mem j p hp _ (h.graph p hps).1 (hd.mem_edge j p hp))
  have hdeep : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -R' →
      p ∈ triangleEnd Ω R (δ / 2) ε 1 ∧ η p = 0 := fun p hp hlt => by
    have hn := hcorner p hp (hlt.trans (neg_lt_neg hR'M.2))
    refine ⟨⟨h.subset_domain hp, mem_ball_zero_iff.2 (by linarith [ha.1, ha.2])⟩, ?_⟩
    have hsq : p.1 ^ 2 + p.2 ^ 2 ≤ (a / 2) ^ 2 := by
      have h1 : |p.1| ≤ a / 4 := (norm_fst_le p).trans hn.le
      have h2 : |p.2| ≤ a / 4 := (norm_snd_le p).trans hn.le
      nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]
    rw [hηe p hp, show θ p = 1 from profile_of_le hab hsq, sub_self, mul_zero, zero_smul]
  -- the base of the domain
  set Q : Set (ℝ × ℝ) := {p | ∀ v ∈ closedBall (0 : Fin d → ℂ) ρ, (p, v + η p) ∈ V}
  have hQ : IsOpen Q := isOpen_iff_mem_nhds.2 fun p hp =>
    (isCompact_closedBall (0 : Fin d → ℂ) ρ).eventually_forall_of_forall_eventually fun v hv =>
      (continuous_fst.prodMk (continuous_snd.add (hηs.continuous.comp continuous_fst))
        ).continuousAt.preimage_mem_nhds (hVo.mem_nhds (hp v hv))
  set P : Set (ℝ × ℝ) := (Ioo (-δ') (1 + δ') ×ˢ univ) ∩ Q
  have hP : IsOpen P := (isOpen_Ioo.prod isOpen_univ).inter hQ
  have hPs : triangleStrip ⊆ P := fun p hp => by
    refine ⟨⟨⟨by linarith [hp.1.1.1, hδ'.1], by linarith [hp.1.1.2, hδ'.1]⟩, mem_univ _⟩,
      fun v hv => (htube p hp _ ?_).1⟩
    rw [mem_closedBall, dist_eq_norm, show v + η p - F (p, g p) = v + (η p - F (p, g p)) by abel]
    linarith [norm_add_le v (η p - F (p, g p)), hclose p hp, mem_closedBall_zero_iff.1 hv, hρ.2,
      hρ.1]
  have hband : ∀ (p : ℝ × ℝ), R' < |p.2| → (p ∈ P ↔ p.1 ∈ Ioo (-δ') (1 + δ')) := fun p hp => by
    refine ⟨fun hm => hm.1.1, fun hs => ⟨⟨hs, mem_univ _⟩, fun v hv => ?_⟩⟩
    rw [hηfar p hp.le, add_zero]
    have hs' : p.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) :=
      ⟨by linarith [hs.1, hδ'.2], by linarith [hs.2, hδ'.2]⟩
    have hvb : v ∈ closedBall (0 : Fin d → ℂ) ρ₁ :=
      closedBall_subset_closedBall (by linarith [hρ.2, hρ.1]) hv
    rcases lt_abs.1 hp with ht | ht
    · exact hballs 2 p ⟨hs', show R < p.2 by linarith⟩ (fun h' => absurd h' (by decide)) v hvb
    · exact hballs 0 p ⟨hs', show p.2 < -R by linarith⟩ (fun h' => absurd h' (by decide)) v hvb
  have hedge' : ∀ j, ∀ p ∈ openEdge j, ∀ v ∈ ball (0 : Fin d → ℂ) ρ,
      Φ (p, v + η p) ∈ T j ↔ v ∈ realVectors d := fun j p hp v hv => by
    have hps := (openEdge_subset j hp).2
    have hin : v + η p ∈ closedBall (F (p, g p)) ρ₁ := by
      rw [mem_closedBall, dist_eq_norm, show v + η p - F (p, g p) = v + (η p - F (p, g p)) by abel]
      linarith [norm_add_le v (η p - F (p, g p)), hclose p hps, mem_ball_zero_iff.1 hv, hρ.2, hρ.1]
    rw [(htube p hps _ hin).2 j hp]
    exact forall_congr' fun k => by simp [hreal j p hp k]
  -- the family
  set V' : Set ((ℝ × ℝ) × (Fin d → ℂ)) := P ×ˢ ball 0 ρ
  have hV'o : IsOpen V' := hP.prod isOpen_ball
  have hTV : ∀ r ∈ V', (r.1, r.2 + η r.1) ∈ V := fun r hr =>
    hr.1.2 r.2 (ball_subset_closedBall hr.2)
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => F q - η q.1) O :=
    h.contMDiffOn.sub (hηs.contMDiff.comp contMDiff_fst).contMDiffOn
  set W' : Set ((ℝ × ℝ) × X) := W ∩ (fun q => (q.1, F q - η q.1)) ⁻¹' V'
  have hW'o : IsOpen W' := (continuous_fst.continuousOn.prodMk
    (hΨ.continuousOn.mono hWO)).isOpen_inter_preimage hWo hV'o
  have hl : ∀ r ∈ V', (r.1, Φ (r.1, r.2 + η r.1)) ∈ W' ∧
      F (r.1, Φ (r.1, r.2 + η r.1)) - η r.1 = r.2 := fun r hr => by
    obtain ⟨h1, h2⟩ := hright _ (hTV r hr)
    have h3 : F (r.1, Φ (r.1, r.2 + η r.1)) - η r.1 = r.2 := by
      rw [show F (r.1, Φ (r.1, r.2 + η r.1)) = r.2 + η r.1 from h2, add_sub_cancel_right]
    refine ⟨⟨h1, ?_⟩, h3⟩
    show (r.1, F (r.1, Φ (r.1, r.2 + η r.1)) - η r.1) ∈ V'
    rw [h3]
    exact hr
  have hΦ's : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun r => Φ (r.1, r.2 + η r.1)) V' :=
    hΦs.comp (contDiff_fst.prodMk (contDiff_snd.add (hηs.comp contDiff_fst))).contMDiff.contMDiffOn
      hTV
  -- the zero section at a vertex
  have hzero : ∀ k, ∀ p ∈ triangleEnd Ω R δ ε k, η p = 0 → Φ (p, 0 + η p) = vert k := by
    intro k p hp h0
    have hw := (hleft _ (hend k p hp _ (hd.mem_source k))).2
    rw [h.value_end k p hp _ (hd.mem_source k), hd.chart_zero, map_zero] at hw
    rw [h0, add_zero]
    exact hw
  have hstatic : ∀ k, ∀ (r : (ℝ × ℝ) × (Fin d → ℂ)) (p : ℝ × ℝ), r ∈ V' →
      r.1 ∈ triangleEnd Ω R δ ε k → p ∈ triangleEnd Ω R δ ε k → p ∈ P → η r.1 = 0 → η p = 0 →
      endAbscissa κ k r.1 = endAbscissa κ k p →
      (p, r.2) ∈ V' ∧ Φ (r.1, r.2 + η r.1) = Φ (p, r.2 + η p) := by
    intro k r p hr hrk hpk hpP h1 h2 hab
    refine ⟨⟨hpP, hr.2⟩, ?_⟩
    have hV := hTV r hr
    rw [h1, add_zero] at hV ⊢
    rw [h2, add_zero]
    exact (h.inverse_static hWO hright hleft hend hrk hpk (h.static_end k _ hrk _ hpk hab) hV).2
  have hwide : ∀ p ∈ P, p.1 ∈ Ioo (-δ) (1 + δ) := fun p hp =>
    ⟨by linarith [hp.1.1.1, hδ'.2, h.delta_pos], by linarith [hp.1.1.2, hδ'.2, h.delta_pos]⟩
  refine ⟨fun r => Φ (r.1, r.2 + η r.1), fun q => F q - η q.1, W', P,
    { radius_pos := hρ.1
      time_nonneg := by linarith
      isOpen_source := hV'o
      isOpen_target := hW'o
      subset_source := prod_mono hPs Subset.rfl
      contMDiffOn := hΦ's
      isInvertible := fun r hr => ?_
      contMDiffOn_inverse := hΨ.mono fun q hq => hWO hq.1
      left_inv := hl
      right_inv := fun q hq => ⟨hq.2, by simpa using (hleft q hq.1).2⟩
      static_pos := fun r t hr h1 h2 => ?_
      static_neg := fun r t hr h1 h2 => ?_
      static_corner := fun r p hr hrs hps h1 h2 hab => ?_
      zero_pos := fun p hp h1 => ?_
      zero_neg := fun p hp h1 => ?_
      zero_corner := fun p hp h1 => ?_
      edge_one := fun t v hv => hedge' 0 (1, t) (by simp [openEdge]) v hv
      edge_lower := fun t ht v hv => hedge' 1 (0, t) (by simp [openEdge, ht]) v hv
      edge_upper := fun t ht v hv => hedge' 2 (0, t) (by simp [openEdge, ht]) v hv },
    hP, hband, fun q hq hR => ⟨hWO hq.1, by simp [hηfar q.1 hR]⟩, fun p hp => ?_⟩
  · refine GLUA.isInvertible_fibreDeriv h.isOpen hΨ
      ((hΦ's.contMDiffAt (hV'o.mem_nhds hr)).mdifferentiableAt (by simp)) (hWO (hl r hr).1.1) ?_
    filter_upwards [(Continuous.prodMk_right r.1).continuousAt.preimage_mem_nhds
      (hV'o.mem_nhds hr)] with v hv
    exact (hl _ hv).2
  · exact hstatic 2 r (r.1.1, t) hr ⟨hwide _ hr.1, show R < r.1.2 by linarith⟩
      ⟨hwide r.1 hr.1, show R < t by linarith⟩
      ((hband _ (lt_abs.2 (Or.inl h2))).2 hr.1.1.1) (hηfar _ (h1.le.trans (le_abs_self _)))
      (hηfar _ (h2.le.trans (le_abs_self _))) rfl
  · exact hstatic 0 r (r.1.1, t) hr ⟨hwide _ hr.1, show r.1.2 < -R by linarith⟩
      ⟨hwide r.1 hr.1, show t < -R by linarith⟩
      ((hband _ (lt_abs.2 (Or.inr (show R' < -t by linarith)))).2 hr.1.1.1)
      (hηfar _ (le_abs.2 (Or.inr (show R' ≤ -r.1.2 by linarith))))
      (hηfar _ (le_abs.2 (Or.inr (show R' ≤ -t by linarith)))) rfl
  · obtain ⟨hre, hr0⟩ := hdeep _ hrs h1
    obtain ⟨hpe, hp0⟩ := hdeep _ hps h2
    exact hstatic 1 r p hr hre hpe (hPs hps) hr0 hp0
      (show κ r.1 = κ p by rw [h.abscissa _ hrs, h.abscissa _ hps, hab])
  · exact hzero 2 p ⟨hwide _ hp.1, show R < p.2 by linarith⟩
      (hηfar _ (h1.le.trans (le_abs_self _)))
  · exact hzero 0 p ⟨hwide _ hp.1, show p.2 < -R by linarith⟩
      (hηfar _ (le_abs.2 (Or.inr (show R' ≤ -p.2 by linarith))))
  · obtain ⟨hpe, hp0⟩ := hdeep _ hp h1
    exact hzero 1 p hpe hp0
  · have hn : ‖F (p, g p) - η p‖ ≤ ρ / 4 := norm_sub_rev (η p) _ ▸ hclose p hp
    exact ⟨⟨hgW p hp, ⟨hPs hp, mem_ball_zero_iff.2 (hn.trans_lt (by linarith [hρ.1]))⟩⟩, hn⟩

end IsTriangleCoordinates

end FloerAnalysis
