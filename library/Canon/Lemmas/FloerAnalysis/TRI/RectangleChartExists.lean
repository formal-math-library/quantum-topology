/-
A chart family along a rectangle from static coordinates.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.ChartOfCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperators
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform

/-!
# Chart families along a rectangle

Static coordinates along a map of the strip without the punctures `0` and `(0, h)` invert to a
family defined on a tube of uniform radius about the section `p ↦ F (p, g p)`, which is small
near the vertices.  Moved by a field that is real on the edges, vanishes near the vertices and is
close to this section, it is a chart family in which the map is a section with small values.

## Main results

* `FloerAnalysis.IsRectangleCoordinates.exists_inverse`: the inverse family.
* `FloerAnalysis.IsRectangleCoordinates.exists_tube`: it contains a tube of uniform radius.
* `FloerAnalysis.IsRectangleCoordinates.exists_small`: the section is small near the vertices.
* `FloerAnalysis.IsRectangleCoordinates.exists_chart`: the chart family.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

variable {h : ℝ}

/-- A point near a point of an open edge has the same abscissa if it lies on that edge. -/
theorem fst_eq_of_mem_rectangleOpenEdge {a : Fin 4} {p q : ℝ × ℝ}
    (hp : p ∈ rectangleOpenEdge h a) (hq : q ∈ rectangleOpenEdge h a) : q.1 = p.1 := by
  fin_cases a <;> simp [rectangleOpenEdge] at hp hq <;> simp [hp, hq]

/-- An open edge is open along the time. -/
theorem eventually_mem_rectangleOpenEdge {a : Fin 4} {p : ℝ × ℝ}
    (hp : p ∈ rectangleOpenEdge h a) :
    ∀ᶠ t in 𝓝 p.2, ((p.1, t) : ℝ × ℝ) ∈ rectangleOpenEdge h a := by
  obtain ⟨s, t⟩ := p
  fin_cases a <;> simp [rectangleOpenEdge] at hp ⊢
  · exact hp
  · exact ⟨hp.1, eventually_lt_nhds hp.2⟩
  · exact ⟨hp.1, eventually_gt_nhds hp.2.1, eventually_lt_nhds hp.2.2⟩
  · exact ⟨hp.1, eventually_gt_nhds hp.2⟩

/-- Off the punctures the closed edges are the open ones. -/
theorem mem_rectangleOpenEdge_of_closedEdge {a : Fin 4} {p : ℝ × ℝ}
    (hp : p ∈ rectangleClosedEdge h a) (h0 : p ∈ rectangleStrip h) :
    p ∈ rectangleOpenEdge h a := by
  obtain ⟨s, t⟩ := p
  have h1 := h0.2
  fin_cases a <;>
    simp [rectangleClosedEdge, rectangleOpenEdge, Prod.ext_iff] at hp h1 ⊢ <;> grind

/-- The closed edges are closed. -/
theorem isClosed_rectangleClosedEdge (a : Fin 4) : IsClosed (rectangleClosedEdge h a) := by
  fin_cases a
  exacts [isClosed_singleton.prod isClosed_univ, isClosed_singleton.prod isClosed_Iic,
    isClosed_singleton.prod isClosed_Icc, isClosed_singleton.prod isClosed_Ici]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {T : Fin 4 → Set X} {vert : Fin 4 → X} {g : ℝ × ℝ → X}
  {e : Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ)}
  {S : Fin 4 → Fin 4 → Submodule ℝ (Fin d → ℂ)} {Ω : Set (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ}
  {Γ : Fin 4 → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {F : (ℝ × ℝ) × X → Fin d → ℂ}
  {O : Set ((ℝ × ℝ) × X)} {R δ ε : ℝ}

namespace IsRectangleCoordinates

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a vertex the points of the narrower region that are off the punctures have a compact set
of representatives. -/
theorem exists_end_representatives (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε)
    (k : Fin 4) :
    ∃ K, IsCompact K ∧ K ⊆ rectangleEndRegion h Ω R δ ε k ∧
      ∀ p ∈ rectangleEndRegion h Ω R (δ / 2) ε k, (k = 1 ∨ k = 2 → p ∈ rectangleStrip h) →
        ∃ q ∈ K, p ∈ rectangleEndRegion h Ω R δ ε k ∧ Γ k p = Γ k q := by
  have hδ := H.delta_pos
  have hε := H.eps_pos
  have hsub : Icc (-(δ / 2)) (1 + δ / 2) ⊆ Ioo (-δ) (1 + δ) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  -- the representatives at a puncture
  have hpunct : ∀ c : ℝ, c = 0 ∨ c = h → ∃ K, IsCompact K ∧ K ⊆ Ω ∩ ball (0, c) ε ∧
      ∀ p ∈ rectangleStrip h, ∃ q ∈ K, κ (p + (0, -c)) = κ (q + (0, -c)) := by
    intro c hc
    have hh : 0 < h := by linarith [H.eps_le_height]
    have htri : ∀ p ∈ rectangleStrip h, p + (0, -c) ∈ triangleStrip := by
      rcases hc with rfl | rfl
      · exact fun p hp => by
          simpa [Prod.mk_zero_zero] using mem_triangleStrip_of_mem_rectangleStrip hp
      · exact fun p hp => add_neg_mem_triangleStrip hp
    set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (c - 1) (c + 1)) ∩
      (closedBall (0, c) (ε / 2) \ ball (0, c) (ε / 4))
    have hKs : K ⊆ rectangleStrip h := by
      rintro q ⟨hq, hb, hb'⟩
      refine ⟨⟨hq.1, mem_univ _⟩, ?_⟩
      rintro (rfl | hqe)
      · rcases hc with rfl | rfl
        · exact hb' (by simp [Prod.mk_zero_zero]; exact hε)
        · simp [Prod.dist_eq, abs_of_pos hh] at hb
          linarith [H.eps_le_height]
      · rw [mem_singleton_iff] at hqe
        subst hqe
        rcases hc with rfl | rfl
        · simp [Prod.dist_eq, abs_of_pos hh] at hb
          linarith [H.eps_le_height]
        · exact hb' (by simp; exact hε)
    refine ⟨K, (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_closedBall.sdiff isOpen_ball), fun q hq =>
      ⟨H.subset_domain (hKs hq), closedBall_subset_ball (by linarith) hq.2.1⟩, fun p hp => ?_⟩
    have hre : (cornerCoord (p + (0, -c))).1 ∈ Icc (0 : ℝ) 1 :=
      re_cornerMap_mem (c := 0) (equivRealProd_symm_mem (htri p hp)).1
    obtain ⟨q, hq, hlow, hup, he⟩ := exists_cornerCoord_fst_eq (half_pos hε)
      ((div_le_one₀ zero_lt_two).2 (H.eps_le.trans (by norm_num))) hre
    refine ⟨q + (0, c), ⟨⟨by simpa using hq.1.1, ?_⟩, ?_, ?_⟩, ?_⟩
    · have := abs_le.1 ((norm_snd_le q).trans hup)
      have := H.eps_le
      simp only [Prod.snd_add, mem_Icc]
      constructor <;> linarith
    · simpa [dist_eq_norm] using hup
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; linarith
    · rw [H.abscissa _ (htri p hp),
        show q + (0, c) + (0, -c) = q by simp [add_assoc, Prod.mk_zero_zero],
        H.abscissa q hq, he]
  fin_cases k
  · refine ⟨Icc (-(δ / 2)) (1 + δ / 2) ×ˢ {-(R + 1)}, isCompact_Icc.prod isCompact_singleton,
      fun q hq => ⟨hsub hq.1, show q.2 < -R by rw [hq.2]; linarith⟩, fun p hp _ => ?_⟩
    refine ⟨(p.1, -(R + 1)), ⟨Ioo_subset_Icc_self hp.1, rfl⟩,
      ⟨hsub (Ioo_subset_Icc_self hp.1), hp.2⟩, H.static_end 0 p ?_ _ ?_ rfl⟩
    · exact ⟨hsub (Ioo_subset_Icc_self hp.1), hp.2⟩
    · exact ⟨hsub (Ioo_subset_Icc_self hp.1), show -(R + 1) < -R from neg_lt_neg
        (lt_add_of_pos_right _ zero_lt_one)⟩
  · obtain ⟨K, hK, hKe, hrep⟩ := hpunct 0 (Or.inl rfl)
    rw [Prod.mk_zero_zero] at hKe
    refine ⟨K, hK, hKe, fun p hp hps => ?_⟩
    obtain ⟨q, hq, he⟩ := hrep p (hps (Or.inl rfl))
    exact ⟨q, hq, ⟨hp.1, hp.2⟩, H.static_end 1 p ⟨hp.1, hp.2⟩ q (hKe hq) (by
      simpa [rectangleEndVariable, Prod.mk_zero_zero] using he)⟩
  · obtain ⟨K, hK, hKe, hrep⟩ := hpunct h (Or.inr rfl)
    refine ⟨K, hK, hKe, fun p hp hps => ?_⟩
    obtain ⟨q, hq, he⟩ := hrep p (hps (Or.inr rfl))
    exact ⟨q, hq, ⟨hp.1, hp.2⟩, H.static_end 2 p ⟨hp.1, hp.2⟩ q (hKe hq) (by
      simpa [rectangleEndVariable] using he)⟩
  · refine ⟨Icc (-(δ / 2)) (1 + δ / 2) ×ˢ {R + 1}, isCompact_Icc.prod isCompact_singleton,
      fun q hq => ⟨hsub hq.1, show R < q.2 by rw [hq.2]; exact lt_add_of_pos_right _ zero_lt_one⟩,
          fun p hp _ => ?_⟩
    refine ⟨(p.1, R + 1), ⟨Ioo_subset_Icc_self hp.1, rfl⟩,
      ⟨hsub (Ioo_subset_Icc_self hp.1), hp.2⟩, H.static_end 3 p ?_ _ ?_ rfl⟩
    · exact ⟨hsub (Ioo_subset_Icc_self hp.1), hp.2⟩
    · exact ⟨hsub (Ioo_subset_Icc_self hp.1), show R < R + 1 from lt_add_of_pos_right _ zero_lt_one⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The region of a vertex lies in the wider one. -/
theorem region_subset (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε) (k : Fin 4) :
    rectangleEndRegion h Ω R (δ / 2) ε k ⊆ rectangleEndRegion h Ω R δ ε k := by
  have hδ := H.delta_pos
  intro p hp
  fin_cases k
  exacts [⟨Ioo_subset_Ioo (neg_le_neg (half_le_self hδ.le)) (by linarith) hp.1, hp.2⟩, ⟨hp.1, hp.2⟩,
      ⟨hp.1, hp.2⟩,
    ⟨Ioo_subset_Ioo (by linarith) (add_le_add (by norm_num) (half_le_self hδ.le)) hp.1, hp.2⟩]

variable [T2Space X]

omit [T2Space X] in
/-- Near a vertex the coordinates have invertible derivative. -/
theorem bijective_sliceDeriv_end (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε)
    (he : GLUA.AreSmoothCharts e) {k : Fin 4} {p : ℝ × ℝ}
    (hp : p ∈ rectangleEndRegion h Ω R δ ε k) {z : X} (hz : z ∈ (e k).source) :
    Function.Bijective (GLUA.sliceDeriv F (p, z)) := by
  have hev : ((fun y => F (p, y)) ∘ (e k).symm) =ᶠ[𝓝 (e k z)] Γ k p := by
    filter_upwards [(e k).open_target.mem_nhds ((e k).map_source hz)] with b hb
    show F (p, (e k).symm b) = _
    rw [H.value_end k p hp _ ((e k).map_target hb), (e k).right_inv hb]
  have hd : GLUA.sliceDeriv F (p, z) = (Γ k p).comp (GLUA.coordDeriv (e k) z) :=
    GLUA.coordDeriv_eq_of_change he hz ((Γ k p).hasFDerivAt.congr_of_eventuallyEq hev)
  have hi : Function.Injective (GLUA.sliceDeriv F (p, z)) := by
    rw [hd]
    exact (H.injective_end k p hp).comp (GLUA.injective_mfderiv_chart he hz)
  exact ⟨hi, LinearMap.surjective_of_injective (f := (GLUA.sliceDeriv F (p, z)).toLinearMap) hi⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] in
/-- Off a compact part a point of the rectangle lies in the region of a vertex. -/
theorem mem_region_of_notMem (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε) {p : ℝ × ℝ}
    (hp : p ∈ rectangleStrip h) {M a : ℝ} (hM : R ≤ M) (ha : a ≤ ε)
    (hout : p ∉ (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) \ (ball 0 a ∪ ball (0, h) a)) :
    ∃ k, p ∈ rectangleEndRegion h Ω R (δ / 2) ε k := by
  have hs : p.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) :=
    ⟨by linarith [hp.1.1.1, H.delta_pos], by linarith [hp.1.1.2, H.delta_pos]⟩
  by_cases ht : p.2 ∈ Icc (-M) M
  · rcases not_not.1 (fun hb => hout ⟨⟨hp.1.1, ht⟩, hb⟩) with hb | hb
    · exact ⟨1, H.subset_domain hp, ball_subset_ball ha hb⟩
    · exact ⟨2, H.subset_domain hp, ball_subset_ball ha hb⟩
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact ⟨0, hs, show p.2 < -R from ht.trans_le (neg_le_neg hM)⟩
    · exact ⟨3, hs, show R < p.2 from hM.trans_lt ht⟩

/-- **The inverse family.**  It is defined near the section and over all chart values at the
vertices, and near the section it is real exactly on the four sets over the edges. -/
theorem exists_inverse (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε)
    (hd : IsRectangleData h T vert g e S) :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W : Set ((ℝ × ℝ) × X)),
      IsOpen V ∧ IsOpen W ∧ W ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V ∧
      (∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2) ∧
      (∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2) ∧
      (∀ p ∈ rectangleStrip h, (p, g p) ∈ W) ∧
      (∀ k, ∀ p ∈ rectangleEndRegion h Ω R δ ε k, ∀ z ∈ (e k).source, (p, z) ∈ W) ∧
      ∀ a, ∀ p ∈ rectangleOpenEdge h a,
        ∀ᶠ r in 𝓝 ((p, F (p, g p)) : (ℝ × ℝ) × (Fin d → ℂ)),
          r.1 ∈ rectangleOpenEdge h a → (Φ r ∈ T a ↔ r.2 ∈ realVectors d) := by
  have : Nonempty X := ⟨g 0⟩
  -- the part away from the vertices
  set L : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) \
    (ball 0 (ε / 2) ∪ ball (0, h) (ε / 2))
  have hLs : L ⊆ rectangleStrip h := fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, fun h0 => hp.2 (by
    rcases h0 with h0 | h0
    · exact Or.inl (h0 ▸ mem_ball_self (half_pos H.eps_pos))
    · exact Or.inr (mem_singleton_iff.1 h0 ▸ mem_ball_self (half_pos H.eps_pos)))⟩
  obtain ⟨Nm, hNm, hKNm, hNmO, hNmi, hNmb⟩ := GLUA.exists_isOpen_injOn H.isOpen H.contMDiffOn
    (K := (fun p => (p, g p)) '' L)
    (((isCompact_Icc.prod isCompact_Icc).diff (isOpen_ball.union isOpen_ball)).image_of_continuousOn
      (continuousOn_id.prodMk (hd.contMDiffOn.continuousOn.mono hLs)))
    (by rintro _ ⟨p, hp, rfl⟩; exact (H.graph p (hLs hp)).1)
    (by rintro _ ⟨p, hp, rfl⟩; exact (H.graph p (hLs hp)).2)
    (by
      rintro _ ⟨p, -, rfl⟩ _ ⟨p', -, rfl⟩ hpp'
      obtain rfl : p = p' := congrArg Prod.fst hpp'
      rfl)
  set W : Set ((ℝ × ℝ) × X) :=
    Nm ∪ (O ∩ Prod.fst ⁻¹' ⋃ k, rectangleEndRegion h Ω R δ ε k) with hW
  have hWo : IsOpen W := hNm.union (H.isOpen.inter
    ((isOpen_iUnion fun k => isOpen_rectangleEndRegion h H.isOpen_domain R δ ε k).preimage
      continuous_fst))
  have hWO : W ⊆ O := union_subset hNmO inter_subset_left
  have hWi : InjOn (fun q => (q.1, F q)) W := by
    rintro ⟨p, z⟩ hz ⟨p', z'⟩ hz' hpp
    obtain ⟨rfl, hval⟩ := Prod.ext_iff.1 hpp
    by_cases hk : p ∈ ⋃ k, rectangleEndRegion h Ω R δ ε k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hk
      have h1 := (H.mem_end k p hk z).1 (hWO hz)
      have h2 := (H.mem_end k p hk z').1 (hWO hz')
      dsimp only at hval
      rw [H.value_end k p hk z h1, H.value_end k p hk z' h2] at hval
      exact Prod.ext rfl ((e k).injOn h1 h2 (H.injective_end k p hk hval))
    · exact hNmi (hz.resolve_right fun h' => hk h'.2) (hz'.resolve_right fun h' => hk h'.2) hpp
  have hWb : ∀ q ∈ W, Function.Bijective (GLUA.sliceDeriv F q) := by
    rintro ⟨p, z⟩ (hq | ⟨hq, hk⟩)
    · exact hNmb _ hq
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hk
      exact H.bijective_sliceDeriv_end hd.smooth_charts hk ((H.mem_end k p hk z).1 hq)
  obtain ⟨himg, Φ, hΦl, hΦs⟩ := GLUA.exists_fibreInverse H.contMDiffOn hWo hWO hWi hWb
  set V := (fun q => (q.1, F q)) '' W
  have hVo : IsOpen V := himg W subset_rfl hWo
  have hright : ∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2 := by
    rintro r ⟨q, hq, rfl⟩
    show (q.1, Φ (q.1, F q)) ∈ W ∧ F (q.1, Φ (q.1, F q)) = F q
    rw [hΦl q hq]
    exact ⟨hq, rfl⟩
  have hleft : ∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2 := fun q hq =>
    ⟨mem_image_of_mem _ hq, hΦl q hq⟩
  have hgW : ∀ p ∈ rectangleStrip h, (p, g p) ∈ W := by
    rintro p hp
    by_cases hL : p ∈ L
    · exact Or.inl (hKNm ⟨p, hL, rfl⟩)
    · obtain ⟨k, hk⟩ := H.mem_region_of_notMem hp (le_add_of_nonneg_right zero_le_one)
        (half_le_self H.eps_pos.le) hL
      exact Or.inr ⟨(H.graph p hp).1, mem_iUnion.2 ⟨k, H.region_subset k hk⟩⟩
  refine ⟨Φ, V, W, hVo, hWo, hWO, hΦs, hright, hleft, hgW,
    fun k p hp z hz => Or.inr ⟨(H.mem_end k p hp z).2 hz, mem_iUnion.2 ⟨k, hp⟩⟩, fun a p hp => ?_⟩
  have hps := (rectangleOpenEdge_subset hd.height_pos a hp).2
  obtain ⟨c, hc, hzc, hcT⟩ := hd.flattened a _ (hd.mem_edge a p hp)
  have hnear : ∀ᶠ b : ℝ × X in 𝓝 (p.2, g p),
      b.2 ∈ T a → F ((p.1, b.1), b.2) ∈ realVectors d := by
    filter_upwards [(continuous_fst.tendsto (p.2, g p)).eventually
        (eventually_mem_rectangleOpenEdge hp),
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd :
        Continuous fun b : ℝ × X => ((p.1, b.1), b.2)).continuousAt.preimage_mem_nhds
        (H.isOpen.mem_nhds (show ((p.1, p.2), g p) ∈ O from (H.graph p hps).1))] with b hb hbO hbT
    exact H.edge_mem a _ hb _ hbO hbT
  filter_upwards [GLUA.eventually_mem_iff_mem_realVectors hWo hVo (H.contMDiffOn.mono hWO) hΦs
    hleft hright (σ := p.1) (t₀ := p.2) (hgW p hps) (hd.mem_edge a p hp) hzc
    (contMDiffOn_of_mem_maximalAtlas hc) (contMDiffOn_symm_of_mem_maximalAtlas hc) hcT hnear]
    with r hr hra
  exact hr (fst_eq_of_mem_rectangleOpenEdge hp hra)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] in
/-- The section is small near the vertices, and lies there in the narrower regions. -/
theorem exists_small (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε)
    (hd : IsRectangleData h T vert g e S) {η : ℝ} (hη : 0 < η) :
    ∃ M > R, ∃ a ∈ Ioo 0 ε, ∀ p ∈ rectangleStrip h,
      dist p 0 ≤ a ∨ dist p (0, h) ≤ a ∨ M ≤ |p.2| →
      (∃ k, p ∈ rectangleEndRegion h Ω R (δ / 2) ε k) ∧ ‖F (p, g p)‖ < η := by
  have hδ := H.delta_pos
  -- the linear maps are bounded
  have hbound : ∀ k, ∃ B > 0, ∀ p ∈ rectangleEndRegion h Ω R (δ / 2) ε k, p ∈ rectangleStrip h →
      p ∈ rectangleEndRegion h Ω R δ ε k ∧ ‖Γ k p‖ ≤ B := fun k => by
    obtain ⟨K, hK, hKe, hrep⟩ := H.exists_end_representatives k
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((H.continuousOn_end k).mono hKe)
    refine ⟨max B 1, lt_max_of_lt_right one_pos, fun p hp hps => ?_⟩
    obtain ⟨q, hq, hpe, hΓ⟩ := hrep p hp fun _ => hps
    exact ⟨hpe, hΓ ▸ (hB q hq).trans (le_max_left _ _)⟩
  choose B hB0 hB using hbound
  set U : Fin 4 → Set X := fun k => (e k).source ∩ e k ⁻¹' ball 0 (η / B k)
  have hU : ∀ k, U k ∈ 𝓝 (vert k) := fun k =>
    ((e k).continuousOn.isOpen_inter_preimage (e k).open_source isOpen_ball).mem_nhds
      ⟨hd.mem_source k, by simp [hd.chart_zero k, hη, hB0 k]⟩
  obtain ⟨M₀, hM₀⟩ := hd.tendsto_bottom _ (hU 0)
  obtain ⟨M₃, hM₃⟩ := hd.tendsto_top _ (hU 3)
  obtain ⟨a₁, ha₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.1
    ((hd.continuousOn 0 ⟨by simp, mem_univ _⟩).preimage_mem_nhdsWithin
      (show U 1 ∈ 𝓝 (g 0) by rw [hd.map_zero]; exact hU 1))
  obtain ⟨a₂, ha₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.1
    ((hd.continuousOn (0, h) ⟨by simp, mem_univ _⟩).preimage_mem_nhdsWithin
      (show U 2 ∈ 𝓝 (g (0, h)) by rw [hd.map_height]; exact hU 2))
  have ham := lt_min (lt_min ha₁ ha₂) H.eps_pos
  have ha1 := (min_le_left (min a₁ a₂) ε).trans (min_le_left a₁ a₂)
  have ha2 := (min_le_left (min a₁ a₂) ε).trans (min_le_right a₁ a₂)
  have hae := min_le_right (min a₁ a₂) ε
  refine ⟨max (R + 1) (max M₀ M₃), (lt_add_one R).trans_le (le_max_left _ _),
    min (min a₁ a₂) ε / 2, ⟨by linarith, (half_lt_self ham).trans_le hae⟩, fun p hp hfar => ?_⟩
  obtain ⟨k, hk, hgk⟩ : ∃ k, p ∈ rectangleEndRegion h Ω R (δ / 2) ε k ∧ g p ∈ U k := by
    have hs : p.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) :=
      ⟨by linarith [hp.1.1.1], lt_add_of_le_of_pos hp.1.1.2 (div_pos hδ zero_lt_two)⟩
    rcases hfar with hn | hn | hn
    · exact ⟨1, ⟨H.subset_domain hp, mem_ball.2 (by linarith)⟩,
        hball₁ ⟨mem_ball.2 (by linarith), hp.1⟩⟩
    · exact ⟨2, ⟨H.subset_domain hp, mem_ball.2 ((hn.trans_lt (half_lt_self ham)).trans_le hae)⟩,
        hball₂ ⟨mem_ball.2 (by linarith), hp.1⟩⟩
    · rw [max_le_iff, max_le_iff] at hn
      rcases le_abs.1 (le_refl |p.2|) with ht | ht
      · exact ⟨3, ⟨hs, show R < p.2 by linarith [hn.1]⟩, hM₃ p hp.1 (hn.2.2.trans ht)⟩
      · exact ⟨0, ⟨hs, show p.2 < -R by linarith [hn.1]⟩, hM₀ p hp.1 (le_neg.2 (hn.2.1.trans ht))⟩
  refine ⟨⟨k, hk⟩, ?_⟩
  obtain ⟨hpe, hΓ⟩ := hB k p hk hp
  rw [H.value_end k p hpe _ hgk.1]
  refine ((Γ k p).le_of_opNorm_le hΓ _).trans_lt ?_
  rw [← lt_div_iff₀' (hB0 k)]
  exact mem_ball_zero_iff.1 hgk.2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] in
/-- Near a vertex the inverse family does not change along a common linear map. -/
theorem inverse_static (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    (hWO : W ⊆ O) (hright : ∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2)
    (hleft : ∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2)
    (hend : ∀ k, ∀ p ∈ rectangleEndRegion h Ω R δ ε k, ∀ z ∈ (e k).source, (p, z) ∈ W) {k : Fin 4}
    {p q : ℝ × ℝ} {v : Fin d → ℂ} (hp : p ∈ rectangleEndRegion h Ω R δ ε k)
    (hq : q ∈ rectangleEndRegion h Ω R δ ε k) (hΓ : Γ k p = Γ k q) (hv : (p, v) ∈ V) :
    (q, v) ∈ V ∧ Φ (p, v) = Φ (q, v) := by
  obtain ⟨hW, hF⟩ := hright _ hv
  have hz := (H.mem_end k p hp _).1 (hWO hW)
  obtain ⟨hV, hΦ⟩ := hleft _ (hend k q hq _ hz)
  have hFq : F (q, Φ (p, v)) = v := by
    rw [H.value_end k q hq _ hz, ← hΓ, ← H.value_end k p hp _ hz]; exact hF
  rw [hFq] at hV hΦ
  exact ⟨hV, hΦ.symm⟩

/-- **The tube.**  The inverse family is defined, and real exactly on the four sets over the
edges, on a tube of uniform radius about the section, and on a ball of this radius at the
vertices. -/
theorem exists_tube (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε)
    (hd : IsRectangleData h T vert g e S) :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W : Set ((ℝ × ℝ) × X)),
      IsOpen V ∧ IsOpen W ∧ W ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V ∧
      (∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2) ∧
      (∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2) ∧
      (∀ p ∈ rectangleStrip h, (p, g p) ∈ W) ∧
      (∀ k, ∀ p ∈ rectangleEndRegion h Ω R δ ε k, ∀ z ∈ (e k).source, (p, z) ∈ W) ∧
      ∃ ρ > 0, (∀ p ∈ rectangleStrip h, ∀ v ∈ closedBall (F (p, g p)) ρ, (p, v) ∈ V ∧
          ∀ a, p ∈ rectangleOpenEdge h a → (Φ (p, v) ∈ T a ↔ v ∈ realVectors d)) ∧
        ∀ k, ∀ p ∈ rectangleEndRegion h Ω R (δ / 2) ε k,
          (k = 1 ∨ k = 2 → p ∈ rectangleStrip h) →
          ∀ v ∈ closedBall (0 : Fin d → ℂ) ρ, (p, v) ∈ V := by
  by_contra hgoal
  obtain ⟨Φ, V, W, hVo, hWo, hWO, hΦs, hright, hleft, hgW, hend, hedge⟩ := H.exists_inverse hd
  -- balls of uniform radius at the vertices
  have hball : ∀ k, ∃ r > 0, ∀ p ∈ rectangleEndRegion h Ω R (δ / 2) ε k,
      (k = 1 ∨ k = 2 → p ∈ rectangleStrip h) →
      p ∈ rectangleEndRegion h Ω R δ ε k ∧ ∀ v ∈ ball (0 : Fin d → ℂ) r, (p, v) ∈ V := fun k => by
    obtain ⟨K, hK, hKe, hrep⟩ := H.exists_end_representatives k
    obtain ⟨r, hr, hsub⟩ := (hK.prod (isCompact_singleton (x := (0 : Fin d → ℂ)))
      ).exists_thickening_subset_open hVo (fun q hq => by
        have hv := (hleft _ (hend k q.1 (hKe hq.1) _ (hd.mem_source k))).1
        rw [H.value_end k q.1 (hKe hq.1) _ (hd.mem_source k), hd.chart_zero, map_zero] at hv
        rw [← Prod.mk.eta (p := q), mem_singleton_iff.1 hq.2]
        exact hv)
    refine ⟨r, hr, fun p hp hps => ?_⟩
    obtain ⟨q, hq, hpe, hΓ⟩ := hrep p hp hps
    refine ⟨hpe, fun v hv => (H.inverse_static hWO hright hleft hend (hKe hq) hpe hΓ.symm
      (hsub (mem_thickening_iff.2 ⟨(q, 0), ⟨hq, rfl⟩, ?_⟩))).1⟩
    rw [Prod.dist_eq, dist_self]
    exact max_lt hr (mem_ball.1 hv)
  choose r hr hball using hball
  obtain ⟨r₀, hr₀, hr₀k⟩ : ∃ r₀ > 0, ∀ k, r₀ ≤ r k := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).2 fun k _ => hr k,
      fun k => Finset.inf'_le _ (Finset.mem_univ k)⟩
  obtain ⟨M, hM, a, ha, hsmall⟩ := H.exists_small hd (half_pos hr₀)
  -- the middle
  set Good : Set ((ℝ × ℝ) × (Fin d → ℂ)) := {b | b ∈ V ∧
    ∀ j, b.1 ∈ rectangleOpenEdge h j → (Φ b ∈ T j ↔ b.2 ∈ realVectors d)}
  set L : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) \ (ball 0 a ∪ ball (0, h) a)
  have hLs : L ⊆ rectangleStrip h := fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, fun h0 => hp.2 (by
    rcases h0 with h0 | h0
    · exact Or.inl (h0 ▸ mem_ball_self ha.1)
    · exact Or.inr (mem_singleton_iff.1 h0 ▸ mem_ball_self ha.1))⟩
  have hgood : ∀ p ∈ rectangleStrip h, (p, F (p, g p)) ∈ interior Good := fun p hp => by
    refine mem_interior_iff_mem_nhds.2 ?_
    have hj : ∀ j, ∀ᶠ b : (ℝ × ℝ) × (Fin d → ℂ) in 𝓝 (p, F (p, g p)),
        b.1 ∈ rectangleOpenEdge h j → (Φ b ∈ T j ↔ b.2 ∈ realVectors d) := fun j => by
      by_cases hpj : p ∈ rectangleOpenEdge h j
      · exact hedge j p hpj
      · have hcl : p ∉ rectangleClosedEdge h j := fun hc =>
          hpj (mem_rectangleOpenEdge_of_closedEdge hc hp)
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          ((isClosed_rectangleClosedEdge j).isOpen_compl.mem_nhds hcl)] with b hb hbj
        exact absurd (rectangleOpenEdge_subset hd.height_pos j hbj).1 hb
    filter_upwards [hVo.mem_nhds (hleft _ (hgW p hp)).1, eventually_all.2 hj] with b hb hb'
    exact ⟨hb, hb'⟩
  obtain ⟨ρ, hρ, hsub⟩ := (((isCompact_Icc.prod isCompact_Icc).diff
    (isOpen_ball.union isOpen_ball)).image_of_continuousOn (f := fun p => (p, F (p, g p)))
    (s := L) (continuousOn_id.prodMk (H.contMDiffOn.continuousOn.comp
      (continuousOn_id.prodMk (hd.contMDiffOn.continuousOn.mono hLs))
      fun p hp => (H.graph p (hLs hp)).1))).exists_thickening_subset_open
    (isOpen_interior (s := Good)) (by rintro _ ⟨p, hp, rfl⟩; exact hgood p (hLs hp))
  refine hgoal ⟨Φ, V, W, hVo, hWo, hWO, hΦs, hright, hleft, hgW, hend, min (ρ / 2) (r₀ / 4),
    by positivity, fun p hp v hv => ?_, fun k p hp hps v hv => (hball k p hp hps).2 v ?_⟩
  · rw [mem_closedBall, le_min_iff] at hv
    by_cases hfar : dist p 0 ≤ a ∨ dist p (0, h) ≤ a ∨ M ≤ |p.2|
    · obtain ⟨⟨k, hk⟩, hFlt⟩ := hsmall p hp hfar
      obtain ⟨hpe, hin⟩ := hball k p hk fun _ => hp
      have hnorm : ‖v‖ < r k := by
        linarith [norm_le_norm_add_norm_sub' v (F (p, g p)), dist_eq_norm v (F (p, g p)), hr₀k k]
      have hV := hin v (mem_ball_zero_iff.2 hnorm)
      refine ⟨hV, fun j hj => ?_⟩
      obtain ⟨hW, hFv⟩ := hright _ hV
      have hz := (H.mem_end k p hpe _).1 (hWO hW)
      rw [H.edge_end k j p ⟨hj, hpe⟩ _ hz, ← H.value_end k p hpe _ hz, hFv]
    · simp only [not_or, not_le] at hfar
      have hG := interior_subset (hsub (mem_thickening_iff.2 ⟨(p, F (p, g p)),
        ⟨p, ⟨⟨hp.1.1, abs_le.1 hfar.2.2.le⟩, ?_⟩, rfl⟩, ?_⟩) :
          ((p, v) : (ℝ × ℝ) × (Fin d → ℂ)) ∈ interior Good)
      · exact hG
      · rintro (hb | hb) <;> linarith [mem_ball.1 hb]
      · rw [Prod.dist_eq, dist_self]
        exact max_lt hρ (hv.1.trans_lt (half_lt_self hρ))
  · rw [mem_closedBall_zero_iff, le_min_iff] at hv
    exact mem_ball_zero_iff.2 (by linarith [hr₀k k, hv.2])

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] in
/-- The section, cut off near the punctures, extends smoothly to the plane: it is a multiple of
the section by a factor in `[0, 1]` that is one at distance `a` from both and zero within
`a / 2`. -/
theorem exists_extension (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε)
    (hd : IsRectangleData h T vert g e S) {a : ℝ} (ha : 0 < a) (hah : a ≤ h / 4) :
    ∃ (E : ℝ × ℝ → Fin d → ℂ) (μ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ E ∧
      (∀ p, μ p ∈ Icc (0 : ℝ) 1) ∧ (∀ p, a < dist p 0 → a < dist p (0, h) → μ p = 1) ∧
      (∀ p, dist p 0 ≤ a / 2 ∨ dist p (0, h) ≤ a / 2 → μ p = 0) ∧
      ∀ p ∈ rectangleStrip h, E p = μ p • F (p, g p) := by
  classical
  have hh := hd.height_pos
  obtain ⟨θ₀, hs₀, hz₀, ho₀, hI₀⟩ := exists_puncture_cut 0 ha
  obtain ⟨θ₁, hs₁, hz₁, ho₁, hI₁⟩ := exists_puncture_cut h ha
  simp only [Prod.mk_zero_zero] at hz₀ ho₀
  have hexcl : ∀ p, θ₀ p = 0 ∨ θ₁ p = 0 := fun p => by
    by_contra! hne
    have h1 := dist_triangle_left (0 : ℝ × ℝ) (0, h) p
    have h2 : h ≤ dist (0 : ℝ × ℝ) (0, h) := by simp [Prod.norm_def, dist_eq_norm, le_abs_self]
    linarith [hz₀ p hne.1, hz₁ p hne.2]
  set μ : ℝ × ℝ → ℝ := fun p => 1 - θ₀ p - θ₁ p
  have hμI : ∀ p, μ p ∈ Icc (0 : ℝ) 1 := fun p => by
    obtain ⟨a1, a2⟩ := hI₀ p; obtain ⟨b1, b2⟩ := hI₁ p
    rcases hexcl p with e | e <;> simp only [μ, e, mem_Icc] <;> constructor <;> linarith
  have hμ1 : ∀ p, a < dist p 0 → a < dist p (0, h) → μ p = 1 := fun p h1 h2 => by
    have e1 : θ₀ p = 0 := by_contra fun hne => (hz₀ p hne).not_gt h1
    have e2 : θ₁ p = 0 := by_contra fun hne => (hz₁ p hne).not_gt h2
    simp [μ, e1, e2]
  have hμ0 : ∀ p, dist p 0 ≤ a / 2 ∨ dist p (0, h) ≤ a / 2 → μ p = 0 := fun p hp => by
    rcases hp with hp | hp
    · have e := ho₀ p hp
      simp [μ, e, (hexcl p).resolve_left (by simp [e])]
    · have e := ho₁ p hp
      simp [μ, e, (hexcl p).resolve_right (by simp [e])]
  set f : ℝ × ℝ → Fin d → ℂ := fun p =>
    if p ∈ rectangleStrip h then μ p • F (p, g p) else 0 with hf
  have hF : ContDiffOn ℝ ∞ (fun p => F (p, g p)) (rectangleStrip h) :=
    contMDiffOn_iff_contDiffOn.1 (H.contMDiffOn.comp (contMDiffOn_id.prodMk hd.contMDiffOn)
      fun p hp => (H.graph p hp).1)
  have hfs : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro p hp
    by_cases hpm : p ∈ rectangleStrip h
    · refine (((((contDiff_const (c := (1 : ℝ))).sub hs₀).sub hs₁).contDiffWithinAt.smul
        (hF p hpm)).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds ((isOpen_compl_punctures h).mem_nhds hpm.2))))
        |>.congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((isOpen_compl_punctures h).mem_nhds hpm.2)] with q hq hq'
      simp [f, μ, show q ∈ rectangleStrip h from ⟨hq, hq'⟩]
    · refine (contDiffWithinAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq_of_mem ?_ hp
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      have hev : ∀ᶠ q in 𝓝 p, μ q = 0 := by
        rcases not_not.1 (fun e => hpm ⟨hp, e⟩) with e | e
        · rw [e]
          filter_upwards [closedBall_mem_nhds (0 : ℝ × ℝ) (half_pos ha)] with q hq
          exact hμ0 q (Or.inl hq)
        · rw [mem_singleton_iff.1 e]
          filter_upwards [closedBall_mem_nhds ((0, h) : ℝ × ℝ) (half_pos ha)] with q hq
          exact hμ0 q (Or.inr hq)
      filter_upwards [hev] with q hq
      simp [f, hq]
  obtain ⟨E, hE, hEe⟩ := TR.exists_extension_strip hfs
  exact ⟨E, μ, hE, hμI, hμ1, hμ0, fun p hp => by rw [(hEe p hp.1).1]; simp [f, hp]⟩

/-- **Chart families along a rectangle.**  For every small radius, every large time and every
narrow band there is a chart family in which `g` has values of norm at most a quarter of the
radius; beyond that time the band is the domain and the inverse is the coordinates. -/
theorem exists_chart (H : IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε)
    (hd : IsRectangleData h T vert g e S) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∃ R₀ ≥ R, ∀ R' > R₀, ∀ δ' ∈ Ioc 0 (δ / 2),
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (W : Set ((ℝ × ℝ) × X)) (P : Set (ℝ × ℝ)),
        IsRectangleChart (T 0) (T 1) (T 2) (T 3) h (vert 0) (vert 1) (vert 2) (vert 3)
            Φ Ψ (P ×ˢ ball 0 ρ) W ρ R' ∧
          (∀ p : ℝ × ℝ, R' < |p.2| → (p ∈ P ↔ p.1 ∈ Ioo (-δ') (1 + δ'))) ∧
          (∀ q ∈ W, R' ≤ |q.1.2| → q ∈ O ∧ Ψ q = F q) ∧
          ∀ p ∈ rectangleStrip h, (p, g p) ∈ W ∧ ‖Ψ (p, g p)‖ ≤ ρ / 4 := by
  obtain ⟨Φ, V, W, hVo, hWo, hWO, hΦs, hright, hleft, hgW, hend, ρ₁, hρ₁, htube, hballs⟩ :=
    H.exists_tube hd
  have hh := hd.height_pos
  refine ⟨ρ₁ / 2, half_pos hρ₁, fun ρ hρI => ?_⟩
  obtain ⟨hρ, hρle⟩ := hρI
  obtain ⟨M, hM, a, ha, hsmall⟩ := H.exists_small hd (show 0 < ρ / 4 by linarith)
  obtain ⟨E, μ, hE, hμI, hμ1, hμ0, hEe⟩ := H.exists_extension hd ha.1
    (ha.2.le.trans H.eps_le_height)
  obtain ⟨Rc, hRc, hcorner⟩ := exists_corner_small (show 0 < a / 2 by linarith [ha.1])
  have hR := H.one_le_time
  refine ⟨max M Rc, hM.le.trans (le_max_left _ _), fun R' hR' δ' hδ'I => ?_⟩
  obtain ⟨hδ'0, hδ'le⟩ := hδ'I
  have hR'M : M < R' ∧ Rc < R' := max_lt_iff.1 hR'
  have hR'R : R < R' := hM.trans hR'M.1
  let β : ContDiffBump (0 : ℝ) := ⟨max M Rc, R', ((zero_le_one.trans hR).trans_lt hM).trans_le
      (le_max_left M Rc), hR'⟩
  -- the field by which the family is moved
  set η : ℝ × ℝ → Fin d → ℂ := fun p => β p.2 • E p
  have hηs : ContDiff ℝ ∞ η := (β.contDiff.comp contDiff_snd).smul hE
  have hηfar : ∀ p : ℝ × ℝ, R' ≤ |p.2| → η p = 0 := fun p hp => by
    simp [η, β.zero_of_le_dist (show R' ≤ dist p.2 0 by simpa [Real.dist_eq] using hp)]
  have hηe : ∀ p ∈ rectangleStrip h, η p = (β p.2 * μ p) • F (p, g p) := fun p hp => by
    simp only [η, hEe p hp, smul_smul]
  have hclose : ∀ p ∈ rectangleStrip h, ‖η p - F (p, g p)‖ ≤ ρ / 4 := fun p hp => by
    rw [hηe p hp]
    by_cases hfar : dist p 0 ≤ a ∨ dist p (0, h) ≤ a ∨ M ≤ |p.2|
    · obtain ⟨h0, h1⟩ := hμI p
      have hc : |β p.2 * μ p - 1| ≤ 1 := abs_le.2
        ⟨by nlinarith [β.nonneg' p.2, β.le_one (x := p.2)],
          by nlinarith [β.nonneg' p.2, β.le_one (x := p.2)]⟩
      rw [show (β p.2 * μ p) • F (p, g p) - F (p, g p) = (β p.2 * μ p - 1) • F (p, g p) by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hsmall p hp hfar).2.le
    · simp only [not_or, not_le] at hfar
      rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2
        (le_trans hfar.2.2.le (le_max_left _ _))), hμ1 p hfar.1 hfar.2.1]
      simp only [mul_one, one_smul, sub_self, norm_zero]
      exact div_nonneg hρ.le (by norm_num)
  have hreal : ∀ j, ∀ p ∈ rectangleOpenEdge h j, η p ∈ realVectors d := fun j p hp => by
    have hps := (rectangleOpenEdge_subset hh j hp).2
    rw [hηe p hps]
    exact (CR.realSubspace d).smul_mem _
      (H.edge_mem j p hp _ (H.graph p hps).1 (hd.mem_edge j p hp))
  have hdeep : ∀ c : ℝ, c = 0 ∨ c = h → ∀ p ∈ rectangleStrip h,
      (holoMap (cornerMap c) p).2 < -R' →
      p ∈ Ω ∧ p ∈ ball ((0, c) : ℝ × ℝ) ε ∧ η p = 0 := by
    intro c hc p hp hlt
    rw [holoMap_cornerMap_eq] at hlt
    have htri : p + (0, -c) ∈ triangleStrip := by
      rcases hc with rfl | rfl
      · simpa [Prod.mk_zero_zero] using mem_triangleStrip_of_mem_rectangleStrip hp
      · exact add_neg_mem_triangleStrip hp
    have hn := hcorner _ htri (hlt.trans (neg_lt_neg hR'M.2))
    have hdist : dist p (0, c) < a / 2 := by
      simpa [dist_eq_norm, sub_eq_add_neg] using hn
    refine ⟨H.subset_domain hp, mem_ball.2 ((hdist.le.trans (half_le_self ha.1.le)).trans_lt ha.2),
        ?_⟩
    rw [hηe p hp, hμ0 p ?_, mul_zero, zero_smul]
    rcases hc with rfl | rfl
    · exact Or.inl (by simpa [Prod.mk_zero_zero] using hdist.le)
    · exact Or.inr hdist.le
  -- the base of the domain
  set Q : Set (ℝ × ℝ) := {p | ∀ v ∈ closedBall (0 : Fin d → ℂ) ρ, (p, v + η p) ∈ V}
  have hQ : IsOpen Q := isOpen_iff_mem_nhds.2 fun p hp =>
    (isCompact_closedBall (0 : Fin d → ℂ) ρ).eventually_forall_of_forall_eventually fun v hv =>
      (continuous_fst.prodMk (continuous_snd.add (hηs.continuous.comp continuous_fst))
        ).continuousAt.preimage_mem_nhds (hVo.mem_nhds (hp v hv))
  set P : Set (ℝ × ℝ) := (Ioo (-δ') (1 + δ') ×ˢ univ) ∩ Q
  have hP : IsOpen P := (isOpen_Ioo.prod isOpen_univ).inter hQ
  have hin : ∀ p ∈ rectangleStrip h, ∀ v ∈ closedBall (0 : Fin d → ℂ) ρ,
      v + η p ∈ closedBall (F (p, g p)) ρ₁ := fun p hp v hv => by
    rw [mem_closedBall, dist_eq_norm, show v + η p - F (p, g p) = v + (η p - F (p, g p)) by abel]
    linarith [norm_add_le v (η p - F (p, g p)), hclose p hp, mem_closedBall_zero_iff.1 hv]
  have hPs : rectangleStrip h ⊆ P := fun p hp =>
    ⟨⟨⟨neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos hp.1.1.1 hδ'0), lt_add_of_le_of_pos hp.1.1.2
        hδ'0⟩, mem_univ _⟩,
      fun v hv => (htube p hp _ (hin p hp v hv)).1⟩
  have hband : ∀ (p : ℝ × ℝ), R' < |p.2| → p.1 ∈ Ioo (-δ') (1 + δ') → p ∈ P := fun p hp hs => by
    have hs' : p.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) :=
      ⟨(neg_le_neg hδ'le).trans_lt hs.1, hs.2.trans_le (add_le_add (by norm_num) hδ'le)⟩
    refine ⟨⟨hs, mem_univ _⟩, fun v hv => ?_⟩
    rw [hηfar p hp.le, add_zero]
    have hvb : v ∈ closedBall (0 : Fin d → ℂ) ρ₁ :=
      closedBall_subset_closedBall (by linarith) hv
    rcases lt_abs.1 hp with ht | ht
    · exact hballs 3 p ⟨hs', show R < p.2 from hM.trans_le (hR'M.1.le.trans ht.le)⟩
        (fun h' => absurd h' (by decide)) v hvb
    · exact hballs 0 p ⟨hs', show p.2 < -R from lt_neg.2 (hM.trans_le (hR'M.1.le.trans ht.le))⟩
        (fun h' => absurd h' (by decide)) v hvb
  have hedge' : ∀ j, ∀ p ∈ rectangleOpenEdge h j, ∀ v ∈ ball (0 : Fin d → ℂ) ρ,
      Φ (p, v + η p) ∈ T j ↔ v ∈ realVectors d := fun j p hp v hv => by
    have hps := (rectangleOpenEdge_subset hh j hp).2
    rw [(htube p hps _ (hin p hps v (ball_subset_closedBall hv))).2 j hp]
    exact forall_congr' fun k => by simp [hreal j p hp k]
  -- the family
  set V' : Set ((ℝ × ℝ) × (Fin d → ℂ)) := P ×ˢ ball 0 ρ
  have hV'o : IsOpen V' := hP.prod isOpen_ball
  have hTV : ∀ r ∈ V', (r.1, r.2 + η r.1) ∈ V := fun r hr =>
    hr.1.2 r.2 (ball_subset_closedBall hr.2)
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => F q - η q.1) O :=
    H.contMDiffOn.sub (hηs.contMDiff.comp contMDiff_fst).contMDiffOn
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
  have hzero : ∀ k, ∀ p ∈ rectangleEndRegion h Ω R δ ε k, η p = 0 →
      Φ (p, 0 + η p) = vert k := by
    intro k p hp h0
    have hw := (hleft _ (hend k p hp _ (hd.mem_source k))).2
    rw [H.value_end k p hp _ (hd.mem_source k), hd.chart_zero, map_zero] at hw
    rw [h0, add_zero]
    exact hw
  have hstatic : ∀ k, ∀ (r : (ℝ × ℝ) × (Fin d → ℂ)) (p : ℝ × ℝ), r ∈ V' →
      r.1 ∈ rectangleEndRegion h Ω R δ ε k → p ∈ rectangleEndRegion h Ω R δ ε k → p ∈ P →
      η r.1 = 0 → η p = 0 →
      rectangleEndVariable h κ k r.1 = rectangleEndVariable h κ k p →
      (p, r.2) ∈ V' ∧ Φ (r.1, r.2 + η r.1) = Φ (p, r.2 + η p) := by
    intro k r p hr hrk hpk hpP h1 h2 hab
    refine ⟨⟨hpP, hr.2⟩, ?_⟩
    have hV := hTV r hr
    rw [h1, add_zero] at hV ⊢
    rw [h2, add_zero]
    exact (H.inverse_static hWO hright hleft hend hrk hpk (H.static_end k _ hrk _ hpk hab) hV).2
  have hwide : ∀ p ∈ P, p.1 ∈ Ioo (-δ) (1 + δ) := fun p hp =>
    ⟨by linarith [hp.1.1.1, H.delta_pos], by linarith [hp.1.1.2, H.delta_pos]⟩
  have hregion : ∀ c, ∀ p ∈ rectangleStrip h, (c = 0 → (holoMap (cornerMap c) p).2 < -R' →
      p ∈ rectangleEndRegion h Ω R δ ε 1) ∧ (c = h → (holoMap (cornerMap c) p).2 < -R' →
      p ∈ rectangleEndRegion h Ω R δ ε 2) := fun c p hp =>
    ⟨fun hc hlt => by
      obtain ⟨h1, h2, -⟩ := hdeep c (Or.inl hc) p hp hlt
      rw [hc, Prod.mk_zero_zero] at h2
      exact ⟨h1, h2⟩,
    fun hc hlt => by
      obtain ⟨h1, h2, -⟩ := hdeep c (Or.inr hc) p hp hlt
      rw [hc] at h2
      exact ⟨h1, h2⟩⟩
  refine ⟨fun r => Φ (r.1, r.2 + η r.1), fun q => F q - η q.1, W', P,
    { height_pos := hh
      radius_pos := hρ
      time_nonneg := ((zero_le_one.trans hR).trans hM.le).trans hR'M.1.le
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
      static_puncture := fun c hc r p hr hrs hps h1 h2 hab => ?_
      zero_pos := fun p hp h1 => ?_
      zero_neg := fun p hp h1 => ?_
      zero_origin := fun p hp h1 => ?_
      zero_height := fun p hp h1 => ?_
      edge_one := fun t v hv => hedge' 0 (1, t) (by simp [rectangleOpenEdge]) v hv
      edge_lower := fun t ht v hv => hedge' 1 (0, t) (by simp [rectangleOpenEdge, ht]) v hv
      edge_middle := fun t ht ht' v hv =>
        hedge' 2 (0, t) (by simp [rectangleOpenEdge, ht, ht']) v hv
      edge_upper := fun t ht v hv => hedge' 3 (0, t) (by simp [rectangleOpenEdge, ht]) v hv },
    fun p hp => ⟨fun hm => hm.1.1, hband p hp⟩,
    fun q hq hqR => ⟨hWO hq.1, show F q - η q.1 = F q by rw [hηfar _ hqR, sub_zero]⟩,
    fun p hp => ?_⟩
  · refine GLUA.isInvertible_fibreDeriv H.isOpen hΨ
      ((hΦ's.contMDiffAt (hV'o.mem_nhds hr)).mdifferentiableAt (by simp)) (hWO (hl r hr).1.1) ?_
    filter_upwards [(Continuous.prodMk_right r.1).continuousAt.preimage_mem_nhds
      (hV'o.mem_nhds hr)] with v hv
    exact (hl _ hv).2
  · exact hstatic 3 r (r.1.1, t) hr ⟨hwide _ hr.1, show R < r.1.2 from hM.trans_le
      (hR'M.1.le.trans h1.le)⟩
      ⟨hwide r.1 hr.1, show R < t from hM.trans_le (hR'M.1.le.trans h2.le)⟩
      (hband _ (lt_abs.2 (Or.inl h2)) hr.1.1.1) (hηfar _ (h1.le.trans (le_abs_self _)))
      (hηfar _ (h2.le.trans (le_abs_self _))) rfl
  · exact hstatic 0 r (r.1.1, t) hr ⟨hwide _ hr.1, show r.1.2 < -R from h1.trans_le
      (neg_le_neg (hM.le.trans hR'M.1.le))⟩
      ⟨hwide r.1 hr.1, show t < -R from h2.trans_le (neg_le_neg (hM.le.trans hR'M.1.le))⟩
      (hband _ (lt_abs.2 (Or.inr (show R' < -t from lt_neg.2 h2))) hr.1.1.1)
      (hηfar _ (le_abs.2 (Or.inr (show R' ≤ -r.1.2 from le_neg.2 h1.le))))
      (hηfar _ (le_abs.2 (Or.inr (show R' ≤ -t from le_neg.2 h2.le)))) rfl
  · have hcase : c = 0 ∨ c = h := by simpa using hc
    have hr0 := (hdeep c hcase _ hrs h1).2.2
    have hp0 := (hdeep c hcase _ hps h2).2.2
    rcases hcase with hc0 | hch
    · refine hstatic 1 r p hr ((hregion c _ hrs).1 hc0 h1) ((hregion c _ hps).1 hc0 h2) (hPs hps)
        hr0 hp0 ?_
      show κ r.1 = κ p
      rw [hc0, holoMap_cornerMap_eq, holoMap_cornerMap_eq] at hab
      simp only [neg_zero, Prod.mk_zero_zero, add_zero] at hab
      rw [H.abscissa _ (mem_triangleStrip_of_mem_rectangleStrip hrs),
        H.abscissa _ (mem_triangleStrip_of_mem_rectangleStrip hps), hab]
    · refine hstatic 2 r p hr ((hregion c _ hrs).2 hch h1) ((hregion c _ hps).2 hch h2) (hPs hps)
        hr0 hp0 ?_
      show κ (r.1 + (0, -h)) = κ (p + (0, -h))
      rw [hch, holoMap_cornerMap_eq, holoMap_cornerMap_eq] at hab
      rw [H.abscissa _ (add_neg_mem_triangleStrip hrs),
        H.abscissa _ (add_neg_mem_triangleStrip hps), hab]
  · exact hzero 3 p ⟨hwide _ hp.1, show R < p.2 from hM.trans_le (hR'M.1.le.trans h1.le)⟩
      (hηfar _ (h1.le.trans (le_abs_self _)))
  · exact hzero 0 p ⟨hwide _ hp.1, show p.2 < -R from h1.trans_le
      (neg_le_neg (hM.le.trans hR'M.1.le))⟩
      (hηfar _ (le_abs.2 (Or.inr (show R' ≤ -p.2 from le_neg.2 h1.le))))
  · exact hzero 1 p ((hregion 0 p hp).1 rfl h1) (hdeep 0 (Or.inl rfl) p hp h1).2.2
  · exact hzero 2 p ((hregion h p hp).2 rfl h1) (hdeep h (Or.inr rfl) p hp h1).2.2
  · have hn : ‖F (p, g p) - η p‖ ≤ ρ / 4 := norm_sub_rev (η p) _ ▸ hclose p hp
    exact ⟨⟨hgW p hp, ⟨hPs hp, mem_ball_zero_iff.2 (hn.trans_lt (div_lt_self hρ (by norm_num)))⟩⟩,
        hn⟩

end IsRectangleCoordinates

end FloerAnalysis
