/-
The motion of the surface that keeps the edges when the tube is stretched.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.EdgeCurve
import Canon.Lemmas.Manifold.BoundaryShift
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.StretchProfile
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.EdgeCrossing

/-!
# The correction at the corners

Stretching the fibres of the product neighbourhood opens a decomposing surface to width one, but
moves points of the boundary a little beyond width one, where the edges of the annuli need not run
along the fibres.  The edges meet the boundary of the surface in finitely many points.  Near each
the fibre is shifted along the boundary by the amount the edge moves, so the parts of the boundary
are kept; elsewhere a thin widening meets no edge.

## Main results

* `Sutured.DecomposingSurface.exists_cornerCorrection`: the motion.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace SuturedManifold

/-- Boundary points whose coordinates across the annuli lie on the same sides of `1` and `-1`
lie in the same parts. -/
theorem mem_parts_iff_of_sides (hT : γ.tori = ∅) {p q : M} (hp : p ∈ (𝓡∂ 3).boundary M)
    (hq : q ∈ (𝓡∂ 3).boundary M)
    (h : ∀ c : ℝ, c = 1 ∨ c = -1 →
      (γ.heightAcross p = c ↔ γ.heightAcross q = c) ∧
        (c < γ.heightAcross p ↔ c < γ.heightAcross q)) :
    (p ∈ γ.rPlus ↔ q ∈ γ.rPlus) ∧ (p ∈ γ.rMinus ↔ q ∈ γ.rMinus) ∧
      (p ∈ γ.annuli ↔ q ∈ γ.annuli) := by
  obtain ⟨a1, p1, m1⟩ := γ.heightAcross_iff hT hp
  obtain ⟨a2, p2, m2⟩ := γ.heightAcross_iff hT hq
  obtain ⟨e1, g1⟩ := h 1 (Or.inl rfl)
  obtain ⟨e2, g2⟩ := h (-1) (Or.inr rfl)
  rw [a1, a2, p1, p2, m1, m2, abs_le, abs_le]
  have hl : γ.heightAcross p < 1 ↔ γ.heightAcross q < 1 := by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, ← not_lt]
    exact and_congr (not_congr g1) (not_congr e1)
  have hl' : γ.heightAcross p < -1 ↔ γ.heightAcross q < -1 := by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, ← not_lt]
    exact and_congr (not_congr g2) (not_congr e2)
  exact ⟨not_lt.symm.trans ((not_congr hl).trans not_lt),
    not_lt.symm.trans ((not_congr g2).trans not_lt),
    and_congr (not_lt.symm.trans ((not_congr hl').trans not_lt))
      (not_lt.symm.trans ((not_congr g1).trans not_lt))⟩

end SuturedManifold

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

theorem hausdorff_surface : T2Space S.Surface :=
  T2Space.of_injective_continuous (f := fun x : S.Surface => S.tube (x, 0))
    (fun _ _ e => congrArg Prod.fst (S.injective_tube e))
    (S.isOpenEmbedding_tube.continuous.comp (continuous_id.prodMk continuous_const))

/-- The coordinate across the annuli is continuous along the fibres over the boundary. -/
theorem continuousOn_heightAcross_tube (hT : γ.tori = ∅) :
    ContinuousOn (fun p : S.Surface × ℝ => γ.heightAcross (S.tube p))
      (((𝓡∂ 2).boundary S.Surface) ×ˢ univ) := by
  have hc : Continuous γ.boundaryCoordinate := (γ.contMDiff_boundaryCoordinate hT).continuous
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hc.comp (Continuous.subtype_mk (S.isOpenEmbedding_tube.continuous.comp
    continuous_subtype_val) fun p => (S.tube_mem_boundary_iff p.1).2 p.2.1)).congr fun p => ?_
  exact (SuturedManifold.heightAcross_val _).symm

/-- The boundary of the surface meets the edges in finitely many points. -/
theorem finite_corners (hT : γ.tori = ∅) :
    {x ∈ (𝓡∂ 2).boundary S.Surface | |γ.heightAcross (S.tube (x, 0))| = 1}.Finite := by
  set B := (𝓡∂ 2).boundary S.Surface
  have hBc : IsClosed B := (𝓡∂ 2).isClosed_boundary (M := S.Surface) (n := ∞) (by simp)
  set C := {x ∈ B | |γ.heightAcross (S.tube (x, 0))| = 1}
  have hcont : ContinuousOn (fun x : S.Surface => |γ.heightAcross (S.tube (x, 0))|) B :=
    continuous_abs.comp_continuousOn ((S.continuousOn_heightAcross_tube hT).comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, mem_univ _⟩)
  have hC : IsCompact C :=
    (hcont.preimage_isClosed_of_isClosed hBc isClosed_singleton
      (t := {(1 : ℝ)})).isCompact
  refine hC.finite ((isDiscrete_iff_forall_mem_exists_isOpen).2 fun x hx => ?_)
  have hxb : S.tube (x, 0) ∈ (𝓡∂ 3).boundary M := (S.tube_mem_boundary_iff _).2 hx.1
  obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 ((γ.heightAcross_iff hT hxb).1.2 hx.2.le)
  have ht' : t = 1 ∨ t = -1 := by
    have h := hx.2
    rw [← he, γ.heightAcross_collar, Profile.saturate_of_abs_le
      ((abs_le.2 ht).trans (by norm_num))] at h
    exact (abs_eq zero_le_one).1 h
  obtain ⟨U, h, hU, hxU, hi, -, hht, -, hcol⟩ :=
    GoodSurface.exists_edge_coordinate S ⟨x, hx.1⟩ ht' he
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨V', hV', hV'o, hxV'⟩ : ∃ V' ⊆ V, IsOpen V' ∧ x ∈ V' :=
    ⟨V, subset_rfl, hV, hxU⟩
  have hnear : ∀ᶠ y in 𝓝[B] x,
      dist (γ.heightAcross (S.tube (y, 0))) (γ.heightAcross (S.tube (x, 0))) < 1 :=
    ((S.continuousOn_heightAcross_tube hT).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun y (hy : y ∈ B) => (⟨hy, mem_univ _⟩ : (y, (0 : ℝ)) ∈ B ×ˢ univ))).continuousWithinAt
      hx.1 (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨W, hW, hxW, hWsub⟩ := mem_nhdsWithin.1 hnear
  refine ⟨V ∩ W, hV.inter hW, ?_⟩
  refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨hxU, hxW⟩, hx⟩)
  rintro y ⟨⟨hyV, hyW⟩, hyB, hy1⟩
  refine congrArg Subtype.val (hi (x₁ := ⟨y, hyB⟩) hyV (x₂ := ⟨x, hx.1⟩) hxU ?_)
  have hd : dist (γ.heightAcross (S.tube (y, 0))) (γ.heightAcross (S.tube (x, 0))) < 1 :=
    hWsub ⟨hyW, hyB⟩
  rw [Real.dist_eq] at hd
  have hxval : γ.heightAcross (S.tube (x, 0)) = t := by
    rw [← he, γ.heightAcross_collar, Profile.saturate_of_abs_le
      ((abs_le.2 ht).trans (by norm_num))]
  have hyval : γ.heightAcross (S.tube (y, 0)) = t := by
    rw [hxval] at hd
    rcases (abs_eq zero_le_one).1 hy1 with e | e <;> rcases ht' with rfl | rfl <;>
      rw [e] at hd ⊢ <;>
      first | rfl | norm_num at hd
  obtain ⟨w, hw⟩ := hcol ⟨y, hyB⟩ hyV
  rw [hht]
  have h1 : Profile.saturate (h ⟨y, hyB⟩) = t := by
    rw [← γ.heightAcross_collar i (w, h ⟨y, hyB⟩), hw]
    exact hyval
  rcases le_or_gt |h ⟨y, hyB⟩| (3 / 2) with h2 | h2
  · rwa [Profile.saturate_of_abs_le h2] at h1
  · exfalso
    rcases lt_abs.1 h2 with h3 | h3
    · have := Profile.one_lt_saturate_iff.2 (show (1 : ℝ) < h ⟨y, hyB⟩ by linarith)
      rcases ht' with rfl | rfl <;> linarith
    · have := Profile.saturate_lt_neg_one_iff.2 (show h ⟨y, hyB⟩ < -1 by linarith)
      rcases ht' with rfl | rfl <;> linarith

/-- **The correction at the corners.**  There are a width and a motion of the surface, one map for
each nonzero fibre coordinate, fixed beyond the width and off a given neighbourhood of the
boundary and tending to the identity at zero, after which the stretch keeps the parts of the
boundary. -/
theorem exists_cornerCorrection (hT : γ.tori = ∅) {O : Set S.Surface} (hO : IsOpen O)
    (hOB : (𝓡∂ 2).boundary S.Surface ⊆ O) :
    ∃ (η : ℝ) (Ψ : ℝ → S.Surface → S.Surface), 0 < η ∧ η ≤ 1 ∧
      ContinuousOn (uncurry Ψ) ({0}ᶜ ×ˢ univ) ∧
      (∀ t ≠ 0, Bijective (Ψ t)) ∧
      (∀ t ≠ 0, ∀ x, Ψ t x ∈ (𝓡∂ 2).boundary S.Surface ↔ x ∈ (𝓡∂ 2).boundary S.Surface) ∧
      (∀ t, ∀ x ∉ O, Ψ t x = x) ∧ (∀ t x, 1 + η ≤ |t| → Ψ t x = x) ∧
      (∀ x, Tendsto (uncurry Ψ) (𝓝[{0}ᶜ ×ˢ univ] (0, x)) (𝓝 x)) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ t ≠ 0,
        (S.tube (Ψ t x, Profile.oddStretch η t) ∈ γ.rPlus ↔ S.tube (x, t) ∈ γ.rPlus) ∧
        (S.tube (Ψ t x, Profile.oddStretch η t) ∈ γ.rMinus ↔ S.tube (x, t) ∈ γ.rMinus) ∧
        (S.tube (Ψ t x, Profile.oddStretch η t) ∈ γ.annuli ↔ S.tube (x, t) ∈ γ.annuli) := by
  classical
  have := S.hausdorff_surface
  set B := (𝓡∂ 2).boundary S.Surface
  have hBc : IsClosed B := (𝓡∂ 2).isClosed_boundary (M := S.Surface) (n := ∞) (by simp)
  set φ : S.Surface × ℝ → ℝ := fun p => γ.heightAcross (S.tube p) with hφ
  have hφc : ContinuousOn φ (B ×ˢ univ) := S.continuousOn_heightAcross_tube hT
  set C := {x ∈ B | |γ.heightAcross (S.tube (x, 0))| = 1}
  have hCfin : C.Finite := S.finite_corners hT
  have : Finite C := hCfin.to_subtype
  obtain ⟨N, hN, hNd⟩ := hCfin.t2_separation
  have hshift := fun i : C => Manifold.exists_boundaryShift (i.2.1 : (i : S.Surface) ∈ B)
    (O := N i ∩ O) (Filter.inter_mem ((hN i).2.mem_nhds (hN i).1) (hO.mem_nhds (hOB i.2.1)))
  choose R U K κ line Ψ₀ hR hU hiU hUN hκ0 hline0 hκs hls hKc hKU hfixK hmaps hlinec hlineU hlκ
    hΨc hΨb hΨ0 hΨB hΨact hΨfix using hshift
  have hdis : Pairwise (Disjoint on U) := fun i j hij =>
    (hNd i.2 j.2 (Subtype.val_injective.ne hij)).mono
      ((hUN i).trans inter_subset_left) ((hUN j).trans inter_subset_left)
  let U' : C → Set S.Surface := fun i => U i ∩ κ i ⁻¹' Ioo (-(3 * R i)) (3 * R i)
  have hU'o : ∀ i, IsOpen (U' i) := fun i =>
    (hκs i).continuousOn.isOpen_inter_preimage (hU i) isOpen_Ioo
  have hedge := fun (i : C) (s : ℝ) (hs : s = 1 ∨ s = -1) =>
    S.exists_edgeCurve hT (R := R i) (hR i) (U := U' i) (hU'o i) (κ := κ i) (line := line i)
      ⟨by rw [hline0]; exact hiU i, by
        rw [hline0, mem_preimage, hκ0]
        exact ⟨by linarith [hR i], by linarith [hR i]⟩⟩
      (by rw [hline0, hκ0]) ((hκs i).mono inter_subset_left)
      ((hls i).mono (Ioo_subset_Ioo (by linarith [hR i]) (by linarith [hR i])))
      (fun a ha => ((hlineU i a ⟨by linarith [ha.1, hR i], by linarith [ha.2, hR i]⟩).1).2)
      (fun x hx hxB => hlκ i x ⟨hx.1, hxB⟩ (abs_le.2 (Ioo_subset_Icc_self hx.2)))
      (by rw [hline0]; exact i.2.2) hs
  choose εP ρP kP eP hεP hεRP hρP hePc hePε heP0 hP using fun i => hedge i 1 (Or.inl rfl)
  choose εN ρN kN eN hεN hεRN hρN heNc heNε heN0 hN' using fun i => hedge i (-1) (Or.inr rfl)
  set z : C → ℝ := fun i => min (εP i) (εN i) / 2 with hzdef
  have hz : ∀ i, 0 < z i := fun i => by
    have := lt_min (hεP i) (hεN i)
    simp only [hzdef]
    linarith
  -- away from the corners no fibre of width one meets an edge
  set W := B \ ⋃ i, {x ∈ U i | |κ i x| < z i / 2}
  have hWo : IsOpen (⋃ i, {x ∈ U i | |κ i x| < z i / 2}) := isOpen_iUnion fun i =>
    (continuous_abs.comp_continuousOn (hκs i).continuousOn).isOpen_inter_preimage (hU i)
      isOpen_Iio
  have hWc : IsCompact W := (hBc.sdiff hWo).isCompact
  have hfib : ∀ x ∈ B, ∀ t ∈ Icc (-1 : ℝ) 1,
      (S.tube (x, t) ∈ γ.rPlus ↔ S.tube (x, 0) ∈ γ.rPlus) ∧
        (S.tube (x, t) ∈ γ.rMinus ↔ S.tube (x, 0) ∈ γ.rMinus) ∧
        (S.tube (x, t) ∈ γ.annuli ↔ S.tube (x, 0) ∈ γ.annuli) :=
    S.isDecomposingTube.2.2.2.2.2.1
  have hoff : W ×ˢ Icc (-1 : ℝ) 1 ⊆ {p | p ∈ B ×ˢ univ → |φ p| ≠ 1} := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩ - h1
    have hxt := (S.tube_mem_boundary_iff (x, t)).2 hx.1
    have hx0 := (S.tube_mem_boundary_iff (x, 0)).2 hx.1
    obtain ⟨hp, hm, hA⟩ := hfib x hx.1 t ht
    obtain ⟨a1, p1, m1⟩ := γ.heightAcross_iff hT hxt
    obtain ⟨a2, p2, m2⟩ := γ.heightAcross_iff hT hx0
    rw [a1, a2] at hA
    rw [p1, p2] at hp
    rw [m1, m2] at hm
    have hle := hA.1 h1.le
    have hxC : x ∈ C := by
      refine ⟨hx.1, le_antisymm hle ?_⟩
      rcases (abs_eq zero_le_one).1 h1 with h | h
      · exact (hp.1 h.ge).trans (le_abs_self _)
      · exact le_trans (by linarith [hm.1 h.le]) (neg_le_abs _)
    refine hx.2 (mem_iUnion.2 ⟨⟨x, hxC⟩, hiU ⟨x, hxC⟩, ?_⟩)
    show |κ ⟨x, hxC⟩ x| < _
    rw [hκ0 ⟨x, hxC⟩, abs_zero]
    exact half_pos (hz _)
  have hnhds : {p : S.Surface × ℝ | p ∈ B ×ˢ univ → |φ p| ≠ 1} ∈
      𝓝ˢ (W ×ˢ Icc (-1 : ℝ) 1) := by
    have hcl : IsClosed {p ∈ B ×ˢ (univ : Set ℝ) | |φ p| = 1} :=
      (continuous_abs.comp_continuousOn hφc).preimage_isClosed_of_isClosed
        (hBc.prod isClosed_univ) isClosed_singleton
    refine mem_of_superset (hcl.isOpen_compl.mem_nhdsSet.2 fun p hp hp' => hoff hp hp'.1 hp'.2)
      fun p hp hpB h1 => hp ⟨hpB, h1⟩
  rw [hWc.nhdsSet_prod_eq isCompact_Icc] at hnhds
  obtain ⟨A, hA, T, hTn, hAT⟩ := mem_prod_iff.1 hnhds
  obtain ⟨η₀, hη₀, hηT⟩ : ∃ η₀ > 0, ∀ t : ℝ, |t| ≤ 1 + η₀ → t ∈ T := by
    obtain ⟨T', hT'o, hT's, hT'T⟩ := mem_nhdsSet_iff_exists.1 hTn
    obtain ⟨δ, hδ, hδT⟩ := isCompact_Icc.exists_cthickening_subset_open hT'o hT's
    refine ⟨δ, hδ, fun t ht => hT'T (hδT ?_)⟩
    refine Metric.mem_cthickening_of_dist_le t (max (-1) (min 1 t)) δ _
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq]
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    rcases le_total t 1 with h | h <;> rcases le_total (-1) t with h' | h'
    · rw [min_eq_right h, max_eq_right h', sub_self, abs_zero]; exact hδ.le
    · rw [min_eq_right h, max_eq_left h', abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left h, max_eq_right (by norm_num), abs_of_nonneg (by linarith)]; linarith
    · exfalso; linarith
  -- the width
  have hsmall : ∀ i : C, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ≤ r,
      |eP i u| < min (R i) (z i / 2) / 2 ∧ |eN i u| < min (R i) (z i / 2) / 2 := fun i => by
    have hb : 0 < min (R i) (z i / 2) / 2 := half_pos (lt_min (hR i) (half_pos (hz i)))
    have h1 : ∀ e : ℝ → ℝ, Continuous e → (∀ u ≤ 0, e u = 0) →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ≤ r, |e u| < min (R i) (z i / 2) / 2 := fun e he he0 => by
      obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 (he.continuousAt (x := 0)) _ hb
      filter_upwards [Ioo_mem_nhdsGT hd] with r hr u hu
      rcases le_or_gt u 0 with h | h
      · rw [he0 u h, abs_zero]; exact hb
      · have := @hd' u (by rw [Real.dist_0_eq_abs, abs_of_pos h]; linarith [hr.2])
        rwa [Real.dist_eq, he0 0 le_rfl, sub_zero] at this
    filter_upwards [h1 _ (hePc i) (heP0 i), h1 _ (heNc i) (heN0 i)] with r h h' u hu
    exact ⟨h u hu, h' u hu⟩
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : C,
      (∀ u ≤ r, |eP i u| < min (R i) (z i / 2) / 2 ∧ |eN i u| < min (R i) (z i / 2) / 2) ∧
        r ≤ ρP i ∧ r ≤ ρN i :=
    eventually_all.2 fun i => (hsmall i).and (((eventually_le_nhds (hρP i)).and
      (eventually_le_nhds (hρN i))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨η, ⟨⟨hηall, hη0'⟩, hη1⟩, hη⟩ :=
    (((hall.and ((eventually_le_nhds hη₀).filter_mono nhdsWithin_le_nhds)).and
      ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds)).and
      self_mem_nhdsWithin).exists
  replace hη : 0 < η := hη
  -- the shift at each corner
  let Δ : C → ℝ → ℝ := fun i t =>
    if 0 < t then eP i (min η (Profile.stretch η t - 1)) - eP i (min η (t - 1))
    else eN i (min η (Profile.stretch η (-t) - 1)) - eN i (min η (-t - 1))
  have hΔ : ∀ i t, |Δ i t| < min (R i) (z i / 2) := fun i t => by
    have key : ∀ a b : ℝ, |a| < min (R i) (z i / 2) / 2 → |b| < min (R i) (z i / 2) / 2 →
        |a - b| < min (R i) (z i / 2) := fun a b ha hb => by
      refine lt_of_le_of_lt (abs_sub a b) ?_
      linarith
    simp only [Δ]
    split
    · exact key _ _ ((hηall i).1 _ (min_le_left _ _)).1 ((hηall i).1 _ (min_le_left _ _)).1
    · exact key _ _ ((hηall i).1 _ (min_le_left _ _)).2 ((hηall i).1 _ (min_le_left _ _)).2
  have hΔR : ∀ i t, |Δ i t| < R i := fun i t => (hΔ i t).trans_le (min_le_left _ _)
  have hΔfar : ∀ i t, 1 + η ≤ |t| → Δ i t = 0 := fun i t ht => by
    simp only [Δ]
    split
    · next h =>
      rw [abs_of_pos h] at ht
      rw [Profile.stretch_of_le hη ht, sub_self]
    · next h =>
      rw [abs_of_nonpos (not_lt.1 h)] at ht
      rw [Profile.stretch_of_le hη ht, sub_self]
  have hΔc : ∀ i, ContinuousOn (Δ i) {0}ᶜ := fun i => by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have hsc := (Profile.contDiff_stretch η).continuous
    rcases lt_or_gt_of_ne (ht : t ≠ 0) with h | h
    · have := heNc i
      have hc : Continuous fun u => eN i (min η (Profile.stretch η (-u) - 1)) -
          eN i (min η (-u - 1)) := by fun_prop
      refine hc.continuousAt.congr ?_
      filter_upwards [gt_mem_nhds h] with u hu
      simp only [Δ, if_neg hu.le.not_gt]
    · have := hePc i
      have hc : Continuous fun u => eP i (min η (Profile.stretch η u - 1)) -
          eP i (min η (u - 1)) := by fun_prop
      refine hc.continuousAt.congr ?_
      filter_upwards [lt_mem_nhds h] with u hu
      simp only [Δ, if_pos hu]
  have hΔ0 : ∀ i, Tendsto (Δ i) (𝓝[≠] (0 : ℝ)) (𝓝 0) := fun i => by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 0)))
    have hsc := (Profile.contDiff_stretch η).continuous
    have hlim : ∀ (e : ℝ → ℝ), Continuous e → (∀ u ≤ 0, e u = 0) → Tendsto
        (fun t => e (min η (Profile.stretch η t - 1)) - e (min η (t - 1))) (𝓝 (0 : ℝ)) (𝓝 0) :=
      fun e he he0 => by
        have hc : Continuous fun t => e (min η (Profile.stretch η t - 1)) - e (min η (t - 1)) := by
          fun_prop
        simpa [Profile.stretch_zero hη, he0 _ (min_le_right η (0 : ℝ)),
          he0 _ ((min_le_right η (-1 : ℝ)).trans (by norm_num))] using hc.tendsto 0
    rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
    constructor
    · refine ((hlim _ (heNc i) (heN0 i)).comp hneg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Δ, if_neg (not_lt.2 (le_of_lt (show t < 0 from ht))), comp_apply]
    · refine ((hlim _ (hePc i) (heP0 i)).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Δ, if_pos (show 0 < t from ht)]
  -- the motion
  let Ψ : ℝ → S.Surface → S.Surface := fun t x =>
    if h : ∃ i, x ∈ U i then Ψ₀ h.choose (Δ h.choose t) x else x
  have hin : ∀ t i x, x ∈ U i → Ψ t x = Ψ₀ i (Δ i t) x := fun t i x hx => by
    have h : ∃ i, x ∈ U i := ⟨i, hx⟩
    have he : h.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hdis hne) h.choose_spec hx
    simp only [Ψ, dif_pos h, he]
  have hout : ∀ t x, (∀ i, x ∉ K i) → Ψ t x = x := fun t x hx => by
    by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := h
      rw [hin t i x hi, hfixK i _ x (hx i)]
    · simp only [Ψ, dif_neg h]
  refine ⟨η, Ψ, hη, hη1, ?_, fun t ht => ?_, fun t _ x => ?_, fun t x hx => ?_, fun t x ht => ?_,
    fun x => ?_, fun x hx t ht => ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hK : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := hK
      have h1 : ContinuousAt (fun a : ℝ × S.Surface => Δ i a.1) (t, x) :=
        ContinuousAt.comp (g := Δ i) (f := Prod.fst) (x := (t, x))
          ((hΔc i).continuousAt (isOpen_compl_singleton.mem_nhds ht)) continuousAt_fst
      have h2 : ContinuousAt (fun a : ℝ × S.Surface => Ψ₀ i (Δ i a.1) a.2) (t, x) :=
        ContinuousAt.comp (g := uncurry (Ψ₀ i)) (f := fun a : ℝ × S.Surface => (Δ i a.1, a.2))
          (x := (t, x)) (hΨc i).continuousAt (h1.prodMk continuousAt_snd)
      refine h2.congr ?_
      filter_upwards [(continuous_snd.continuousAt (x := (t, x))).preimage_mem_nhds
        ((hU i).mem_nhds (hKU i hi))] with a ha
      exact (hin a.1 i a.2 ha).symm
    · push Not at hK
      refine continuousAt_snd.congr ?_
      filter_upwards [(continuous_snd.continuousAt (x := (t, x))).preimage_mem_nhds
        ((isClosed_iUnion_of_finite fun i => (hKc i).isClosed).isOpen_compl.mem_nhds
          (show x ∈ (⋃ i, K i)ᶜ by simpa using hK))] with a ha
      refine (hout a.1 a.2 fun i hi => ha (mem_iUnion.2 ⟨i, hi⟩)).symm
  · refine ⟨fun x y h => ?_, fun y => ?_⟩
    · by_cases hx : ∃ i, x ∈ U i <;> by_cases hy : ∃ j, y ∈ U j
      · obtain ⟨i, hi⟩ := hx
        obtain ⟨j, hj⟩ := hy
        rw [hin t i x hi, hin t j y hj] at h
        obtain rfl : i = j := by
          by_contra hne
          exact disjoint_left.1 (hdis hne) (hmaps i _ (hΔR i t) hi)
            (h ▸ hmaps j _ (hΔR j t) hj)
        exact (hΨb i _ (hΔR i t)).1 h
      · obtain ⟨i, hi⟩ := hx
        rw [hin t i x hi] at h
        simp only [Ψ, dif_neg hy] at h
        exact absurd ⟨i, h ▸ hmaps i _ (hΔR i t) hi⟩ hy
      · obtain ⟨j, hj⟩ := hy
        rw [hin t j y hj] at h
        simp only [Ψ, dif_neg hx] at h
        exact absurd ⟨j, h ▸ hmaps j _ (hΔR j t) hj⟩ hx
      · simpa only [Ψ, dif_neg hx, dif_neg hy] using h
    · by_cases hy : ∃ i, y ∈ U i
      · obtain ⟨i, hi⟩ := hy
        obtain ⟨x, hx⟩ := (hΨb i _ (hΔR i t)).2 y
        refine ⟨x, ?_⟩
        by_cases hxU : x ∈ U i
        · rw [hin t i x hxU, hx]
        · rw [hfixK i _ x fun hk => hxU (hKU i hk)] at hx
          exact absurd (hx ▸ hi) hxU
      · exact ⟨y, dif_neg hy⟩
  · by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := h
      rw [hin t i x hi]
      exact hΨB i _ x (hΔR i t)
    · simp only [Ψ, dif_neg h]
  · exact dif_neg fun ⟨i, hi⟩ => hx (hUN i hi).2
  · by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := h
      rw [hin t i x hi, hΔfar i t ht, hΨ0]
    · exact dif_neg h
  · by_cases hK : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := hK
      have hfst : Tendsto (Prod.fst : ℝ × S.Surface → ℝ) (𝓝[{0}ᶜ ×ˢ univ] (0, x)) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun a ha => ha.1⟩
      have hsnd : Tendsto (Prod.snd : ℝ × S.Surface → S.Surface) (𝓝[{0}ᶜ ×ˢ univ] (0, x)) (𝓝 x) :=
        (continuous_snd.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
      have h := ((hΨc i).tendsto (0, x)).comp (((hΔ0 i).comp hfst).prodMk_nhds hsnd)
      simp only [uncurry_apply_pair, hΨ0] at h
      refine h.congr' ?_
      filter_upwards [hsnd ((hU i).mem_nhds (hKU i hi))] with a ha
      exact (hin a.1 i a.2 ha).symm
    · push Not at hK
      have hsnd : Tendsto (Prod.snd : ℝ × S.Surface → S.Surface) (𝓝[{0}ᶜ ×ˢ univ] (0, x)) (𝓝 x) :=
        (continuous_snd.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
      refine hsnd.congr' ?_
      filter_upwards [hsnd ((isClosed_iUnion_of_finite fun i => (hKc i).isClosed).isOpen_compl
        |>.mem_nhds (show x ∈ (⋃ i, K i)ᶜ by simpa using hK))] with a ha
      exact (hout a.1 a.2 fun i hi => ha (mem_iUnion.2 ⟨i, hi⟩)).symm
  -- the parts of the boundary
  · by_cases htfar : 1 + η ≤ |t|
    · have hx' : Ψ t x = x := by
        by_cases h : ∃ i, x ∈ U i
        · obtain ⟨i, hi⟩ := h
          rw [hin t i x hi, hΔfar i t htfar, hΨ0]
        · exact dif_neg h
      rw [hx', Profile.oddStretch_of_le_abs hη htfar]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    push Not at htfar
    have hbd' : Ψ t x ∈ B := by
      by_cases h : ∃ i, x ∈ U i
      · obtain ⟨i, hi⟩ := h
        rw [hin t i x hi]
        exact (hΨB i _ x (hΔR i t)).2 hx
      · simp only [Ψ, dif_neg h]; exact hx
    refine γ.mem_parts_iff_of_sides hT ((S.tube_mem_boundary_iff _).2 hbd')
      ((S.tube_mem_boundary_iff _).2 hx) ?_
    have hstr := Profile.abs_oddStretch_le hη ht htfar.le
    by_cases hzone : ∃ i, x ∈ U i ∧ |κ i x| ≤ z i
    · -- beside a corner
      obtain ⟨i, hi, hκx⟩ := hzone
      have hzεP : z i ≤ εP i / 2 := by
        have := min_le_left (εP i) (εN i)
        simp only [hzdef]; linarith
      have hzεN : z i ≤ εN i / 2 := by
        have := min_le_right (εP i) (εN i)
        simp only [hzdef]; linarith
      have hzR : |κ i x| ≤ R i := by linarith [hεRP i, hεP i]
      obtain ⟨c, -, hc1, -, -, hmove⟩ := hΨact i (Δ i t) x hx (hΔR i t) hi (by linarith [hR i])
      rw [hc1 hzR, one_mul] at hmove
      have hlx : line i (κ i x) = x := hlκ i x ⟨hi, hx⟩ (by linarith [hR i])
      have hΔz : |Δ i t| < z i / 2 := (hΔ i t).trans_le (min_le_right _ _)
      rw [hin t i x hi, hmove]
      -- one side or the other
      have key : ∀ (s ε ρ k : ℝ) (e : ℝ → ℝ), (s = 1 ∨ s = -1) → z i ≤ ε / 2 → η ≤ ρ → 0 < ε →
          (∀ u ≤ 0, e u = 0) → 0 < s * t →
          Δ i t = e (min η (Profile.stretch η (s * t) - 1)) - e (min η (s * t - 1)) →
          (∀ a τ, |a| ≤ ε → |τ| ≤ ρ →
            |γ.heightAcross (S.tube (line i a, s * (1 + τ))) -
              γ.heightAcross (S.tube (line i 0, 0))| < 1 ∧
            (γ.heightAcross (S.tube (line i a, s * (1 + τ))) =
              γ.heightAcross (S.tube (line i 0, 0)) ↔ a = e τ) ∧
            (γ.heightAcross (S.tube (line i 0, 0)) <
              γ.heightAcross (S.tube (line i a, s * (1 + τ))) ↔ 0 < k * (a - e τ))) →
          ∀ c : ℝ, c = 1 ∨ c = -1 →
            (φ (line i (κ i x + Δ i t), s * Profile.stretch η (s * t)) = c ↔
              φ (line i (κ i x), t) = c) ∧
            (c < φ (line i (κ i x + Δ i t), s * Profile.stretch η (s * t)) ↔
              c < φ (line i (κ i x), t)) := by
        intro s ε ρ k e hs hzε hηρ hε he0 hst hΔe hg c hc
        have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        have habs : |t| = s * t := by
          rcases hs with rfl | rfl
          · rw [one_mul, abs_of_pos (by linarith)]
          · rw [neg_one_mul, abs_of_neg (by linarith)]
        set u := s * t - 1 with hu
        set u' := max u (-ρ) with hu'
        set v := Profile.stretch η (s * t) - 1 with hv
        have hv0 : 0 < v := by linarith [Profile.one_lt_stretch hη hst]
        have hvη : v ≤ η := by linarith [Profile.stretch_le hη (habs ▸ htfar.le : s * t ≤ 1 + η)]
        have huη : u ≤ η := by linarith [habs ▸ htfar.le]
        rw [min_eq_right hvη, min_eq_right huη] at hΔe
        have hu'ρ : |u'| ≤ ρ := abs_le.2 ⟨le_max_right _ _, max_le (huη.trans hηρ) (by linarith)⟩
        have hvρ : |v| ≤ ρ := by rw [abs_of_pos hv0]; linarith
        have hbase : e u' = e u := by
          rcases le_total (-ρ) u with h | h
          · rw [hu', max_eq_left h]
          · rw [hu', max_eq_right h, he0 _ (by linarith [hη]), he0 _ (by linarith [hη])]
        have hval : γ.heightAcross (S.tube (line i 0, 0)) = 1 ∨
            γ.heightAcross (S.tube (line i 0, 0)) = -1 := by
          rw [hline0]; exact (abs_eq zero_le_one).1 i.2.2
        set c₀ := γ.heightAcross (S.tube (line i 0, 0))
        obtain ⟨hn1, he1, hl1⟩ := hg (κ i x + Δ i t) v
          ((abs_add_le _ _).trans (by linarith)) hvρ
        obtain ⟨hn2, he2, hl2⟩ := hg (κ i x) u' (by linarith) hu'ρ
        have hA : S.tube (line i (κ i x + Δ i t), s * (1 + v)) =
            S.tube (line i (κ i x + Δ i t), s * Profile.stretch η (s * t)) := by
          rw [hv]; congr 2; ring
        rw [hA] at hn1 he1 hl1
        have he' : φ (line i (κ i x + Δ i t), s * Profile.stretch η (s * t)) = c₀ ↔
            φ (line i (κ i x), s * (1 + u')) = c₀ := by
          simp only [hφ]
          rw [he1, he2, hΔe, hbase]
          constructor <;> intro h <;> linarith
        have hl' : c₀ < φ (line i (κ i x + Δ i t), s * Profile.stretch η (s * t)) ↔
            c₀ < φ (line i (κ i x), s * (1 + u')) := by
          simp only [hφ]
          rw [hl1, hl2, hΔe, hbase,
            show κ i x + (e v - e u) - e v = κ i x - e u by ring]
        have hsame : ∀ c : ℝ, c = 1 ∨ c = -1 →
            (φ (line i (κ i x), s * (1 + u')) = c ↔ φ (line i (κ i x), t) = c) ∧
              (c < φ (line i (κ i x), s * (1 + u')) ↔ c < φ (line i (κ i x), t)) := by
          intro c hc
          rcases le_total (-ρ) u with h | h
          · rw [hu', max_eq_left h, hu,
              show s * (1 + (s * t - 1)) = t by linear_combination t * hs2]
            exact ⟨Iff.rfl, Iff.rfl⟩
          · rw [hlx]
            have ht1 : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by rw [habs]; linarith)
            have ht2 : s * (1 + u') ∈ Icc (-1 : ℝ) 1 := by
              rw [hu', max_eq_right h]
              have hρ0 : 0 ≤ ρ := by linarith
              have : ρ < 1 := by linarith
              rcases hs with rfl | rfl <;> constructor <;> linarith
            obtain ⟨p1, m1, a1⟩ := hfib x hx t ht1
            obtain ⟨p2, m2, a2⟩ := hfib x hx _ ht2
            obtain ⟨A1, P1, M1⟩ := γ.heightAcross_iff hT ((S.tube_mem_boundary_iff (x, t)).2 hx)
            obtain ⟨A2, P2, M2⟩ :=
              γ.heightAcross_iff hT ((S.tube_mem_boundary_iff (x, s * (1 + u'))).2 hx)
            have hp := p2.trans p1.symm
            have hm := m2.trans m1.symm
            have ha := a2.trans a1.symm
            rw [P2, P1] at hp
            rw [M2, M1] at hm
            rw [A2, A1, abs_le, abs_le] at ha
            simp only [hφ]
            have hp' := not_congr hp
            have hm' := not_congr hm
            push Not at hp' hm'
            rcases hc with rfl | rfl
            · refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
              · exact le_antisymm (ha.1 ⟨by linarith, h.le⟩).2 (hp.1 h.ge)
              · exact le_antisymm (ha.2 ⟨by linarith, h.le⟩).2 (hp.2 h.ge)
              · by_contra hle; push Not at hle
                exact absurd (ha.2 ⟨(hm'.1 (by linarith)).le, hle⟩).2 (not_le.2 h)
              · by_contra hle; push Not at hle
                exact absurd (ha.1 ⟨(hm'.2 (by linarith)).le, hle⟩).2 (not_le.2 h)
            · refine ⟨⟨fun h => ?_, fun h => ?_⟩, hm'⟩
              · exact le_antisymm (hm.1 h.le) (ha.1 ⟨h.ge, by linarith⟩).1
              · exact le_antisymm (hm.2 h.le) (ha.2 ⟨h.ge, by linarith⟩).1
        refine ⟨Iff.trans ?_ (hsame c hc).1, Iff.trans ?_ (hsame c hc).2⟩
        · by_cases hcc : c = c₀
          · rw [hcc]; exact he'
          · obtain ⟨q1, q2⟩ := abs_lt.1 hn1
            obtain ⟨q3, q4⟩ := abs_lt.1 hn2
            simp only [hφ]
            refine iff_of_false ?_ ?_ <;> intro h <;> rcases hc with rfl | rfl <;>
              rcases hval with h0 | h0 <;> first | exact hcc h0.symm | linarith
        · by_cases hcc : c = c₀
          · rw [hcc]; exact hl'
          · obtain ⟨q1, q2⟩ := abs_lt.1 hn1
            obtain ⟨q3, q4⟩ := abs_lt.1 hn2
            simp only [hφ]
            rcases hc with rfl | rfl <;> rcases hval with h0 | h0
            · exact absurd h0.symm hcc
            · refine iff_of_false (fun h => ?_) (fun h => ?_) <;> linarith
            · refine iff_of_true ?_ ?_ <;> linarith
            · exact absurd h0.symm hcc
      intro c hc
      show (φ (line i (κ i x + Δ i t), Profile.oddStretch η t) = c ↔ φ (x, t) = c) ∧
        (c < φ (line i (κ i x + Δ i t), Profile.oddStretch η t) ↔ c < φ (x, t))
      rcases lt_or_gt_of_ne ht with h | h
      · rw [Profile.oddStretch_of_neg h,
          show -Profile.stretch η (-t) = -1 * Profile.stretch η (-1 * t) by
            rw [neg_one_mul, neg_one_mul]]
        have := key (-1) (εN i) (ρN i) (kN i) (eN i) (Or.inr rfl) hzεN (hηall i).2.2 (hεN i)
          (heN0 i) (by linarith) (by simp only [Δ, if_neg h.le.not_gt, neg_one_mul]) (hN' i) c hc
        rwa [hlx] at this
      · rw [Profile.oddStretch_of_pos h,
          show Profile.stretch η t = 1 * Profile.stretch η (1 * t) by rw [one_mul, one_mul]]
        have := key 1 (εP i) (ρP i) (kP i) (eP i) (Or.inl rfl) hzεP (hηall i).2.1 (hεP i)
          (heP0 i) (by linarith) (by simp only [Δ, if_pos h, one_mul]) (hP i) c hc
        rwa [hlx] at this
    · -- away from the corners
      push Not at hzone
      obtain ⟨y, hyc, hy0, hy1, hyW⟩ : ∃ y : ℝ → S.Surface, ContinuousOn y (Icc 0 1) ∧ y 0 = x ∧
          y 1 = Ψ t x ∧ ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ W := by
        by_cases hU' : ∃ i, x ∈ U i ∧ |κ i x| < 2 * R i
        · obtain ⟨i, hi, hκx⟩ := hU'
          obtain ⟨c, hc, -, -, -, hmove⟩ :=
            hΨact i (Δ i t) x hx (hΔR i t) hi (by linarith [hR i])
          have hlx : line i (κ i x) = x := hlκ i x ⟨hi, hx⟩ (by linarith [hR i])
          have hcu : ∀ u ∈ Icc (0 : ℝ) 1, |u * (c * Δ i t)| ≤ |Δ i t| := fun u hu => by
            rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hc.1, ← mul_assoc]
            refine mul_le_of_le_one_left (abs_nonneg _) ?_
            calc u * c ≤ 1 * 1 := mul_le_mul hu.2 hc.2 hc.1 zero_le_one
              _ = 1 := one_mul 1
          have hmem : ∀ u ∈ Icc (0 : ℝ) 1,
              κ i x + u * (c * Δ i t) ∈ Icc (-(3 * R i)) (3 * R i) := fun u hu =>
            abs_le.1 ((abs_add_le _ _).trans (by linarith [hcu u hu, hΔR i t]))
          refine ⟨fun u => line i (κ i x + u * (c * Δ i t)),
            (hlinec i).comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
              hmem, by simp [hlx], by simp only [hin t i x hi, hmove, one_mul], fun u hu => ?_⟩
          obtain ⟨⟨hyU, hyB⟩, hyκ⟩ := hlineU i _ (hmem u hu)
          refine ⟨hyB, fun hin' => ?_⟩
          obtain ⟨j, hjU, hjκ⟩ := mem_iUnion.1 hin'
          obtain rfl : i = j := by
            by_contra hne
            exact disjoint_left.1 (hdis hne) hyU hjU
          simp only [hyκ] at hjκ
          have h1 := hzone i hi
          have h2 := abs_sub_abs_le_abs_sub (κ i x) (κ i x + u * (c * Δ i t))
          rw [sub_add_cancel_left, abs_neg] at h2
          linarith [hcu u hu, (hΔ i t).trans_le (min_le_right _ _)]
        · push Not at hU'
          have hfix : Ψ t x = x := by
            by_cases h : ∃ i, x ∈ U i
            · obtain ⟨i, hi⟩ := h
              rw [hin t i x hi]
              exact hΨfix i _ x hx fun _ => hU' i hi
            · exact dif_neg h
          refine ⟨fun _ => x, continuousOn_const, rfl, hfix.symm, fun u _ => ⟨hx, fun hin' => ?_⟩⟩
          obtain ⟨j, hjU, hjκ⟩ := mem_iUnion.1 hin'
          linarith [hzone j hjU, hz j]
      set f : ℝ → ℝ := fun u => φ (y u, t + u * (Profile.oddStretch η t - t)) with hf
      have hfc : ContinuousOn f (Icc 0 1) :=
        hφc.comp (hyc.prodMk (continuousOn_const.add (continuousOn_id.mul continuousOn_const)))
          fun u hu => ⟨(hyW u hu).1, mem_univ _⟩
      have hf1 : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≠ 1 := fun u hu => by
        have hw : |t + u * (Profile.oddStretch η t - t)| ≤ 1 + η₀ := by
          obtain ⟨h1, h2⟩ := abs_le.1 hstr
          obtain ⟨h3, h4⟩ := abs_le.1 htfar.le
          rw [show t + u * (Profile.oddStretch η t - t) =
            (1 - u) * t + u * Profile.oddStretch η t by ring]
          have k1 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hu.2)
          have k2 := mul_le_mul_of_nonneg_left h2 hu.1
          have k3 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hu.2)
          have k4 := mul_le_mul_of_nonneg_left h1 hu.1
          exact abs_le.2 ⟨by linarith, by linarith⟩
        exact hAT (show (y u, t + u * (Profile.oddStretch η t - t)) ∈ A ×ˢ T from
          ⟨subset_of_mem_nhdsSet hA (hyW u hu), hηT _ hw⟩) ⟨(hyW u hu).1, mem_univ _⟩
      have hne : ∀ c : ℝ, c = 1 ∨ c = -1 → ∀ u ∈ Icc (0 : ℝ) 1, f u ≠ c := fun c hc u hu h =>
        hf1 u hu (by rw [h]; rcases hc with rfl | rfl <;> norm_num)
      have e0 : f 0 = φ (x, t) := by simp [hf, hy0]
      have e1 : f 1 = φ (Ψ t x, Profile.oddStretch η t) := by simp [hf, hy1]
      intro c hc
      show (φ (Ψ t x, Profile.oddStretch η t) = c ↔ φ (x, t) = c) ∧
        (c < φ (Ψ t x, Profile.oddStretch η t) ↔ c < φ (x, t))
      rw [← e0, ← e1]
      refine ⟨iff_of_false (hne c hc 1 ⟨zero_le_one, le_rfl⟩)
        (hne c hc 0 ⟨le_rfl, zero_le_one⟩), ?_⟩
      by_contra hcon
      obtain ⟨u, hu, hu'⟩ : c ∈ f '' Icc 0 1 := by
        rcases lt_or_ge c (f 1) with h | h <;> rcases lt_or_ge c (f 0) with h' | h'
        · exact absurd (iff_of_true h h') hcon
        · exact intermediate_value_Icc zero_le_one hfc ⟨h', h.le⟩
        · exact intermediate_value_Icc' zero_le_one hfc ⟨h, h'.le⟩
        · exact absurd (iff_of_false h.not_gt h'.not_gt) hcon
      exact hne c hc u hu hu'

end DecomposingSurface

end Sutured
