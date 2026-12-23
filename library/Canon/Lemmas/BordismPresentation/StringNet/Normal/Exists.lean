import Canon.Lemmas.BordismPresentation.StringNet.Normal.Heights
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reading
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists

/-!
# Every graph off the corners has a normal form at the small heights

At a good height the graph is in general position with the bands and the shrunk polygons, and the
legs of a band on one of its long sides are the legs of the polygon there, seen from the other
side.  So the values there give the normal form.

## Main results

* `BordismPresentation.StringNets.IsSideList.eq_face`, `IsSideList.eq_band`: the legs of polygons
  and bands as crossings of the lines.
* `BordismPresentation.StringNets.eventually_exists_isNormalAt`: the normal form exists.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- A graph that passes at the frontier of the square from the inside to the outside is in general
position with the square. -/
theorem isTransverse_unitSquare (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hv : ∀ z ∈ frontier unitSquare, ∀ v, G.vertex v ≠ h z)
    (hpass : ∀ e, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ frontier unitSquare, G.edge e τ = h z →
      ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ᶠ (x : ℝ) in 𝓝[>] 0,
        G.edge e (τ + ς * x) ∈ h '' openUnitSquare ∧ G.edge e (τ - ς * x) ∉ h '' unitSquare) :
    IsTransverse G.toGraphData h unitSquare := by
  refine ⟨⟨_, squareCentre_mem_interior⟩, hv, fun e τ hτ z hz he => ?_⟩
  obtain ⟨ς, hς, hev⟩ := hpass e τ hτ z hz he
  obtain ⟨D, hD, hDτ⟩ : ∃ D : ℝ, 0 < D ∧ Icc (τ - D) (τ + D) ⊆ Icc 0 1 :=
    ⟨min τ (1 - τ), lt_min hτ.1 (sub_pos.2 hτ.2), Icc_subset_Icc
      (by linarith [min_le_left τ (1 - τ)]) (by linarith [min_le_right τ (1 - τ)])⟩
  obtain ⟨ε, hε, htame⟩ := exists_isTamePiece hd (G.isPLPath e) (t := τ) (d := ς * D)
    (mul_ne_zero (by rcases hς with rfl | rfl <;> norm_num) hD.ne') (by
      refine Subset.trans ?_ hDτ
      rcases hς with rfl | rfl <;>
        exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hev.and (Ioo_mem_nhdsGT (mul_pos hε.1 hD)))
  have hpiece : ∀ x ∈ Ioo (0 : ℝ) (ε * D), τ + ς * x ∈
      Ioo (min τ (τ + ε * (ς * D))) (max τ (τ + ε * (ς * D))) := by
    intro x hx
    rcases hς with rfl | rfl
    · exact ⟨(min_le_left _ _).trans_lt (by linarith [hx.1]),
        lt_max_of_lt_right (by linarith [hx.2])⟩
    · exact ⟨(min_le_right _ _).trans_lt (by linarith [hx.2]),
        lt_max_of_lt_left (by linarith [hx.1])⟩
  rcases htame with hout | ⟨p, q, hpq⟩
  · obtain ⟨⟨h1, -⟩, h2⟩ := hsub (show r / 2 ∈ Ioo 0 r from
      ⟨half_pos hr, half_lt_self hr⟩)
    exact absurd (image_mono openUnitSquare_subset h1) (hout _ (hpiece _ h2))
  have hz0 : p + τ • q = z :=
    hd.injOn (hpq τ ⟨min_le_left _ _, le_max_left _ _⟩).1 (isPiece_unitSquare.frontier_subset hz)
      (((hpq τ ⟨min_le_left _ _, le_max_left _ _⟩).2).symm.trans he)
  refine ⟨ς • q, ς, r / 2, half_pos hr, hς, fun x hx => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hsub (show x ∈ Ioo 0 r from
    ⟨hx.1, hx.2.trans_lt (half_lt_self hr)⟩)
  obtain ⟨hm, heq⟩ := hpq _ (Ioo_subset_Icc_self (hpiece x h3))
  rw [show z + (x : ℂ) * (ς • q) = p + (τ + ς * x) • q by
    rw [← hz0, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring]
  obtain ⟨w, hw, hwe⟩ := h1
  obtain rfl := hd.injOn (openUnitSquare_subset hw) hm (hwe.trans heq)
  exact ⟨interior_unitSquare ▸ hw, heq, h2⟩

omit [T2Space S] in
/-- The list along the rim of the legs of a graph is the list along the rim of points that
cover them. -/
theorem eq_of_isRimList (G : ColouredGraph C σ U') {L L' : List (Leg C)}
    (H : HasLegs G.toGraphData h unitSquare L) (hL : IsRimList L) (hL' : IsRimList L')
    (hleg : ∀ x ∈ L', x.point ∈ frontier unitSquare ∧ IsLegAt G.toGraphData h unitSquare x)
    (hcover : ∀ z ∈ frontier unitSquare, h z ∈ G.support → ∃ x ∈ L', x.point = z) : L = L' := by
  refine hL.eq hL' fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, hy, hyx⟩ :=
      hcover _ (H.mem_frontier x hx) (mem_support_of_isLegAt (H.isLegAt x hx))
    exact IsLegAt.colour_eq G (hleg y hy).2 (H.isLegAt x hx) hyx ▸ hy
  · obtain ⟨y, hy, hyx⟩ := H.exists_leg _ (hleg x hx).1 (mem_support_of_isLegAt (hleg x hx).2)
    exact IsLegAt.colour_eq G (H.isLegAt y hy) (hleg x hx).2 hyx ▸ hy

/-- A graph in general position with the square has a value on legs listed along the rim. -/
theorem exists_rimValue [PivotalCategoryB C] (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (ht : IsTransverse G.toGraphData h unitSquare) :
    ∃ (L : List (Leg C)) (c : 𝟙_ C ⟶ legsObj L), IsRimList L ∧
      HasValue G.toGraphData h unitSquare L c := by
  obtain ⟨L₀, c₀, hv⟩ := exists_hasValue G hd isPiece_unitSquare ht
  obtain ⟨L, hL, hr⟩ := (hasLegs_of_hasValue G hd hv isPiece_unitSquare).exists_isRimList
  obtain ⟨c, htu⟩ := exists_turned hr c₀
  exact ⟨L, c, hL, htu.hasValue hv⟩

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base} {η : ℝ}
  {G : ColouredGraph C σ U}

omit [T2Space S] in
/-- A point of the rim of a shrunk polygon lies on the line of one of its sides. -/
theorem exists_sidePoint (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {f : F} {z : ℂ}
    (hz : z ∈ frontier unitSquare) : ∃ d ∈ _root_.StringNet.walk M (base.1 f),
      M.face d = f ∧ ∃ u ∈ Icc η (1 - η),
        z = sideLinePoint base η d u ∧ faceDisc Δ η f z = edgeKite Δ d ⟨u, η⟩ := by
  obtain ⟨t, ht, rfl⟩ := exists_rim_eq (frontier_unitSquare_subset hz)
  obtain ⟨j, a, ha, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) ht
  refine ⟨_, List.get_mem _ j, face_side f j, η + (1 - 2 * η) * a,
    ⟨by nlinarith [hη.2, ha.1], by nlinarith [hη.2, ha.2]⟩, ?_⟩
  obtain ⟨e₁, e₂⟩ := sideStart_get (base := base) j rfl
  have e : sideLinePoint base η ((_root_.StringNet.walk M (base.1 f)).get j) (η + (1 - 2 * η) * a) =
      rim ((j + a) / (_root_.StringNet.walk M (base.1 f)).length) := by
    rw [sideLinePoint, e₁, e₂, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (by linarith [hη.2] : (1 - 2 * η) ≠ 0)]
    congr 1
    ring
  refine ⟨e.symm, ?_⟩
  rw [← e, ← faceDisc_sidePoint Δ hη, face_side]

omit [T2Space S] in
/-- A point of the rim of a band lies at an end or on one of the two lines. -/
theorem exists_bandPoint (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {z : ℂ} (hz : z ∈ frontier unitSquare) :
    (∃ v ∈ Icc (-η) η, ∀ d, bandDisc Δ η d z = edgeKite Δ d ⟨2 * η, v⟩) ∨
      (∃ v ∈ Icc (-η) η, ∀ d, bandDisc Δ η d z = edgeKite Δ d ⟨1 - 2 * η, v⟩) ∨
      ∃ u ∈ Icc (2 * η) (1 - 2 * η), (z = topPoint η u ∧
          ∀ d, bandDisc Δ η d z = edgeKite Δ d ⟨u, η⟩) ∨
        (z = lowPoint η u ∧ ∀ d, bandDisc Δ η d z = edgeKite Δ (M.flip d) ⟨u, η⟩) := by
  obtain ⟨⟨⟨a0, a1⟩, b0, b1⟩, hno⟩ := frontier_unitSquare_subset hz
  obtain ⟨h0, h4⟩ := hη
  have hv : η * (2 * z.im - 1) ∈ Icc (-η) η := ⟨by nlinarith, by nlinarith⟩
  by_cases hr0 : z.re = 0
  · refine .inl ⟨_, hv, fun d => ?_⟩
    rw [bandDisc, Function.comp_apply, bandAffine_apply, hr0, mul_zero, add_zero]
  by_cases hr1 : z.re = 1
  · refine .inr (.inl ⟨_, hv, fun d => ?_⟩)
    rw [bandDisc, Function.comp_apply, bandAffine_apply, hr1, mul_one,
      show 2 * η + (1 - 4 * η) = 1 - 2 * η by ring]
  have hd' : (1 - 4 * η) ≠ 0 := by linarith
  have hi : z.im = 0 ∨ z.im = 1 := by
    by_contra hc
    exact hno ⟨⟨a0.lt_of_ne' hr0, a1.lt_of_ne hr1⟩, b0.lt_of_ne' (not_or.1 hc).1,
      b1.lt_of_ne (not_or.1 hc).2⟩
  rcases hi with hi | hi
  · have hu : 2 * η + (1 - 4 * η) * (1 - z.re) ∈ Icc (2 * η) (1 - 2 * η) :=
      ⟨by nlinarith, by nlinarith⟩
    have e : z = lowPoint η (2 * η + (1 - 4 * η) * (1 - z.re)) := by
      rw [lowPoint, topPoint, add_sub_cancel_left, mul_div_cancel_left₀ _ hd']
      exact Complex.ext (by simp) (by simp [hi])
    refine .inr (.inr ⟨_, hu, .inr ⟨e, fun d => ?_⟩⟩)
    rw [← bandDisc_lowPoint Δ ⟨h0, h4⟩ d ⟨by linarith [hu.1], by linarith [hu.2]⟩, ← e]
  · have hu : 2 * η + (1 - 4 * η) * z.re ∈ Icc (2 * η) (1 - 2 * η) :=
      ⟨by nlinarith, by nlinarith⟩
    have e : z = topPoint η (2 * η + (1 - 4 * η) * z.re) := by
      rw [topPoint, add_sub_cancel_left, mul_div_cancel_left₀ _ hd']
      exact Complex.ext (by simp) (by simp [hi])
    refine .inr (.inr ⟨_, hu, .inl ⟨e, fun d => ?_⟩⟩)
    rw [← bandDisc_topPoint Δ ⟨h0, h4⟩ d, ← e]

omit [T2Space S] in
/-- A line carries the graph over the inside of the band alone. -/
theorem IsFaceClearAt.mem_Ioo (H : IsFaceClearAt Δ G.toGraphData η) {d : D} {u : ℝ}
    (hu : u ∈ Icc η (1 - η)) (hs : edgeKite Δ d ⟨u, η⟩ ∈ G.support) :
    u ∈ Ioo (2 * η) (1 - 2 * η) := by
  refine ⟨?_, ?_⟩ <;> by_contra hc <;> refine H.gap d u ?_ hs
  · exact .inl ⟨hu.1, not_lt.1 hc⟩
  · exact .inr ⟨not_lt.1 hc, hu.2⟩

/-- The graph is in general position with the shrunk polygons. -/
theorem IsFaceClearAt.isTransverse_faceDisc (H : IsFaceClearAt Δ G.toGraphData η) (f : F) :
    IsTransverse G.toGraphData (faceDisc Δ η f) unitSquare := by
  refine isTransverse_unitSquare G (isEmbeddedDisc_faceDisc Δ H.mem f) (fun z hz v hv => ?_)
    fun e τ hτ z hz he => ?_
  · obtain ⟨d, -, -, u, hu, -, hk⟩ := exists_sidePoint (Δ := Δ) H.mem (f := f) hz
    exact H.vertex_ne d u hu v (hv.trans hk)
  obtain ⟨d, -, rfl, u, hu, -, hk⟩ := exists_sidePoint (Δ := Δ) H.mem (f := f) hz
  have he' := he.trans hk
  obtain ⟨m, hm, hev⟩ := H.sides d
    (H.mem_Ioo hu (.inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, he'⟩))) hτ he'
  obtain ⟨ς, hς, hsm⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ 0 < ς * m := by
    rcases lt_or_gt_of_ne hm with hm' | hm'
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  refine ⟨ς, hς, ?_⟩
  have hto : ∀ c : ℝ, c ≠ 0 → Tendsto (fun x => τ + c * x) (𝓝[>] 0) (𝓝[≠] τ) := fun c hc =>
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)),
      eventually_nhdsWithin_of_forall fun x hx e =>
        mul_ne_zero hc (mem_Ioi.1 hx).ne' (by simpa using e)⟩
  have hς0 : ς ≠ 0 := fun e0 => by simp [e0] at hsm
  filter_upwards [(hto ς hς0).eventually hev, (hto (-ς) (neg_ne_zero.2 hς0)).eventually hev,
    self_mem_nhdsWithin] with x h1 h2 hx
  rw [neg_mul, ← sub_eq_add_neg] at h2
  have hpos : 0 < ς * x * m := by
    rw [mul_right_comm]
    exact mul_pos hsm hx
  refine ⟨?_, ?_⟩
  · rcases h1 with ⟨-, h, -⟩ | ⟨h, -, -⟩
    · exact h
    · rw [add_sub_cancel_left] at h
      linarith
  · rcases h2 with ⟨h, -, -⟩ | ⟨-, -, h⟩
    · rw [sub_sub_cancel_left, neg_mul] at h
      linarith
    · exact h

/-- The graph is in general position with the bands. -/
theorem IsClearAt.isTransverse_bandDisc (H : IsClearAt Δ G.toGraphData η) (d : D) :
    IsTransverse G.toGraphData (bandDisc Δ η d) unitSquare := by
  have himage : ∀ d' w, w ∈ openUnitSquare →
      bandDisc Δ η (M.flip d') w ∈ bandDisc Δ η d' '' openUnitSquare := fun d' w hw => by
    refine ⟨(⟨1, 1⟩ : ℂ) - w, ?_, (bandDisc_flip Δ H.mem d' (openUnitSquare_subset hw)).symm⟩
    obtain ⟨⟨a, b⟩, c, c'⟩ := hw
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  refine isTransverse_unitSquare G (isEmbeddedDisc_bandDisc Δ H.mem d) (fun z hz v hv => ?_)
    fun e τ hτ z hz he => ?_
  · rcases exists_bandPoint (Δ := Δ) H.mem hz with
      ⟨y, hy, hk⟩ | ⟨y, hy, hk⟩ | ⟨u, hu, ⟨-, hk⟩ | ⟨-, hk⟩⟩
    · exact (H.side d y hy).1 (hk d ▸ hv ▸ .inl (mem_range_self v))
    · exact (H.side d y hy).2 (hk d ▸ hv ▸ .inl (mem_range_self v))
    all_goals
      exact H.vertex_ne _ u ⟨by linarith [hu.1, H.mem.1], by linarith [hu.2, H.mem.1]⟩ v
        (hv.trans (hk d))
  have hs : bandDisc Δ η d z ∈ G.support :=
    he ▸ .inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, rfl⟩)
  obtain ⟨d', hd', hd'', u, hu, he'⟩ : ∃ d',
      bandDisc Δ η d' '' unitSquare = bandDisc Δ η d '' unitSquare ∧
      bandDisc Δ η d' '' openUnitSquare ⊆ bandDisc Δ η d '' openUnitSquare ∧
      ∃ u ∈ Ioo (2 * η) (1 - 2 * η), G.edge e τ = edgeKite Δ d' ⟨u, η⟩ := by
    rcases exists_bandPoint (Δ := Δ) H.mem hz with
      ⟨y, hy, hk⟩ | ⟨y, hy, hk⟩ | ⟨u, hu, ⟨-, hk⟩ | ⟨-, hk⟩⟩
    · exact absurd (hk d ▸ hs) (H.side d y hy).1
    · exact absurd (hk d ▸ hs) (H.side d y hy).2
    · exact ⟨d, rfl, subset_rfl, u, H.mem_Ioo ⟨by linarith [hu.1, H.mem.1],
        by linarith [hu.2, H.mem.1]⟩ (hk d ▸ hs), he.trans (hk d)⟩
    · exact ⟨M.flip d, image_bandDisc_flip Δ H.mem d,
        image_subset_iff.2 (himage d), u, H.mem_Ioo ⟨by linarith [hu.1, H.mem.1],
        by linarith [hu.2, H.mem.1]⟩ (hk d ▸ hs), he.trans (hk d)⟩
  obtain ⟨m, hm, hev⟩ := H.sides d' hu hτ he'
  obtain ⟨ς, hς, hsm⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ς * m < 0 := by
    rcases lt_or_gt_of_ne hm with hm' | hm'
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  refine ⟨ς, hς, ?_⟩
  have hto : ∀ c : ℝ, c ≠ 0 → Tendsto (fun x => τ + c * x) (𝓝[>] 0) (𝓝[≠] τ) := fun c hc =>
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)),
      eventually_nhdsWithin_of_forall fun x hx e =>
        mul_ne_zero hc (mem_Ioi.1 hx).ne' (by simpa using e)⟩
  have hς0 : ς ≠ 0 := fun e0 => by simp [e0] at hsm
  filter_upwards [(hto ς hς0).eventually hev, (hto (-ς) (neg_ne_zero.2 hς0)).eventually hev,
    self_mem_nhdsWithin] with x h1 h2 hx
  rw [neg_mul, ← sub_eq_add_neg] at h2
  have hneg : ς * x * m < 0 := by
    rw [mul_right_comm]
    exact mul_neg_of_neg_of_pos hsm hx
  refine ⟨?_, ?_⟩
  · rcases h1 with ⟨h, -, -⟩ | ⟨-, h, -⟩
    · rw [add_sub_cancel_left] at h
      linarith
    · exact hd'' h
  · rcases h2 with ⟨-, -, h⟩ | ⟨h, -, -⟩
    · rwa [← hd']
    · rw [sub_sub_cancel_left, neg_mul] at h
      linarith

omit [T2Space S] in
/-- Where the graph crosses a line it has a colour, seen from the polygon on the left, and the
opposite colour seen from the bands. -/
theorem IsFaceClearAt.exists_colour (H : IsFaceClearAt Δ G.toGraphData η) (d : D) {u : ℝ}
    (hu : u ∈ Ioo (2 * η) (1 - 2 * η)) (hs : edgeKite Δ d ⟨u, η⟩ ∈ G.support) :
    ∃ a : C × Bool,
      IsLegAt G.toGraphData (faceDisc Δ η (M.face d)) unitSquare ⟨sideLinePoint base η d u, a⟩ ∧
      IsLegAt G.toGraphData (bandDisc Δ η d) unitSquare ⟨topPoint η u, opposite a⟩ ∧
      IsLegAt G.toGraphData (bandDisc Δ η (M.flip d)) unitSquare ⟨lowPoint η u, opposite a⟩ := by
  have hu' : u ∈ Icc η (1 - η) := ⟨by linarith [hu.1, H.mem.1], by linarith [hu.2, H.mem.1]⟩
  rcases hs with ⟨v, hv⟩ | hs
  · exact absurd hv (H.vertex_ne d u hu' v)
  obtain ⟨e, τ, hτ, he⟩ := mem_iUnion.1 hs
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hτ.1.lt_of_ne' fun e0 => H.vertex_ne d u hu' (G.source e) ?_,
      hτ.2.lt_of_ne fun e1 => H.vertex_ne d u hu' (G.target e) ?_⟩
    · rw [← G.edge_zero, ← e0]
      exact he
    · rw [← G.edge_one, ← e1]
      exact he
  obtain ⟨m, hm, hev⟩ := H.sides d hu hτ' he
  refine ⟨(G.colour e, decide (m < 0)), ⟨e, τ, hτ', ?_, rfl, ?_⟩, ⟨e, τ, hτ', ?_, rfl, ?_⟩,
    ⟨e, τ, hτ', ?_, rfl, ?_⟩⟩
  · rw [he, faceDisc_sidePoint Δ H.mem]
  rotate_left
  · rw [he, bandDisc_topPoint Δ H.mem]
  rotate_left
  · rw [he, bandDisc_lowPoint Δ H.mem _ ⟨by linarith [hu'.1, H.mem.1],
      by linarith [hu'.2, H.mem.1]⟩, M.flip_flip]
  all_goals
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htτ
    try rw [image_bandDisc_flip Δ H.mem d]
    rcases lt_or_gt_of_ne (show t ≠ τ from htτ) with hlt | hlt <;>
      rcases lt_or_gt_of_ne hm with hm' | hm' <;>
      rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      first
      | nlinarith
      | simp [hlt, hlt.not_gt, hm', hm'.not_gt, h3, image_mono openUnitSquare_subset h2]

omit [T2Space S] in
/-- The times of the points of a line on the rim of the polygon. -/
theorem atTime_sidePoint (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {f : F}
    (j : Fin (_root_.StringNet.walk M (base.1 f)).length) {u : ℝ}
    (hu : u ∈ Ioo (2 * η) (1 - 2 * η)) :
    ∃ s ∈ Ioo (0 : ℝ) 1, s = (u - η) / (1 - 2 * η) ∧
      AtTime (sideLinePoint base η ((_root_.StringNet.walk M (base.1 f)).get j) u)
        ((j + s) / (_root_.StringNet.walk M (base.1 f)).length) := by
  obtain ⟨e₁, e₂⟩ := sideStart_get (base := base) j rfl
  have hden : 0 < 1 - 2 * η := by linarith [hη.2]
  have hs : (u - η) / (1 - 2 * η) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hu.1, hη.1]) hden, (div_lt_one hden).2 (by linarith [hu.2, hη.1])⟩
  have hj : (j : ℝ) + 1 ≤ (_root_.StringNet.walk M (base.1 f)).length := by exact_mod_cast j.2
  refine ⟨_, hs, rfl, ⟨div_nonneg (by have := hs.1; positivity) (by positivity), ?_⟩, ?_⟩
  · exact (div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)])).2 (by linarith [hs.2])
  · rw [sideLinePoint, e₁, e₂]
    congr 1
    ring

omit [T2Space S] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- The legs along the sides of a polygon, side after side, are listed along the rim. -/
theorem isRimList_sides (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (f : F) (W : D → List (ℝ × (C × Bool)))
    (hsort : ∀ d, (W d).Pairwise fun x y => x.1 < y.1)
    (hW : ∀ d, ∀ x ∈ W d, x.1 ∈ Ioo (2 * η) (1 - 2 * η)) :
    IsRimList ((_root_.StringNet.walk M (base.1 f)).flatMap fun d =>
      (W d).map fun x => (⟨sideLinePoint base η d x.1, x.2⟩ : Leg C)) := by
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 f)).length := by
    exact_mod_cast length_walk_pos (base := base) f
  rw [IsRimList, List.pairwise_flatMap]
  refine ⟨fun d hd => ?_, List.pairwise_iff_get.2 fun i j hij => ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hd
    refine List.pairwise_map.2 ((hsort _).imp_of_mem fun {x y} hx hy hxy => ?_)
    obtain ⟨s, -, rfl, hs⟩ := atTime_sidePoint hη j (hW _ x hx)
    obtain ⟨t, -, rfl, ht⟩ := atTime_sidePoint hη j (hW _ y hy)
    refine hs.rimBefore ht (div_lt_div_of_pos_right ?_ hn)
    have := div_lt_div_of_pos_right (sub_lt_sub_right hxy η)
      (show 0 < 1 - 2 * η by linarith [hη.2])
    linarith
  · intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    obtain ⟨s, hs, -, ha⟩ := atTime_sidePoint hη i (hW _ x hx')
    obtain ⟨t, ht, -, hb⟩ := atTime_sidePoint hη j (hW _ y hy')
    refine ha.rimBefore hb (div_lt_div_of_pos_right ?_ hn)
    have : (i : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast (Fin.lt_def.1 hij)
    linarith [hs.2, ht.1]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs on the two lines of a band are legs on the bottom and the top of its square. -/
theorem isSideLegs_lines (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {B T : List (ℝ × (C × Bool))}
    (hB : B.Pairwise fun x y => x.1 < y.1) (hT : T.Pairwise fun x y => x.1 < y.1)
    (hBm : ∀ x ∈ B, x.1 ∈ Ioo (2 * η) (1 - 2 * η))
    (hTm : ∀ x ∈ T, x.1 ∈ Ioo (2 * η) (1 - 2 * η)) :
    IsSideLegs (B.reverse.map fun x => (⟨lowPoint η x.1, opposite x.2⟩ : Leg C)) []
      (T.reverse.map fun x => ⟨topPoint η x.1, opposite x.2⟩) [] := by
  have hd : 0 < 1 - 4 * η := by linarith [hη.2]
  have hlt : ∀ {a b : ℝ}, a < b → (a - 2 * η) / (1 - 4 * η) < (b - 2 * η) / (1 - 4 * η) :=
    fun h => div_lt_div_of_pos_right (by linarith) hd
  have hmem : ∀ {a : ℝ}, a ∈ Ioo (2 * η) (1 - 2 * η) →
      (a - 2 * η) / (1 - 4 * η) ∈ Ioo (0 : ℝ) 1 := fun h =>
    ⟨div_pos (by linarith [h.1]) hd, (div_lt_one hd).2 (by linarith [h.2])⟩
  refine ⟨List.pairwise_map.2 (List.pairwise_reverse.2 (hB.imp fun {x y} h => ?_)), .nil,
    List.pairwise_map.2 (List.pairwise_reverse.2 (hT.imp fun {x y} h => hlt h)), .nil,
    fun x hx => ?_, by simp, fun x hx => ?_, by simp⟩
  · simp only [lowPoint, topPoint, Complex.sub_re]
    linarith [hlt h]
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := hmem (hBm y (List.mem_reverse.1 hy))
    refine ⟨by simp [lowPoint, topPoint], ?_⟩
    simp only [lowPoint, topPoint, Complex.sub_re]
    constructor <;> linarith
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨rfl, hmem (hTm y (List.mem_reverse.1 hy))⟩

variable [PivotalCategoryB C]

variable (Δ) in
/-- The crossings of a graph with the line of a dart: their abscissae in increasing order, with the
colours seen from the polygon on the left and the opposite ones seen from the bands. -/
structure IsSideList (G : ColouredGraph C σ U) (η : ℝ) (d : D)
    (W : List (ℝ × (C × Bool))) : Prop where
  sorted : W.Pairwise fun x y => x.1 < y.1
  mem : ∀ x ∈ W, x.1 ∈ Ioo (2 * η) (1 - 2 * η)
  face : ∀ x ∈ W, IsLegAt G.toGraphData (faceDisc Δ η (M.face d)) unitSquare
    ⟨sideLinePoint base η d x.1, x.2⟩
  band : ∀ x ∈ W, IsLegAt G.toGraphData (bandDisc Δ η d) unitSquare
    ⟨topPoint η x.1, opposite x.2⟩
  band_flip : ∀ x ∈ W, IsLegAt G.toGraphData (bandDisc Δ η (M.flip d)) unitSquare
    ⟨lowPoint η x.1, opposite x.2⟩
  cover : ∀ u ∈ Icc η (1 - η), edgeKite Δ d ⟨u, η⟩ ∈ G.support → ∃ x ∈ W, x.1 = u

/-- At a good height the crossings with a line, in their order, with their colours. -/
theorem IsFaceClearAt.exists_sideList (H : IsFaceClearAt Δ G.toGraphData η) (d : D) :
    ∃ W, IsSideList Δ G η d W := by
  classical
  obtain ⟨L, c, -, hv⟩ := exists_rimValue G (isEmbeddedDisc_faceDisc Δ H.mem (M.face d))
    (H.isTransverse_faceDisc _)
  have HL := hasLegs_of_hasValue G (isEmbeddedDisc_faceDisc Δ H.mem _) hv isPiece_unitSquare
  set Z : Set ℝ := {u ∈ Ioo (2 * η) (1 - 2 * η) | edgeKite Δ d ⟨u, η⟩ ∈ G.support}
  have hZ : Z.Finite := by
    refine Finite.of_injOn (f := fun u => edgeKite Δ d ⟨u, η⟩)
      (t := (fun x => faceDisc Δ η (M.face d) x.point) '' {x | x ∈ L}) (fun u hu => ?_)
      (fun u hu u' hu' e => ?_) (L.finite_toSet.image _)
    · obtain ⟨x, hx, hxp⟩ := HL.exists_leg (sideLinePoint base η d u)
        (rim_mem_frontier (side_range d ⟨div_nonneg (by linarith [hu.1.1, H.mem.1])
          (by linarith [H.mem.2]), (div_le_one (by linarith [H.mem.2])).2
            (by linarith [hu.1.2, H.mem.1])⟩)) (by rw [faceDisc_sidePoint Δ H.mem]; exact hu.2)
      exact ⟨x, hx, by simp only [hxp, faceDisc_sidePoint Δ H.mem]⟩
    · have hR : ∀ u ∈ Z, (⟨u, η⟩ : ℂ) ∈ edgeRhombus := fun u hu => by
        refine ⟨?_, ?_⟩ <;> simp only [abs_of_pos H.mem.1] <;> linarith [hu.1.1, hu.1.2, H.mem.1]
      exact congrArg Complex.re ((isPlaneChart_edgeKite Δ d).injOn (hR u hu) (hR u' hu') e)
  choose a ha using fun u : hZ.toFinset =>
    H.exists_colour d (hZ.mem_toFinset.1 u.2).1 (hZ.mem_toFinset.1 u.2).2
  refine ⟨(hZ.toFinset.attach.sort (· ≤ ·)).map fun u : hZ.toFinset => ((u : ℝ), a u),
    ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun u hu hs => ?_⟩
  · exact List.pairwise_map.2 ((Finset.sortedLT_sort _).pairwise.imp fun h => h)
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    exact (hZ.mem_toFinset.1 u.2).1
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    exact (ha u).1
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    exact (ha u).2.1
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    exact (ha u).2.2
  · exact ⟨_, List.mem_map.2 ⟨⟨u, hZ.mem_toFinset.2 ⟨H.mem_Ioo hu hs, hs⟩⟩, by simp, rfl⟩,
      rfl⟩

omit [PivotalCategoryB C] [T2Space S] in
/-- **The legs of a shrunk polygon along the rim are the crossings of its sides, side after
side.** -/
theorem IsSideList.eq_face (H : IsFaceClearAt Δ G.toGraphData η) {W : D → List (ℝ × (C × Bool))}
    (hW : ∀ d, IsSideList Δ G η d (W d)) {f : F} {L : List (Leg C)}
    (HL : HasLegs G.toGraphData (faceDisc Δ η f) unitSquare L) (hL : IsRimList L) :
    L = (_root_.StringNet.walk M (base.1 f)).flatMap fun d =>
      (W d).map fun x => (⟨sideLinePoint base η d x.1, x.2⟩ : Leg C) := by
  refine eq_of_isRimList G HL hL (isRimList_sides (base := base) H.mem f W (fun d => (hW d).sorted)
    fun d => (hW d).mem) (fun x hx => ?_) fun z hz hs => ?_
  · obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain rfl : M.face d = f := (_root_.StringNet.mem_walk_base_iff M base.2 f d).1 hd
    have hu := (hW d).mem y hy
    exact ⟨rim_mem_frontier (side_range d ⟨div_nonneg (by linarith [hu.1, H.mem.1])
      (by linarith [H.mem.2]), (div_le_one (by linarith [H.mem.2])).2
        (by linarith [hu.2, H.mem.1])⟩), (hW d).face y hy⟩
  · obtain ⟨d, hd, -, u, hu, rfl, hk⟩ := exists_sidePoint (Δ := Δ) H.mem (f := f) hz
    obtain ⟨x, hx, rfl⟩ := (hW d).cover u hu (hk ▸ hs)
    exact ⟨_, List.mem_flatMap.2 ⟨d, hd, List.mem_map.2 ⟨x, hx, rfl⟩⟩, rfl⟩

omit [PivotalCategoryB C] [T2Space S] in
/-- **The legs of a band along the rim are the crossings of the reversed dart on the bottom and
those of the dart on the top, seen from the other side.** -/
theorem IsSideList.eq_band (H : IsClearAt Δ G.toGraphData η) {W : D → List (ℝ × (C × Bool))}
    (hW : ∀ d, IsSideList Δ G η d (W d)) {d : D} {L : List (Leg C)}
    (HL : HasLegs G.toGraphData (bandDisc Δ η d) unitSquare L) (hL : IsRimList L) :
    L = ((W (M.flip d)).reverse.map fun x => (⟨lowPoint η x.1, opposite x.2⟩ : Leg C)) ++
      (W d).reverse.map fun x => ⟨topPoint η x.1, opposite x.2⟩ := by
  have hS := isSideLegs_lines H.mem (hW (M.flip d)).sorted (hW d).sorted
    (hW (M.flip d)).mem (hW d).mem
  have hR := hS.isRimList
  simp only [List.append_nil, List.nil_append] at hR
  have hfr : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → (z.im = 0 ∨ z.im = 1) →
      z ∈ frontier unitSquare := fun z hr hi => by
    refine ⟨subset_closure ⟨Ioo_subset_Icc_self hr, ?_⟩, fun hin => ?_⟩
    · rcases hi with hi | hi <;> simp [hi]
    · rw [interior_unitSquare] at hin
      have hin' : z.im ∈ Ioo (0 : ℝ) 1 := hin.2
      rcases hi with hi | hi <;> simp [hi] at hin'
  refine eq_of_isRimList G HL hL hR (fun x hx => ?_) fun z hz hs => ?_
  · rcases List.mem_append.1 hx with hx | hx
    · refine ⟨hfr _ (hS.bottom x hx).2 (.inl (hS.bottom x hx).1), ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := (hW _).band_flip y (List.mem_reverse.1 hy)
      rwa [M.flip_flip] at this
    · refine ⟨hfr _ (hS.top x hx).2 (.inr (hS.top x hx).1), ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (hW _).band y (List.mem_reverse.1 hy)
  · rcases exists_bandPoint (Δ := Δ) H.mem hz with
      ⟨y, hy, hk⟩ | ⟨y, hy, hk⟩ | ⟨u, hu, ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩
    · exact absurd (hk d ▸ hs) (H.side _ y hy).1
    · exact absurd (hk d ▸ hs) (H.side _ y hy).2
    all_goals
      obtain ⟨x, hx, rfl⟩ := (hW _).cover u
        ⟨by linarith [hu.1, H.mem.1], by linarith [hu.2, H.mem.1]⟩ (hk d ▸ hs)
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨x, List.mem_reverse.2 hx, rfl⟩), rfl⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨x, List.mem_reverse.2 hx, rfl⟩), rfl⟩

/-- **The reading of a shrunk polygon** on the colours of the crossings with its sides. -/
theorem IsSideList.exists_faceValue (H : IsFaceClearAt Δ G.toGraphData η)
    {W : D → List (ℝ × (C × Bool))} (hW : ∀ d, IsSideList Δ G η d (W d)) (f : F) :
    ∃ φ, IsFaceValue G.toGraphData (faceDisc Δ η f)
      ((_root_.StringNet.walk M (base.1 f)).flatMap fun d => (W d).map Prod.snd) φ := by
  obtain ⟨L, c, hL, hv⟩ :=
    exists_rimValue G (isEmbeddedDisc_faceDisc Δ H.mem f) (H.isTransverse_faceDisc f)
  have e' : L.map Leg.colour =
      (_root_.StringNet.walk M (base.1 f)).flatMap fun d => (W d).map Prod.snd := by
    rw [IsSideList.eq_face H hW
      (hasLegs_of_hasValue G (isEmbeddedDisc_faceDisc Δ H.mem f) hv isPiece_unitSquare) hL,
      List.map_flatMap]
    exact List.flatMap_congr fun d _ => by simp [Function.comp_def]
  exact ⟨c ≫ castLine e', _, hL, e', by simpa [castLine] using hv⟩

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (o : _root_.StringNet.Orientation M)

variable (Δ) in
/-- **At all small heights the normal form exists.** -/
theorem eventually_exists_isNormalAt (G : ColouredGraph C σ (range Δ.point)ᶜ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ z, IsNormalAt k Δ o G.toGraphData η z := by
  filter_upwards [eventually_isClearAt Δ G] with η H
  choose W hW using H.exists_sideList
  choose pos hpos using exists_positive_dart o
  let T : E → List (C × Bool) := fun e => (W (pos e)).map Prod.snd
  let B : E → List (C × Bool) := fun e => (W (M.flip (pos e))).map Prod.snd
  have hword : ∀ d, sideWord o T B d = (W d).map Prod.snd :=
    congrFun (sideWord_positive hpos fun d => (W d).map Prod.snd)
  have hface : ∀ f, ∃ φ, IsFaceValue G.toGraphData (faceDisc Δ η f)
      ((_root_.StringNet.walk M (base.1 f)).flatMap (sideWord o T B)) φ := fun f => by
    rw [List.flatMap_congr fun d _ => hword d]
    exact IsSideList.exists_faceValue H.toIsFaceClearAt hW f
  have hband : ∀ e, ∃ c, IsBandValue G.toGraphData (bandDisc Δ η (pos e)) (B e) (T e) c := by
    intro e
    obtain ⟨L, c, hL, hv⟩ := exists_rimValue G (isEmbeddedDisc_bandDisc Δ H.mem (pos e))
      (H.isTransverse_bandDisc (pos e))
    obtain rfl := IsSideList.eq_band H hW
      (hasLegs_of_hasValue G (isEmbeddedDisc_bandDisc Δ H.mem (pos e)) hv isPiece_unitSquare) hL
    have hS := isSideLegs_lines H.mem (hW (M.flip (pos e))).sorted (hW (pos e)).sorted
      (hW _).mem (hW _).mem
    have hb : ((W (M.flip (pos e))).reverse.map
        fun x => (⟨lowPoint η x.1, opposite x.2⟩ : Leg C)).map Leg.colour =
          oppositeLine (B e) := by
      simp [B, oppositeLine, Function.comp_def, List.map_reverse]
    have ht : ((W (pos e)).reverse.map
        fun x => (⟨topPoint η x.1, opposite x.2⟩ : Leg C)).map Leg.colour =
          oppositeLine (T e) := by
      simp [T, oppositeLine, Function.comp_def, List.map_reverse]
    exact ⟨c ≫ castLine (by rw [List.map_append, hb, ht]), _, _, hL,
      fun x hx => (hS.bottom x hx).1, fun x hx => (hS.top x hx).1, hb, ht,
      by simpa [castLine] using hv⟩
  choose φ hφ using hface
  choose c hc using hband
  refine ⟨_, T, B, c, φ, fun d hd => ?_, hφ, rfl⟩
  have := hc (M.edge d)
  rwa [positive_edge hpos hd] at this

end BordismPresentation.StringNets
