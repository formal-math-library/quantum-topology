import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerFaces
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LegsCongr
import Canon.Lemmas.BordismPresentation.StringNet.Marked.StraightBands

/-!
# The legs of marked polygons

The edge from a marked point enters a slightly shrunk polygon through its first side, before all
other edges.  So if a graph with marked points is, away from these edges, a graph with straight
exits, its legs in a shrunk polygon are the edge from the marked point and these exits.

## Main definitions and results

* `BordismPresentation.StringNets.legTime`: where the edge from the marked point enters.
* `BordismPresentation.StringNets.IsMarkedGraph.eventually_hasLegs`: the legs of marked polygons.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

/-- The time on the rim at which the edge from the marked point enters the polygon shrunk by the
height `η`. -/
noncomputable def legTime (η : ℝ) : ℝ :=
  3 * η / (2 * (1 - 2 * η))

theorem legTime_mem {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 8)) : legTime η ∈ Ioo (0 : ℝ) (1 / 4) := by
  have h : 0 < 2 * (1 - 2 * η) := by linarith [hη.2]
  refine ⟨div_pos (by linarith [hη.1]) h, (div_lt_iff₀ h).2 ?_⟩
  linarith [hη.2]

theorem shrink_rim_legTime {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 8)) :
    shrink η (rim (legTime η)) = (8 * η) • cornerPoint := by
  have h : 1 - 2 * η ≠ 0 := by linarith [hη.2]
  rw [rim, if_pos (legTime_mem hη).2.le, legTime, AffineMap.homothety_apply]
  apply Complex.ext
  · simp [squareCentre, cornerPoint]
    field_simp
    ring
  · simp [squareCentre, cornerPoint]
    ring

/-- The part of the path to the moved centre in a shrunk polygon. -/
theorem smul_cornerPoint_mem_iff {η t : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 8)) (ht : t ≤ 1) :
    t • cornerPoint ∈ shrink η '' unitSquare ↔ 8 * η ≤ t := by
  have h : 0 < 1 - 2 * η := by linarith [hη.2]
  constructor
  · rintro ⟨w, ⟨-, h1, -⟩, e⟩
    have := congrArg Complex.im e
    simp [AffineMap.homothety_apply, squareCentre, cornerPoint] at this
    nlinarith
  · intro h8
    refine ⟨⟨(t * (7 / 8) - η) / (1 - 2 * η), (t * (1 / 8) - η) / (1 - 2 * η)⟩,
      ⟨⟨div_nonneg (by linarith [hη.1]) h.le, (div_le_one h).2 (by linarith [hη.2])⟩,
        div_nonneg (by linarith [hη.1]) h.le, (div_le_one h).2 (by linarith [hη.2])⟩, ?_⟩
    rw [AffineMap.homothety_apply]
    apply Complex.ext <;> simp [squareCentre, cornerPoint] <;> field_simp <;> ring

/-- On the rim of the shrunk polygon this path has one point. -/
theorem eq_of_shrink_eq {η t : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 8)) (ht : t ≤ 1) {z : ℂ}
    (hz : z ∈ frontier unitSquare) (h : shrink η z = t • cornerPoint) : t = 8 * η := by
  obtain ⟨⟨⟨a, b⟩, c, d⟩, ho⟩ := frontier_unitSquare_subset hz
  have h0 : 0 < 1 - 2 * η := by linarith [hη.2]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [AffineMap.homothety_apply, squareCentre, cornerPoint] at hre him
  by_contra hne
  refine ho ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra hn <;> rw [not_lt] at hn
  · nlinarith [hη.1]
  · nlinarith [hη.2]
  · exact hne (by nlinarith [le_antisymm hn c])
  · nlinarith [hη.2]

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S}
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}} {Φ : Set F}
  {Δ : CellDecomposition σ M base} {Y : Φ → C}

omit [T2Space S] in
/-- On the rim of a shrunk polygon the edges from the marked points have one point. -/
theorem eq_of_mem_markedRays {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 8)) {f : F} {z : ℂ}
    (hz : z ∈ frontier unitSquare) (h : faceDisc Δ η f z ∈ markedRays Δ Φ) :
    z = rim (legTime η) := by
  have hη2 : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη.1, by linarith [hη.2]⟩
  have hzo : shrink η z ∈ openUnitSquare := homothety_mem_openUnitSquare
    ⟨by linarith [hη.2], by linarith [hη.1]⟩ (isPiece_unitSquare.frontier_subset hz)
  obtain ⟨f', t, ht, e⟩ := mem_iUnion.1 h
  have ht0 : 0 < t := ht.1.lt_of_ne' fun h0 => by
    rw [h0, slantArc_zero] at e
    exact Δ.cell_notMem f _ hzo (.inl ⟨_, e⟩)
  have hto := smul_mem_openUnitSquare cornerPoint_mem ⟨ht0, ht.2⟩
  obtain rfl : f'.1 = f := by
    by_contra hne
    exact Δ.cell_disjoint _ _ hne _ hto _ hzo e
  have e' := Δ.cell_injOn _ hto hzo e
  have hinj : Function.Injective (shrink η) := (AffineMap.linear_injective_iff _).1
    (LinearMap.equivOfDetNeZero _ (det_homothety_pos (by linarith [hη2.2])).ne').injective
  refine hinj ?_
  rw [shrink_rim_legTime hη, ← eq_of_shrink_eq hη ht.2 hz e'.symm, e']

/-- **The legs of marked polygons**: the edge from the marked point and the straight exits. -/
theorem IsMarkedGraph.eventually_hasLegs {G' : ColouredGraph C σ univ}
    (hG' : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G'.toGraphData)
    {G : ColouredGraph C σ (range Δ.point)ᶜ} {K : D → List (RimExit G.numEdges)} {η₀ : ℝ}
    (hK : IsRimFamily Δ G.toGraphData K η₀)
    (ha : G'.AgreeOutside G.toGraphData (markedRays Δ Φ)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ f : Φ,
      IsRimList (⟨rim (legTime η), (Y f, false)⟩ :: exitLegs base G.colour K η f) ∧
      HasLegs G'.toGraphData (faceDisc Δ η f) unitSquare
        (⟨rim (legTime η), (Y f, false)⟩ :: exitLegs base G.colour K η f) := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hR := isClosed_markedRays Δ Φ
  -- the first exits stay away from the first corner
  have hfirst : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, ∀ c ∈ (K d).toFinset,
      legTime η < coneRimTime base d ((c.place : ℂ) + (η / c.dir.im) • c.dir) ∧
        coneRimTime base d ((c.place : ℂ) + (η / c.dir.im) • c.dir) < 1 :=
    eventually_all.2 fun d => (Finset.eventually_all _).2 fun c hc => by
      obtain ⟨hp0, hp1⟩ := (hK.exit d c (List.mem_toFinset.1 hc)).place_mem
      obtain ⟨hs0, hs1, hs2⟩ := sideStart_mem (base := base) d
      have hcont : ContinuousAt
          (fun η : ℝ => coneRimTime base d ((c.place : ℂ) + (η / c.dir.im) • c.dir)) 0 := by
        unfold coneRimTime coneTime
        exact continuousAt_const.add (continuousAt_const.mul
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)))
      have hleg : ContinuousAt legTime 0 := by
        unfold legTime
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      refine nhdsWithin_le_nhds ((hleg.eventually_lt hcont ?_).and
        (hcont.eventually_lt continuousAt_const ?_)) <;>
        simp only [coneRimTime, coneTime, legTime, zero_div, zero_smul, add_zero,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, mul_zero, div_one] <;> nlinarith
  -- near a marked point the other graph has no points
  have hmiss : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ f : Φ, slantArc Δ f (8 * η) ∉ G.support :=
    eventually_all.2 fun f => by
      have h0 : slantArc Δ f 0 ∉ G.support := fun h =>
        support_subset_part G h (slantArc_zero Δ f ▸ mem_range_self _)
      have ht : Tendsto (fun η : ℝ => 8 * η) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
          ((by fun_prop : Continuous fun η : ℝ => 8 * η).tendsto' _ _ (by simp)), ?_⟩
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
        exact ⟨by linarith [hη.1], by linarith [hη.2]⟩
      exact ht.eventually ((continuousOn_iff_continuous_domRestrict.2 (isPLPath_slantArc Δ f).1
        0 ⟨le_rfl, zero_le_one⟩).eventually ((isClosed_support G).isOpen_compl.mem_nhds h0))
  choose p e hp hpe hc c hc0 ε hε hcε hlin using hG'.exists_linear
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ f : Φ, 8 * η < ε f := eventually_all.2 fun f => by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε f / 8 by linarith [(hε f).1])] with η hη
    linarith [hη.2]
  filter_upwards [hfirst, hmiss, hsmall, hK.eventually_hasLegs,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η h1 h2 h3 h4 hη f
  obtain ⟨hrim, hL, -⟩ := h4 f
  have hleg : faceDisc Δ η f (rim (legTime η)) = slantArc Δ f (8 * η) :=
    congrArg (Δ.cell f) (shrink_rim_legTime hη)
  have hleg' : slantArc Δ f (8 * η) = G'.edge (e f) (c f * (8 * η)) :=
    (hlin f _ ⟨by linarith [hη.1], (h3 f).le⟩).symm
  have hτ : c f * (8 * η) ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos (hc0 f) (by linarith [hη.1]),
    (mul_lt_mul_of_pos_left (h3 f) (hc0 f)).trans_le (hcε f)⟩
  have hmem : rim (legTime η) ∈ frontier unitSquare := rim_mem_frontier
    ⟨(legTime_mem hη).1.le, by linarith [(legTime_mem hη).2]⟩
  have hlist : IsRimList (⟨rim (legTime η), (Y f, false)⟩ :: exitLegs base G.colour K η f) := by
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, hrim⟩
    obtain ⟨d, hd, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h5, h6⟩ := h1 d a (List.mem_toFinset.2 ha)
    exact ⟨_, _, (legTime_mem hη).1.le, h5, h6, rfl, rfl⟩
  refine ⟨hlist, hlist.hasLegs (fun y hy => ?_) (fun y hy => ?_) (fun z hz hzs => ?_)
    fun z hz v hv => ?_⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    exacts [hmem, hL.mem_frontier y hy]
  · rcases List.mem_cons.1 hy with rfl | hy
    · refine ⟨e f, c f * (8 * η), hτ, hleg'.symm.trans hleg.symm, hc f, ?_⟩
      have hev : ∀ᶠ t in 𝓝 (c f * (8 * η)), t / c f ∈ Ioo 0 (ε f) :=
        (continuous_id.div_const (c f)).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
          (by rw [id, mul_div_cancel_left₀ _ (hc0 f).ne']; exact ⟨by linarith [hη.1], h3 f⟩))
      filter_upwards [nhdsWithin_le_nhds hev] with t ht
      have ht1 : t / c f ≤ 1 := ht.2.le.trans (hε f).2
      have hto := smul_mem_openUnitSquare cornerPoint_mem ⟨ht.1, ht1⟩
      have hiff : G'.edge (e f) t ∈ faceDisc Δ η f '' unitSquare ↔
          (t / c f) • cornerPoint ∈ shrink η '' unitSquare := by
        have he := hlin f _ ⟨ht.1.le, ht.2.le⟩
        rw [mul_div_cancel₀ _ (hc0 f).ne'] at he
        rw [he]
        refine ⟨fun ⟨w, hw, hwe⟩ => ⟨w, hw, ?_⟩, fun ⟨w, hw, hwe⟩ => ⟨w, hw, ?_⟩⟩
        · exact Δ.cell_injOn _ (homothety_mem_openUnitSquare
            ⟨by linarith [hη.2], by linarith [hη.1]⟩ hw) hto hwe
        · exact congrArg (Δ.cell f) hwe
      rw [hiff, smul_cornerPoint_mem_iff hη ht1, le_div_iff₀' (hc0 f)]
      simp
    · refine (hL.isLegAt y hy).of_occursOutside hR ha.2 fun hy' => h2 f ?_
      rw [← hleg, ← eq_of_mem_markedRays hη (hL.mem_frontier y hy) hy']
      exact mem_support_of_isLegAt (hL.isLegAt y hy)
  · by_cases hzR : faceDisc Δ η f z ∈ markedRays Δ Φ
    · exact ⟨_, List.mem_cons_self, (eq_of_mem_markedRays hη hz hzR).symm⟩
    · obtain ⟨y, hy, h⟩ := hL.exists_leg z hz (support_sdiff_subset hR ha.1 ⟨hzs, hzR⟩)
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
  · by_cases hzR : faceDisc Δ η f z ∈ markedRays Δ Φ
    · rw [eq_of_mem_markedRays hη hz hzR, hleg, hleg'] at hv
      exact (G'.edge_mem _ _ hτ).2 ⟨v, hv⟩
    · obtain ⟨w, hw, -⟩ := ha.1.2 v (hv ▸ hzR)
      exact hL.vertex_ne z hz w (hw.trans hv)

end BordismPresentation.StringNets
