import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualData
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Bundle
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace

/-!
# Every string net has one vertex at every centre

In the polygons shrunk a little a bundled graph is replaced by one vertex at the centre with
straight legs: every class is that of a graph with one vertex at every centre, straight legs to
the middles of the sides and straight strands across the edges.

## Main definitions and results

* `BordismPresentation.StringNets.IsCentred`: such a graph.
* `BordismPresentation.StringNets.exists_isCentred`: every class has one.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
  (o : _root_.StringNet.Orientation M)

/-- All vertices at the centres, in each shrunk polygon a star at the centre to the middles of its
sides with the colours `A` and `ψ`, and straight strands across the edges at their middles. -/
structure IsCentred (G : GraphData C S) (η : ℝ) (A : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 A f) : Prop where
  vertex : ∀ w, ∃ f, G.vertex w = Δ.cell f squareCentre
  star : ∀ f, ∃ v, G.IsStar (faceDisc Δ η f) unitSquare v squareCentre
      ((_root_.StringNet.walk M (base.1 f)).map fun d => sideLinePoint base η d (1 / 2)) ∧
    G.ends v = (_root_.StringNet.walk M (base.1 f)).map (fun d => (A (M.edge d), o.1 d)) ∧
    ∃ he : lineObj (G.ends v) = _root_.StringNet.boundaryWord M o base.1 A f,
      G.vertexColour v ≫ eqToHom he = ψ f
  strand : ∀ d, ∀ v ∈ Icc (0 : ℝ) η, edgeKite Δ d ⟨1 / 2, v⟩ ∈ G.support

/-- The shrunk polygons of different faces are disjoint. -/
theorem disjoint_faceDisc {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {f g : F} (h : f ≠ g) :
    Disjoint (faceDisc Δ η f '' unitSquare) (faceDisc Δ η g '' unitSquare) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  have hr : (1 : ℝ) - 2 * η ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
  exact Δ.cell_disjoint _ _ h _ (homothety_mem_openUnitSquare hr hz) _
    (homothety_mem_openUnitSquare hr hw) e.symm

variable {η : ℝ} {A : E → C} {G : ColouredGraph C σ (range Δ.point)ᶜ}

variable {Δ o}

/-- Near the skeleton a bundled graph has the middles of the edges alone. -/
theorem IsBundled.mem_cases (H : IsBundled Δ o G.toGraphData η A)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {y : S} (hy : y ∈ G.support) :
    (∃ f, y ∈ faceDisc Δ (η / 4) f '' openUnitSquare) ∨
      ∃ d, ∃ v ∈ Icc (0 : ℝ) (η / 4), y = edgeKite Δ d ⟨1 / 2, v⟩ ∧ y ∉ range G.vertex := by
  rcases exists_faceDisc_or_edgeKite Δ
    (show η / 4 ∈ Ioo (0 : ℝ) (1 / 4) from ⟨by linarith [hη.1], by linarith [hη.2, hη.1]⟩)
    (fun hp => (disjoint_support_of_compl G).le_bot ⟨hy, hp⟩) with hf | ⟨d, v, hv, u, hu, rfl⟩
  · exact .inl hf
  · obtain ⟨rfl, hn⟩ := H.middle d v hv u hu hy
    exact .inr ⟨d, v, hv, rfl, hn⟩

/-- The strand is the graph above the edge. -/
theorem IsBundled.mem_support (H : IsBundled Δ o G.toGraphData η A)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (η / 4)) :
    edgeKite Δ d ⟨1 / 2, v⟩ ∈ G.support := by
  obtain ⟨e, ψ, -, -, -, pI, pg⟩ := H.strand d
  have ht : 1 - 2 * v / η ∈ Icc (0 : ℝ) 1 :=
    ⟨by rw [sub_nonneg, div_le_one hη.1]; linarith [hv.2, hη.1],
      by linarith [div_nonneg (mul_nonneg zero_le_two hv.1) hη.1.le]⟩
  have hg := pg _ ht
  rw [show η * (1 - (1 - 2 * v / η)) / 2 = v by field_simp [hη.1.ne']; ring] at hg
  rw [← hg]
  refine .inr (mem_iUnion.2 ⟨e, _, ?_, rfl⟩)
  cases o.1 d
  · show 1 - ψ (1 - 2 * v / η) ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith [(pI ht).2], by linarith [(pI ht).1]⟩
  · exact pI ht

/-- **A bundled graph crosses the rim of a shrunk polygon at the middle of each side, once, out
into the strip.** -/
theorem IsBundled.crossing (H : IsBundled Δ o G.toGraphData η A) (hη : η ∈ Ioo (0 : ℝ) (1 / 4))
    (d : D) : ∃ e, ∃ τ ∈ Ioo (0 : ℝ) 1, G.colour e = A (M.edge d) ∧
      G.edge e τ = edgeKite Δ d ⟨1 / 2, η / 4⟩ ∧
      ∀ᶠ s in 𝓝[≠] τ,
        (s < τ ↔ o.1 d = true) ∧
            G.edge e s ∈ faceDisc Δ (η / 4) (M.face d) '' openUnitSquare ∨
          ¬ (s < τ ↔ o.1 d = true) ∧
            ∀ f, G.edge e s ∉ faceDisc Δ (η / 4) f '' unitSquare := by
  obtain ⟨e, ψ, hA, pm, pc, pI, pg⟩ := H.strand d
  have q : ∀ {x : ℝ}, x ∈ Icc (1 / 4 : ℝ) (3 / 4) → x ∈ Icc (0 : ℝ) 1 := fun hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h12 : (1 / 2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by constructor <;> norm_num
  set lo := ψ (1 / 4)
  set hi := ψ (3 / 4)
  have hlo : lo < ψ (1 / 2) := pm (q ⟨le_rfl, by norm_num⟩) (q h12) (by norm_num)
  have hhi : ψ (1 / 2) < hi := pm (q h12) (q ⟨by norm_num, le_rfl⟩) (by norm_num)
  have hI : ψ (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(pI (q ⟨le_rfl, by norm_num⟩)).1.trans_lt hlo,
      hhi.trans_le (pI (q ⟨by norm_num, le_rfl⟩)).2⟩
  set τ := cond (o.1 d) (ψ (1 / 2)) (1 - ψ (1 / 2)) with hτ
  refine ⟨e, τ, by rw [hτ]; cases o.1 d <;> simp <;> constructor <;> linarith [hI.1, hI.2], hA,
    ?_, ?_⟩
  · refine (pg _ (q h12)).trans ?_
    congr 2
    ring
  have hev : ∀ᶠ s in 𝓝[≠] τ, cond (o.1 d) s (1 - s) ∈ Ioo lo hi := by
    refine nhdsWithin_le_nhds ((show Continuous fun s : ℝ => cond (o.1 d) s (1 - s) by
      cases o.1 d <;> simp <;> fun_prop).continuousAt.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_)) <;>
      rw [hτ] <;> cases o.1 d <;> simp only [cond_true, cond_false, sub_sub_cancel] <;>
        first | exact hlo | exact hhi
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hne
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    (pc.mono fun x hx => q hx) (Ioo_subset_Icc_self hs)
  have hedge : G.edge e s = edgeKite Δ d ⟨1 / 2, η * (1 - t) / 2⟩ := by
    rw [← pg t (q ht), hts]
    cases o.1 d <;> simp [GraphData.germ]
  have hiff : (s < τ ↔ o.1 d = true) ↔ t < 1 / 2 := by
    have h1 : t < 1 / 2 ↔ ψ t < ψ (1 / 2) := (pm.lt_iff_lt (q ht) (q h12)).symm
    have hne' : s ≠ τ := hne
    rw [h1, hts]
    revert hne'
    simp only [hτ]
    cases o.1 d <;>
      simp only [cond_true, cond_false, Bool.false_eq_true, iff_true, iff_false, not_lt] <;>
      intro hne'
    · constructor
      · intro h; linarith [lt_of_le_of_ne h hne'.symm]
      · intro h; linarith
    · trivial
  have hrh : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) (1 / 4) → (⟨1 / 2, v⟩ : ℂ) ∈ edgeRhombus := fun hv => by
    constructor <;> rw [abs_of_nonneg (show (0 : ℝ) ≤ (⟨1 / 2, _⟩ : ℂ).im from hv.1)] <;>
      simp <;> linarith [hv.2]
  have hv : η * (1 - t) / 2 ∈ Icc (0 : ℝ) (1 / 4) := by
    constructor <;> nlinarith [ht.1, ht.2, hη.1, hη.2]
  rw [hiff, hedge]
  rcases lt_or_ge t (1 / 2) with hlt | hge
  · exact .inl ⟨hlt, edgeKite_mem_faceDisc Δ (by linarith [hη.1]) d (hrh hv)
      (by show η / 4 < η * (1 - t) / 2; nlinarith [hη.1])⟩
  · have hne2 : t ≠ 1 / 2 := fun e2 => hne <| by
      rw [e2] at hts
      show s = τ
      rw [hτ, hts]
      cases o.1 d <;> simp
    exact .inr ⟨hge.not_gt, fun f => edgeKite_notMem_faceDisc Δ (by linarith [hη.2, hη.1]) d
      (hrh hv) (show 0 < η * (1 - t) / 2 by nlinarith [hη.1, ht.2])
      (show η * (1 - t) / 2 < η / 4 by nlinarith [hη.1, hge.lt_of_ne' hne2]) f⟩

variable [PivotalCategoryB C] [T2Space S]

/-- The value of a bundled graph in a shrunk polygon has one leg at the middle of each side. -/
theorem IsBundled.exists_faceValue (H : IsBundled Δ o G.toGraphData η A)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (f : F) :
    ∃ c : 𝟙_ C ⟶ legsObj ((_root_.StringNet.walk M (base.1 f)).map fun d =>
        (⟨sideLinePoint base (η / 4) d (1 / 2), (A (M.edge d), o.1 d)⟩ : Leg C)),
      HasValue G.toGraphData (faceDisc Δ (η / 4) f) unitSquare _ c := by
  have hη' : η / 4 ∈ Ioo (0 : ℝ) (1 / 4) := ⟨by linarith [hη.1], by linarith [hη.1, hη.2]⟩
  have hd := isEmbeddedDisc_faceDisc Δ hη' f
  have hu2 : (1 / 2 : ℝ) ∈ Ioo (2 * (η / 4)) (1 - 2 * (η / 4)) :=
    ⟨by linarith [hη.2], by linarith [hη.2]⟩
  -- where the graph meets the rim
  have hon : ∀ z ∈ frontier unitSquare, faceDisc Δ (η / 4) f z ∈ G.support →
      ∃ d ∈ _root_.StringNet.walk M (base.1 f), M.face d = f ∧
        z = sideLinePoint base (η / 4) d (1 / 2) ∧
        faceDisc Δ (η / 4) f z = edgeKite Δ d ⟨1 / 2, η / 4⟩ ∧
        faceDisc Δ (η / 4) f z ∉ range G.vertex := by
    intro z hz hs
    obtain ⟨d, hd', hf, u, hu, hzu, hk⟩ := exists_sidePoint (Δ := Δ) hη' (f := f) hz
    obtain ⟨rfl, hn⟩ := H.middle d (η / 4) ⟨hη'.1.le, le_rfl⟩ u hu (hk ▸ hs)
    exact ⟨d, hd', hf, hzu, hk, hk ▸ hn⟩
  have htr : IsTransverse G.toGraphData (faceDisc Δ (η / 4) f) unitSquare := by
    refine isTransverse_unitSquare G hd (fun z hz v hv => ?_) fun e τ hτ z hz he => ?_
    · obtain ⟨-, -, -, -, -, hn⟩ := hon z hz (hv ▸ .inl ⟨v, rfl⟩)
      exact hn ⟨v, hv⟩
    obtain ⟨d, -, hf, -, hk, -⟩ :=
      hon z hz (he ▸ .inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, rfl⟩))
    obtain ⟨e', τ', hτ', -, he', hev⟩ := H.crossing hη d
    obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ' (Ioo_subset_Icc_self hτ)
      ((he'.trans hk.symm).trans he.symm)
    rename' τ => τ'
    obtain ⟨ς, hς, hςo⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ (ς = -1 ↔ o.1 d = true) := by
      cases o.1 d
      · exact ⟨1, .inl rfl, iff_of_false (by norm_num) (by simp)⟩
      · exact ⟨-1, .inr rfl, iff_of_true rfl rfl⟩
    refine ⟨ς, hς, ?_⟩
    have hto : ∀ c : ℝ, c ≠ 0 → Tendsto (fun x => τ' + c * x) (𝓝[>] 0) (𝓝[≠] τ') := fun c hc =>
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)),
        eventually_nhdsWithin_of_forall fun x hx e =>
          mul_ne_zero hc (mem_Ioi.1 hx).ne' (by simpa using e)⟩
    have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
    filter_upwards [(hto ς hς0).eventually hev, (hto (-ς) (neg_ne_zero.2 hς0)).eventually hev,
      self_mem_nhdsWithin] with x h1 h2 hx
    rw [neg_mul, ← sub_eq_add_neg] at h2
    have hx0 : (0 : ℝ) < x := hx
    have hp : (τ' + ς * x < τ' ↔ o.1 d = true) := by
      rw [← hςo]
      rcases hς with rfl | rfl <;> norm_num <;> linarith
    have hm : ¬ (τ' - ς * x < τ' ↔ o.1 d = true) := by
      rw [← hςo]
      rcases hς with rfl | rfl <;> norm_num <;> linarith
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact hf ▸ h
      · exact absurd hp h
    · rcases h2 with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hm
      · exact h f
  obtain ⟨L, c, hL, hv⟩ := exists_rimValue G hd htr
  have hL' : IsRimList ((_root_.StringNet.walk M (base.1 f)).map fun d =>
      (⟨sideLinePoint base (η / 4) d (1 / 2), (A (M.edge d), o.1 d)⟩ : Leg C)) := by
    have := isRimList_sides (base := base) (C := C) hη' f
      (fun d => [((1 / 2 : ℝ), (A (M.edge d), o.1 d))]) (fun d => List.pairwise_singleton _ _)
      (fun d x hx => by rw [List.mem_singleton.1 hx]; exact hu2)
    simpa [← List.map_eq_flatMap] using this
  obtain rfl := eq_of_isRimList G (hasLegs_of_hasValue G hd hv isPiece_unitSquare) hL hL'
    (fun x hx => by
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hx
      obtain rfl : M.face d = f := (_root_.StringNet.mem_walk_base_iff M base.2 f d).1 hd'
      obtain ⟨e, τ, hτ, hc, he, hev⟩ := H.crossing hη d
      refine ⟨rim_mem_frontier (side_range d ⟨div_nonneg (by linarith [hu2.1, hη'.1])
        (by linarith [hη'.2]), (div_le_one (by linarith [hη'.2])).2
          (by linarith [hu2.2, hη'.1])⟩), e, τ, hτ, ?_, hc, ?_⟩
      · exact he.trans (faceDisc_sidePoint Δ hη' d _).symm
      · filter_upwards [hev] with s hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact iff_of_true (image_mono openUnitSquare_subset h2) h1
        · exact iff_of_false (h2 _) h1)
    (fun z hz hs => by
      obtain ⟨d, hd', -, hzu, -, -⟩ := hon z hz hs
      exact ⟨_, List.mem_map.2 ⟨d, hd', rfl⟩, hzu.symm⟩)
  exact ⟨c, hv⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] (Δ o)

variable (k) in
/-- **Every class is that of a graph with one vertex at every centre.** -/
theorem exists_isCentred (G : ColouredGraph C σ (range Δ.point)ᶜ) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 4), ∃ (G' : ColouredGraph C σ (range Δ.point)ᶜ) (A : E → C)
      (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 A f),
      netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single G' 1) ∧
          IsCentred Δ o G'.toGraphData η A ψ := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  obtain ⟨η, hη, G₁, A, hcls, H⟩ := exists_isBundled (k := k) Δ o G
  have hη' : η / 4 ∈ Ioo (0 : ℝ) (1 / 4) := ⟨by linarith [hη.1], by linarith [hη.1, hη.2]⟩
  choose c hc using fun f => H.exists_faceValue hη f
  set h : F → ℂ → S := fun f => faceDisc Δ (η / 4) f
  set L : F → List (Leg C) := fun f => (_root_.StringNet.walk M (base.1 f)).map fun d =>
    (⟨sideLinePoint base (η / 4) d (1 / 2), (A (M.edge d), o.1 d)⟩ : Leg C)
  have hd : ∀ f, IsEmbeddedDisc σ (range Δ.point)ᶜ (h f) := fun f =>
    isEmbeddedDisc_faceDisc Δ hη' f
  have hcl : ∀ f, IsClosed (h f '' unitSquare) := fun f =>
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hd f))).isClosed
  have hlab : ∀ f, lineObj ((L f).map Leg.colour) =
      _root_.StringNet.boundaryWord M o base.1 A f := fun f =>
    listObj_eq_of_map_eq (by simp [L, Function.comp_def])
  let ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 A f := fun f =>
    c f ≫ eqToHom (hlab f)
  -- the strands inside the strips
  have hout : ∀ d, ∀ v ∈ Ico (0 : ℝ) (η / 4), ∀ g, edgeKite Δ d ⟨1 / 2, v⟩ ∉ h g '' unitSquare := by
    intro d v hv g
    have hrh : (⟨1 / 2, v⟩ : ℂ) ∈ edgeRhombus := by
      constructor <;> rw [abs_of_nonneg (show (0 : ℝ) ≤ (⟨1 / 2, v⟩ : ℂ).im from hv.1)] <;>
        simp <;> linarith [hv.2, hη.2]
    rcases hv.1.eq_or_lt with rfl | h0
    · rintro ⟨z, hz, hze⟩
      refine Δ.cell_notMem g _ (homothety_mem_openUnitSquare (r := 1 - 2 * (η / 4))
        ⟨by linarith [hη.2], by linarith [hη.1]⟩ hz) ?_
      show h g z ∈ Δ.skeleton
      rw [hze]
      exact edgeKite_mem_skeleton Δ d rfl ⟨by norm_num, by norm_num⟩
    · exact edgeKite_notMem_faceDisc Δ (by linarith [hη.2, hη.1]) d hrh h0 hv.2 g
  have key : ∀ T : Finset F, ∃ G' : ColouredGraph C σ (range Δ.point)ᶜ,
      netClass k σ (Finsupp.single G₁ 1) = netClass k σ (Finsupp.single G' 1) ∧
      (∀ f ∈ T, ∃ v, G'.IsStar (h f) unitSquare v squareCentre ((L f).map Leg.point) ∧
        ∃ he : G'.ends v = (L f).map Leg.colour, G'.vertexColour v ≫ castLine he = c f) ∧
      (∀ f ∉ T, HasValue G'.toGraphData (h f) unitSquare (L f) (c f)) ∧
      (∀ w, (∀ f, G'.vertex w ∉ h f '' unitSquare) → G'.vertex w ∈ range G₁.vertex) ∧
      ∀ d, ∀ v ∈ Ico (0 : ℝ) (η / 4), edgeKite Δ d ⟨1 / 2, v⟩ ∈ G'.support := by
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨G₁, rfl, fun f hf => absurd hf (Finset.notMem_empty f), fun f _ => hc f,
        fun w _ => ⟨w, rfl⟩, fun d v hv => H.mem_support hη d (Ico_subset_Icc_self hv)⟩
    | @insert f T hfT ih =>
      obtain ⟨G₂, hcl₂, hdone, htodo, hvert, hstrand⟩ := ih
      obtain ⟨G₃, v₀, E', hR, ha, hs⟩ := exists_replacement G₂ (hd f) isPiece_unitSquare
        (hasLegs_of_hasValue G₂ (hd f) (htodo f hfT) isPiece_unitSquare)
        squareCentre_mem_interior (c f)
      obtain ⟨he, hcol⟩ := hR.colour_new
      have hval : HasValue G₃.toGraphData (h f) unitSquare (L f) (c f) :=
        hcol ▸ .vertex v₀ squareCentre he hs
      refine ⟨G₃, hcl₂.trans (netClass_eq_of_hasValue (hd f) (htodo f hfT) hval ha),
        fun g hg => ?_, fun g hg => ?_, fun w hw => ?_, fun d v hv => ?_⟩
      · rcases Finset.mem_insert.1 hg with rfl | hg
        · exact ⟨v₀, hs, he, hcol⟩
        · obtain ⟨v₁, hs₁, he₁, hc₁⟩ := hdone g hg
          obtain ⟨v₁', he', hcol', hs₁'⟩ := exists_isStar_of_agreeOutside (hcl f) ha
            isPiece_unitSquare (disjoint_faceDisc Δ hη' fun e => hfT (e ▸ hg)) hs₁
          refine ⟨v₁', hs₁', he'.symm.trans he₁, ?_⟩
          rw [← hcol', ← hc₁, Category.assoc, castLine, eqToHom_trans]
      · rw [Finset.mem_insert, not_or] at hg
        exact hasValue_of_agreeOutside (hcl f) ha (htodo g hg.2) isPiece_unitSquare
          (disjoint_faceDisc Δ hη' hg.1)
      · obtain ⟨w₂, hw₂, -⟩ := ha.2.2 w (hw f)
        rw [← hw₂]
        exact hvert w₂ fun g hg => hw g (hw₂ ▸ hg)
      · exact support_sdiff_subset (hcl f) ha.1 ⟨hstrand d v hv, hout d v hv f⟩
  obtain ⟨G', hcls', hdone, -, hvert, hstrand⟩ := key Finset.univ
  refine ⟨η / 4, hη', G', A, ψ, hcls.trans hcls', fun w => ?_, fun f => ?_, fun d v hv => ?_⟩
  · by_cases hin : ∃ f, G'.vertex w ∈ h f '' unitSquare
    · obtain ⟨f, hf⟩ := hin
      obtain ⟨v, hs, -⟩ := hdone f (Finset.mem_univ f)
      obtain rfl := hs.2.2.2.2.2.1 w hf
      refine ⟨f, hs.2.2.2.1.trans ?_⟩
      simp [h, faceDisc]
    · push Not at hin
      obtain ⟨w₁, hw₁⟩ := hvert w hin
      rcases H.mem_cases hη (show G₁.vertex w₁ ∈ G₁.support from .inl ⟨w₁, rfl⟩) with
        ⟨f, hf⟩ | ⟨-, -, -, -, hn⟩
      · exact absurd (image_mono openUnitSquare_subset (hw₁ ▸ hf)) (hin f)
      · exact absurd ⟨w₁, rfl⟩ hn
  · obtain ⟨v, hs, he, hcol⟩ := hdone f (Finset.mem_univ f)
    have he' : G'.ends v = (_root_.StringNet.walk M (base.1 f)).map
        (fun d => (A (M.edge d), o.1 d)) := by
      rw [he]
      simp [L, Function.comp_def]
    refine ⟨v, by simpa [L, Function.comp_def] using hs, he',
      (congrArg lineObj he).trans (hlab f), ?_⟩
    simp only [ψ, ← hcol, castLine, Category.assoc, eqToHom_trans]
  · -- up to the rim by continuity
    have hsub : ∀ x ∈ Ioo (0 : ℝ) (η / 4), edgeKite Δ d ⟨1 / 2, x⟩ ∈ G'.support := fun x hx =>
      hstrand d x (Ioo_subset_Ico_self hx)
    have hcont : ContinuousOn (fun x : ℝ => edgeKite Δ d ⟨1 / 2, x⟩) (Icc 0 (η / 4)) := by
      refine ((continuousOn_disc (isEmbeddedDisc_bandDisc Δ hη' d)).comp
        (f := fun x : ℝ => (⟨1 / 2, (x / (η / 4) + 1) / 2⟩ : ℂ)) ?_ fun x hx => ?_).congr
        fun x _ => ?_
      · refine (show Continuous fun x : ℝ => ((1 / 2 : ℝ) : ℂ) +
          (((x / (η / 4) + 1) / 2 : ℝ) : ℂ) * Complex.I by fun_prop).continuousOn.congr
            fun x _ => ?_
        apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
      · have h1 := div_nonneg hx.1 hη'.1.le
        have h2 := (div_le_one hη'.1).2 hx.2
        exact ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
      · have := hη.1.ne'
        simp only [bandDisc, Function.comp_apply, bandAffine_apply]
        congr 2 <;> field_simp <;> ring
    rw [← closure_Ioo (by linarith [hη.1] : (0 : ℝ) ≠ η / 4)] at hv hcont
    exact (isClosed_support G').closure_subset
      (closure_mono (image_subset_iff.2 hsub) (hcont.image_closure ⟨v, hv, rfl⟩))

end BordismPresentation.StringNets
