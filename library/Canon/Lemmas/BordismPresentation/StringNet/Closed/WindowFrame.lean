import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowAgree
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowPieces
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr

/-!
# Windows

A window is a graph in a disc with a value above and a value below a horizontal band across the
middle, in which it runs along two vertical segments: down on the left with one colour and up on
the right with another.  A half turn of the disc exchanges the two values and the two colours,
and the value above can be changed without disturbing the window.

## Main definitions and results

* `BordismPresentation.StringNets.IsWindow`: a window with given values.
* `BordismPresentation.StringNets.IsWindow.halfTurn`: the window turned half way round.
* `BordismPresentation.StringNets.IsWindow.of_top`: the value above changed.
* `BordismPresentation.StringNets.IsWindow.hasLegs`: the two legs of a window in the square.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The rectangle above the band of a window. -/
abbrev topBand : Set ℂ := Icc 0 1 ×ℂ Icc (9 / 16) 1

/-- The rectangle below the band of a window. -/
abbrev bottomBand : Set ℂ := Icc 0 1 ×ℂ Icc 0 (7 / 16)

/-- The band of a window. -/
abbrev middleBand : Set ℂ := Icc 0 1 ×ℂ Icc (7 / 16) (9 / 16)

/-- The legs of a window above the band. -/
noncomputable abbrev topLegs (a : C × Bool) (i r : C) : List (Leg C) :=
  [⟨⟨5 / 8, 9 / 16⟩, (r, false)⟩, ⟨⟨1 / 2, 1⟩, a⟩, ⟨⟨3 / 8, 9 / 16⟩, (i, true)⟩]

/-- The legs of a window below the band. -/
noncomputable abbrev bottomLegs (a : C × Bool) (i r : C) : List (Leg C) :=
  [⟨⟨3 / 8, 7 / 16⟩, (i, false)⟩, ⟨⟨1 / 2, 0⟩, a⟩, ⟨⟨5 / 8, 7 / 16⟩, (r, true)⟩]

/-- The segments in the band of a window. -/
abbrev bandSegments : Set ℂ :=
  segment ℝ (⟨3 / 8, 7 / 16⟩ : ℂ) ⟨3 / 8, 9 / 16⟩ ∪
    segment ℝ (⟨5 / 8, 7 / 16⟩ : ℂ) ⟨5 / 8, 9 / 16⟩

variable [PivotalCategoryB C]

/-- The graph is a window in the disc, with the colours `a` and `a'` at the middle of the top and
bottom sides, `i` downwards on the left and `r` upwards on the right, the value `u` above and `w`
below. -/
structure IsWindow (G : GraphData C S) (h : ℂ → S) (a a' : C × Bool) (i r : C)
    (u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)])
    (w : 𝟙_ C ⟶ lineObj [(i, false), a', (r, true)]) : Prop where
  top : HasValue G h topBand (topLegs a i r) u
  bottom : HasValue G h bottomBand (bottomLegs a' i r) w
  band : G.support ∩ h '' middleBand ⊆ h '' bandSegments
  disjoint_band : Disjoint (range G.vertex) (h '' middleBand)
  leftRun : IsRun G h ⟨3 / 8, 9 / 16⟩ ⟨3 / 8, 1 / 2⟩ i ∧
    IsRun G h ⟨3 / 8, 1 / 2⟩ ⟨3 / 8, 7 / 16⟩ i
  rightRun : IsRun G h ⟨5 / 8, 7 / 16⟩ ⟨5 / 8, 1 / 2⟩ r ∧
    IsRun G h ⟨5 / 8, 1 / 2⟩ ⟨5 / 8, 9 / 16⟩ r

omit [PivotalCategoryB C] in
/-- A run in an affine chart is a run on the image segment. -/
theorem isRun_comp_affine_iff {G : GraphData C S} {h : ℂ → S} (E : ℂ ≃ᵃ[ℝ] ℂ) {p q : ℂ} {X : C} :
    IsRun G (h ∘ E) p q X ↔ IsRun G h (E p) (E q) X := by
  simp only [IsRun, affineEquiv_combination, Function.comp_apply]

/-- The half turn of the square about its centre. -/
theorem exists_halfTurn : ∃ E : ℂ ≃ᵃ[ℝ] ℂ, 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ) ∧
    (∀ z : ℂ, E z = ⟨1 - z.re, 1 - z.im⟩) ∧ ∀ a₁ a₂ b₁ b₂ : ℝ,
      E '' (Icc a₁ a₂ ×ℂ Icc b₁ b₂) = Icc (1 - a₂) (1 - a₁) ×ℂ Icc (1 - b₂) (1 - b₁) := by
  obtain ⟨E, hE, hdet⟩ := exists_affineEquiv (similarity (-1) ⟨1, 1⟩)
    (det_similarity_linear_pos (by norm_num) _)
  have happ : ∀ z : ℂ, E z = ⟨1 - z.re, 1 - z.im⟩ := fun z => by
    rw [← AffineEquiv.coe_toAffineMap, hE]
    apply Complex.ext <;> simp <;> ring
  refine ⟨E, hdet, happ, fun a₁ a₂ b₁ b₂ => ?_⟩
  ext z
  constructor
  · rintro ⟨w, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rw [happ]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨1 - z.re, 1 - z.im⟩, ⟨⟨by simp; linarith, by simp; linarith⟩,
      by simp; linarith, by simp; linarith⟩, ?_⟩
    rw [happ]
    simp

/-- **A window turned half way round.** -/
theorem IsWindow.halfTurn {G : GraphData C S} {h : ℂ → S} {a a' : C × Bool} {i r : C}
    {u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]}
    {w : 𝟙_ C ⟶ lineObj [(i, false), a', (r, true)]} (hW : IsWindow G h a a' i r u w) :
    IsWindow G (fun z => h ⟨1 - z.re, 1 - z.im⟩) a' a r i w u := by
  obtain ⟨E, hdet, happ, himg⟩ := exists_halfTurn
  have hh : (fun z : ℂ => h ⟨1 - z.re, 1 - z.im⟩) = h ∘ E := funext fun z => by simp [happ]
  have hsymm : ∀ z : ℂ, E.symm z = ⟨1 - z.re, 1 - z.im⟩ := fun z =>
    E.injective (by rw [E.apply_symm_apply, happ]; simp)
  have htop : E '' topBand = bottomBand := by norm_num [himg]
  have hbot : E '' bottomBand = topBand := by norm_num [himg]
  have hmid : E '' middleBand = middleBand := by norm_num [himg]
  rw [hh]
  refine ⟨?_, ?_, ?_, by rw [image_comp, hmid]; exact hW.disjoint_band, ?_, ?_⟩
  · have := hasValue_congr ((hasValue_comp_affine_iff E hdet).2 (htop.symm ▸ hW.bottom))
      (L' := topLegs a' r i) (by norm_num [moveLeg, hsymm]) w rfl (comp_castLine_heq _ _)
    exact (show w ≫ castLine (rfl : [(i, false), a', (r, true)] = _) = w from
      Category.comp_id w) ▸ this
  · have := hasValue_congr ((hasValue_comp_affine_iff E hdet).2 (hbot.symm ▸ hW.top))
      (L' := bottomLegs a r i) (by norm_num [moveLeg, hsymm]) u rfl (comp_castLine_heq _ _)
    exact (show u ≫ castLine (rfl : [(r, false), a, (i, true)] = _) = u from
      Category.comp_id u) ▸ this
  · rw [image_comp, hmid, image_comp]
    refine hW.band.trans (image_mono ?_)
    rw [image_union, ← AffineEquiv.coe_toAffineMap, image_segment, image_segment]
    simp only [AffineEquiv.coe_toAffineMap, happ]
    norm_num
    exact ⟨subset_union_of_subset_right (segment_symm ℝ _ _).subset _,
      subset_union_of_subset_left (segment_symm ℝ _ _).subset _⟩
  · rw [isRun_comp_affine_iff, isRun_comp_affine_iff, happ, happ, happ]
    norm_num
    exact hW.rightRun
  · rw [isRun_comp_affine_iff, isRun_comp_affine_iff, happ, happ, happ]
    norm_num
    exact hW.leftRun

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {a a' : C × Bool} {i r : C} {u u' : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]}
  {w : 𝟙_ C ⟶ lineObj [(i, false), a', (r, true)]}

/-- **The value above changed**: a graph which agrees with a window off the rectangle above the
band and has a value there is a window. -/
theorem IsWindow.of_top (hd : IsEmbeddedDisc σ univ h) {G G' : ColouredGraph C σ U}
    (hW : IsWindow G.toGraphData h a a' i r u w)
    (hag : G.AgreeOutside G'.toGraphData (h '' topBand))
    (hv : HasValue G'.toGraphData h topBand (topLegs a i r) u') :
    IsWindow G'.toGraphData h a a' i r u' w := by
  have hT : IsPiece topBand := isPiece_box le_rfl le_rfl (by norm_num) le_rfl
  have hM : IsPiece middleBand := isPiece_box le_rfl le_rfl (by norm_num) (by norm_num)
  have hcl := isClosed_image_piece hd hT
  have hH := hasLegs_of_hasValue G' hd hv hT
  have hoff : ∀ z ∈ unitSquare, z.im < 9 / 16 → h z ∉ h '' topBand := by
    rintro z hz hzi ⟨y, hy, e⟩
    rw [hd.injOn (hT.subset hy) hz e] at hy
    linarith [hy.2.1]
  have hedge : ∀ z ∈ middleBand, ¬ z.im < 9 / 16 → z ∈ frontier topBand := fun z hz hzi =>
    mem_frontier_box hz.1 ⟨not_lt.1 hzi, hz.2.2.trans (by norm_num)⟩
      (.inr (.inr (.inl (le_antisymm hz.2.2 (not_lt.1 hzi)))))
  refine ⟨hv, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine hasValue_of_agreeOutside hcl hag hW.bottom
      (isPiece_box le_rfl le_rfl le_rfl (by norm_num)) (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact hoff z ⟨hz.1, hz.2.1, hz.2.2.trans (by norm_num)⟩ (by linarith [hz.2.2])
  · rintro _ ⟨hs, z, hz, rfl⟩
    by_cases hzi : z.im < 9 / 16
    · exact hW.band ⟨support_sdiff_subset hcl hag.2 ⟨hs, hoff z (hM.subset hz) hzi⟩,
        mem_image_of_mem h hz⟩
    obtain ⟨x, hx, rfl⟩ := hH.exists_leg z (hedge z hz hzi) hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_image_of_mem h (.inr (right_mem_segment ℝ _ _))
    · exact absurd hz.2.2 (by norm_num)
    · exact mem_image_of_mem h (.inl (right_mem_segment ℝ _ _))
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨z, hz, hzv⟩
    by_cases hzi : z.im < 9 / 16
    · obtain ⟨v', hv', -⟩ := hag.2.2 v (hzv ▸ hoff z (hM.subset hz) hzi)
      exact disjoint_left.1 hW.disjoint_band ⟨v', rfl⟩ ⟨z, hz, hzv.trans hv'.symm⟩
    · exact hH.vertex_ne z (hedge z hz hzi) v hzv.symm
  all_goals first
    | refine hW.leftRun.1.transfer hag.1 fun t ht => ?_
    | refine hW.leftRun.2.transfer hag.1 fun t ht => ?_
    | refine hW.rightRun.1.transfer hag.1 fun t ht => ?_
    | refine hW.rightRun.2.transfer hag.1 fun t ht => ?_
  all_goals
    obtain ⟨h0, h1⟩ := ht
    refine hoff _ ⟨⟨?_, ?_⟩, ?_, ?_⟩ ?_ <;> simp <;> linarith

omit [PivotalCategoryB C] in
/-- A segment along which a graph runs is on the graph. -/
theorem IsRun.image_segment_subset (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U)
    {p q : ℂ} {X : C} (hr : IsRun G.toGraphData h p q X) (hsub : segment ℝ p q ⊆ unitSquare) :
    h '' segment ℝ p q ⊆ G.support := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hz
  refine (isClosed_support G).closure_subset (MapsTo.closure_of_continuousOn
    (f := fun t : ℝ => h (((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q)) (s := Ioo (0 : ℝ) 1)
    (fun x hx => ?_) ?_ ?_)
  · obtain ⟨s, hs0, hsx⟩ := exists_between hx.1
    obtain ⟨u, hxu, hu1⟩ := exists_between hx.2
    obtain ⟨e, φ, -, -, -, hI, hon⟩ := hr s u hs0 (hsx.trans hxu) hu1
    show h _ ∈ G.support
    rw [← hon x ⟨hsx.le, hxu.le⟩]
    exact edge_mem_support G.toGraphData e (hI ⟨hsx.le, hxu.le⟩)
  · rw [closure_Ioo zero_ne_one]
    exact (continuousOn_disc hd).comp (by fun_prop) fun x hx =>
      hsub (mem_segment_iff_exists.2 ⟨x, hx, rfl⟩)
  · rwa [closure_Ioo zero_ne_one]

omit [PivotalCategoryB C] in
/-- A leg of a part of a piece is one of the piece when the piece is the part near it. -/
theorem IsLegAt.of_nhds (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U) {Q Q' O : Set ℂ}
    (hQ : IsPiece Q) (hsub : Q' ⊆ Q) {x : Leg C} (hx : IsLegAt G.toGraphData h Q' x)
    (hxQ : x.point ∈ Q) (hO : O ∈ 𝓝 x.point) (hOQ : Q ∩ O ⊆ Q') :
    IsLegAt G.toGraphData h Q x :=
  IsLegAt.of_inter G hd hQ (T := Q' ∪ O)
    (by rwa [inter_union_distrib_left, inter_eq_right.2 hsub, union_eq_left.2 hOQ]) hxQ
    (Filter.mem_of_superset hO subset_union_right)

/-- **The legs of a window in the square.** -/
theorem IsWindow.hasLegs (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U)
    (hW : IsWindow G.toGraphData h a a' i r u w) :
    HasLegs G.toGraphData h unitSquare [⟨⟨1 / 2, 1⟩, a⟩, ⟨⟨1 / 2, 0⟩, a'⟩] := by
  have hT : IsPiece topBand := isPiece_box le_rfl le_rfl (by norm_num) le_rfl
  have hB : IsPiece bottomBand := isPiece_box le_rfl le_rfl le_rfl (by norm_num)
  have HT := hasLegs_of_hasValue G hd hW.top hT
  have HB := hasLegs_of_hasValue G hd hW.bottom hB
  have hfr : frontier unitSquare = unitSquare \ openUnitSquare := by
    rw [isPiece_unitSquare.isClosed.frontier_eq, interior_unitSquare]
  have htop : ∀ z ∈ frontier unitSquare, z ∈ topBand → z ∈ frontier topBand := fun z hz hzT =>
    ⟨subset_closure hzT, fun hi => hz.2 (interior_mono hT.subset hi)⟩
  have hbot : ∀ z ∈ frontier unitSquare, z ∈ bottomBand → z ∈ frontier bottomBand := fun z hz hzT =>
    ⟨subset_closure hzT, fun hi => hz.2 (interior_mono hB.subset hi)⟩
  have hcases : ∀ z ∈ unitSquare, z ∈ topBand ∨ z ∈ bottomBand ∨ z ∈ middleBand := fun z hz => by
    rcases le_total (9 / 16) z.im with h1 | h1
    · exact .inl ⟨hz.1, h1, hz.2.2⟩
    rcases le_total z.im (7 / 16) with h2 | h2
    exacts [.inr (.inl ⟨hz.1, hz.2.1, h2⟩), .inr (.inr ⟨hz.1, h2, h1⟩)]
  refine ⟨?_, ?_, by norm_num [Complex.ext_iff], fun z _ => by simp [IsCcwList], ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, hfr]
    rintro x (rfl | rfl) <;> refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩ <;> norm_num <;>
      linarith [h.2.1, h.2.2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · refine (HT.isLegAt _ (by simp)).of_nhds hd G isPiece_unitSquare hT.subset
        ⟨by norm_num, by norm_num⟩ (O := {z | 9 / 16 < z.im})
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by norm_num)) ?_
      exact fun z hz => ⟨hz.1.1, le_of_lt hz.2, hz.1.2.2⟩
    · refine (HB.isLegAt _ (by simp)).of_nhds hd G isPiece_unitSquare hB.subset
        ⟨by norm_num, by norm_num⟩ (O := {z | z.im < 7 / 16})
        ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by norm_num)) ?_
      exact fun z hz => ⟨hz.1.1, hz.1.2.1, le_of_lt hz.2⟩
  · intro z hz hzs
    have hzsq := isPiece_unitSquare.frontier_subset hz
    have hopen : ¬ (0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < 1) := fun ⟨h1, h2, h3, h4⟩ =>
      (hfr ▸ hz).2 ⟨⟨h1, h2⟩, h3, h4⟩
    rcases hcases z hzsq with hzT | hzB | hzM
    · obtain ⟨x, hx, rfl⟩ := HT.exists_leg z (htop z hz hzT) hzs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [absurd (by norm_num) hopen, ⟨_, List.mem_cons_self .., rfl⟩,
        absurd (by norm_num) hopen]
    · obtain ⟨x, hx, rfl⟩ := HB.exists_leg z (hbot z hz hzB) hzs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [absurd (by norm_num) hopen, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩,
        absurd (by norm_num) hopen]
    · obtain ⟨y, hy, e⟩ := hW.band ⟨hzs, mem_image_of_mem h hzM⟩
      have hb : y ∈ unitSquare ∧ y.im ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧
          y.re ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
        rcases hy with hy | hy <;> obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := mem_segment_iff_exists.1 hy <;>
          refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
      obtain rfl := hd.injOn hb.1 hzsq e
      exact absurd ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2], by linarith [hb.2.1.1],
        by linarith [hb.2.1.2]⟩ hopen
  · intro z hz v hv
    rcases hcases z (isPiece_unitSquare.frontier_subset hz) with hzT | hzB | hzM
    exacts [HT.vertex_ne z (htop z hz hzT) v hv, HB.vertex_ne z (hbot z hz hzB) v hv,
      disjoint_left.1 hW.disjoint_band ⟨v, hv⟩ (mem_image_of_mem h hzM)]

end BordismPresentation.StringNets
