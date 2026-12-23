/-
A-moves as two F-moves.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CirclePoints
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CircleRemoval
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CommonCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Distinguished
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnMove
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnPoints
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Legs
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.LowerStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.SideMap
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StraightStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Turn

/-!
# A-moves as two F-moves

In a sphere with four holes either cut of an A-move may be removed.  Both times the same marking is
left, up to its distinguished edges.  So an A-move is an F-move followed by the inverse of one, with
Z-moves before, between and after them.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {U : Set S} {M N : Marking X} {R b r R₁ : ℝ} {a a₁ : Finset ℂ} {φ : ℂ → S} {B B' : Set ℂ}
  {T : ℂ ≃ₜ ℂ}

/-- Z-moves can be undone. -/
instance stdSymm_isZMove : Std.Symm (IsZMove (X := X)) where
  symm M N := by
    rintro ⟨hc, hp, he, A, hA, B, hB, hd⟩
    refine ⟨hc.symm, hp.symm, he.symm, B, hd ▸ mem_insert _ _, A, fun h => ?_, ?_⟩
    · rcases hd ▸ h with rfl | h
      exacts [hB hA, h.2 rfl]
    · rw [hd, insert_sdiff_self_of_notMem fun h => hB h.1, insert_sdiff_singleton,
        insert_eq_of_mem hA]

/-- **Another edge of a piece becomes the distinguished one** by a Z-move. -/
theorem exists_isZMove_of_mem (hU : IsCutComponent I M.curves U) {A : Set S}
    (hA : A ∈ seamsIn M.edges U) : ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧
      N.edges = M.edges ∧ (∀ B ∈ seamsIn M.edges U, B ∈ N.distinguished ↔ B = A) ∧
      (∀ B, ¬ (B ∩ U).Nonempty → (B ∈ N.distinguished ↔ B ∈ M.distinguished)) ∧
      Relation.ReflTransGen IsZMove M N := by
  have := X.t2Space
  have hs := isPieceStar M hU
  obtain ⟨N, hc, hp, he, hd, h⟩ := exists_exchange M hU (hs.exchange hA)
  have hedge (B : Set S) : B ∈ N.edges ↔ B ∈ M.edges := by
    constructor
    · intro hB
      obtain ⟨V, hV, hBV⟩ := exists_piece_of_mem_edges N hB
      by_cases e : V = U
      · exact (he.subset (e ▸ hBV)).1
      · exact ((h V (hc ▸ hV) e).1.subset hBV).1
    · intro hB
      obtain ⟨V, hV, hBV⟩ := exists_piece_of_mem_edges M hB
      by_cases e : V = U
      · exact (he.superset (e ▸ hBV)).1
      · exact ((h V hV e).1.superset hBV).1
  have hout (B : Set S) (hB : ¬ (B ∩ U).Nonempty) : B ∈ N.distinguished ↔ B ∈ M.distinguished := by
    constructor
    · intro hBN
      obtain ⟨V, hV, hBV⟩ := exists_piece_of_mem_edges N (N.distinguished_subset hBN)
      exact ((h V (hc ▸ hV) fun e => hB (e ▸ hBV.2)).2.subset ⟨hBN, hBV.2⟩).1
    · intro hBM
      obtain ⟨V, hV, hBV⟩ := exists_piece_of_mem_edges M (M.distinguished_subset hBM)
      exact ((h V hV fun e => hB (e ▸ hBV.2)).2.superset ⟨hBM, hBV.2⟩).1
  have hin (B : Set S) (hB : (B ∩ U).Nonempty) : B ∈ N.distinguished ↔ B = A :=
    ⟨fun h => hd.subset ⟨h, hB⟩, fun h => (hd.superset h).1⟩
  refine ⟨N, hc, hp, Set.ext hedge, fun B hB => hin B hB.2, hout, ?_⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, seamsIn M.distinguished U = {A₀} := by
    rcases hs with ⟨R, a, G, D, φ, hG, -, -, -, hd⟩ | ⟨-, he, -⟩
    · obtain ⟨-, -, v, -, -, -, rfl⟩ := hG
      exact ⟨_, hd.trans image_singleton⟩
    · exact (he.subset hA).elim
  have hin' (B : Set S) (hB : (B ∩ U).Nonempty) : B ∈ M.distinguished ↔ B = A₀ :=
    ⟨fun h => hA₀.subset ⟨h, hB⟩, fun h => (hA₀.superset h).1⟩
  have hA₀M := hA₀.superset (mem_singleton A₀)
  by_cases e : A = A₀
  · subst e
    rw [show N = M from Marking.ext hc hp (Set.ext hedge) (Set.ext fun B => by
      by_cases hB : (B ∩ U).Nonempty
      exacts [(hin B hB).trans (hin' B hB).symm, hout B hB])]
  · refine .single ⟨hc.symm, hp.symm, (Set.ext hedge).symm, A₀, hA₀M.1, A,
      fun h => e ((hin' A hA.2).1 h), Set.ext fun B => ?_⟩
    rw [mem_insert_iff, mem_sdiff, mem_singleton_iff]
    by_cases hB : (B ∩ U).Nonempty
    · rw [hin B hB, hin' B hB]
      tauto
    · rw [hout B hB]
      have : B ≠ A := fun h => hB (h ▸ hA.2)
      have : B ≠ A₀ := fun h => hB (h ▸ hA₀M.2)
      tauto

/-- A lowest point on one side of a round cut is one of this side. -/
theorem IsSideMap.symm_mem_vertices (hT : IsSideMap R a b r B B' R₁ a₁ T) (hB : IsSides b r B B')
    (h : IsRoundCut R a b r) (hR : IsRowDisc R a) {v : ℂ}
    (hv : v ∈ insert (b - r * Complex.I) (vertices R a)) (hvB : v ∈ B) :
    T.symm v ∈ vertices R₁ a₁ := by
  have hlow : (b - r * Complex.I : ℂ) ∈ sphere (b : ℂ) r := by simp [abs_of_pos h.pos]
  have hcut : sphere (b : ℂ) r ⊆ B' := by
    rcases hB with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [fun z hz hz' => (mem_ball.1 hz').ne hz, sphere_subset_closedBall]
  have hver : ∀ w ∈ vertices R a, w ∉ openHoledDisc R a := fun w hw =>
    (vertex_bounds hR.mem hR.half_lt hw).2.2
  have hR₀ : 0 < R := by linarith [hR.half_lt]
  -- a circle of the side contains one lowest point only
  have huniq : ∀ K ∈ insert (sphere (b : ℂ) r) (circles R a), ∀ x ∈ insert (b - r * Complex.I)
      (vertices R a), ∀ y ∈ insert (b - r * Complex.I) (vertices R a), x ∈ K → y ∈ K → x = y := by
    rintro K (rfl | hK) x hx y hy hxK hyK
    · rw [hx.resolve_right fun h' => hver x h' (h.subset hxK),
        hy.resolve_right fun h' => hver y h' (h.subset hyK)]
    · have hno : ∀ z ∈ K, z ≠ b - r * Complex.I := fun z hz e =>
        (circle_spec hR₀ (fun w hw => (hR.mem w hw).2) hR.pairwise hK hz).2.1 (e ▸ h.subset hlow)
      exact hR.eq_of_mem_circle hK (hx.resolve_left (hno x hxK)) (hy.resolve_left (hno y hyK)) hxK
        hyK
  have hvD : v ∈ holedDisc R a := by
    rcases hv with rfl | hv
    exacts [openHoledDisc_subset R a (h.subset hlow),
      vertices_subset_holedDisc hR.mem hR.half_lt hv]
  have hw : T.symm v ∈ holedDisc R₁ a₁ := (hT.mem_holedDisc _).1 (by
    rw [T.apply_symm_apply]
    exact ⟨hvD, hvB⟩)
  have hwo : T.symm v ∉ openHoledDisc R₁ a₁ := fun hw => by
    have := (hT.mem_openHoledDisc _).2 hw
    rw [T.apply_symm_apply] at this
    rcases hv with rfl | hv
    exacts [this.2 (hcut hlow), hver v hv this.1]
  obtain ⟨K, hK, hwK⟩ := (mem_openHoledDisc_or_mem_circle hw).resolve_left hwo
  obtain ⟨u, hu, huK⟩ := exists_vertex_mem (by linarith [hT.isRowDisc.half_lt]) hK
  have : T u = v := huniq _ (hT.image_circles K hK) _ (hT.mapsTo_vertices hu) _ hv
    (mem_image_of_mem T huK) ⟨_, hwK, T.apply_symm_apply v⟩
  rwa [← this, T.symm_apply_apply]

/-- A connected set over a leg of a star is this leg. -/
theorem IsLowerStar.eq_of_image_eq {A : ℂ → Set ℂ} {p v : ℂ} (hA : IsLowerStar R a A p)
    (h : IsRowDisc R a) {C : Set (Set S)} {P : Set S} (hC : IsCutSystem I C P)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) (hv : v ∈ vertices R a) {s : Set ℂ}
    (hs : s ⊆ holedDisc R a) (hsc : IsPreconnected s) (he : φ '' s = φ '' A v) : s = A v := by
  have hAv := fun z (hz : z ∈ A v) => (hA.subset_lowerHalf h hv hz).1
  have key {z} (hz : z ∈ s) : z ∈ openHoledDisc R a ∨ z = v :=
    or_iff_not_imp_left.2 (hA.eq_of_mem h hC hφ hv hs hsc he hz)
  have hinj {y z} (hy : y ∈ holedDisc R a) (hz : z ∈ openHoledDisc R a) (e : φ y = φ z) : y = z :=
    hφ.2.1 (mem_open_of_apply_mem hφ hy (e ▸ mem_image_of_mem φ hz)) hz e
  refine subset_antisymm (fun z hz => ?_) fun z hz => ?_
  · rcases key hz with hzo | rfl
    · obtain ⟨y, hy, e⟩ := he.subset (mem_image_of_mem φ hz)
      exact hinj (hAv y hy) hzo e ▸ hy
    · exact (hA.isArc z hv).right_mem
  · obtain ⟨y, hy, e⟩ := he.superset (mem_image_of_mem φ hz)
    rcases key hy with hyo | rfl
    · exact hinj (hAv z hz) hyo e.symm ▸ hy
    · by_cases hzy : z = y
      · exact hzy ▸ hy
      · exact hinj (hs hy) (hA.subset y hv ⟨hz, hzy⟩).1 e ▸ hy

/-- Different arcs of a star are different edges, and only one of them contains a given lowest
point. -/
theorem IsLowerStar.image_eq_iff {A : ℂ → Set ℂ} {p v w : ℂ} (hA : IsLowerStar R a A p)
    (h : IsRowDisc R a) {C : Set (Set S)} {V : Set S} (hφ : IsPieceChart X C V R a φ)
    (hv : v ∈ vertices R a)
    (hw : w ∈ vertices R a) : φ '' A w = φ '' A v ↔ v ∈ A w := by
  refine ⟨fun e => ?_, fun hvw => ?_⟩
  · rw [hA.injOn_image h hφ hw hv e]
    exact (hA.isArc v hv).right_mem
  · by_cases e : v = w
    · rw [e]
    · exact ((vertex_bounds h.mem h.half_lt hv).2.2 (hA.subset w hw ⟨hvw, e⟩).1).elim

/-- **The edge to a circle on one side of a round cut.**  Of the edges on this side it is the one
which is drawn from the lowest point of the circle. -/
theorem IsDrawnCut.exists_edge_to (h : IsDrawnCut R a φ b r N M) (hB : IsSides b r B B') {v : ℂ}
    (hv : v ∈ insert (b - r * Complex.I) (vertices R a)) (hvB : v ∈ B) :
    ∃ A ∈ seamsIn N.edges (φ '' (openHoledDisc R a \ B')),
      ∀ C ∈ seamsIn N.edges (φ '' (openHoledDisc R a \ B')), ∃ s ⊆ lowerHalf R a ∩ B,
        IsPreconnected s ∧ φ '' s = C ∧ (C = A ↔ v ∈ s) ∧ ¬ s ⊆ B' := by
  have := X.t2Space
  obtain ⟨R₁, a₁, T, hT⟩ := hB.exists_isSideMap h.isRoundCut
  obtain ⟨himg, hl⟩ := h.isLowerChart_comp hB hT
  obtain ⟨A, p, hA, he⟩ := hl.exists_isLowerStar
  rw [himg] at he
  have hw := hT.symm_mem_vertices hB h.isRoundCut h.isLowerChart.isRowDisc hv hvB
  refine ⟨_, he.superset (mem_image_of_mem _ hw), fun C hC => ?_⟩
  obtain ⟨w, hw', rfl⟩ := he.subset hC
  refine ⟨T '' A w, ?_, (hA.isArc w hw').isConnected.isPreconnected.image T
    T.continuous.continuousOn, (image_comp φ T _).symm, ?_, fun hs => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz₁, hz₂⟩ := hA.subset_lowerHalf hl.isRowDisc hw' hz
    obtain ⟨hz₃, hz₄⟩ := (hT.mem_holedDisc z).2 hz₁
    exact ⟨⟨hz₃, sign_nonpos_iff.1 ((hT.isAxial.sign_im z).trans_le (sign_nonpos_iff.2 hz₂))⟩, hz₄⟩
  · refine (hA.image_eq_iff hl.isRowDisc hl.isPieceChart hw hw').trans ?_
    rw [← T.injective.mem_set_image, T.apply_symm_apply]
  · have hp := (hA.subset w hw' ⟨(hA.isArc w hw').left_mem, (hA.isArc w hw').ne⟩).1
    exact ((hT.mem_openHoledDisc p).2 hp).2 (hs (mem_image_of_mem T (hA.isArc w hw').left_mem))

/-- An edge which enters the piece of a new round cut enters exactly one of its sides. -/
theorem IsDrawnCut.inter_nonempty_or (h : IsDrawnCut R a φ b r N M) {C : Set S}
    (hC : C ∈ seamsIn N.edges (φ '' openHoledDisc R a)) :
    (C ∩ φ '' (openHoledDisc R a \ (ball (b : ℂ) r)ᶜ)).Nonempty ∧
        ¬ (C ∩ φ '' (openHoledDisc R a \ closedBall (b : ℂ) r)).Nonempty ∨
      (C ∩ φ '' (openHoledDisc R a \ closedBall (b : ℂ) r)).Nonempty ∧
        ¬ (C ∩ φ '' (openHoledDisc R a \ (ball (b : ℂ) r)ᶜ)).Nonempty := by
  have := X.t2Space
  have hφ := h.isLowerChart.isPieceChart
  have hB : IsSides b r (closedBall (b : ℂ) r) (ball (b : ℂ) r)ᶜ := Or.inl ⟨rfl, rfl⟩
  have h₁ := h.isCutComponent hB
  have h₂ := h.isCutComponent hB.symm
  have hne : φ '' (openHoledDisc R a \ (ball (b : ℂ) r)ᶜ) ≠
      φ '' (openHoledDisc R a \ closedBall (b : ℂ) r) := fun e => by
    obtain ⟨_, z, hz, rfl⟩ := (isConnected_of_isCutComponent h₁).nonempty
    obtain ⟨w, hw, hwz⟩ := e.subset (mem_image_of_mem φ hz)
    exact hz.2 fun hz' => hw.2 (hφ.2.1 hw.1 hz.1 hwz ▸ ball_subset_closedBall hz')
  obtain ⟨V, hV, hCV⟩ := exists_piece_of_mem_edges N hC.1
  have hV' := hV
  have key := fun {U : Set S} (hU : IsCutComponent I N.curves U) =>
    (isPieceStar N hV).inter_nonempty_iff (isCutSystem N) hV hU hCV
  rw [h.curves, h.isRoundCut.isCutComponent_iff hφ] at hV'
  rcases hV' with ⟨hVM, hVW⟩ | rfl | rfl
  · have hd := (eq_or_disjoint hφ.2.2.1 hVM).resolve_left hVW
    obtain ⟨x, hxC, hxW⟩ := hC.2
    exact (disjoint_left.1 (hd.closure_left ((isCutSystem M).isOpen_piece Subset.rfl hφ.2.2.1))
      (((isPieceStar N hV).edges.2 C hCV).2 hxC) hxW).elim
  · rw [← sdiff_compl] at key
    exact Or.inl ⟨(key h₁).2 rfl, fun h' => hne ((key h₂).1 h')⟩
  · exact Or.inr ⟨(key h₂).2 rfl, fun h' => hne ((key h₁).1 h').symm⟩

/-- **A new round cut around the last holes is removed by an F-move**, after Z-moves which choose
the distinguished edges. -/
theorem IsDrawnCut.exists_isFMove_isZMove (h : IsDrawnCut R a φ b r N M)
    (hag : Marking.AgreeOutside (φ '' openHoledDisc R a) N M) (hab : ∀ z ∈ a, z.re < b + r) :
    ∃ N₁ M₁ : Marking X, Relation.ReflTransGen IsZMove N N₁ ∧ IsFMove N₁ M₁ ∧
      Relation.ReflTransGen IsZMove M₁ M := by
  have := X.t2Space
  have hφ := h.isLowerChart.isPieceChart
  have hR := h.isLowerChart.isRowDisc
  have hR₀ : 0 < R := by linarith [hR.half_lt]
  have htop : (-R * Complex.I : ℂ) ∉ closedBall (b : ℂ) r := fun hz => by
    have := (h.isRoundCut.of_dist_le hz).1
    rw [dist_zero_right, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real] at this
    exact absurd this (not_lt.2 (le_abs_self R))
  have hB : IsSides b r (closedBall (b : ℂ) r) (ball (b : ℂ) r)ᶜ := Or.inl ⟨rfl, rfl⟩
  have hlow : (b - r * Complex.I : ℂ) ∈ closedBall (b : ℂ) r := by
    simp [abs_of_pos h.isRoundCut.pos]
  have hv : -R * Complex.I ∈ vertices R a := mem_insert _ _
  -- the coarse marking with the edge to the outer circle distinguished
  obtain ⟨A, p, hA, he⟩ := h.isLowerChart.exists_isLowerStar
  obtain ⟨M₁, hMc, hMp, hMe, hMin, hMout, hMz⟩ :=
    exists_isZMove_of_mem hφ.2.2.1 (he.superset (mem_image_of_mem _ hv))
  -- the fine marking with the edges to the outer circle and to the cut distinguished
  obtain ⟨A₂, hA₂, hs₂⟩ := h.exists_edge_to hB.symm (mem_insert_of_mem _ hv)
    fun hz => htop (ball_subset_closedBall hz)
  obtain ⟨A₁, hA₁, hs₁⟩ := h.exists_edge_to hB (mem_insert _ _) hlow
  obtain ⟨L, hLc, hLp, hLe, hLin, hLout, hLz⟩ :=
    exists_isZMove_of_mem (h.isCutComponent hB.symm) hA₂
  obtain ⟨N₁, hNc, hNp, hNe, hNin, hNout, hNz⟩ := exists_isZMove_of_mem (M := L)
    (hLc ▸ h.isCutComponent hB) (hLe ▸ hA₁)
  set W := φ '' openHoledDisc R a with hW
  have hU₁ : φ '' (openHoledDisc R a \ (ball (b : ℂ) r)ᶜ) ⊆ W := image_mono sdiff_subset
  have hU₂ : φ '' (openHoledDisc R a \ closedBall (b : ℂ) r) ⊆ W := image_mono sdiff_subset
  have hN : ∀ C ∈ seamsIn N₁.edges W, ∃ s ⊆ holedDisc R a ∩ {z | z.im ≤ 0}, IsPreconnected s ∧
      φ '' s = C ∧ (C ∈ N₁.distinguished ↔ s ∈ {s | -R * Complex.I ∈ s ∨
        b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r}) := fun C hC => by
    rw [hNe, hLe] at hC
    rcases h.inter_nonempty_or hC with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · obtain ⟨s, hs, hsc, hsC, hsA, -⟩ := hs₁ C ⟨hC.1, h₁⟩
      refine ⟨s, fun z hz => (hs hz).1, hsc, hsC, (hNin C ⟨hLe ▸ hC.1, h₁⟩).trans (hsA.trans ?_)⟩
      exact ⟨fun hb => Or.inr ⟨hb, fun z hz => (hs hz).2⟩,
        fun hb => (hb.resolve_left fun hz => htop (hs hz).2).1⟩
    · obtain ⟨s, hs, hsc, hsC, hsA, hsB⟩ := hs₂ C ⟨hC.1, h₂⟩
      refine ⟨s, fun z hz => (hs hz).1, hsc, hsC, (hNout C h₁).trans ((hLin C ⟨hC.1, h₂⟩).trans
        (hsA.trans ?_))⟩
      exact ⟨Or.inl, fun hb => hb.resolve_right fun hb => hsB hb.2⟩
  have hcut : ∀ c ∈ M.curves, ¬ c ⊆ W := fun c hc => not_subset_piece (isCutSystem M) hφ.2.2.1 hc
  refine ⟨N₁, M₁, hLz.trans hNz, Or.inl ⟨R, a, b, r, φ, hab, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨⟨D, hD, hDW⟩, ⟨D', hD', hDW'⟩, h₁, h₂, h₃, h₄⟩ := hag
    refine ⟨⟨D, (hNc.trans hLc).symm ▸ hD, hDW⟩, ⟨D', hMc ▸ hD', hDW'⟩, ?_, ?_, ?_, ?_⟩
    · rw [hNc, hLc, hMc, h₁]
    · rw [hNp, hLp, hMp, h₂]
    · rw [hNe, hLe, hMe, h₃]
    · have key (D : Set (Set S)) (C : Set S) : C ∈ D \ seamsIn D W ↔ C ∈ D ∧ ¬ (C ∩ W).Nonempty :=
        ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
      refine Set.ext fun C => (key _ C).trans ((and_congr_left fun hC => ?_).trans (key _ C).symm)
      have := (key _ C).symm.trans ((Set.ext_iff.1 h₄ C).trans (key _ C))
      rw [and_iff_left hC, and_iff_left hC] at this
      rw [hNout C fun h' => hC (h'.mono (inter_subset_inter_right C hU₁)),
        hLout C fun h' => hC (h'.mono (inter_subset_inter_right C hU₂)), hMout C hC, this]
  · exact h.isRoundCut.isDrawnBelow hR.half_lt (isCutSystem M) hφ (by rw [hNc, hLc, h.curves])
      (by rw [hNp, hLp, h.points]; exact subset_insert _ _) hN
  · refine ⟨exists_isStandardGraph hR.half_lt hR.mem hR.pairwise, ?_, by simp, ?_, fun C hC => ?_⟩
    · rwa [hMc, hMp, sep_eq_self_iff_mem_true.2 hcut]
    · rw [hMc, image_empty, sep_eq_empty_iff_mem_false]
      exact hcut
    · rw [hMe] at hC
      have hCd := hMin C hC
      obtain ⟨w, hw, rfl⟩ := he.subset hC
      exact ⟨A w, hA.subset_lowerHalf hR hw, (hA.isArc w hw).isConnected.isPreconnected, rfl,
        hCd.trans (hA.image_eq_iff hR hφ hv hw)⟩
  · exact symm_of _ hMz

/-- **A drawn cut may be left out.**  Some marking has no cut in the chart and agrees with the given
one outside it. -/
theorem IsDrawnBelow.exists_isLowerChart {D : Set (Set ℂ)}
    (h : IsDrawnBelow N R a {sphere (b : ℂ) r} D φ) (hb : IsRoundCut R a b r) (hR : 1 / 2 < R) :
    ∃ M : Marking X, IsLowerChart M R a φ ∧
      Marking.AgreeOutside (φ '' openHoledDisc R a) N M := by
  classical
  have := X.t2Space
  have hpt := h.points_sdiff_image
  obtain ⟨-, hφ, -, hc, -⟩ := h
  rw [image_singleton] at hc
  set W := φ '' openHoledDisc R a with hW
  have hcN := hc.superset (mem_singleton _)
  have hsep : {c ∈ N.curves | ¬ c ⊆ W} = N.curves \ {φ '' sphere (b : ℂ) r} := by
    rw [← hc]
    ext c
    simp only [mem_ofPred_eq, mem_sdiff, not_and]
    exact and_congr_right fun h => (imp_iff_right h).symm
  have hC := (isCutSystem N).sdiff_singleton hcN.1
  have hφ' : IsPieceChart X (N.curves \ {φ '' sphere (b : ℂ) r})
      (N.points \ φ '' sphere (b : ℂ) r ∪ X.markedPoints) R a φ := by
    rw [← hsep, hpt]
    refine ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, fun p hp =>
      (hφ.2.2.2.2.2 hp).imp_left fun h => ⟨h, fun hpW => ?_⟩⟩
    exact (vertex_bounds hb.hole hR hp).2.2 (mem_open_of_apply_mem hφ
      (vertices_subset_holedDisc hb.hole hR hp) hpW)
  obtain ⟨G₀, D₀, hG₀⟩ := exists_isStandardGraph hR hb.hole hb.disjoint
  have hO := hC.isOpen_piece Subset.rfl hφ'.2.2.1
  obtain ⟨M, hMc, hMp, hMs⟩ := exists_marking_of_pieceStars (X := X) hC
    (fun U => if U = W then (fun s => φ '' s) '' G₀ else seamsIn N.edges U)
    (fun U => if U = W then (fun s => φ '' s) '' D₀ else seamsIn N.distinguished U) fun U hU => by
      by_cases e : U = W
      · simp only [e, if_true]
        exact Or.inl ⟨R, a, G₀, D₀, φ, hG₀, hφ', rfl, rfl, rfl⟩
      · simp only [e, if_false]
        have hd := (eq_or_disjoint hφ'.2.2.1 hU).resolve_left e
        refine (isPieceStar N ((isCutComponent_iff_of_disjoint hφ'.2.2.1 hsep hd).2 hU)).of_disjoint
          hO hd hU (fun c hc' => ?_) fun p hp => ?_
        · by_cases h' : c = φ '' sphere (b : ℂ) r
          exacts [Or.inr (h' ▸ hcN.2), Or.inl ⟨hc', h'⟩]
        · by_cases h' : p ∈ φ '' sphere (b : ℂ) r
          exacts [Or.inr (hcN.2 h'), Or.inl ⟨hp, h'⟩]
  have hMW := hMs W hφ'.2.2.1
  rw [if_pos rfl, if_pos rfl] at hMW
  have hd := isDrawnBelow_of_star hG₀ (by rwa [hMc, hMp]) hMW.1 hMW.2
  refine ⟨M, ⟨⟨hR, hb.hole, hb.disjoint⟩, by rwa [hMc, hMp], fun A hA => ?_⟩,
    agreeOutside_of_stars hφ'.2.2.1 hsep (hMc ▸ hd.sep_curves) ?_ fun U hU hUW => ?_⟩
  · obtain ⟨s, hs, hsc, hsA, -⟩ := hd.2.2.2.2 A hA
    exact ⟨s, hs, hsc, hsA⟩
  · rw [hd.points_sdiff, hMp, hpt]
  · have := hMs U hU
    simp only [hUW, if_false] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- **A drawn cut is one more cut** than in a marking which agrees outside the chart. -/
theorem IsDrawnBelow.isDrawnCut
    (h : IsDrawnBelow N R a {sphere (b : ℂ) r} {s | b - r * Complex.I ∈ s} φ)
    (hb : IsRoundCut R a b r) (hM : IsLowerChart M R a φ)
    (hag : Marking.AgreeOutside (φ '' openHoledDisc R a) N M) : IsDrawnCut R a φ b r N M := by
  obtain ⟨-, -, h₁, h₂, h₃, -⟩ := hag
  have hlow : (b - r * Complex.I : ℂ) ∈ sphere (b : ℂ) r := by simp [abs_of_pos hb.pos]
  obtain ⟨w, hw, hwb⟩ : (openHoledDisc R a ∩ ball (b : ℂ) r).Nonempty :=
    hb.openRowDisc_inner ▸ hb.isHoleRow_inner.isConnected.nonempty
  have hp := h.mem_points hlow hw (mem_ball.1 hwb).ne
  have hpt := h.points_sdiff_image
  obtain ⟨-, -, -, hc, he⟩ := h
  rw [image_singleton] at hc
  have hcN := hc.superset (mem_singleton _)
  have hW := hM.isPieceChart.2.2.1
  have hMW : ∀ p ∈ M.points, p ∉ φ '' openHoledDisc R a := fun p hp hpW =>
    let ⟨c, hc, hpc⟩ := M.points_subset hp
    (mem_region.1 (subset_region hW hpW)).2 c hc hpc
  refine ⟨hM, hb, Set.ext fun c => ⟨fun hcN => ?_, ?_⟩, Set.ext fun p => ⟨fun hpN => ?_, ?_⟩, h₃,
    fun A hA => ?_⟩
  · by_cases hcW : c ⊆ φ '' openHoledDisc R a
    exacts [Or.inl (hc.subset ⟨hcN, hcW⟩), Or.inr (h₁.subset ⟨hcN, hcW⟩).1]
  · rintro (rfl | hcM)
    exacts [hcN.1, (h₁.superset ⟨hcM, not_subset_piece (isCutSystem M) hW hcM⟩).1]
  · by_cases hpc : p ∈ φ '' sphere (b : ℂ) r
    · exact Or.inl ((N.existsUnique_point _ hcN.1).unique ⟨hpN, hpc⟩ ⟨hp, mem_image_of_mem φ hlow⟩)
    · exact Or.inr (h₂.subset (hpt.subset ⟨hpN, hpc⟩)).1
  · rintro (rfl | hpM)
    exacts [hp, (h₂.superset ⟨hpM, hMW p hpM⟩).1]
  · obtain ⟨s, hs, hsc, hsA, -⟩ := he A hA
    exact ⟨s, hs, hsc, hsA⟩

/-- **An A-move is an F-move followed by the inverse of one**, with Z-moves before, between and
after them. -/
theorem IsAMove.exists_isFMove {K K' : Marking X} (h : IsAMove K K') : ∃ N M M' N' : Marking X,
    Relation.ReflTransGen IsZMove K N ∧ IsFMove N M ∧ Relation.ReflTransGen IsZMove M M' ∧
      IsFMove N' M' ∧ Relation.ReflTransGen IsZMove N' K' := by
  obtain ⟨φ, hag, h₁, h₂⟩ := h
  have hb₁ := (isRoundCut_four (Or.inl rfl)).1
  have hb₂ := (isRoundCut_four (Or.inr rfl)).1
  have h₁' : IsDrawnBelow K 4 {-2, 0, 2} {sphere ((-1 : ℝ) : ℂ) 2}
      {s | (-1 : ℝ) - (2 : ℝ) * Complex.I ∈ s} φ := by simpa using h₁
  have h₂' : IsDrawnBelow K' 4 {-2, 0, 2} {sphere ((1 : ℝ) : ℂ) 2}
      {s | (1 : ℝ) - (2 : ℝ) * Complex.I ∈ s} φ := by simpa using h₂
  obtain ⟨M, hM, hKM⟩ := h₁'.exists_isLowerChart hb₁ (by norm_num)
  have hKM' : Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) K' M :=
    ⟨hag.2.1, hKM.2.1, hag.2.2.1.symm.trans hKM.2.2.1, hag.2.2.2.1.symm.trans hKM.2.2.2.1,
      hag.2.2.2.2.1.symm.trans hKM.2.2.2.2.1, hag.2.2.2.2.2.symm.trans hKM.2.2.2.2.2⟩
  obtain ⟨R', a', b', r', ρ, hR', hb', hρ, -, hρc, hρp, hlast⟩ :=
    exists_isRowMap_turn hM.isRowDisc hb₁ (q := 2) (by simp)
  have hab : ∀ z ∈ a', z.re < b' + r' := fun z hz => by
    rcases hlast (by simp; norm_num) (by norm_num) (by simp) z hz with h | h
    · have := (Complex.re_le_norm (z - b')).trans_lt h
      rw [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    · linarith [hb'.pos]
  obtain ⟨N₁, M₁, hN₁, hF₁, hM₁⟩ := (hρ.isDrawnCut hR' hb' hρc hρp
    (h₁'.isDrawnCut hb₁ hM hKM)).exists_isFMove_isZMove
      ((hρ.image_openHoledDisc φ).symm ▸ hKM) hab
  obtain ⟨N₂, M₂, hN₂, hF₂, hM₂⟩ := (h₂'.isDrawnCut hb₂ hM hKM').exists_isFMove_isZMove hKM'
    (by simp; norm_num)
  exact ⟨N₁, M₁, M₂, N₂, hN₁, hF₁, hM₁.trans (symm_of _ hM₂), hF₂, symm_of _ hN₂⟩

end FurtherTheorems.MaximalMarkings
