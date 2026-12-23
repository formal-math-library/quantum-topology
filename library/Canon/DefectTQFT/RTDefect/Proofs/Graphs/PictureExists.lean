/-
Every wall model has a picture.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureSplit
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.StraightNetworks
import Canon.Lemmas.DGGPR.LawsHold.FigureSeam
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.Operations.Gluing

/-!
# Pictures exist

The figure of straight networks is split by a cut into graphs of two pieces, which are glued to a
graph with this figure away from the seams.  A cut at smaller depths has other seams, so the
glued graph has this figure everywhere.

## Main results

* `FieldTheoryResults.RTDefect.exists_graph_of_isPictureBy`: a straight figure of networks is that of a
  graph.
* `FieldTheoryResults.RTDefect.exists_isPicture`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  {M : WallModel k P P' V}

/-- A figure straight below a depth is straight below every smaller one. -/
theorem IsStraightAtEnds.mono {G : BordismFigure C V.carrier} {c c' : ℝ}
    (h : IsStraightAtEnds M G c) (hc' : 0 < c') (hle : c' ≤ c) : IsStraightAtEnds M G c' := by
  have hsub : endZone V (Iio c') ⊆ endZone V (Iio c) :=
    union_subset_union (image_mono fun q hq => LT.lt.trans_le hq hle)
      (image_mono fun q hq => LT.lt.trans_le hq hle)
  refine ⟨hc', fun b u hu => h.band_eq b u (hu.trans_le hle), ?_,
    fun w hw => (h.coupon_disjoint w hw).mono_right hsub⟩
  have hiff : ∀ b, ∀ v ∈ Ioo 0 c, (endLine P P' V b v ∈ endZone V (Iio c') ↔ v ∈ Iio c') :=
    fun b v hv => by
      refine ⟨fun hm => ?_, fun hv' => ?_⟩
      · rcases b with i | i <;> rcases hm with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
        · cases V.injective_inCollar e
          simpa [halfLineCoord_mk_of_nonneg hv.1.le] using hq
        · exact absurd e.symm (V.inCollar_ne_outCollar _ _)
        · exact absurd e (V.inCollar_ne_outCollar _ _)
        · cases V.injective_outCollar e
          simpa [halfLineCoord_mk_of_nonneg hv.1.le] using hq
      · have hv'' : halfLineCoord (halfLineMk v) ∈ Iio c' := by
          rwa [halfLineCoord_mk_of_nonneg hv.1.le]
        rcases b with i | i
        exacts [Or.inl ⟨_, hv'', rfl⟩, Or.inr ⟨_, hv'', rfl⟩]
  refine Eq.trans (b := {z ∈ {z ∈ G.1 | z.1 ∈ endZone V (Iio c)} | z.1 ∈ endZone V (Iio c')})
    (Set.ext fun z => ⟨fun hz => ⟨⟨hz.1, hsub hz.2⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩) ?_
  rw [h.figure_eq]
  ext z
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨b, hb⟩, hz⟩
    have := (sep_curveFigure (hiff b)).subset ⟨hb, hz⟩
    obtain ⟨v, hv, hrest⟩ := this
    exact ⟨b, v, ⟨hv.1.1, hv.2⟩, hrest⟩
  · rintro ⟨b, v, hv, hrest⟩
    have := (sep_curveFigure (hiff b)).symm.subset
      (show z ∈ curveFigure (𝓡∂ (2 + 1)) (endLine P P' V b) (endFrame P P' V b)
        (M.algebra (M.owner b)).obj (Ioo 0 c ∩ Iio c') from
          ⟨v, ⟨⟨hv.1, hv.2.trans_le hle⟩, hv.2⟩, hrest⟩)
    exact ⟨⟨b, this.1⟩, this.2⟩

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A graph joined from a split figure has this figure outside the finitely many seam points,
which are points both of the graph and of the figure. -/
theorem exists_graph_of_isSplit {R L R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
    {Φ : BordismFigure C W.carrier}
    {E : BordismB R.surface L.surface} {Cc : BordismB L.surface R'.surface}
    {T : CobordismGraph (S := R) (S' := L) E} {T₂ : CobordismGraph (S := L) (S' := R') Cc}
    {J : E.carrier → W.carrier} {j₂ : Cc.carrier → W.carrier}
    (hgl : BordismB.IsGluing E Cc W J j₂)
    (hl : (T.figure.map J).1 = {z ∈ Φ.1 | z.1 ∉ range j₂})
    (hr : (T₂.figure.map j₂).1 = {z ∈ Φ.1 | z.1 ∉ range J})
    (hc : Φ.2 = (T.figure.map J).2 ∪ (T₂.figure.map j₂).2)
    (hseam : Sigma.fst '' Φ.1 ∩ (range J ∩ range j₂) =
      (J ∘ E.outEnd) '' (MarkedPoint.pt '' L.marks)) :
    ∃ G : CobordismGraph (S := R) (S' := R') W, G.figure.2 = Φ.2 ∧
      (J ∘ E.outEnd) '' (MarkedPoint.pt '' L.marks) ⊆ G.support ∧
      {z ∈ G.figure.1 | z.1 ∉ (J ∘ E.outEnd) '' (MarkedPoint.pt '' L.marks)} =
        {z ∈ Φ.1 | z.1 ∉ (J ∘ E.outEnd) '' (MarkedPoint.pt '' L.marks)} := by
  obtain ⟨A⟩ := Gluing.exists_seams hgl T T₂
  have hS := A.support_graph hgl
  refine ⟨A.graph hgl, (A.figure_graph_snd hgl).trans hc.symm, ?_, ?_⟩
  · rw [hS]
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inl ⟨E.outEnd y, (T.outEnd_mem_support_iff y).2 hy, rfl⟩
  have hover : range J ∩ range j₂ ⊆ range (J ∘ E.outEnd) := by
    rintro _ ⟨⟨w, rfl⟩, z, hz⟩
    obtain ⟨y, rfl, -⟩ := (hgl.eq_iff _ _).1 hz.symm
    exact ⟨y, rfl⟩
  have hseamJ : range (J ∘ E.outEnd) ⊆ range J ∩ range j₂ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨mem_range_self _, Cc.inEnd y, ((hgl.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩
  have hfig : {z ∈ (A.graph hgl).figure.1 | z.1 ∉ range (J ∘ E.outEnd)} =
      {z ∈ Φ.1 | z.1 ∉ range (J ∘ E.outEnd)} := by
    rw [A.figure_graph_fst hgl, hl, hr]
    ext z
    constructor
    · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
      exacts [⟨hz, fun hs => h (hseamJ hs).2⟩, ⟨hz, fun hs => h (hseamJ hs).1⟩]
    · rintro ⟨hz, hs⟩
      by_cases h : z.1 ∈ range j₂
      exacts [Or.inr ⟨hz, fun h' => hs (hover ⟨h', h⟩)⟩, Or.inl ⟨hz, h⟩]
  ext z
  constructor
  · rintro ⟨hz, hzF⟩
    refine ⟨(hfig.subset ⟨hz, fun hs => hzF ?_⟩).1, hzF⟩
    exact DecoratedCobordism.fst_mem_of_mem_range_seam (M₁ := ⟨E, T, 0⟩) (M₂ := ⟨Cc, T₂, 0⟩)
      hgl (A.graph hgl) hS hz hs
  · rintro ⟨hz, hzF⟩
    refine ⟨(hfig.symm.subset ⟨hz, fun hs => hzF ?_⟩).1, hzF⟩
    exact hseam.subset ⟨mem_image_of_mem _ hz, hseamJ hs⟩

/-- **A straight figure of networks is that of a graph.** -/
theorem exists_graph_of_isPictureBy {Φ : BordismFigure C V.carrier}
    {D : ∀ a, Double (M.sheet a)} {N : ∀ a, Network (M.sheet a)} {c₀ : ℝ}
    (hP : IsPictureBy M Φ D N) (hG : IsStraightAtEnds M Φ c₀) :
    ∃ G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V, G.figure = Φ := by
  obtain ⟨L, E, Cc, J, j₂, T, -, T₂, m, hm, hgl, h, -, hdepth, -⟩ :=
    exists_pictureSplit hP hP hG hG
  obtain ⟨m', hm', hm'c, hm'm⟩ : ∃ m' : ℝ, 0 < m' ∧ m' ≤ c₀ ∧ m' ≤ m :=
    ⟨min m c₀, lt_min hm hG.pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨L', E', Cc', J', j₂', T', -, T₂', m₂, hm₂, hgl', h', -, hdepth', -⟩ :=
    exists_pictureSplit hP hP (hG.mono hm' hm'c) (hG.mono hm' hm'c)
  obtain ⟨G, hG2, hGsupp, hfig⟩ :=
    exists_graph_of_isSplit (R := P.marked true) (L := L) (R' := P'.marked false)
      (W := V) hgl h.fst_left h.fst_right h.snd_eq h.seam
  obtain ⟨G', -, hG'supp, hfig'⟩ :=
    exists_graph_of_isSplit (R := P.marked true) (L := L') (R' := P'.marked false)
      (W := V) hgl' h'.fst_left h'.fst_right h'.snd_eq h'.seam
  set F₁ := (J ∘ E.outEnd) '' (MarkedPoint.pt '' L.marks)
  set F₂ := (J' ∘ E'.outEnd) '' (MarkedPoint.pt '' L'.marks)
  have hd : Disjoint F₁ F₂ := disjoint_left.2 fun x hx hx' => by
    obtain ⟨b, v, hv, rfl⟩ := hdepth x hx
    obtain ⟨b', v', hv', e⟩ := hdepth' _ hx'
    have hv₀ : 0 ≤ v' := hm₂.le.trans hv'.1
    obtain ⟨rfl, hu, -, -⟩ := eq_of_endCollar_eq hG
      (by rw [halfLineCoord_mk_of_nonneg (hm.le.trans hv.1)]; exact hv.2)
      (by rw [halfLineCoord_mk_of_nonneg hv₀]; exact hv'.2.trans_le hm'c) e
    have := congrArg halfLineCoord hu
    rw [halfLineCoord_mk_of_nonneg (hm.le.trans hv.1), halfLineCoord_mk_of_nonneg hv₀] at this
    linarith [hv.1, hv'.2]
  have hoff : {z ∈ G.figure.1 | z.1 ∉ F₁ ∪ F₂} = {z ∈ G'.figure.1 | z.1 ∉ F₁ ∪ F₂} := by
    ext z
    constructor
    · rintro ⟨hz, hzF⟩
      exact ⟨(hfig'.symm.subset
        ⟨(hfig.subset ⟨hz, fun h => hzF (Or.inl h)⟩).1, fun h => hzF (Or.inr h)⟩).1, hzF⟩
    · rintro ⟨hz, hzF⟩
      exact ⟨(hfig.symm.subset
        ⟨(hfig'.subset ⟨hz, fun h => hzF (Or.inr h)⟩).1, fun h => hzF (Or.inl h)⟩).1, hzF⟩
  have hΦ : ∀ {L : DecoratedSurface C} {X : Type} {J : X → V.carrier} {j : Set V.carrier}
      {f : L.surface.carrier → V.carrier}, Sigma.fst '' Φ.1 ∩ (range J ∩ j) =
        f '' (MarkedPoint.pt '' L.marks) → f '' (MarkedPoint.pt '' L.marks) ⊆ Sigma.fst '' Φ.1 :=
    fun h => h.symm.subset.trans inter_subset_left
  have hmem : ∀ {H : CobordismGraph (S := P.marked true) (S' := P'.marked false) V}
      {F F' : Set V.carrier}, Disjoint F F' → F ⊆ Sigma.fst '' Φ.1 →
      {z ∈ H.figure.1 | z.1 ∉ F'} = {z ∈ Φ.1 | z.1 ∉ F'} → F ⊆ H.support := by
    intro H F F' hFF hF he x hx
    obtain ⟨z, hz, rfl⟩ := hF hx
    exact (H.fst_mem_of_mem_figure
      (he.symm.subset ⟨hz, fun h => disjoint_left.1 hFF hx h⟩).1).1
  have hfin : (F₁ ∪ F₂).Finite :=
    ((L.finite_marks.image _).image _).union ((L'.finite_marks.image _).image _)
  have heq : G.figure.1 = G'.figure.1 :=
    (G.figure_fst_subset G' hfin
      (fun x hx => hx.2.elim (fun hx => hmem hd (hΦ h.seam) hfig' hx) fun h => hG'supp h)
      (hoff.subset.trans fun _ hz => hz.1)).antisymm
    (G'.figure_fst_subset G hfin
      (fun x hx => hx.2.elim (fun h => hGsupp h) fun hx => hmem hd.symm (hΦ h'.seam) hfig hx)
      (hoff.symm.subset.trans fun _ hz => hz.1))
  refine ⟨G, Prod.ext ?_ hG2⟩
  ext z
  by_cases hz : z.1 ∈ F₁
  · rw [heq]
    have hz' : z.1 ∉ F₂ := disjoint_left.1 hd hz
    exact ⟨fun h => (hfig'.subset ⟨h, hz'⟩).1, fun h => (hfig'.symm.subset ⟨h, hz'⟩).1⟩
  · exact ⟨fun h => (hfig.subset ⟨h, hz⟩).1, fun h => (hfig.symm.subset ⟨h, hz⟩).1⟩

/-- **Every wall model has a picture.** -/
theorem exists_isPicture (M : WallModel k P P' V) : ∃ G, M.IsPicture G := by
  obtain ⟨D, N, c₀, hF, hP, hG⟩ := exists_straightNetworks M
  obtain ⟨G, hΦ⟩ := exists_graph_of_isPictureBy hP hG
  exact ⟨G, D, N, hF, hΦ⟩

end FieldTheoryResults.RTDefect

end
