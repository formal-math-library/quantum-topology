/-
Decorated cobordisms with the colour of one coupon changed.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Parts
import Canon.Lemmas.DefectTQFT.CouponChange.Value

/-!
# The colour of one coupon in a bordism

A graph in a bordism with another morphism at one coupon has the figure of the graph with the
class of that coupon recoloured.  Gluings and parts change along with it.

## Main definitions

* `DefectTQFT.RT.cobordismWithCoupon M c f`: the cobordism with the coupon `c` coloured by `f`.

## Main results

* `DefectTQFT.RT.exists_isGluing_withCoupon`: gluings.
* `DefectTQFT.RT.exists_isPart_withCoupon`: parts.
-/

open CategoryTheory MonoidalCategory Set DGGPR RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe w w' v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' S'' : DecoratedSurface C}

/-- The graph with the coupon `c` coloured by `f`. -/
def graphWithCoupon {W : BordismB S.surface S'.surface} (T : CobordismGraph W)
    (c : Fin T.diagram.graph.coupons)
    (f : T.diagram.graph.baseColour T.diagram.colouring.ribbon c false ⟶
      T.diagram.graph.baseColour T.diagram.colouring.ribbon c true) : CobordismGraph W :=
  { T with diagram := withCoupon T.diagram c f }

/-- The cobordism with the coupon `c` of its graph coloured by `f`. -/
def cobordismWithCoupon (M : DecoratedCobordism S S') (c : Fin M.graph.diagram.graph.coupons)
    (f : M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c false ⟶
      M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c true) :
    DecoratedCobordism S S' :=
  { M with graph := graphWithCoupon M.graph c f }

section Figure

variable {W : BordismB S.surface S'.surface} (T : CobordismGraph W)
  (c : Fin T.diagram.graph.coupons)
  (f : T.diagram.graph.baseColour T.diagram.colouring.ribbon c false ⟶
    T.diagram.graph.baseColour T.diagram.colouring.ribbon c true)

theorem figure_fst_graphWithCoupon : (graphWithCoupon T c f).figure.1 = T.figure.1 := by
  ext z
  rw [CobordismGraph.mem_figure_fst_iff, CobordismGraph.mem_figure_fst_iff]
  rfl

/-- The points of a coupon are in the domain of the chart. -/
theorem plaque_mem_nhd (q : unitSquare) : T.diagram.plaque c q ∈ T.nhd :=
  T.support_subset_nhd
    ⟨Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, rfl⟩), T.diagram.plaque_mem_openCube c q.1 q.2⟩

theorem nhd_nonempty (c : Fin T.diagram.graph.coupons) : T.nhd.Nonempty :=
  ⟨_, plaque_mem_nhd T c ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩

/-- The image of the coupon `c` in the bordism. -/
def couponImage : Set W.carrier :=
  T.chart (nhd_nonempty T c) '' range (unitSquare.domRestrict (T.diagram.plaque c))

/-- The image of a coupon is not empty, and interior. -/
theorem exists_mem_couponImage : ∃ x ∈ couponImage T c, ∀ y, x ≠ W.outEnd y :=
  ⟨_, mem_image_of_mem _ (mem_range_self
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩),
    fun y => T.chart_ne_outEnd _ (plaque_mem_nhd T c _) y⟩

theorem figure_snd_graphWithCoupon :
    (graphWithCoupon T c f).figure.2 =
      recolourSquare (couponImage T c) (Arrow.mk f) '' T.figure.2 := by
  have key : ∀ (h : T.nhd.Nonempty) (c' : Fin T.diagram.graph.coupons) (z : unitSquare → W.carrier),
      IsSameCoupon (T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c')) z →
        (range z = couponImage T c ↔ range (unitSquare.domRestrict (T.diagram.plaque c')) =
          range (unitSquare.domRestrict (T.diagram.plaque c))) := fun h c' z hs => by
    rw [hs.range_eq, range_comp, couponImage]
    exact (T.injOn_chart h).image_eq_image_iff
      (range_subset_iff.2 (plaque_mem_nhd T c')) (range_subset_iff.2 (plaque_mem_nhd T c))
  ext z
  rw [CobordismGraph.mem_figure_snd_iff]
  constructor
  · rintro ⟨h, w, hw, harr, hs⟩
    obtain ⟨w₀, ⟨c', rfl⟩, rfl⟩ := (figure_snd_withCoupon T.diagram c f).subset hw
    rw [recolourSquare_fst] at hs
    refine ⟨(z.1, Arrow.mk (T.diagram.colouring.coupon c')),
      (T.mem_figure_snd_iff _).2 ⟨h, _, ⟨c', rfl⟩, rfl, hs⟩, ?_⟩
    simp only [recolourSquare, key h c' z.1 hs] at harr ⊢
    split_ifs at harr ⊢ <;> exact Prod.ext rfl harr.symm
  · rintro ⟨z₀, hz₀, rfl⟩
    obtain ⟨h, _, ⟨c', rfl⟩, harr, hs⟩ := (T.mem_figure_snd_iff z₀).1 hz₀
    refine ⟨h, recolourSquare (range (unitSquare.domRestrict (T.diagram.plaque c))) (Arrow.mk f)
      (unitSquare.domRestrict (T.diagram.plaque c'), Arrow.mk (T.diagram.colouring.coupon c')),
      (figure_snd_withCoupon T.diagram c f).superset (mem_image_of_mem _ ⟨c', rfl⟩), ?_,
      by rwa [recolourSquare_fst, recolourSquare_fst]⟩
    simp only [recolourSquare, key h c' z₀.1 hs]
    split_ifs <;> [rfl; exact harr]

/-- A coupon of the figure is the image of a coupon of the drawing. -/
theorem exists_coupon_of_mem {z : (unitSquare → W.carrier) × Arrow C} (hz : z ∈ T.figure.2) :
    ∃ c, Arrow.mk (T.diagram.colouring.coupon c) = z.2 ∧ couponImage T c = range z.1 := by
  obtain ⟨h, _, ⟨c, rfl⟩, harr, hs⟩ := (T.mem_figure_snd_iff z).1 hz
  exact ⟨c, harr.symm, ((hs.range_eq).trans (range_comp _ _)).symm⟩

/-- A coupon of the drawing gives one of the figure. -/
theorem exists_mem_figure_snd : ∃ z ∈ T.figure.2,
    z.2 = Arrow.mk (T.diagram.colouring.coupon c) ∧ range z.1 = couponImage T c :=
  ⟨(T.chart (nhd_nonempty T c) ∘ unitSquare.domRestrict (T.diagram.plaque c), _),
    (T.mem_figure_snd_iff _).2 ⟨nhd_nonempty T c, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩, rfl,
    by rw [couponImage, range_comp]⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Recolouring commutes with the image under an injective map. -/
theorem map_snd_recolourSquare {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {j : X → Y} (hj : Function.Injective j)
    (K : Set X) (g : Arrow C) {F F' : BordismFigure C X} (h : F'.2 = recolourSquare K g '' F.2) :
    (F'.map j).2 = recolourSquare (j '' K) g '' (F.map j).2 := by
  show (fun w => (j ∘ w.1, w.2)) '' F'.2 = _ '' ((fun w => (j ∘ w.1, w.2)) '' F.2)
  rw [h, image_image, image_image]
  exact image_congr fun z _ => (recolourSquare_map j g fun e => hj.image_injective e).symm

end Figure

section Image

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Recolouring commutes with the image of a figure of space under a map which tells the square
`K` from the others. -/
theorem image_snd_recolourSquare (I : ModelWithCorners ℝ E H) (ψ : ℝ × ℝ × ℝ → M)
    {K : Set (ℝ × ℝ × ℝ)} (g : Arrow C) {F F' : Figure C}
    (hinj : ∀ z ∈ F.2, ψ '' range z.1 = ψ '' K → range z.1 = K)
    (h : F'.2 = recolourSquare K g '' F.2) :
    (Figure.image I ψ F').2 = recolourSquare (ψ '' K) g '' (Figure.image I ψ F).2 := by
  have key : ∀ z ∈ F.2, ∀ w : unitSquare → M, IsSameCoupon (ψ ∘ z.1) w →
      (range w = ψ '' K ↔ range z.1 = K) := fun z hz w hs => by
    rw [hs.range_eq, range_comp]
    exact ⟨hinj z hz, congrArg _⟩
  ext ⟨w, arr⟩
  constructor
  · rintro ⟨z', hz', harr, hs⟩
    obtain ⟨z, hz, rfl⟩ := h.subset hz'
    rw [recolourSquare_fst] at hs
    refine ⟨(w, z.2), ⟨z, hz, rfl, hs⟩, ?_⟩
    simp only [recolourSquare, key z hz w hs] at harr ⊢
    split_ifs at harr ⊢ <;> exact Prod.ext rfl harr.symm
  · rintro ⟨w₀, ⟨z, hz, harr, hs⟩, he⟩
    have hw : w₀.1 = w := (recolourSquare_fst _ g w₀).symm.trans (congrArg Prod.fst he)
    refine ⟨recolourSquare K g z, h.superset (mem_image_of_mem _ hz), ?_,
      by rw [recolourSquare_fst]; exact hw ▸ hs⟩
    have he' := congrArg Prod.snd he
    simp only [recolourSquare, key z hz w₀.1 hs] at he' ⊢
    split_ifs at he' ⊢ <;> [exact he'.symm; exact he'.symm.trans harr]

end Image

section Family

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] {ι : Type w'} [Fintype ι]
  {t : ι → k}

/-- **Gluings of a cobordism with a changed coupon.** -/
theorem exists_isGluing_withCoupon {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
    {V : DecoratedCobordism S S''} (h : M.IsGluing N V) (c : Fin M.graph.diagram.graph.coupons)
    {f : ι → (M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c false ⟶
      M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c true)}
    (hf : ∑ a, t a • f a = 0) :
    ∃ (cV : Fin V.graph.diagram.graph.coupons)
      (fV : ι → (V.graph.diagram.graph.baseColour V.graph.diagram.colouring.ribbon cV false ⟶
        V.graph.diagram.graph.baseColour V.graph.diagram.colouring.ribbon cV true)),
      ∑ a, t a • fV a = 0 ∧
        ∀ a, (cobordismWithCoupon M c (f a)).IsGluing N (cobordismWithCoupon V cV (fV a)) := by
  obtain ⟨j₁, j₂, hg, hs, h1, h2, β, hβ, hw⟩ := h
  obtain ⟨z, hz, hzc, hzr⟩ := exists_mem_figure_snd M.graph c
  obtain ⟨cV, harr, himg⟩ := exists_coupon_of_mem V.graph (z := (j₁ ∘ z.1, z.2))
    (h2.superset (Or.inl ⟨z, hz, rfl⟩))
  obtain ⟨fV, hfV, hlin⟩ := exists_castFamily (k := k) (harr.trans hzc) f
  rw [range_comp, hzr] at himg
  refine ⟨cV, fV, hlin t hf, fun a => ⟨j₁, j₂, hg, hs, ?_, ?_, β, hβ, hw⟩⟩
  · show {z ∈ (graphWithCoupon V.graph cV (fV a)).figure.1 | _} = _ ∪ _
    rw [figure_fst_graphWithCoupon]
    refine h1.trans (congrArg (· ∪ _) ?_)
    show _ = _ '' (graphWithCoupon M.graph c (f a)).figure.1
    rw [figure_fst_graphWithCoupon]
    rfl
  · show (graphWithCoupon V.graph cV (fV a)).figure.2 = _ ∪ _
    rw [figure_snd_graphWithCoupon, himg, hfV a, h2, image_union]
    refine congrArg₂ (· ∪ ·) (map_snd_recolourSquare hg.injective_left _ _
      (figure_snd_graphWithCoupon M.graph c (f a))).symm (recolourSquare_image_eq_self _ ?_)
    rintro _ ⟨w, -, rfl⟩ e
    obtain ⟨x, hx, hne⟩ := exists_mem_couponImage M.graph c
    obtain ⟨q, hq⟩ := e.superset (mem_image_of_mem j₁ hx)
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 hq.symm
    exact hne y hy

end Family

section Parts

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] {ι : Type w'} [Fintype ι]
  {t : ι → k}
  {V P Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}

/-- **The parts of a closed cobordism with a changed coupon.** -/
theorem exists_isPart_withCoupon {j : P.toBordismB.carrier → V.toBordismB.carrier}
    {jQ : Q.toBordismB.carrier → V.toBordismB.carrier} (hP : V.IsPart P j) (hQ : V.IsPart Q jQ)
    (hcompl : range jQ = (range j)ᶜ) (c : Fin V.graph.diagram.graph.coupons)
    (hc : couponImage V.graph c ⊆ range j)
    {f : ι → (V.graph.diagram.graph.baseColour V.graph.diagram.colouring.ribbon c false ⟶
      V.graph.diagram.graph.baseColour V.graph.diagram.colouring.ribbon c true)}
    (hf : ∑ a, t a • f a = 0) :
    ∃ (cP : Fin P.graph.diagram.graph.coupons)
      (fP : ι → (P.graph.diagram.graph.baseColour P.graph.diagram.colouring.ribbon cP false ⟶
        P.graph.diagram.graph.baseColour P.graph.diagram.colouring.ribbon cP true)),
      ∑ a, t a • fP a = 0 ∧ ∀ a,
        (cobordismWithCoupon V c (f a)).IsPart (cobordismWithCoupon P cP (fP a)) j ∧
          (cobordismWithCoupon V c (f a)).IsPart Q jQ := by
  obtain ⟨z, hz, hzc, hzr⟩ := exists_mem_figure_snd V.graph c
  obtain ⟨z₀, hz₀, rfl⟩ := (congrArg Prod.snd hP.figure).subset
    (show z ∈ (V.graph.figure.part (range j)).2 from ⟨hz, fun q => hc (hzr ▸ mem_range_self q)⟩)
  obtain ⟨cP, harr, himg⟩ := exists_coupon_of_mem P.graph hz₀
  obtain ⟨fP, hfP, hlin⟩ := exists_castFamily (k := k) (harr.trans hzc) f
  rw [range_comp, ← himg] at hzr
  have hpart : ∀ a (U : Set V.toBordismB.carrier),
      ((graphWithCoupon V.graph c (f a)).figure.part U).2 =
        recolourSquare (couponImage V.graph c) (Arrow.mk (f a)) '' (V.graph.figure.part U).2 := by
    intro a U
    refine Subset.antisymm ?_ ?_
    · rintro w ⟨hw, hwU⟩
      obtain ⟨w₀, hw₀, rfl⟩ := (figure_snd_graphWithCoupon V.graph c (f a)).subset hw
      exact ⟨w₀, ⟨hw₀, fun q => by simpa [recolourSquare_fst] using hwU q⟩, rfl⟩
    · rintro _ ⟨w₀, ⟨hw₀, hwU⟩, rfl⟩
      exact ⟨(figure_snd_graphWithCoupon V.graph c (f a)).superset (mem_image_of_mem _ hw₀),
        fun q => by simpa [recolourSquare_fst] using hwU q⟩
  refine ⟨cP, fP, hlin t hf, fun a => ⟨⟨hP.isLocalDiffeomorph, hP.injective, hP.preserves, ?_⟩,
    ⟨hQ.isLocalDiffeomorph, hQ.injective, hQ.preserves, ?_⟩⟩⟩
  · refine Prod.ext ?_ ?_
    · show {z ∈ (graphWithCoupon V.graph c (f a)).figure.1 | _} =
        _ '' (graphWithCoupon P.graph cP (fP a)).figure.1
      rw [figure_fst_graphWithCoupon, figure_fst_graphWithCoupon]
      exact congrArg Prod.fst hP.figure
    · refine (hpart a _).trans ?_
      refine (congrArg (_ '' ·) (congrArg Prod.snd hP.figure)).trans ?_
      rw [← hzr, ← hfP a]
      exact (map_snd_recolourSquare hP.injective _ _
        (figure_snd_graphWithCoupon P.graph cP (fP a))).symm
  · refine Prod.ext ?_ ?_
    · show {z ∈ (graphWithCoupon V.graph c (f a)).figure.1 | _} = _
      rw [figure_fst_graphWithCoupon]
      exact congrArg Prod.fst hQ.figure
    · refine (hpart a _).trans (Eq.trans ?_ (congrArg Prod.snd hQ.figure))
      refine recolourSquare_image_eq_self _ fun w hw e => ?_
      obtain ⟨x, hx, -⟩ := exists_mem_couponImage V.graph c
      obtain ⟨q, rfl⟩ := e.superset hx
      exact (hcompl.subset (hw.2 q)) (hc hx)

end Parts

end DefectTQFT.RT

end
