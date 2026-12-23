/-
Networks which show substitutes in one plane give one vector.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.StripMap
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.ChartVectors
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SketchColumn
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.Values
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.CouponPlane

/-!
# Substitution in a plane

A network in the slice may show straight data in the box of a plane of its sheet, as a coupon
plane shows a single rectangle.  Two networks which show substitutes in one box, and are equal
outside it, give one vector.

## Main definitions

* `FieldTheoryResults.RTDefect.ShowsSketch`: the network shows the data in the box.

## Main results

* `FieldTheoryResults.RTDefect.IsCouponPlane.showsSketch`: a coupon plane shows one rectangle.
* `FieldTheoryResults.RTDefect.fillingVector_eq_of_showsSketch`: substitutes give one vector.
-/

open CategoryTheory MonoidalCategory Set Function DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect
open DefectTQFT.FRS.Network
open RibbonGraphB (unitSquare IsSameCoupon Figure level)
open DGGPR
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {T : StraightData A}

/-- A rectangle of straight data, read from the unit square. -/
def StraightData.square (T : StraightData A) (d : T.Coupon) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((T.rect d).1.1 + ((T.rect d).1.2 - (T.rect d).1.1) * q.1,
    (T.rect d).2.1 + ((T.rect d).2.2 - (T.rect d).2.1) * q.2)

/-- The coupon `c` is the rectangle `d` of the data, read in the plane. -/
def IsSquareAt (N : Network X) (Ψ : ℝ × ℝ → X.carrier) (T : StraightData A)
    (c : Fin N.graph.coupons) (d : T.Coupon) : Prop :=
  Arrow.mk (N.colouring.coupon c) = Arrow.mk (T.morph d) ∧
    IsSameCoupon (unitSquare.domRestrict (N.plaque c))
      (unitSquare.domRestrict fun q => Ψ (T.square d q))

/-- In the box over `[0, 1]` between the heights `-1` and `2` of the plane the network shows the
data: its ribbons there are the straight ones, run upwards, and its coupons the rectangles. -/
structure ShowsSketch (N : Network X) (Ψ : ℝ × ℝ → X.carrier) (T : StraightData A) : Prop where
  /-- The ribbons in the box are straight ones. -/
  ribbon : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ columnSlice, (N.strand ρ s).1 = Ψ q →
    ∃ t : T.Ribbon, q.1 = T.place t ∧ q.2 ∈ Icc (T.levels t).1 (T.levels t).2 ∧
      N.colouring.ribbon ρ = A ∧ ∃ x > (0 : ℝ), (curveVelocity (N.strand ρ) s).1 =
        x • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ q ((0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))
  /-- The straight ribbons are there. -/
  line : ∀ t : T.Ribbon, ∀ u ∈ Icc (T.levels t).1 (T.levels t).2, u ∈ Ioo (-1 : ℝ) 2 →
    ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1, (N.strand ρ s).1 = Ψ (T.place t, u)
  /-- The rectangles are there, between the heights `0` and `1`. -/
  square : ∀ d, 0 < (T.rect d).2.1 ∧ (T.rect d).2.2 < 1 ∧ ∃ c, IsSquareAt N Ψ T c d
  /-- Other coupons keep off the box. -/
  only : ∀ c, Disjoint (N.plaque c '' unitSquare) (Ψ '' columnRect) ∨ ∃ d, IsSquareAt N Ψ T c d

/-- A plane of the sheet is a chart over the box. -/
def planeChart {Ψ : ℝ × ℝ → X.carrier} (hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ)
    (hi : Injective Ψ)
    (hp : ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      X.orientation Ψ q)
    (hint : ∀ q, Ψ q ∈ (𝓡∂ 2).interior X.carrier) : ColumnChart X where
  toFun := Ψ
  dom := univ
  isOpen_dom := isOpen_univ
  rect_subset := subset_univ _
  contMDiffOn := hs.contMDiffOn
  injOn := hi.injOn
  mapsTo_interior q _ := hint q
  positive q _ := isPositivePair_of_preservesAt (hp q)

/-- **A coupon plane shows one rectangle** with the legs as straight ribbons. -/
theorem IsCouponPlane.showsSketch {c : Fin N.graph.coupons} {l r : ℝ}
    {place : N.LegIndex c → ℝ} {Ψ : ℝ × ℝ → X.carrier} (h : IsCouponPlane N c l r place Ψ)
    {d₀ : T.Coupon} (hd : ∀ d, d = d₀) (hrect : T.rect d₀ = ((l, r), ((1 : ℝ) / 3, (2 : ℝ) / 3)))
    (hmorph : Arrow.mk (N.colouring.coupon c) = Arrow.mk (T.morph d₀))
    (e : T.Ribbon ≃ N.LegIndex c) (hplace : ∀ t, T.place t = place (e t))
    (hlev : ∀ t, T.levels t = bif (e t).1 then ((2 : ℝ) / 3, (3 : ℝ)) else (-2, 1 / 3))
    (hcol : ∀ j : N.LegIndex c, N.colouring.ribbon (legAt j).1 = A) :
    ShowsSketch N Ψ T where
  ribbon ρ s hs q hq he := by
    obtain ⟨j, rfl, h1, h2, hx⟩ := h.ribbon ρ s hs q he
    refine ⟨e.symm j, by rw [hplace, e.apply_symm_apply, h1], ?_, hcol j, hx⟩
    rw [hlev, e.apply_symm_apply]
    cases hj : j.1 <;> simp [sideHeights, hj] at h2 ⊢ <;>
      constructor <;> linarith [hq.2.1, hq.2.2]
  line t u hu _ := by
    obtain ⟨s, hs, he⟩ := h.line (e t) u (by
      rw [hlev] at hu
      cases hj : (e t).1 <;> simp [sideHeights, hj] at hu ⊢ <;> linarith [hu.1, hu.2])
    exact ⟨_, s, hs, by rw [he, hplace]⟩
  square d := by
    obtain rfl := hd d
    refine ⟨by rw [hrect]; norm_num, by rw [hrect]; norm_num, c, hmorph, ?_⟩
    refine (congrArg (IsSameCoupon _) (funext fun q => congrArg Ψ ?_)).mp h.square
    simp only [StraightData.square, rectPoint, hrect]
    exact Prod.ext (by ring) (by ring)
  only c' := by
    by_cases hc : c' = c
    · subst hc
      refine Or.inr ⟨d₀, hmorph, ?_⟩
      refine (congrArg (IsSameCoupon _) (funext fun q => congrArg Ψ ?_)).mp h.square
      simp only [StraightData.square, rectPoint, hrect]
      exact Prod.ext (by ring) (by ring)
    · exact Or.inl ((h.only c' hc).mono_right (image_subset_range _ _))

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]
  [FrobeniusObj A] in
/-- The rectangles of data between the heights `0` and `1` lie in the box. -/
theorem StraightData.square_mem_columnRect (d : T.Coupon)
    (hd : 0 < (T.rect d).2.1 ∧ (T.rect d).2.2 < 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.square d q ∈ columnRect := by
  obtain ⟨h1, h2, h3, h4⟩ := T.rect_mem d
  obtain ⟨⟨a, b⟩, a', b'⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [StraightData.square] <;>
    nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 h2.le),
      mul_le_mul_of_nonneg_left b' (sub_nonneg.2 h4.le)]

variable {D : Double X} {Γ : ColumnChart X} {δ : ℝ}

/-- **The ribbons over the box** are those of the column of the data. -/
theorem ShowsSketch.strandFigure_eq (h : ShowsSketch N Γ T)
    (hslice : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand ρ s).2 = 0)
    (hvert : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, N.framing ρ s = (0, 1)) (hδ : 0 < δ)
    (hpos : ∀ q ∈ columnSlice, 0 < D.height (Γ q)) (hw : T.sketch.IsWindow 0 1)
    (hlo : T.sketch.IsStill (-1) 0) (hhi : T.sketch.IsStill 1 2) :
    {z ∈ N.strandFigure D.height | z.1 ∈ columnMap Γ δ '' columnSlab} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ)
        (drawingColumn (T.sketch.row 0 hw.low) (T.sketch.row 1 hw.high)
          (T.sketch.diagram hw).figure)).1 := by
  have hlo' : T.sketch.IsStill (0 - (1 - 0)) 0 := by norm_num; exact hlo
  have hhi' : T.sketch.IsStill 1 (1 + (1 - 0)) := by norm_num; exact hhi
  have hp : ∀ t u, T.sketch.cubePoint 0 1 t u = (1 / 2, T.place t, u) ∧
      T.sketch.cubeSpeed 0 1 t u = (0, 0, 1) := fun t u =>
    ⟨by simp [DefectTQFT.FRS.GraphSketch.cubePoint],
      by simp [DefectTQFT.FRS.GraphSketch.cubeSpeed]⟩
  have hdom : ∀ q ∈ columnSlice, q ∈ Γ.dom := fun q hq => Γ.rect_subset (columnSlice_subset hq)
  have hlin : ∀ (q : ℝ × ℝ) (y : ℝ), Γ.diff q ((0 : ℝ), y) = y • Γ.diff q ((0 : ℝ), (1 : ℝ)) :=
    fun q y => by rw [← map_smul]; simp
  have hvel : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (curveVelocity (N.strand ρ) s).2 = 0 := fun ρ s hs =>
    curveVelocity_snd_eq_zero (N.strand_contMDiffOn ρ) hs (hslice ρ)
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨⟨ρ, s, hs, -, a, ha, b, hb, c, rfl⟩, p, hp', hpe⟩
    have hq : (N.strand ρ s).1 = Γ p.2 := (congrArg Prod.fst hpe).symm
    have hqS := snd_mem_columnSlice hp'
    have hp1 : p.1 = 1 / 2 := by
      have := (mul_eq_zero.1 ((congrArg Prod.snd hpe).trans (hslice ρ s hs))).resolve_left hδ.ne'
      linarith
    obtain ⟨t, ht1, ht2, hcol, x, hx, hv⟩ := h.ribbon ρ s hs p.2 hqS hq
    replace hv : (curveVelocity (N.strand ρ) s).1 = x • Γ.diff p.2 ((0 : ℝ), (1 : ℝ)) := hv
    refine ⟨(p, (a * x) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)),
      (b / (2 * δ)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (c * x) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)), A),
      (DefectTQFT.FRS.GraphSketch.mem_drawingColumn_diagram hw hlo' hhi').2
        ⟨hp', t, p.2.2, ht2, ⟨by linarith [hqS.2.1], by linarith [hqS.2.2]⟩, ?_⟩, ?_⟩
    · rw [(hp t _).1, (hp t _).2]
      exact ⟨a * x, mul_pos ha hx, b / (2 * δ), div_pos hb (by positivity), c * x,
        Prod.ext (Prod.ext hp1 (Prod.ext ht1 rfl)) rfl⟩
    · rw [hcol]
      refine Network.figurePoint_ext hpe ?_ ?_
      · rw [mfderiv_columnMap (hdom _ hqS)]
        refine Prod.ext ?_ ?_
        · simp [hlin _ (a * x), hv, smul_smul]
        · simp [hvel ρ s hs]
      · rw [mfderiv_columnMap (hdom _ hqS), hvert ρ s hs]
        refine Prod.ext ?_ ?_
        · simp [hlin _ (c * x), hv, smul_smul]
        · simp [hvel ρ s hs]
          field_simp
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy1, t, u, hu, hu', hc⟩ :=
      (DefectTQFT.FRS.GraphSketch.mem_drawingColumn_diagram hw hlo' hhi').1 hy
    rw [(hp t u).1, (hp t u).2] at hc
    obtain ⟨a, ha, b, hb, c, rfl⟩ := hc
    have hqS : ((T.place t, u) : ℝ × ℝ) ∈ columnSlice := snd_mem_columnSlice hy1
    obtain ⟨ρ, s, hs, he⟩ := h.line t u hu ⟨hqS.2.1, hqS.2.2⟩
    obtain ⟨-, -, -, hcol, x, hx, hv⟩ := h.ribbon ρ s hs _ hqS he
    replace hv : (curveVelocity (N.strand ρ) s).1 =
      x • Γ.diff (T.place t, u) ((0 : ℝ), (1 : ℝ)) := hv
    have hst : N.strand ρ s = columnMap Γ δ (1 / 2, T.place t, u) :=
      Prod.ext he ((hslice ρ s hs).trans (by simp [columnMap]))
    refine ⟨⟨ρ, s, hs, ?_, a / x, div_pos ha hx, 2 * δ * b, by positivity, c / x, ?_⟩,
      mem_image_of_mem _ hy1⟩
    · rw [hslice ρ s hs, he, zero_pow two_ne_zero]
      exact hpos _ hqS
    · rw [hcol]
      refine Network.figurePoint_ext hst.symm ?_ ?_
      · rw [mfderiv_columnMap (hdom _ hqS)]
        refine Prod.ext ?_ ?_
        · simp [hlin _ a, hv, smul_smul, div_mul_cancel₀ _ hx.ne']
        · simp [hvel ρ s hs]
      · rw [mfderiv_columnMap (hdom _ hqS), hvert ρ s hs]
        refine Prod.ext ?_ ?_
        · simp [hlin _ c, hv, smul_smul, div_mul_cancel₀ _ hx.ne']
        · simp [hvel ρ s hs]
          ring

/-- **The coupons over the box** are the rectangles of the data. -/
theorem ShowsSketch.couponFigure_eq (h : ShowsSketch N Γ T) (δ : ℝ) (hw : T.sketch.IsWindow 0 1) :
    {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ Γ '' columnRect} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ)
        (drawingColumn (T.sketch.row 0 hw.low) (T.sketch.row 1 hw.high)
          (T.sketch.diagram hw).figure)).2 := by
  have hmap : ∀ d, (columnMap Γ δ ∘ unitSquare.domRestrict (T.sketch.cubeSquare 0 1 d)) =
      (fun x => (x, (0 : ℝ))) ∘ unitSquare.domRestrict fun q => Γ (T.square d q) := fun d =>
    funext fun q => by
      simp [columnMap, DefectTQFT.FRS.GraphSketch.cubeSquare, StraightData.square,
        Set.domRestrict]
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨⟨c, hwc, hsame⟩, q, hq⟩
    obtain ⟨σ, hσ, -⟩ := id hsame
    have hm : N.plaque c (σ q : ℝ × ℝ) ∈ Γ '' columnRect := by
      rw [hσ q] at hq
      exact hq
    rcases h.only c with hd | ⟨d, hmor, hsq⟩
    · exact absurd hm (disjoint_left.1 hd (mem_image_of_mem _ (σ q).2))
    refine ⟨(unitSquare.domRestrict (T.sketch.cubeSquare 0 1 d), Arrow.mk (T.morph d)), ?_,
      hwc.trans hmor, ?_⟩
    · rw [DefectTQFT.FRS.GraphSketch.drawingColumn_diagram_snd]
      exact ⟨d, ⟨(h.square d).1, (h.square d).2.1⟩, rfl⟩
    · rw [hmap]
      exact ((hsq.comp_left fun x => (x, (0 : ℝ))).symm).trans hsame
  · rintro ⟨w₀, hw₀, hw2, hsame⟩
    rw [DefectTQFT.FRS.GraphSketch.drawingColumn_diagram_snd] at hw₀
    obtain ⟨d, -, rfl⟩ := hw₀
    obtain ⟨hd1, hd2, c, hmor, hsq⟩ := h.square d
    rw [hmap] at hsame
    obtain ⟨σ, hσ, -⟩ := id hsame
    set q₀ : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
    refine ⟨⟨c, hw2.trans hmor.symm, (hsq.comp_left fun x => (x, (0 : ℝ))).trans hsame⟩, q₀, ?_⟩
    rw [hσ q₀]
    exact mem_image_of_mem _ (T.square_mem_columnRect d ⟨hd1, hd2⟩ (σ q₀).2)

end

section Vectors

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {N N' : Network X}
  {T T' : StraightData A}

include hθ hd in
/-- **Substitution in a plane**: networks in the slice with vertical framing which show
substitutes in one box, and are equal outside it, give one vector. -/
theorem fillingVector_eq_of_showsSketch (Γ : ColumnChart X)
    (hsub : IsSubstitute hθ.1.2 T.sketch T'.sketch)
    (h : ShowsSketch N Γ T) (h' : ShowsSketch N' Γ T')
    (hslice : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand ρ s).2 = 0)
    (hvert : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, N.framing ρ s = (0, 1))
    (hslice' : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (N'.strand ρ s).2 = 0)
    (hvert' : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, N'.framing ρ s = (0, 1))
    (hout : Network.AgreeOn D.height N N' (Γ '' columnSlice)ᶜ)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M)
    (hM' : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  obtain ⟨δ, hδ, hmap⟩ := exists_isSpaceMap_columnMap D Γ
  obtain ⟨U, -, hΦ⟩ := hmap δ ⟨hδ, le_rfl⟩
  have hpos : ∀ q ∈ columnSlice, 0 < D.height (Γ q) := fun q hq => by
    simpa [columnMap] using (hΦ.inside (1 / 2, q) (hΦ.column_subset
      ⟨⟨⟨by norm_num, by norm_num⟩, hq.1⟩, Ioo_subset_Icc_self hq.2⟩)).2
  obtain ⟨w, w', φ, hS, hS'⟩ := hsub.value
  refine fillingVector_eq_of_sketches Z hθ hd hΦ hsub.window hsub.window' hsub.low hsub.high
    (fun d₁ hd₁ => ?_) (Γ '' columnRect) (fun p hp => mem_image_of_mem Γ ⟨hp.1.2, hp.2⟩)
    (h.strandFigure_eq hslice hvert hδ hpos _ hsub.still.1 hsub.still.2)
    (h'.strandFigure_eq hslice' hvert' hδ hpos _ hsub.still'.1 hsub.still'.2)
    (h.couponFigure_eq δ _) (h'.couponFigure_eq δ _) (fun z hz => ?_) (fun w hw => ?_) hM hM'
  · obtain ⟨_, _, h1⟩ := hS.presentedVal_eq hθ.1.2 (T.sketch.isCentred_row 0 hsub.window.low)
      (T.sketch.isCentred_row 1 hsub.window.high) hsub.window rfl rfl
      (D := T.sketch.diagram hsub.window) rfl
    obtain ⟨_, _, h2⟩ := hS'.presentedVal_eq hθ.1.2 (T.sketch.isCentred_row 0 hsub.window.low)
      (T.sketch.isCentred_row 1 hsub.window.high) hsub.window' hsub.low.symm hsub.high.symm hd₁
    rw [h1, h2]
  · have key : ∀ H : Network X, (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (H.strand ρ s).2 = 0) →
        z ∈ H.strandFigure D.height → z.1.1 ∉ Γ '' columnSlice := fun H hH hzH ⟨q, hq, e⟩ => by
      obtain ⟨ρ, s, hs, _, _, _, _, _, _, hz'⟩ := hzH
      subst hz'
      exact hz ⟨(1 / 2, q), ⟨⟨⟨by norm_num, by norm_num⟩, hq.1⟩, hq.2⟩,
        Prod.ext e (by simp [columnMap, hH ρ s hs])⟩
    have a := Set.ext_iff.1 hout.1 z
    simp only [mem_ofPred_eq, mem_compl_iff] at a
    exact ⟨fun hzH => (a.1 ⟨hzH, key N hslice hzH⟩).1,
      fun hzH => (a.2 ⟨hzH, key N' hslice' hzH⟩).1⟩
  · have a := Set.ext_iff.1 hout.2 w
    have hex : ∃ q, (w.1 q).1 ∈ (Γ '' columnSlice)ᶜ :=
      ⟨⟨(0, 0), by simp [unitSquare]⟩, fun hm =>
        hw _ (image_mono columnSlice_subset hm)⟩
    simpa only [mem_ofPred_eq, hex, and_true] using a

end Vectors

end FieldTheoryResults.RTDefect

end
