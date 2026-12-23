/-
The figures of the fills of a glued model.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionEnds
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionSeam

/-!
# The figures of the fills

Below a depth at which the second graph is straight a fill by squeezed bubbles shows, off the
marks at the seam, the two graphs and between them the bubbles: of the second graph only the legs
over the marks reach into that depth, and the segments replace them.

## Main results

* `FieldTheoryResults.RTDefect.IsModelUnion.pushFigure_seamPart`: the bubble over one circle.
* `FieldTheoryResults.RTDefect.placedFigure_fill`: the figures of the fills.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect
open RibbonGraphB (unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] in
/-- The figure over a smaller set of parameters is smaller. -/
theorem sliceFigure_mono {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {f : ℝ → X} {v : ℝ → EuclideanSpace ℝ (Fin 2)} {col : C} {J J' : Set ℝ} (h : J ⊆ J') :
    sliceFigure f v col J ⊆ sliceFigure f v col J' :=
  fun _ ⟨s, hs, hz⟩ => ⟨s, h hs, hz⟩

/-- **The figure of a leg over a common circle**: the leg without its start. -/
theorem SeamPieces.ribbonFigure_leg {A : C} [FrobeniusObj A] {Y : WorldSheet k A}
    {S : SeamPieces Y} (B : SeamBands S) (l : S.Seam) (s : Bool) :
    S.ribbonFigure (S.union.own l s) (S.leg l s) =
      sliceFigure (S.legCurve l s) (coreVel (S.legCurve l s)) A (Ioc 0 1) := by
  rw [ribbonFigure, S.colour_leg]
  refine congrArg (sliceFigure (S.legCurve l s) (coreVel (S.legCurve l s)) A) (Set.ext fun u => ?_)
  constructor
  · rintro ⟨hu, hi⟩
    refine ⟨hu.1.lt_of_ne fun h0 => ?_, hu.2⟩
    subst h0
    obtain ⟨τ, u₃, h3, -, -, -, h0, -, hl⟩ := B.leg_line l s
    have e : S.union.map _ ((S.net _).strand (S.leg l s) 0).1 =
        S.union.map _ (S.union.rim l s 1) := by
      rw [hl 0 ⟨le_rfl, h3.le⟩, h0, mul_zero, B.band_zero l s]
    exact S.ne_rim_of_interior hi l s 1
      (S.union.eq_of_map_eq (p := ⟨_, _⟩) (q := ⟨_, _⟩) e (S.ne_rim_of_interior hi)).symm
  · intro hu
    exact ⟨Ioc_subset_Icc_self hu,
      ((S.isFRS _).2.1.1 (S.leg l s) (isPlanar_of_isEmpty _)).2 u hu⟩

variable {θ : 𝟭 C ≅ 𝟭 C} {S S' S'' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {Q : CircleModel θ S'} {R : CircleModel θ S''}
  {V : BordismB S.surface S'.surface} {V' : BordismB S'.surface S''.surface}
  {X : BordismB S.surface S''.surface} {j₁ : V.carrier → X.carrier}
  {j₂ : V'.carrier → X.carrier} {N : WallModel k P R X}

/-- A figure on a sheet carried into the bordism by its bicollar. -/
abbrev sheetPush (N : WallModel k P R X) (a : Fin N.count)
    (F : Set (Σ x : (N.sheet a).carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)) :
    Set (Σ x : X.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (N.band a) F

/-- A point of the image of a figure in a slice is the image of a point of its core. -/
theorem fst_mem_of_mem_sheetPush {a : Fin N.count} {f : ℝ → (N.sheet a).carrier}
    {v : ℝ → EuclideanSpace ℝ (Fin 2)} {col : C} {J : Set ℝ}
    {z : Σ x : X.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ sheetPush N a (sliceFigure f v col J)) :
    ∃ s ∈ J, z.1 = N.band a (f s, 0) := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨s, hs, e⟩ := fst_mem_of_mem_sliceFigure hw
  exact ⟨s, hs, congrArg (N.band a) e⟩

variable {U : ∀ a, SeamPieces (N.sheet a)} {B : ∀ a, SeamBands (U a)}
  {circle : ∀ a, (U a).Seam → Fin Q.count} {side : ∀ a, (U a).Index → Bool}

/-- The ribbons of a side other than the legs over common circles. -/
abbrev keptFigure (N : WallModel k P R X) (U : ∀ a, SeamPieces (N.sheet a))
    (side : ∀ a, (U a).Index → Bool) (a : Fin N.count) (s : Bool) :
    Set (Σ x : X.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  ⋃ i ∈ {i | side a i = s}, ⋃ r ∈ (range ((U a).slotRibbon i))ᶜ,
    sheetPush N a ((U a).ribbonFigure i r)

namespace IsModelUnion

section Figures

variable {G : BordismFigure C V.carrier} {G' : BordismFigure C V'.carrier}
  (h : IsModelUnion j₁ j₂ N U B circle side G G')
include h

/-- **The figure of a side**: its ribbons and the legs over the common circles. -/
theorem pieceFigure_fst (s : Bool) :
    (pieceFigure N U side s).1 = ⋃ a, (keptFigure N U side a s ∪
      ⋃ l, sheetPush N a (sliceFigure ((U a).legCurve l s) (coreVel ((U a).legCurve l s))
        (N.algebra a).obj (Ioc 0 1))) := by
  simp only [pieceFigure, Prod.fst_iSup, iSup_eq_iUnion]
  refine iUnion_congr fun a => ?_
  have hi : ∀ i, (placedFigure (fun p => N.band a ((U a).union.map i p.1, p.2))
      ((U a).double i).height ((U a).net i)).1 =
        ⋃ r, sheetPush N a ((U a).ribbonFigure i r) := fun i => by
    show pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1))
      (N.band a ∘ Prod.map ((U a).union.map i) id) _ = _
    rw [← pushFigure_pushFigure (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun z _ => (((U a).smooth i _).mdifferentiableAt (by simp)).prodMap' mdifferentiableAt_id)
      (fun z _ => (N.isLocalDiffeomorph_band a).contMDiff.mdifferentiableAt (by simp)),
      (U a).strandFigure_net, pushFigure, image_iUnion]
    rfl
  simp only [hi]
  ext z
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨⟨i, hside⟩, r, hz⟩
    by_cases hr : r ∈ range ((U a).slotRibbon i)
    · obtain ⟨l, s', e⟩ := (U a).mem_range_slotRibbon.1 hr
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
      obtain rfl := eq_of_heq e
      obtain rfl : s' = s := (h.own a l s').symm.trans hside
      exact Or.inr ⟨l, by rwa [SeamPieces.ribbonFigure_leg (B a)] at hz⟩
    · exact Or.inl ⟨i, hside, r, hr, hz⟩
  · rintro (⟨i, hside, r, -, hz⟩ | ⟨l, hz⟩)
    · exact ⟨⟨i, hside⟩, r, hz⟩
    · exact ⟨⟨_, h.own a l s⟩, (U a).leg l s, by rwa [SeamPieces.ribbonFigure_leg (B a)]⟩

variable (hgl : BordismB.IsGluing V V' X j₁ j₂) {η : ℝ} {φ : ℝ → ℝ}
include hgl

/-- The band along a seam is the squeezed collar over its annulus. -/
theorem isSqueezedBand (a : Fin N.count) (l : (U a).Seam)
    (hp : IsBandProfile (B a).width η φ) :
    IsSqueezedBand (Q := Q) (N.band a) j₂ ((B a).band l) (circle a l) (B a).width η φ where
  profile := hp
  regular := (B a).regular l
  band_eq t z r ht := by
    rw [h.band_eq a l t z r
      (abs_lt.2 ⟨by linarith [ht.1, (B a).width_pos], ht.2.trans_lt hp.lt⟩),
      hgl.bicollar_of_nonneg ht.1]
  mdifferentiable_band := (N.isLocalDiffeomorph_band a).contMDiff.mdifferentiable (by simp)
  mdifferentiable_map := hgl.contMDiff_right.mdifferentiable (by simp)

/-- **The bubble over one circle** in the coordinates of its seam. -/
theorem pushFigure_seamPart {a : Fin N.count} {l : (U a).Seam} {F : SeamFill (U a)}
    (hp : IsBandProfile (B a).width η φ) (hF : IsBubbleFill F (B a) φ η) :
    pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j₂ ∘ collarInsert V' φ)
        (seamPart Q (circle a l) (bubbleContent (Q.algebra (circle a l)).obj)).1 =
      sheetPush N a (⋃ r, F.bubbleFigure l r) ∪
        ⋃ s, sheetPush N a (sliceFigure (squeezedFlip ((B a).band l) φ s)
          (curveVel (𝓡∂ 2) (squeezedFlip ((B a).band l) φ s)) (N.algebra a).obj
          (Ico (seamAngle (bubbleSlot (sideSlot s) 1)) 1)) := by
  have hA : (Q.algebra (circle a l)).obj = (N.algebra a).obj :=
    congrArg WallAlgebra.obj (h.algebra_eq a l).symm
  have hS := h.isSqueezedBand hgl a l hp
  set c := circle a l
  set T := bubbleContent (Q.algebra c).obj
  have hinner : ∀ r : InnerRibbon T bubbleLegs,
      pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j₂ ∘ collarInsert V' φ)
          (curveFigure (𝓡∂ (2 + 1)) (seamCurve Q c T r.1) (seamFraming Q c T r.1)
            (Q.algebra c).obj (seamTimes Q c T r.1)) =
        sheetPush N a (sliceFigure
          (fun x => (B a).band l (φ (seamHeight (T.place r.1)), Circle.exp x))
          (curveVel (𝓡∂ 2)
            fun x => (B a).band l (φ (seamHeight (T.place r.1)), Circle.exp x))
          (N.algebra a).obj
          (Icc (seamAngle (T.levels r.1).1) (seamAngle (T.levels r.1).2))) := by
    rintro ⟨r, hr⟩
    have hn : ¬ 1 < (T.levels r).2 := by
      cases r
      all_goals first
        | exact absurd ⟨0, rfl⟩ hr
        | exact absurd ⟨1, rfl⟩ hr
        | norm_num [T]
    have hh : seamHeight (T.place r) ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨h0, h1⟩ := seamHeight_mem (Ioo_subset_Icc_self (T.place_mem r))
      exact ⟨by linarith, by linarith⟩
    have e1 : seamCurve Q c T r = fun x => bandPoint Q c (seamHeight (T.place r), x, 0) := by
      funext x
      simp [seamCurve, seamCurveHeight, seamCurveTurn, hn]
    have e2 : seamFraming Q c T r = fun x => bandFrame Q c (seamHeight (T.place r)) x := by
      funext x
      simp [seamFraming, seamCurveHeight, seamCurveTurn, hn]
    rw [seamTimes, if_neg hn, e1, e2]
    exact (hS.pushFigure_curve (H := fun _ => seamHeight (T.place r)) (W := fun x => x) _
      fun x _ => ⟨hh, differentiableAt_const _, differentiableAt_id⟩).trans
        (congrArg (fun col => sheetPush N a (sliceFigure _ _ col _)) hA)
  have hleg : ∀ s, pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j₂ ∘ collarInsert V' φ)
        (curveFigure (𝓡∂ (2 + 1)) (seamCurve Q c T (bubbleLegs (sideSlot s)))
          (seamFraming Q c T (bubbleLegs (sideSlot s))) (Q.algebra c).obj
          (seamTimes Q c T (bubbleLegs (sideSlot s)))) =
      sheetPush N a (sliceFigure (squeezedFlip ((B a).band l) φ s)
        (curveVel (𝓡∂ 2) (squeezedFlip ((B a).band l) φ s)) (N.algebra a).obj
        (Ico (seamAngle (bubbleSlot (sideSlot s) 1)) 1)) := fun s => by
    have hth : 1 < (T.levels (bubbleLegs (sideSlot s))).2 := by
      cases s <;> norm_num [T, sideSlot, bubbleLegs]
    have hside : seamSide (T.place (bubbleLegs (sideSlot s))) = s := by
      cases s <;> norm_num [T, seamSide, sideSlot, bubbleLegs]
    have hlo : (T.levels (bubbleLegs (sideSlot s))).1 = bubbleSlot (sideSlot s) 1 := by
      cases s <;> norm_num [T, sideSlot, bubbleLegs, bubbleSlot]
    obtain ⟨e1, e2⟩ := seamCurve_of_through Q (a := c) (T := T) hth
    rw [seamTimes, if_pos hth, e1, e2, hside, hlo]
    exact (hS.pushFigure_curve (H := flipHeight s) (W := flipTurn) _ fun x hx =>
      ⟨flipHeight_mem_Ioo s hx.2, (contDiffAt_flipHeight s hx.2.le).differentiableAt (by simp),
        contDiff_flipTurn.differentiable (by simp) x⟩).trans
        (congrArg (fun col => sheetPush N a (sliceFigure _ _ col _)) hA)
  rw [hF.bubbleFigure_eq hp l]
  show pushFigure _ _ _ (⋃ r : BubbleRibbon, _) = _
  rw [pushFigure, image_iUnion, sheetPush, pushFigure, image_iUnion]
  refine Subset.antisymm (iUnion_subset fun r => ?_) (union_subset (iUnion_subset fun r => ?_)
    (iUnion_subset fun s => ?_))
  · by_cases hr : r ∈ range bubbleLegs
    · obtain ⟨j, rfl⟩ := hr
      obtain ⟨s, rfl⟩ := exists_sideSlot j
      exact Subset.trans (hleg s).subset ((subset_iUnion (fun s => sheetPush N a (sliceFigure
        (squeezedFlip ((B a).band l) φ s) (curveVel (𝓡∂ 2) (squeezedFlip ((B a).band l) φ s))
        (N.algebra a).obj (Ico (seamAngle (bubbleSlot (sideSlot s) 1)) 1))) s).trans
          subset_union_right)
    · exact Subset.trans (hinner ⟨r, hr⟩).subset (Subset.trans
        (subset_iUnion_of_subset ⟨r, hr⟩ (Subset.refl _)) subset_union_left)
  · exact Subset.trans (hinner r).superset (subset_iUnion_of_subset r.1 (Subset.refl _))
  · exact Subset.trans (hleg s).superset
      (subset_iUnion_of_subset (bubbleLegs (sideSlot s)) (Subset.refl _))

/-- **The coupons over one circle** in the coordinates of its seam. -/
theorem image_seamPart {a : Fin N.count} {l : (U a).Seam} {F : SeamFill (U a)}
    (hp : IsBandProfile (B a).width η φ) (hF : IsBubbleFill F (B a) φ η) :
    (fun w => ((j₂ ∘ collarInsert V' φ) ∘ w.1, w.2)) ''
        (seamPart Q (circle a l) (bubbleContent (Q.algebra (circle a l)).obj)).2 =
      ⋃ c, {w : (unitSquare → X.carrier) × Arrow C | w.2 = (F.bubble l).morph c ∧
        IsSameCoupon (fun q => N.band a ((F.bubble l).plaque c (q : ℝ × ℝ), (0 : ℝ))) w.1} := by
  have hS := h.isSqueezedBand hgl a l hp
  obtain ⟨e, he⟩ := hF.coupon l
  set c := circle a l
  set T := bubbleContent (Q.algebra c).obj
  set H : BubbleCoupon → ℝ × ℝ → ℝ := fun i q =>
    seamHeight ((T.rect i).1.1 + q.1 * ((T.rect i).1.2 - (T.rect i).1.1))
  set W : BubbleCoupon → ℝ × ℝ → ℝ := fun i q =>
    seamAngle ((T.rect i).2.1 + q.2 * ((T.rect i).2.2 - (T.rect i).2.1))
  have hH : ∀ i, ∀ q ∈ unitSquare, H i q ∈ Icc (0 : ℝ) 1 := fun i q hq => by
    obtain ⟨h0, h1, h2, -⟩ := T.rect_mem i
    obtain ⟨⟨q0, q1⟩, -⟩ := hq
    obtain ⟨a0, a1⟩ := seamHeight_mem
      (p := (T.rect i).1.1 + q.1 * ((T.rect i).1.2 - (T.rect i).1.1))
      ⟨by nlinarith, by nlinarith⟩
    exact ⟨le_trans (by norm_num) a0, le_trans a1 (by norm_num)⟩
  have hsq : ∀ i : BubbleCoupon, unitSquare.domRestrict (seamSquare Q c T i) =
      fun q : unitSquare => bandPoint Q c (H i q, W i q, 0) := fun i => by
    funext q
    show bandPoint Q c (seamBox (T.sketch.cubeSquare 0 1 i q)) = _
    refine congrArg (bandPoint Q c) ?_
    simp only [seamBox, GraphSketch.cubeSquare, H, W, sub_zero, div_one]
    refine Prod.ext (congrArg seamHeight ?_) (Prod.ext (congrArg seamAngle ?_) ?_)
    · show (T.rect i).1.1 + _ = _
      ring
    · show (T.rect i).2.1 + _ = _
      ring
    · norm_num
  have hmorph : ∀ i, Arrow.mk (T.morph i) = Arrow.mk ((bubbleContent (N.algebra a).obj).morph i) :=
    fun i => congrArg (fun w : WallAlgebra θ => Arrow.mk ((bubbleContent w.obj).morph i))
      (h.algebra_eq a l).symm
  show _ '' {w | ∃ i : BubbleCoupon, _} = _
  rw [ofPred_exists, image_iUnion, ← e.surjective.iUnion_comp]
  refine iUnion_congr fun i => ?_
  rw [hsq, hS.image_isSameCoupon (Arrow.mk (T.morph (e i))) (hH (e i))]
  obtain ⟨hm, hq⟩ := he i
  rw [hm, hmorph]
  refine congrArg (fun f => {w : (unitSquare → X.carrier) × Arrow C |
    w.2 = Arrow.mk ((bubbleContent (N.algebra a).obj).morph (e i)) ∧ IsSameCoupon f w.1})
    (funext fun q => ?_)
  rw [hq q q.2]
  rfl

/-- **The coupons of the fills** are those of the two sides and of the bubbles. -/
theorem snd_placedFigure_fill {η : ℝ} {φ : ℝ → ℝ} (hp : ∀ a, IsBandProfile (B a).width η φ)
    {F : ∀ a, SeamFill (U a)} (hF : ∀ a, IsBubbleFill (F a) (B a) φ η)
    (D : ∀ a, Double (N.sheet a)) :
    (⨆ a, placedFigure (N.band a) (D a).height (F a).network).2 =
      (G.map j₁).2 ∪ ((seamFigure Q fun c => bubbleContent (Q.algebra c).obj).map
        (j₂ ∘ collarInsert V' φ)).2 ∪ (G'.map j₂).2 := by
  rw [h.left, h.right, pieceFigure, pieceFigure]
  show _ = _ ∪ _ '' (⋃ c, _) ∪ _
  rw [image_iUnion, ← h.circle_bijective.2.iUnion_comp, iUnion_sigma]
  simp only [h.image_seamPart hgl (hp _) (hF _)]
  simp only [Prod.snd_iSup, iSup_eq_iUnion]
  simp only [placedFigure, (F _).image_couponFigure_network]
  ext w
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨a, ⟨i, hw'⟩ | hw'⟩
    · cases hi : side a i
      · exact Or.inl (Or.inl ⟨a, ⟨i, hi⟩, hw'⟩)
      · exact Or.inr ⟨a, ⟨i, hi⟩, hw'⟩
    · exact Or.inl (Or.inr ⟨a, hw'⟩)
  · rintro ((⟨a, i, hw'⟩ | ⟨a, hw'⟩) | ⟨a, i, hw'⟩)
    · exact ⟨a, Or.inl ⟨i.1, hw'⟩⟩
    · exact ⟨a, Or.inr hw'⟩
    · exact ⟨a, Or.inl ⟨i.1, hw'⟩⟩

end Figures

section Depth

variable {G : BordismFigure C V.carrier}
  {G' : CobordismGraph (S := Q.marked true) (S' := R.marked false) V'}
  (h : IsModelUnion j₁ j₂ N U B circle side G G'.figure)
  (hgl : BordismB.IsGluing V V' X j₁ j₂) {M' : WallModel k Q R V'} {c₂ η : ℝ}
  (hG' : IsStraightAtEnds M' G'.figure c₂) (hηc : η < c₂) (hw : ∀ a, η < (B a).width)
  {φ : ℝ → ℝ} {F : ∀ a, SeamFill (U a)} (hF : ∀ a, IsBubbleFill (F a) (B a) φ η)
include h hgl hG' hηc hw hF

/-- **Near the seam the second side has only the legs** over the marks. -/
theorem exists_of_mem_collar {a : Fin N.count} {i : (U a).Index}
    {r : Fin ((U a).net i).graph.ribbons}
    {z : Σ x : X.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hi : side a i = true) (hz : z ∈ sheetPush N a ((U a).ribbonFigure i r))
    (hzone : z.1 ∈ j₂ '' (V'.inCollar '' {q | halfLineCoord q.1 ≤ η})) :
    ∃ l, (⟨(U a).union.own l true, (U a).leg l true⟩ :
        Σ i, Fin ((U a).net i).graph.ribbons) = ⟨i, r⟩ ∧
      ∃ t ∈ Icc 0 η, z.1 = N.band a ((B a).band l (t, 1), 0) := by
  have hmem : z ∈ (G'.figure.map j₂).1 := by
    rw [h.right, h.pieceFigure_fst]
    refine mem_iUnion.2 ⟨a, ?_⟩
    by_cases hr : r ∈ range ((U a).slotRibbon i)
    · obtain ⟨l, s', e⟩ := (U a).mem_range_slotRibbon.1 hr
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
      obtain rfl := eq_of_heq e
      obtain rfl : s' = true := (h.own a l s').symm.trans hi
      exact Or.inr (mem_iUnion.2 ⟨l, by rwa [SeamPieces.ribbonFigure_leg (B a)] at hz⟩)
    · exact Or.inl (mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨r, hr, hz⟩⟩)
  obtain ⟨z₀, hz₀, e₀⟩ := hmem
  have hz0 : j₂ z₀.1 = z.1 := congrArg Sigma.fst e₀
  obtain ⟨_, ⟨q, hq, rfl⟩, hqz⟩ := hzone
  have hq0 : V'.inCollar q = z₀.1 := hgl.injective_right (hqz.trans hz0.symm)
  obtain ⟨c, hc⟩ := mem_iUnion.1
    (hG'.sep_inCollar.le ⟨hz₀, q, lt_of_le_of_lt hq hηc, hq0⟩)
  obtain ⟨v, hv, ev⟩ := fst_mem_of_mem_curveFigure hc
  have hvη : v ≤ η := by
    have := V'.injective_inCollar (hq0.trans ev :
      V'.inCollar q = V'.inCollar (halfLineMk v, Q.annulus c (1, 0)))
    rw [← halfLineCoord_mk_of_nonneg hv.1.le, ← show q.1 = halfLineMk v from congrArg Prod.fst this]
    exact hq
  obtain ⟨⟨a', l⟩, rfl⟩ := h.circle_bijective.2 c
  have hband : z.1 = N.band a' ((B a').band l (v, 1), 0) := by
    rw [h.band_eq a' l v 1 0 (abs_lt.2 ⟨by linarith [hv.1, (B a').width_pos],
      hvη.trans_lt (hw a')⟩), hgl.bicollar_of_nonneg hv.1.le, ← hz0, ev]
    rfl
  obtain ⟨u, ⟨hu, hint⟩, eu⟩ := fst_mem_of_mem_sheetPush hz
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (N.injective_band
    (a₁ := ⟨a, ((U a).imageCore i r u, 0)⟩) (a₂ := ⟨a', ((B a').band l (v, 1), 0)⟩)
    (eu.symm.trans hband))
  refine ⟨l, ?_, v, ⟨hv.1.le, hvη⟩, hband⟩
  obtain ⟨τ, u₀, hleg, -⟩ := (hF a).seg l true
  obtain ⟨u', hu', eu'⟩ := intermediate_value_Icc hleg.pos.le hleg.smooth_coord.continuousOn
    (show v ∈ Icc (τ 0) (τ u₀) from
      ⟨by rw [hleg.coord_zero]; exact hv.1.le, hvη.trans hleg.band_lt.le⟩)
  have hu1 : u' ∈ Icc (0 : ℝ) 1 := ⟨hu'.1, hu'.2.trans hleg.le_one⟩
  have hrim : (U a).imageCore i r u = (B a).band l (v, 1) := congrArg Prod.fst (eq_of_heq e)
  have hmap : (U a).union.map i (((U a).net i).strand r u).1 =
      (U a).union.map _ (((U a).net _).strand ((U a).leg l true) u').1 := by
    refine Eq.trans hrim ((hleg.line u' hu').trans ?_).symm
    rw [eu', seamSign, if_pos rfl, one_mul]
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 ((U a).union.eq_of_map_eq (p := ⟨_, _⟩) (q := ⟨_, _⟩)
    hmap ((U a).ne_rim_of_interior hint))
  have hp := (U a).isPlacedPiece ((U a).union.own l true)
  obtain ⟨rfl, -⟩ := ((U a).net _).strand_injective r ((U a).leg l true) u hu u' hu1
    (Prod.ext (eq_of_heq e') ((hp.slice r u hu).trans (hp.slice _ u' hu1).symm))
  rfl

end Depth

end IsModelUnion

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- The part of an image off the image of a set. -/
theorem map_sep_notMem {Y Y' : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y'] {f : Y → Y'} (hf : Injective f)
    (G : BordismFigure C Y) (K : Set Y) :
    (BordismFigure.map f ({z ∈ G.1 | z.1 ∉ K}, G.2)).1 =
      {z ∈ (G.map f).1 | z.1 ∉ f '' K} := by
  ext z
  constructor
  · rintro ⟨z₀, ⟨hz₀, hn⟩, rfl⟩
    exact ⟨⟨z₀, hz₀, rfl⟩, fun hm => hn (hf.mem_set_image.1 hm)⟩
  · rintro ⟨⟨z₀, hz₀, rfl⟩, hn⟩
    exact ⟨z₀, ⟨hz₀, fun hm => hn (mem_image_of_mem f hm)⟩, rfl⟩

/-- **The figures of the fills of a glued model**: off the marks at the seam the two graphs and
the bubbles between them, with all their coupons, and the marks are points of the figure. -/
theorem placedFigure_fill (hgl : BordismB.IsGluing V V' X j₁ j₂)
    {G : CobordismGraph (S := P.marked true) (S' := Q.marked false) V}
    {G' : CobordismGraph (S := Q.marked true) (S' := R.marked false) V'}
    (h : IsModelUnion j₁ j₂ N U B circle side G.figure G'.figure) {M' : WallModel k Q R V'}
    {c₂ η : ℝ} (hG' : IsStraightAtEnds M' G'.figure c₂) (hη : 0 < η) (hηc : η < c₂)
    (hw : ∀ a, η < (B a).width) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = η) (F : ∀ a, SeamFill (U a))
    (hF : ∀ a, IsBubbleFill (F a) (B a) φ η) (D : ∀ a, Double (N.sheet a)) :
    {z ∈ (⨆ a, placedFigure (N.band a) (D a).height (F a).network).1 |
        z.1 ∉ flipMarks Q j₁ j₂ η} = (flipPieces Q j₁ j₂ G G' η φ).1 ∧
      (⨆ a, placedFigure (N.band a) (D a).height (F a).network).2 =
        (flipPieces Q j₁ j₂ G G' η φ).2 ∧
      flipMarks Q j₁ j₂ η ⊆
        Sigma.fst '' (⨆ a, placedFigure (N.band a) (D a).height (F a).network).1 := by
  classical
  have hp : ∀ a, IsBandProfile (B a).width η φ := fun a => ⟨hη, hw a, hφ, hφ0, hφ1, hφd⟩
  set Φ := ⨆ a, placedFigure (N.band a) (D a).height (F a).network
  choose τ u₀ u₁ m hleg hu₁ hτ hm hmark hout hseg using
    fun a l s => (hF a).exists_segFigure_split (hp a) l s
  set bubbles : Fin N.count → Set _ := fun a => ⋃ l, (sheetPush N a (⋃ r, (F a).bubbleFigure l r) ∪
    ⋃ s, sheetPush N a (sliceFigure (squeezedFlip ((B a).band l) φ s)
      (curveVel (𝓡∂ 2) (squeezedFlip ((B a).band l) φ s)) (N.algebra a).obj
      (Ico (seamAngle (bubbleSlot (sideSlot s) 1)) 1))) with hbub
  set ends : Fin N.count → Bool → Set _ := fun a s => ⋃ l, sheetPush N a
    (sliceFigure ((F a).seg l s) (coreVel ((F a).seg l s)) (N.algebra a).obj {m a l s}) with hends
  set legs : Fin N.count → Bool → Set _ := fun a s => ⋃ l, sheetPush N a
    (sliceFigure ((U a).legCurve l s) (coreVel ((U a).legCurve l s)) (N.algebra a).obj
      (Ioc (u₁ a l s) 1)) with hlegs
  set Z : Set X.carrier := j₂ '' (V'.inCollar '' {q | halfLineCoord q.1 ≤ η})
  -- the figure of the fill
  have hΦ : ∀ z, z ∈ Φ.1 ↔ ∃ a, (∃ s, z ∈ keptFigure N U side a s) ∨ z ∈ bubbles a ∨
      ∃ s, z ∈ ends a s ∨ z ∈ legs a s := fun z => by
    show z ∈ (⨆ a, placedFigure (N.band a) (D a).height (F a).network).1 ↔ _
    simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
    refine exists_congr fun a => ?_
    show z ∈ sheetPush N a ((F a).network.strandFigure (D a).height) ↔ _
    rw [(F a).strandFigure_network]
    simp only [hseg, hbub, hends, hlegs, sheetPush, pushFigure, image_union, image_iUnion,
      mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (⟨i, r, hr, hz⟩ | ⟨l, hz⟩ | ⟨l, s, hz | hz | hz⟩)
      · exact Or.inl ⟨_, i, rfl, r, hr, hz⟩
      · exact Or.inr (Or.inl ⟨l, Or.inl hz⟩)
      · exact Or.inr (Or.inl ⟨l, Or.inr ⟨s, hz⟩⟩)
      · exact Or.inr (Or.inr ⟨s, Or.inl ⟨l, hz⟩⟩)
      · exact Or.inr (Or.inr ⟨s, Or.inr ⟨l, hz⟩⟩)
    · rintro (⟨s, i, -, r, hr, hz⟩ | ⟨l, hz | ⟨s, hz⟩⟩ | ⟨s, ⟨l, hz⟩ | ⟨l, hz⟩⟩)
      · exact Or.inl ⟨i, r, hr, hz⟩
      · exact Or.inr (Or.inl ⟨l, hz⟩)
      · exact Or.inr (Or.inr ⟨l, s, Or.inl hz⟩)
      · exact Or.inr (Or.inr ⟨l, s, Or.inr (Or.inl hz)⟩)
      · exact Or.inr (Or.inr ⟨l, s, Or.inr (Or.inr hz)⟩)
  -- the marks
  have hband : ∀ a l t z, t ∈ Icc 0 η → N.band a ((B a).band l (t, z), 0) =
      j₂ (V'.inCollar (halfLineMk t, Q.annulus (circle a l) (z, 0))) :=
    fun a l t z ht => (h.isSqueezedBand hgl a l (hp a)).band_eq t z 0 ht
  have hlim : ∀ s, seamLimit s η ∈ Icc 0 η := fun s => by cases s <;> simp [seamLimit, hη.le]
  have hmarks : ∀ {x}, x ∈ flipMarks Q j₁ j₂ η → ∃ (a : Fin N.count) (l : (U a).Seam) (s : Bool),
      x = N.band a ((B a).band l (seamLimit s η, 1), 0) := by
    rintro x (⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩) <;>
      obtain ⟨⟨a, l⟩, rfl⟩ := h.circle_bijective.2 c
    · refine ⟨a, l, false, ?_⟩
      rw [hband a l _ _ (hlim false)]
      exact (hgl.eq_iff _ _).2 ⟨_, rfl, rfl⟩
    · refine ⟨a, l, true, ?_⟩
      rw [hband a l _ _ (hlim true)]
      rfl
  have hmem : ∀ a l s, N.band a ((B a).band l (seamLimit s η, 1), 0) ∈
      flipMarks Q j₁ j₂ η := fun a l s => by
    cases s
    · refine Or.inl ⟨_, ⟨_, ⟨circle a l, rfl⟩, rfl⟩, ?_⟩
      rw [hband a l _ _ (hlim false)]
      exact (hgl.eq_iff _ _).2 ⟨_, rfl, rfl⟩
    · refine Or.inr ⟨_, ⟨_, ⟨circle a l, rfl⟩, rfl⟩, ?_⟩
      rw [hband a l _ _ (hlim true)]
      rfl
  have hcoord : ∀ {t t' : ℝ} {y y' : S'.surface.carrier}, 0 ≤ t → 0 ≤ t' →
      j₂ (V'.inCollar (halfLineMk t, y)) = j₂ (V'.inCollar (halfLineMk t', y')) → t = t' :=
    fun {t t' y y'} ht ht' e => by
      have := congrArg (fun p : EuclideanHalfSpace 1 × S'.surface.carrier => halfLineCoord p.1)
        (V'.injective_inCollar (hgl.injective_right e))
      simpa only [halfLineCoord_mk_of_nonneg ht, halfLineCoord_mk_of_nonneg ht'] using this
  have hseamOff : ∀ {x a l t z}, x = N.band a ((B a).band l (t, z), 0) → t ∈ Ioo 0 η →
      x ∉ flipMarks Q j₁ j₂ η := fun {x a l t z} ex ht hx => by
    obtain ⟨a', l', s, e⟩ := hmarks hx
    rw [ex, hband a l t z (Ioo_subset_Icc_self ht), hband a' l' _ _ (hlim s)] at e
    have := hcoord ht.1.le (hlim s).1 e
    cases s <;> simp [seamLimit] at this <;> linarith [ht.1, ht.2]
  have hmarksZ : ∀ {x}, x ∈ flipMarks Q j₁ j₂ η → x ∈ Z := fun {x} hx => by
    obtain ⟨a, l, s, rfl⟩ := hmarks hx
    rw [hband a l _ _ (hlim s)]
    refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
    show halfLineCoord (halfLineMk _) ≤ η
    rw [halfLineCoord_mk_of_nonneg (hlim s).1]
    exact (hlim s).2
  -- the parts
  have hfalse : ∀ a l, u₁ a l false = 0 := fun a l =>
    (SeamJoin.strictMonoOn_legCoord (hleg a l false)).injOn
      ⟨(hu₁ a l false).1, (hu₁ a l false).2.le⟩ ⟨le_rfl, (hleg a l false).pos.le⟩
      ((hτ a l false).trans (hleg a l false).coord_zero.symm)
  have hleft : (G.figure.map j₁).1 = ⋃ a, (keptFigure N U side a false ∪ legs a false) := by
    rw [h.left, h.pieceFigure_fst]
    simp only [hlegs, hfalse]
  have hright : (BordismFigure.map j₂
      ({z ∈ G'.figure.1 | z.1 ∉ V'.inCollar '' {q | halfLineCoord q.1 ≤ η}}, G'.figure.2)).1 =
        ⋃ a, (keptFigure N U side a true ∪ legs a true) := by
    rw [map_sep_notMem hgl.injective_right, h.right, h.pieceFigure_fst]
    refine Set.ext fun z => ⟨fun ⟨hz, hn⟩ => ?_, fun hz => ?_⟩
    · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
      refine mem_iUnion.2 ⟨a, hz.imp_right fun hz => ?_⟩
      obtain ⟨l, hz⟩ := mem_iUnion.1 hz
      refine mem_iUnion.2 ⟨l, ?_⟩
      obtain ⟨w, ⟨u, hu, hw'⟩, rfl⟩ := hz
      refine ⟨w, ⟨u, ⟨lt_of_not_ge fun hle => hn ?_, hu.2⟩, hw'⟩, rfl⟩
      have hu0 : u ∈ Icc 0 (u₀ a l true) := ⟨hu.1.le, hle.trans (hu₁ a l true).2.le⟩
      have hmono := (SeamJoin.strictMonoOn_legCoord (hleg a l true)).monotoneOn
      have h0 : 0 ≤ τ a l true u := by
        rw [← (hleg a l true).coord_zero]
        exact hmono ⟨le_rfl, (hleg a l true).pos.le⟩ hu0 hu.1.le
      have h1 : τ a l true u ≤ η := by
        refine (hmono hu0 ⟨(hu₁ a l true).1, (hu₁ a l true).2.le⟩ hle).trans ?_
        rw [hτ, seamLimit, if_pos rfl]
      obtain ⟨-, -, -, -, -, -, rfl⟩ := hw'
      refine ⟨_, ⟨(halfLineMk (τ a l true u), Q.annulus (circle a l) (1, 0)), ?_, rfl⟩, ?_⟩
      · show halfLineCoord (halfLineMk _) ≤ η
        rw [halfLineCoord_mk_of_nonneg h0]
        exact h1
      · show _ = N.band a ((U a).legCurve l true u, 0)
        rw [(hleg a l true).line u hu0, seamSign, if_pos rfl, one_mul, hband a l _ _ ⟨h0, h1⟩]
    · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
      rcases hz with hz | hz
      · refine ⟨mem_iUnion.2 ⟨a, Or.inl hz⟩, fun hn => ?_⟩
        obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
        obtain ⟨r, hr, hz⟩ := mem_iUnion₂.1 hz
        obtain ⟨l, e, -⟩ := h.exists_of_mem_collar hgl hG' hηc hw hF hi hz hn
        exact hr ((U a).mem_range_slotRibbon.2 ⟨l, true, e⟩)
      · obtain ⟨l, hz⟩ := mem_iUnion.1 hz
        have hsub : Ioc (u₁ a l true) 1 ⊆ Ioc 0 1 := Ioc_subset_Ioc_left (hu₁ a l true).1
        have hz' := image_mono (sliceFigure_mono hsub) hz
        refine ⟨mem_iUnion.2 ⟨a, Or.inr (mem_iUnion.2 ⟨l, hz'⟩)⟩, fun hn => ?_⟩
        obtain ⟨l', e, t, ht, ez⟩ := h.exists_of_mem_collar hgl hG' hηc hw hF
          (i := (U a).union.own l true) (r := (U a).leg l true) (h.own a l true)
          (by rw [SeamPieces.ribbonFigure_leg (B a)]; exact hz') hn
        obtain rfl := ((U a).leg_injective e).1
        obtain ⟨u, hu, eu⟩ := fst_mem_of_mem_sheetPush hz
        have := eq_of_heq (Sigma.mk.inj_iff.1 (N.injective_band
          (a₁ := ⟨a, ((U a).legCurve l' true u, 0)⟩) (a₂ := ⟨a, ((B a).band l' (t, 1), 0)⟩)
          (eu.symm.trans ez))).2
        exact hout a l' true u hu ⟨(t, 1), ⟨ht, mem_univ _⟩, (congrArg Prod.fst this).symm⟩
  have hmid : ((seamFigure Q fun c => bubbleContent (Q.algebra c).obj).map
      (j₂ ∘ collarInsert V' φ)).1 = ⋃ a, bubbles a := by
    show pushFigure _ _ _ (⋃ c, _) = _
    rw [pushFigure, image_iUnion, ← h.circle_bijective.2.iUnion_comp, iUnion_sigma]
    exact iUnion_congr fun a => iUnion_congr fun l => h.pushFigure_seamPart hgl (hp a) (hF a)
  refine ⟨?_, ?_, ?_⟩
  · show _ = (G.figure.map j₁).1 ∪ _ ∪ _
    rw [hleft, hmid, hright]
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      obtain ⟨a, ⟨s, hz⟩ | hz | ⟨s, hz | hz⟩⟩ := (hΦ z).1 hz
      · cases s
        · exact Or.inl (Or.inl (mem_iUnion.2 ⟨a, Or.inl hz⟩))
        · exact Or.inr (mem_iUnion.2 ⟨a, Or.inl hz⟩)
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨a, hz⟩))
      · obtain ⟨l, hz⟩ := mem_iUnion.1 hz
        obtain ⟨_, rfl, e⟩ := fst_mem_of_mem_sheetPush hz
        rw [e, hmark] at hn
        exact absurd (hmem a l s) hn
      · cases s
        · exact Or.inl (Or.inl (mem_iUnion.2 ⟨a, Or.inr hz⟩))
        · exact Or.inr (mem_iUnion.2 ⟨a, Or.inr hz⟩)
    · rintro ((hz | hz) | hz)
      · refine ⟨?_, fun hx => ?_⟩
        · obtain ⟨a, hz | hz⟩ := mem_iUnion.1 hz
          · exact (hΦ z).2 ⟨a, Or.inl ⟨_, hz⟩⟩
          · exact (hΦ z).2 ⟨a, Or.inr (Or.inr ⟨_, Or.inr hz⟩)⟩
        · rw [← hleft] at hz
          obtain ⟨z₀, hz₀, rfl⟩ := hz
          obtain ⟨_, -, e⟩ := hmarksZ hx
          obtain ⟨y, hy, -⟩ := (hgl.eq_iff _ _).1 e.symm
          exact (G.fst_mem_of_mem_figure hz₀).2.2
            ⟨(halfLineMk 0, y), (halfLine_coord_eq_zero_iff _).2 rfl, hy.symm⟩
      · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
        refine ⟨(hΦ z).2 ⟨a, Or.inr (Or.inl hz)⟩, ?_⟩
        obtain ⟨l, hz | hz⟩ := mem_iUnion.1 hz
        · rw [(hF a).bubbleFigure_eq (hp a), sheetPush, pushFigure, image_iUnion] at hz
          obtain ⟨r, hz⟩ := mem_iUnion.1 hz
          obtain ⟨x, -, e⟩ := fst_mem_of_mem_sheetPush hz
          refine hseamOff e ?_
          obtain ⟨h0, h1⟩ := seamHeight_mem
            (Ioo_subset_Icc_self ((bubbleContent (N.algebra a).obj).place_mem r.1))
          exact (hp a).mem_Ioo ⟨lt_of_lt_of_le (by norm_num) h0, lt_of_le_of_lt h1 (by norm_num)⟩
        · obtain ⟨s, hz⟩ := mem_iUnion.1 hz
          obtain ⟨x, hx, e⟩ := fst_mem_of_mem_sheetPush hz
          refine hseamOff e ?_
          obtain ⟨h0, h1⟩ := flipHeight_mem_Ioo s hx.2
          exact (hp a).mem_Ioo ⟨h0, h1⟩
      · refine ⟨?_, fun hx => ?_⟩
        · obtain ⟨a, hz | hz⟩ := mem_iUnion.1 hz
          · exact (hΦ z).2 ⟨a, Or.inl ⟨_, hz⟩⟩
          · exact (hΦ z).2 ⟨a, Or.inr (Or.inr ⟨_, Or.inr hz⟩)⟩
        · rw [← hright, map_sep_notMem hgl.injective_right] at hz
          exact hz.2 (hmarksZ hx)
  · exact h.snd_placedFigure_fill hgl hp hF D
  · intro x hx
    obtain ⟨a, l, s, rfl⟩ := hmarks hx
    rw [← hmark a l s]
    exact ⟨_, (hΦ _).2 ⟨a, Or.inr (Or.inr ⟨s, Or.inl (mem_iUnion.2
      ⟨l, mem_image_of_mem _ (mem_sliceFigure (mem_singleton _))⟩)⟩)⟩, rfl⟩

end FieldTheoryResults.RTDefect

end
