/-
A loop spliced around the fragment of a bulk insertion.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.LineBand
import Canon.DefectTQFT.Proofs.FRS.Mark.Loops
import Canon.DefectTQFT.Proofs.FRS.Mark.Ring
import Canon.DefectTQFT.Proofs.FRS.Mark.Slide
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Arcs
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Connected

/-!
# Networks with a loop around a fragment

A network which shows the line `x = 2` in the ring between the radii `287 / 100` and `47 / 10` of
the disc of an insertion is spliced with the drawn loop along two circles.  The result is looped in
both senses.

Everything here serves the proof that the prescription gives one correlator.

## Main results

* `DefectTQFT.FRS.lineFigure_loopNetwork`: the loop part next to the two circles.
* `DefectTQFT.FRS.exists_loopNetwork`: the looped network.
-/

open CategoryTheory MonoidalCategory Set Real Metric Clasper Filter
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {b : X.Bulk} (F : BulkFrame X b) {φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
  (hφ : IsLoopShear φ) {U V : C} (f : (U ⊗ A) ⊗ V ⟶ A)

omit [RightRigidCategory C] in
include hφ in
/-- Where a place of the loop is drawn: on the middle line above `1`, or strictly between the
bands. -/
theorem loopPlace_radius {p : ℝ × ℝ} (hp : p ∈ loopPlaces) :
    (φ.toFun 1 (unbend (warp p)) = (0, p.2) ∧ ∃ r : LoopRibbon, (r = .base .exit ∨ r = .out) ∧
        p.2 ∈ Icc r.loopStart r.levels.2 ∧ p.1 = r.place p.2) ∨
      (φ.toFun 1 (unbend (warp p))).1 ^ 2 + (φ.toFun 1 (unbend (warp p))).2 ^ 2 ∈
        Ioo ((293 / 100) ^ 2 : ℝ) ((46 / 10) ^ 2) := by
  rcases hp with ⟨r, hr, hy, hx⟩ | ⟨c, hc, hx, hy⟩
  · have h := LoopRibbon.radius_drawn (φ := φ.toFun 1) (fun q hq => hφ.apply_of_one_le hq) hφ.fst
      hφ.drop hφ.mem_of_mem hr hy
    rw [← hx, Prod.mk.eta] at h
    rcases h with ⟨e, hr'⟩ | h
    · exact Or.inl ⟨e, r, hr', hy, hx⟩
    · exact Or.inr h
  · exact Or.inr (LoopCoupon.radius_drawn (φ := φ.toFun 1) (fun q hq => hφ.apply_of_one_le hq)
      hφ.drop hc hx hy)

omit [RightRigidCategory C] in
include hφ in
/-- A ribbon of the loop in a band is the exit or the leg out, at its height on the line. -/
theorem loopPoint_band {p : ℝ × ℝ} (hp : p ∈ loopPlaces) {a c : ℝ}
    (hb : 0 ≤ a ∧ a < c ∧ c ≤ 293 / 100 ∨ 23 / 5 ≤ a ∧ a < c ∧ c ≤ 24 / 5)
    (hm : F.loopPoint φ p ∈ F.insertionDisc.openRing a c) :
    p.2 ∈ Ioo a c ∧ φ.toFun 1 (unbend (warp p)) = (0, p.2) ∧
      ∃ r : LoopRibbon, (r = .base .exit ∨ r = .out) ∧ p.2 ∈ Icc r.loopStart r.levels.2 ∧
        p.1 = r.place p.2 := by
  obtain ⟨ha, hac, hc⟩ : 0 ≤ a ∧ a < c ∧ c ≤ 24 / 5 := by
    rcases hb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, by linarith⟩
  have h := (F.rebend_mem_openRing (F.loopPoint_mem_dom hφ hp) ha hac hc).1 hm
  rcases loopPlace_radius hφ hp with ⟨e, r, hr, hy, hx⟩ | hw
  · rw [e] at h
    have h0 : 0 ≤ p.2 := by
      rcases hr with rfl | rfl <;>
        simp only [LoopRibbon.loopStart, LoopRibbon.levels, mem_Icc] at hy
        <;> linarith [hy.1]
    simp only [zero_pow two_ne_zero, zero_add] at h
    exact ⟨⟨(pow_lt_pow_iff_left₀ ha h0 two_ne_zero).1 h.1,
      (pow_lt_pow_iff_left₀ h0 (by linarith) two_ne_zero).1 h.2⟩, e, r, hr, hy, hx⟩
  · exfalso
    rcases hb with ⟨-, -, h'⟩ | ⟨h', -, -⟩
    · nlinarith [h.2, hw.1]
    · nlinarith [h.1, hw.2]

include hφ in
/-- No coupon of the loop meets the bands. -/
theorem disjoint_plaque_loopNetwork {a c : ℝ}
    (hb : 0 ≤ a ∧ a < c ∧ c ≤ 293 / 100 ∨ 23 / 5 ≤ a ∧ a < c ∧ c ≤ 24 / 5)
    (i : Fin (F.loopNetwork hφ f).graph.coupons) :
    Disjoint ((F.loopNetwork hφ f).plaque i '' unitSquare) (F.insertionDisc.openRing a c) := by
  rw [disjoint_left]
  intro x hx hm
  obtain ⟨⟨d, hd⟩, rfl⟩ := (loopPart A f).exists_couponIndex _ _ _ _ _ _ _ _ i
  obtain ⟨q, hq, rfl⟩ := hx
  unfold BulkFrame.loopNetwork at hm
  erw [((loopPart A f).drawnNetwork_coupon _ _ _ _ _ _ _ _ ⟨d, hd⟩).1] at hm
  obtain ⟨hp, hy⟩ := GraphSketch.PlaneSelection.rect_mem (S := loopSketch A f) d hq
  obtain ⟨x, hx⟩ := exists_loopPlace
    (p := (loopSketch A f).left d + q.1 * ((loopSketch A f).right d - (loopSketch A f).left d))
  rw [hx] at hp
  dsimp only at hm
  rw [hx, F.loopDrawing_planePoint] at hm
  have hx' : x ∈ Icc d.rect.1.1 d.rect.1.2 := ⟨loopPlace_le.1 hp.1, loopPlace_le.1 hp.2⟩
  have hmem : ((x, _) : ℝ × ℝ) ∈ loopPlaces := Or.inr ⟨d, hd, hx', hy⟩
  have h := LoopCoupon.radius_drawn (φ := φ.toFun 1) (fun q hq => hφ.apply_of_one_le hq)
    hφ.drop hd hx' hy
  obtain ⟨-, e, r, hr, -, hyr⟩ := loopPoint_band F hφ hmem hb hm
  obtain ⟨ha, hac, hc⟩ : 0 ≤ a ∧ a < c ∧ c ≤ 24 / 5 := by
    rcases hb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, by linarith⟩
  have h' := (F.rebend_mem_openRing (F.loopPoint_mem_dom hφ hmem) ha hac hc).1 hm
  rcases hb with ⟨-, -, h''⟩ | ⟨h'', -, -⟩
  · nlinarith [h'.2, h.1]
  · nlinarith [h'.1, h.2]

/-- An end of a ribbon of the loop which is no leg is the lower end of the exit or the upper end
of the leg out. -/
theorem loopEnd (r : LoopRibbon) (hr : r ∈ LoopRibbon.loop) (e : Bool)
    (h : ¬∃ c ∈ LoopCoupon.loop, r ∈ cond (!e) c.above c.below) :
    r = .base .exit ∧ e = false ∨ r = .out ∧ e = true := by
  rcases r with q | _ | _ | _ | _ | _ | _ <;> cases e
  all_goals first
    | exact Or.inl ⟨by rw [hr _ rfl], rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | exact absurd ⟨.loopPair, (fun b h => nomatch h), by decide⟩ h
    | exact absurd ⟨.fan, (fun b h => nomatch h), by decide⟩ h
    | exact absurd ⟨.edgeExit, (fun b h => nomatch h), by rw [hr _ rfl]; decide⟩ h
    | exact absurd ⟨.edgeExit, (fun b h => nomatch h), by decide⟩ h
    | exact absurd ⟨.edgeLeft, (fun b h => nomatch h), by decide⟩ h
    | exact absurd ⟨.edgeRight, (fun b h => nomatch h), by decide⟩ h

/-- An end of the loop is on one of its coupons, or the exit at `5 / 2` or the leg out at
`19 / 4`. -/
theorem loopNetwork_end (i : Fin (F.loopNetwork hφ f).graph.ribbons) (e : Bool) :
    (∃ c top, (i, e) ∈ (F.loopNetwork hφ f).graph.legs c top) ∨
      ((F.loopNetwork hφ f).strand i (level e)).1 = F.loopPoint φ (2, 5 / 2) ∨
      ((F.loopNetwork hφ f).strand i (level e)).1 = F.loopPoint φ (2, 19 / 4) := by
  unfold BulkFrame.loopNetwork
  obtain ⟨⟨r, hr⟩, rfl⟩ := (loopPart A f).exists_ribbonIndex _ _ _ _ _ _ _ _ i
  by_cases hleg : ∃ c : {c // c ∈ (loopPart A f).coupons}, r ∈ cond (!e) c.1.above c.1.below
  · obtain ⟨c, hc⟩ := hleg
    refine Or.inl ⟨(loopPart A f).couponIndex _ _ _ _ _ _ _ _ c, !e, ?_⟩
    erw [((loopPart A f).drawnNetwork_coupon _ _ _ _ _ _ _ _ c).2.2.2]
    refine List.mem_map.2 ⟨⟨r, hr⟩, (loopPart A f).mem_baseLegs.2 ?_, by simp⟩
    cases e <;> exact hc
  · refine Or.inr ?_
    erw [((loopPart A f).drawnNetwork_ribbon _ _ _ _ _ _ _ _ ⟨r, hr⟩).1]
    show F.loopDrawing φ (GraphSketch.planePoint (-1) 6 (loopPlace (r.place
      ((loopPart A f).height r (level e)))) ((loopPart A f).height r (level e))) = _ ∨
      F.loopDrawing φ (GraphSketch.planePoint (-1) 6 (loopPlace (r.place
      ((loopPart A f).height r (level e)))) ((loopPart A f).height r (level e))) = _
    rw [F.loopDrawing_planePoint, (loopPart A f).height_level]
    rcases loopEnd r hr e fun ⟨c, hc, h⟩ => hleg ⟨⟨c, hc⟩, h⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      show F.loopPoint φ (exitPath (5 / 2), 5 / 2) = _
      rw [exitPath_of_le (by norm_num)]
    · right
      rfl

omit [RightRigidCategory C] in
include hφ in
/-- A place at a given height of the line is drawn there. -/
theorem loopPoint_two {y : ℝ} (hy : 1 ≤ y) : F.loopPoint φ (2, y) = F (2, y) := by
  unfold BulkFrame.loopPoint
  rw [unbend_warp_of_one_le hy, hφ.apply_of_one_le (by exact hy)]
  simp [rebend, lineShift_of_ge (show 1 / 2 ≤ y by linarith)]

include hφ in
/-- No ribbon of the loop ends in the bands. -/
theorem end_notMem_band {a c : ℝ}
    (hb : 5 / 2 ≤ a ∧ a < c ∧ c ≤ 293 / 100 ∨ 23 / 5 ≤ a ∧ a < c ∧ c ≤ 19 / 4)
    (i : Fin (F.loopNetwork hφ f).graph.ribbons) (e : Bool) :
    ((F.loopNetwork hφ f).strand i (level e)).1 ∉ F.insertionDisc.openRing a c := by
  have hb' : 0 ≤ a ∧ a < c ∧ c ≤ 293 / 100 ∨ 23 / 5 ≤ a ∧ a < c ∧ c ≤ 24 / 5 :=
    hb.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩
  rcases loopNetwork_end F hφ f i e with ⟨d, top, hleg⟩ | h | h
  · exact fun hm => disjoint_left.1 (disjoint_plaque_loopNetwork F hφ f hb' d)
      ((F.loopNetwork hφ f).point_mem_plaque_of_mem_legs hleg) hm
  all_goals
    rw [h, loopPoint_two F hφ (by norm_num), F.middle_mem_openRing ⟨by norm_num, by norm_num⟩]
    rintro ⟨h1, h2⟩
    rcases hb with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> linarith

variable (hpos : ∀ x ∈ F.insertionDisc.carrier, 0 < D.height x)

include hpos in
/-- **Next to the two circles the loop is the line.** -/
theorem lineFigure_loopNetwork {a c : ℝ}
    (hb : 5 / 2 ≤ a ∧ a < c ∧ c ≤ 293 / 100 ∨ 23 / 5 ≤ a ∧ a < c ∧ c ≤ 19 / 4) :
    {z ∈ (F.loopNetwork hφ f).strandFigure D.height | z.1.1 ∈ F.insertionDisc.openRing a c} =
      F.lineFigure a c := by
  have hb' : 0 ≤ a ∧ a < c ∧ c ≤ 293 / 100 ∨ 23 / 5 ≤ a ∧ a < c ∧ c ≤ 24 / 5 :=
    hb.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩
  obtain ⟨ha, hc⟩ : 11 / 5 ≤ a ∧ c ≤ 24 / 5 := by
    rcases hb with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> constructor <;> linarith
  refine lineFigure_of_strands ha hc
    (fun x hx => hpos x (Net.Disc.openRing_subset_carrier (F.insertionDisc_spec.2.1.symm ▸ hc) hx))
    (fun i s hs hm => ?_) fun y hy => ?_
  · obtain ⟨r, hr, hst, hfr, hA⟩ := F.loopNetwork_strand hφ f i
    obtain ⟨h1, h2, -⟩ := LoopRibbon.loopStart_spec hr
    set g := fun t : ℝ => r.loopStart + t * (r.levels.2 - r.loopStart) with hg
    have hgm : g s ∈ Icc r.loopStart r.levels.2 := by
      constructor <;> simp only [hg] <;> nlinarith [hs.1, hs.2]
    have hm' : F.loopPoint φ (r.place (g s), g s) ∈ F.insertionDisc.openRing a c := by
      rw [hst] at hm
      exact hm
    obtain ⟨hy, -, r', hr', hy', hx'⟩ :=
      loopPoint_band F hφ (p := (r.place (g s), g s)) (Or.inl ⟨r, hr, hgm, rfl⟩) hb' hm'
    have hry : r = r' := by
      have hr'l : r' ∈ LoopRibbon.loop := by
        rcases hr' with rfl | rfl
        · exact fun b h => (LoopRibbon.base.inj h).symm
        · exact fun b h => nomatch h
      refine LoopRibbon.apart r r' (y := g s) ⟨h1.trans hgm.1, hgm.2⟩
        ⟨(LoopRibbon.loopStart_spec hr'l).1.trans hy'.1, hy'.2⟩ ?_ hx'
      rw [LoopRibbon.depth_of_mem_loop hr, LoopRibbon.depth_of_mem_loop hr'l]
      exact congrArg (sliceDepth · _) hx'
    subst hry
    have hnear : ∀ᶠ t in 𝓝 s, F.loopPoint φ (r.place (g t), g t) = F (2, g t) := by
      have hgc : Continuous g := by fun_prop
      rcases hr' with rfl | rfl
      · have hlt : g s < 59 / 20 := by
          have := hy'.2
          simp only [LoopRibbon.levels] at this
          rcases hb with ⟨-, -, h5⟩ | ⟨h5, -, -⟩ <;> linarith [hy.1, hy.2]
        filter_upwards [hgc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
          (show (1 : ℝ) < g s by linarith [hy.1]) hlt)] with t ht
        show F.loopPoint φ (exitPath (g t), g t) = _
        rw [exitPath_of_le (le_of_lt ht.2), loopPoint_two F hφ (le_of_lt ht.1)]
      · filter_upwards [hgc.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (show (1 : ℝ) < g s by linarith [hy.1]))] with t ht
        exact loopPoint_two F hφ (le_of_lt ht)
    refine ⟨g s, hy, r.levels.2 - r.loopStart, sub_pos.2 h2, ?_, ?_, by rw [hfr], hA⟩
    · rw [hst]
      exact Prod.ext hnear.self_of_nhds rfl
    · have hq : ((2 : ℝ), g s) ∈ F.dom := F.rect_subset (mem_frameRect_of_discSq (by
        rw [discSq_middle (by linarith [hy.1])]
        nlinarith [hy.1, hy.2]))
      have hline : HasDerivAt (fun t => ((2 : ℝ), g t)) ((0 : ℝ), r.levels.2 - r.loopStart) s :=
        (hasDerivAt_const s (2 : ℝ)).prodMk (((hasDerivAt_id' s).mul_const _).const_add _
          |>.congr_deriv (one_mul _))
      have hF : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => F (2, g t)) s
          ((F.diff (2, g s)).comp (ContinuousLinearMap.toSpanSingleton ℝ
            ((0 : ℝ), r.levels.2 - r.loopStart))) :=
        ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hq)).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp s hline.hasFDerivAt.hasMFDerivAt
      have hF' := (hF.congr_of_eventuallyEq hnear).hasMFDerivWithinAt (s := Icc (0 : ℝ) 1)
      rw [hst]
      erw [curveVelocity_slice hs hF'.mdifferentiableWithinAt,
        hF'.mfderivWithin (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt]
      refine Prod.ext ?_ rfl
      show F.diff (2, g s) (ContinuousLinearMap.toSpanSingleton ℝ _ (1 : ℝ)) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, ← map_smul]
      simp
  · obtain ⟨r, hr, hyr, hplace⟩ : ∃ r ∈ LoopRibbon.loop, y ∈ Icc r.loopStart r.levels.2 ∧
        r.place y = 2 := by
      rcases hb with ⟨h3, -, h5⟩ | ⟨h3, -, h5⟩
      · refine ⟨.base .exit, fun b h => (LoopRibbon.base.inj h).symm, ?_,
          exitPath_of_le (by linarith [hy.2])⟩
        simp only [LoopRibbon.loopStart, LoopRibbon.levels, mem_Icc]
        constructor <;> linarith [hy.1, hy.2]
      · refine ⟨.out, (fun b h => nomatch h), ?_, rfl⟩
        simp only [LoopRibbon.loopStart, LoopRibbon.levels, mem_Icc]
        constructor <;> linarith [hy.1, hy.2]
    have hmem : F (2, y) ∈ (F.loopNetwork hφ f).trace := by
      rw [F.trace_loopNetwork hφ f, ← loopPoint_two F hφ (show 1 ≤ y by linarith [hy.1])]
      exact mem_image_of_mem _ (Or.inl ⟨r, hr, hyr, hplace.symm⟩)
    rcases hmem with h | h
    · obtain ⟨d, hd⟩ := mem_iUnion.1 h
      exact absurd ((F.middle_mem_openRing ⟨by linarith [hy.1], by linarith [hy.2]⟩).2 hy)
        (disjoint_left.1 (disjoint_plaque_loopNetwork F hφ f hb' d) hd)
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
      exact ⟨i, t, ht, e⟩

include hpos in
/-- **The looped network.**  A network which shows the line in the wide ring is changed there into
one which is looped in both senses, across radii which miss it, and shows the sheared loop. -/
theorem exists_loopNetwork {N : Network X} (hN : N.IsInRegion D)
    (hline : {z ∈ N.strandFigure D.height |
        z.1.1 ∈ F.insertionDisc.openRing (287 / 100) (47 / 10)} =
      ⋃ y ∈ {y : ℝ | 0 < y ∧ discSq (2, y) ∈ Ioo ((287 / 100) ^ 2) ((47 / 10) ^ 2)},
        F.planarClass ((2, y), 0))
    (hcoupon : ∀ c, Disjoint (N.plaque c '' unitSquare)
      (F.insertionDisc.openRing (287 / 100) (47 / 10)))
    (hplanar : N.IsPlanarIn (F.insertionDisc.openRing (29 / 10) (47 / 10)))
    (hR : (47 / 10 : ℝ) ≤ F.insertionDisc.radius) :
    ∃ K : Network X, K.IsInRegion D ∧
      Network.AgreeOn D.height K N (F.insertionDisc.coord.symm ''
        (closedBall F.insertionDisc.centre (468 / 100) \
          ball F.insertionDisc.centre (292 / 100)))ᶜ ∧
      Network.AgreeOn D.height K (F.loopNetwork hφ f)
        (F.insertionDisc.openRing (291 / 100) (47 / 10)) ∧
      K.IsPlanarIn (F.insertionDisc.openRing (291 / 100) (47 / 10)) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        IsLooped D N K (F.insertionDisc.shrink (47 / 10) (by norm_num) hR) (loopAngle σ) σ
          (291 / 100) (47 / 10) ∧
        ∀ ρ ∈ Ioo (291 / 100 : ℝ) (47 / 10),
          F.insertionDisc.coord.symm (Net.polar F.insertionDisc.centre ρ (loopAngle σ)) ∉
            N.trace := by
  set W := F.insertionDisc
  set L := F.loopNetwork hφ f
  obtain ⟨hcen, hrad, -⟩ := F.insertionDisc_spec
  have hoff : W.radius < W.centre 0 := by rw [hrad, hcen]; norm_num [discCentre]
  have hposr : ∀ {a c : ℝ}, c ≤ 24 / 5 → ∀ x ∈ W.openRing a c, 0 < D.height x := fun hc x hx =>
    hpos x (Net.Disc.openRing_subset_carrier (hrad.symm ▸ hc) hx)
  have hsubring : W.openRing (291 / 100) (47 / 10) ⊆ W.openRing (287 / 100) (47 / 10) :=
    Net.Disc.openRing_mono (by norm_num) le_rfl
  have hthin : W.openRing (291 / 100) (47 / 10) ⊆ W.openRing (29 / 10) (47 / 10) :=
    Net.Disc.openRing_mono (by norm_num) le_rfl
  have hNp : N.IsPlanarIn (W.openRing (291 / 100) (47 / 10)) :=
    ⟨fun c q hq h => (disjoint_left.1 (hcoupon c) (mem_image_of_mem _ hq) (hsubring h)).elim,
      fun c q hq h => hplanar.coupon c q hq (hthin h),
      fun r s hs h => hplanar.slice r s hs (hthin h),
      fun r s hs h => hplanar.framing r s hs (hthin h),
      fun r s hs h => hplanar.colour r s hs (hthin h)⟩
  have hline' := lineFigure_mono (F := F) (v₁ := 291 / 100) (v₂ := 47 / 10) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
    (hline.trans (F.lineFigure_eq (by norm_num) (by norm_num)).symm)
  have hNc : ∀ c, Disjoint (N.plaque c '' unitSquare) (W.openRing (291 / 100) (47 / 10)) :=
    fun c => (hcoupon c).mono_right hsubring
  obtain ⟨hNe, hNt⟩ := line_band (by norm_num) (by norm_num) hN hNp (hposr (by norm_num)) hNc hline'
  -- the loop part
  have hLp : L.IsPlanarIn (W.openRing (291 / 100) (47 / 10)) :=
    F.isPlanarIn_loopNetwork hφ f fun c hc p hx hy => by
      have h := LoopCoupon.radius_drawn (φ := φ.toFun 1) (fun q hq => hφ.apply_of_one_le hq)
        hφ.drop hc hx hy
      refine (F.rebend_mem_openRing (F.loopPoint_mem_dom hφ (p := p) (Or.inr ⟨c, hc, hx, hy⟩))
        (by norm_num) (by norm_num) (by norm_num)).2 ⟨?_, ?_⟩
      · linarith [h.1]
      · linarith [h.2]
  have hLc : ∀ c, Disjoint (L.plaque c '' unitSquare)
      (W.openRing (291 / 100) (293 / 100) ∪ W.openRing (23 / 5) (47 / 10)) := fun c =>
    (disjoint_plaque_loopNetwork F hφ f (Or.inl ⟨by norm_num, by norm_num, le_rfl⟩) c).union_right
      (disjoint_plaque_loopNetwork F hφ f (Or.inr ⟨le_rfl, by norm_num, by norm_num⟩) c)
  have hLe : ∀ r e, (L.strand r (level e)).1 ∉
      W.openRing (291 / 100) (293 / 100) ∪ W.openRing (23 / 5) (47 / 10) := fun r e h =>
    h.elim (end_notMem_band F hφ f (Or.inl ⟨by norm_num, by norm_num, le_rfl⟩) r e)
      (end_notMem_band F hφ f (Or.inr ⟨le_rfl, by norm_num, by norm_num⟩) r e)
  have hLf : ∀ i, L.graph.IsFree i →
      (L.strand i.1 (level i.2)).1 ∉ W.openRing (291 / 100) (47 / 10) := by
    rintro ⟨r, e⟩ hi hm
    rcases loopNetwork_end F hφ f r e with ⟨c, top, hleg⟩ | h | h
    · exact hi.2 c top hleg
    all_goals
      rw [h, loopPoint_two F hφ (by norm_num),
        F.middle_mem_openRing ⟨by norm_num, by norm_num⟩] at hm
      norm_num at hm
  have hLin : ∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (L.strand r s).2 ^ 2 < D.height (L.strand r s).1 := by
    intro r s hs
    obtain ⟨q, hq, hst, -⟩ := F.loopNetwork_strand hφ f r
    obtain ⟨-, h2, -⟩ := LoopRibbon.loopStart_spec hq
    rw [hst]
    simp only [zero_pow two_ne_zero]
    refine height_pos_of_interior D (F.mapsTo_interior (F.loopPoint_mem_dom hφ
      (Or.inl ⟨q, hq, ⟨?_, ?_⟩, rfl⟩))) <;> nlinarith [hs.1, hs.2]
  have hagree : Network.AgreeOn D.height N L
      (W.openRing (291 / 100) (293 / 100) ∪ W.openRing (23 / 5) (47 / 10)) := by
    refine Network.AgreeOn.sup ?_ ?_
    · exact agreeOn_of_line
        (fun c => (hNc c).mono_right (Net.Disc.openRing_mono le_rfl (by norm_num)))
        (fun c => (hLc c).mono_right subset_union_left)
        (lineFigure_mono (by norm_num) (by norm_num) le_rfl (by norm_num) hline')
        (lineFigure_loopNetwork F hφ f hpos (Or.inl ⟨by norm_num, by norm_num, le_rfl⟩))
    · exact agreeOn_of_line
        (fun c => (hNc c).mono_right (Net.Disc.openRing_mono (by norm_num) le_rfl))
        (fun c => (hLc c).mono_right subset_union_right)
        (lineFigure_mono (by norm_num) (by norm_num) (by norm_num) le_rfl hline')
        (lineFigure_loopNetwork F hφ f hpos (Or.inr ⟨le_rfl, by norm_num, by norm_num⟩))
  obtain ⟨K, hKr, hKN, hKL, hKp⟩ := Network.exists_ringSplice (a := 292 / 100) (b := 468 / 100)
    hoff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hrad.symm ▸ by norm_num)
    (hposr (by norm_num)) hN hNp hNc hNe hNt hLp hLin hLc hLe hLf hagree
  have hKring := hKp _ subset_rfl hNp
  have hmem : ∀ x ∈ W.openRing (291 / 100) (47 / 10), x ∈ K.trace ↔ x ∈ L.trace := fun x hx =>
    hKL.mem_trace_iff hKring hLp hx hx (hposr (by norm_num) x hx)
  refine ⟨K, hKr, hKN, hKL, hKring, fun σ hσ => ?_⟩
  set α := loopAngle σ
  set Z := W.shrink (47 / 10) (by norm_num) hR
  have hpolar : ∀ ρ ∈ Ioo (291 / 100 : ℝ) (47 / 10),
      W.coord.symm (Net.polar W.centre ρ α) ∈ W.openRing (291 / 100) (47 / 10) := fun ρ hρ =>
    (Net.Disc.polar_mem_openRing hoff ⟨by linarith [hρ.1], by linarith [hρ.2]⟩ α).1.2 hρ
  have hx₀ := hpolar (31 / 10) ⟨by norm_num, by norm_num⟩
  obtain ⟨harc, hhead⟩ := F.isArcAt_loopNetwork hφ f hσ (R := 47 / 10) (by norm_num) hR
    (by norm_num)
  have hKarc : K.IsArcAt Z (Z.coord.symm (Net.polar Z.centre (31 / 10) α)) :=
    Network.IsArcAt.of_agreeOn harc (W.isOpen_openRing _ _) hx₀ (hposr (by norm_num)) hKL hKring
      hLp hKr
  have hdir : Net.dir α ≠ Net.dir (Real.pi / 2) := fun h => by
    have h0 := congrArg (fun v : Net.Plane => v 0) h
    simp only [Net.dir_zero_apply, Real.cos_pi_div_two] at h0
    have h1 := Real.cos_arctan_pos (59 / 100)
    rcases hσ with rfl | rfl <;> norm_num [α, loopAngle, sin_pi_sub, cos_pi_sub] at h0 <;> linarith
  refine ⟨⟨hKr, ⟨292 / 100, 468 / 100, by norm_num, by norm_num, by norm_num, hKN⟩, ?_, ?_, ?_⟩,
    fun ρ hρ h => hdir ((hNt ρ hρ α).1 h)⟩
  · intro S _ ρ hρ hS hpl
    exact hKp S (fun x hx => (hS x hx.1 hx.2.2).2 (hρ.trans_lt hx.2.1)) hpl
  · refine ⟨31 / 10, ⟨by norm_num, by norm_num⟩, fun ρ hρ => ?_, hKarc,
      hhead.of_agreeOn hKarc hx₀ (hposr (by norm_num) _ hx₀) hKL hKring hLp⟩
    exact (hmem _ (hpolar ρ hρ)).trans (F.loopPoint_crossing hφ f hσ ⟨by linarith [hρ.1], hρ.2⟩)
  · -- connected in the slit ring
    have hsin : Real.sin α = Real.sin (arctan (59 / 100)) := by
      rcases hσ with rfl | rfl <;> norm_num [α, loopAngle, sin_pi_sub, cos_pi_sub]
    have hcos : Real.cos α = σ * Real.cos (arctan (59 / 100)) := by
      rcases hσ with rfl | rfl <;> norm_num [α, loopAngle, sin_pi_sub, cos_pi_sub]
    set y₀ := 31 / 10 * Real.sin (arctan (59 / 100))
    have hc := Real.cos_arctan_pos (59 / 100)
    have hts : Real.sin (arctan (59 / 100)) = 59 / 100 * Real.cos (arctan (59 / 100)) := by
      rw [sin_arctan, cos_arctan]
      ring
    have hone := Real.sin_sq_add_cos_sq (arctan (59 / 100))
    have hy₀ : y₀ ∈ Ioo (11 / 10 : ℝ) (5 / 2) := by
      constructor <;> simp only [y₀, hts] <;> rw [hts] at hone <;> nlinarith
    obtain ⟨r, hr, hplace, hrl⟩ : ∃ r, (r = LoopRibbon.armLeft ∨ r = LoopRibbon.armRight) ∧
        r.place y₀ - 2 = σ * √(961 / 100 - y₀ ^ 2) ∧ r ∈ LoopRibbon.loop ∧
          y₀ ∈ Icc r.loopStart r.levels.2 := by
      have hw : loopWidth y₀ = √(961 / 100 - y₀ ^ 2) := by
        rw [loopWidth_circle hy₀.1.le (by linarith [hy₀.2])]
        norm_num
      have := chartEps_pos
      rcases hσ with rfl | rfl
      · exact ⟨.armRight, Or.inr rfl, by simp [LoopRibbon.place, hw],
          (fun b h => nomatch h), by
            simp only [LoopRibbon.loopStart, LoopRibbon.levels, mem_Icc]
            constructor <;> linarith [hy₀.1, hy₀.2]⟩
      · exact ⟨.armLeft, Or.inl rfl, by simp [LoopRibbon.place, hw],
          (fun b h => nomatch h), by
            simp only [LoopRibbon.loopStart, LoopRibbon.levels, mem_Icc]
            constructor <;> linarith [hy₀.1, hy₀.2]⟩
    have hp₀ : (r.place y₀, y₀) ∈ loopPlaces := Or.inl ⟨r, hrl.1, hrl.2, rfl⟩
    have hrt : √(961 / 100 - y₀ ^ 2) = 31 / 10 * Real.cos (arctan (59 / 100)) := by
      rw [Real.sqrt_eq_iff_eq_sq (by nlinarith [hy₀.2, hy₀.1]) (by positivity)]
      simp only [y₀]
      linear_combination -(961 / 100) * hone
    have hx₀' : F.loopPoint φ (r.place y₀, y₀) = W.coord.symm (Net.polar W.centre (31 / 10) α) := by
      rw [F.coord_symm_polar ⟨by norm_num, by norm_num⟩, hsin, hcos]
      unfold BulkFrame.loopPoint
      rw [unbend_warp_of_one_le (by linarith [hy₀.1]),
        hφ.apply_of_one_le (by linarith [hy₀.1]), hplace, hrt]
      simp only [y₀]
      ring_nf
    set S := {p ∈ loopPlaces | p ≠ (r.place y₀, y₀) ∧
      ¬(p.1 = 2 ∧ p.2 ∈ Icc (5 / 2 : ℝ) (291 / 100)) ∧ p.2 < 47 / 10}
    have hset : K.trace ∩ Z.slitRegion α (291 / 100) (47 / 10) = F.loopPoint φ '' S := by
      have hslit : ∀ x, x ∈ W.openRing (291 / 100) (47 / 10) →
          (x ∈ Z.slitRegion α (291 / 100) (47 / 10) ↔ ∀ ρ ∈ Ioo (291 / 100 : ℝ) (47 / 10),
            x ≠ W.coord.symm (Net.polar W.centre ρ α)) := fun x hx =>
        Net.Disc.mem_slitRegion_iff hoff hR (by norm_num) hx
      ext x
      constructor
      · rintro ⟨hxK, hxS⟩
        have hxr : x ∈ W.openRing (291 / 100) (47 / 10) := ⟨hxS.1, hxS.2.1⟩
        have hxL := (hmem x hxr).1 hxK
        rw [F.trace_loopNetwork hφ f] at hxL
        obtain ⟨p, hp, rfl⟩ := hxL
        have hring := (F.rebend_mem_openRing (F.loopPoint_mem_dom hφ hp) (by norm_num)
          (by norm_num) (by norm_num)).1 hxr
        refine ⟨p, ⟨hp, fun e => ?_, ?_, ?_⟩, rfl⟩
        · exact (hslit _ hxr).1 hxS (31 / 10) ⟨by norm_num, by norm_num⟩ (by rw [e, hx₀'])
        · rintro ⟨h1, h2⟩
          rw [unbend_warp_of_one_le (x := p.1) (y := p.2) (by linarith [h2.1]),
            hφ.apply_of_one_le (by linarith [h2.1]), h1] at hring
          simp only [sub_self, zero_pow two_ne_zero, zero_add] at hring
          nlinarith [hring.1, h2.1, h2.2]
        · by_contra h
          push Not at h
          rw [unbend_warp_of_one_le (x := p.1) (y := p.2) (by linarith),
            hφ.apply_of_one_le (by linarith)] at hring
          nlinarith [hring.2]
      · rintro ⟨p, ⟨hp, hne, hlow, hhigh⟩, rfl⟩
        have hxr : F.loopPoint φ p ∈ W.openRing (291 / 100) (47 / 10) := by
          refine (F.rebend_mem_openRing (F.loopPoint_mem_dom hφ hp) (by norm_num) (by norm_num)
            (by norm_num)).2 ?_
          rcases loopPlace_radius hφ hp with ⟨e, q, hq, hy, hx⟩ | h
          · rw [e]
            have hlo : 291 / 100 < p.2 := by
              rcases hq with rfl | rfl
              · by_contra hcon
                push Not at hcon
                simp only [LoopRibbon.loopStart, LoopRibbon.levels, mem_Icc] at hy
                refine hlow ⟨hx.trans (exitPath_of_le (by linarith)), hy.1, hcon⟩
              · simp only [LoopRibbon.loopStart, LoopRibbon.levels, mem_Icc] at hy
                linarith [hy.1]
            simp only [zero_pow two_ne_zero, zero_add]
            constructor <;> nlinarith
          · exact ⟨by linarith [h.1], by linarith [h.2]⟩
        have hxL : F.loopPoint φ p ∈ L.trace := by
          rw [F.trace_loopNetwork hφ f]
          exact mem_image_of_mem _ hp
        refine ⟨(hmem _ hxr).2 hxL, (hslit _ hxr).2 fun ρ hρ e => hne ?_⟩
        have h := (F.loopPoint_crossing hφ f hσ ⟨by linarith [hρ.1], hρ.2⟩).1 (e ▸ hxL)
        subst h
        exact F.injOn_loopPoint hφ hp hp₀ (e.trans hx₀'.symm)
    rw [hset]
    refine (isPreconnected_loopPlaces hr hy₀).image _ fun p hp => ?_
    have hc2 : ContinuousOn (F.loopDrawing φ) loopBox :=
      (F.isDrawingMap_loopDrawing (fun _ hq => F.shear_mem_dom hφ hq) hφ.fst
        hφ.deriv_pos).smooth.continuousOn
    have hj : Continuous fun q : ℝ × ℝ => (!₂[q.1, q.2] : Net.Plane) := by fun_prop
    have := hc2.comp hj.continuousOn (fun q hq => mem_loopBox_of_mem_loopPlaces hq : MapsTo
      (fun q : ℝ × ℝ => (!₂[q.1, q.2] : Net.Plane)) loopPlaces loopBox)
    refine (this.congr (fun q _ => ?_) p hp.1).mono fun q hq => hq.1
    simp [BulkFrame.loopPoint, BulkFrame.loopDrawing, loopPlane, planePair_apply]

end DefectTQFT.FRS

end
