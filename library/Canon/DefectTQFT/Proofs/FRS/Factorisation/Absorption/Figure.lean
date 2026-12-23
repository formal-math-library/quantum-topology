/-
The graph of a filling glued with a gluing cobordism.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Defs
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Ribbons
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.Main
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.Lemmas.LatticeConjectures.Skein.Loop.SameCoupon

/-!
# The gluing with a gluing cobordism is an absorption

For a normalised parametrisation of a gluing cobordism the absorbing map of a small depth is an
absorption: the ribbons of the two pieces and those on the seam are the images of the ribbons of
the filling, cut over the centres where the new coupons begin.

## Main results

* `DefectTQFT.FRS.IsGluingParam.exists_absorption`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Topology Function
open Manifold
open Metric (ball)
open LatticeConjectures.Skein (isSameCoupon_of_height)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {δ d : ℝ} {M : DecoratedCobordism R S} {X : DecoratedCobordism R T}
  {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : N.toBordismB.carrier → X.toBordismB.carrier}

theorem side_decide_mul_abs (σ : ℝ) : side (decide (0 ≤ σ)) * |σ| = σ := by
  rcases le_or_gt 0 σ with h | h
  · simp [side, h, abs_of_nonneg h]
  · simp [side, not_le.2 h, abs_of_neg h]

/-- Straight sides are one map at a signed depth. -/
theorem IsGluingParam.IsStraightNearDiscs.isLocalDiffeomorphAt_signedSide
    (hs : IsGluingParam.IsStraightNearDiscs P δ q) (i : Fin P.num)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ discSegment δ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
      (P.signedSide q i) (0, w) := by
  obtain ⟨β, ε, W, hε, hW, hδW, -, -, hβ, hq⟩ := hs i
  have hz : ((0 : ℝ), w) ∈ Ioo (-ε) ε ×ˢ W := ⟨⟨by linarith, hε⟩, hδW hw⟩
  refine (hβ _ hz).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo.prod hW).mem_nhds hz] with z hz'
  rw [ArcPairs.signedSide, hq _ _ ⟨abs_nonneg _, abs_lt.2 hz'.1⟩ _ hz'.2, side_decide_mul_abs]

namespace IsGluingParam

variable (h : IsGluingParam P glue N q δ)
  (hg : BordismB.IsGluing M.toBordismB N.toBordismB X.toBordismB j₁ j₂) (hd : 0 < d)
include h hg hd

/-- The coupons of the gluing cobordism are the squares of the absorption. -/
theorem isSameCoupon_absorbedSquare {s : ℝ} (hs : 0 < s) (hs4 : absorbDepth d s = 1 / 4)
    (i : Fin P.num) :
    IsSameCoupon (P.absorbedSquare M (absorbMap M q j₁ j₂ d) s δ i)
      (j₂ ∘ P.couponSquare q δ i) := by
  have hm := strictMono_absorbDepth hd
  set ψ : ℝ → ℝ := fun y => absorbDepth d y - absorbDepth d (-y) - y with hψ
  have hψpos : ∀ {y}, 0 ≤ y → ψ y = absorbDepth d y := fun {y} hy => by
    simp only [hψ, absorbDepth_of_le hd (show -y ≤ d / 3 by linarith)]
    ring
  have hψneg : ∀ {y}, y ≤ 0 → ψ y = -absorbDepth d (-y) := fun {y} hy => by
    simp only [hψ, absorbDepth_of_le hd (show y ≤ d / 3 by linarith)]
    ring
  have hψm : StrictMono ψ := fun y y' hy => by
    have h1 := monotone_absorbShift hd hy.le
    have h2 := monotone_absorbShift hd (neg_le_neg hy.le)
    simp only [hψ, absorbDepth] at h1 h2 ⊢
    linarith
  set τ : ℝ → ℝ := fun t => 1 / 2 + 2 * ψ (s * (2 * t - 1)) with hτ
  have hτm : StrictMono τ := fun t t' ht => by
    have := hψm (show s * (2 * t - 1) < s * (2 * t' - 1) by
      exact mul_lt_mul_of_pos_left (by linarith) hs)
    simp only [hτ]
    linarith
  have hτ0 : τ 0 = 0 := by
    simp only [hτ, hψneg (show s * (2 * 0 - 1) ≤ 0 by linarith)]
    rw [show -(s * (2 * 0 - 1)) = s by ring, hs4]
    norm_num
  have hτ1 : τ 1 = 1 := by
    simp only [hτ, show s * (2 * 1 - 1) = s by ring, hψpos hs.le, hs4]
    norm_num
  have hτc : Continuous τ := by
    have := (contDiff_absorbDepth d).continuous
    simp only [hτ, hψ]
    fun_prop
  have hτI : ∀ a : unitSquare, ((a : ℝ × ℝ).1, τ (a : ℝ × ℝ).2) ∈ unitSquare := fun a =>
    ⟨a.2.1, hτ0.ge.trans (hτm.monotone a.2.2.1), (hτm.monotone a.2.2.2).trans hτ1.le⟩
  refine IsSameCoupon.symm (isSameCoupon_of_height (hτm.strictMonoOn _) hτc.continuousOn hτ0
    hτ1 hτI fun a => ?_)
  have ha : |s * (2 * (a : ℝ × ℝ).2 - 1)| ≤ s := by
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (abs_le.2 ⟨by linarith [a.2.2.1], by linarith [a.2.2.2]⟩)
  have hw : meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2)) ∈ ball 0 1 :=
    discSegment_subset_ball h.width (mem_image_of_mem meridianPt
      ⟨by nlinarith [mul_nonneg h.width.1.le a.2.1.1],
        by nlinarith [mul_le_mul_of_nonneg_left a.2.1.2 h.width.1.le]⟩)
  have hdepth : absorbDepth d |s * (2 * (a : ℝ × ℝ).2 - 1)| ≤ 1 / 4 := hs4 ▸ hm.monotone ha
  rw [ArcPairs.absorbedSquare, ArcPairs.signedCollar, absorbMap_collar (abs_nonneg _),
    h.extendedCylinder_of_nonneg hg (by linarith), Function.comp_apply]
  refine congrArg j₂ ?_
  dsimp only
  rw [ArcPairs.couponSquare_eq_capSide]
  dsimp only
  rcases lt_trichotomy (s * (2 * (a : ℝ × ℝ).2 - 1)) 0 with hσ | hσ | hσ
  · have e : τ (a : ℝ × ℝ).2 = 1 / 2 - 2 * absorbDepth d |s * (2 * (a : ℝ × ℝ).2 - 1)| := by
      simp only [hτ, hψneg hσ.le, abs_of_neg hσ]
      ring
    rw [decide_eq_false (not_le.2 hσ), if_pos (by
      linarith [le_absorbDepth d |s * (2 * (a : ℝ × ℝ).2 - 1)|,
        abs_nonneg (s * (2 * (a : ℝ × ℝ).2 - 1))]), P.capSide_eq_depth, ArcPairs.capDepth]
    congr 3
    linarith
  · have e : τ (a : ℝ × ℝ).2 = 1 / 2 := by
      simp only [hτ, hσ, hψpos le_rfl, absorbDepth_of_le hd (show (0 : ℝ) ≤ d / 3 by linarith)]
      norm_num
    rw [if_pos e.le, show (1 / 4 : ℝ) - τ (a : ℝ × ℝ).2 / 2 = 0 by linarith,
      h.capSide_zero (c := true) hw, P.capSide_eq_depth, ArcPairs.capDepth]
    simp [hσ, absorbDepth_of_le hd (show (0 : ℝ) ≤ d / 3 by linarith)]
  · have e : τ (a : ℝ × ℝ).2 = 1 / 2 + 2 * absorbDepth d |s * (2 * (a : ℝ × ℝ).2 - 1)| := by
      simp only [hτ, hψpos hσ.le, abs_of_pos hσ]
    rw [decide_eq_true hσ.le, if_neg (by
      linarith [le_absorbDepth d |s * (2 * (a : ℝ × ℝ).2 - 1)|, abs_pos.2 hσ.ne']),
      P.capSide_eq_depth, ArcPairs.capDepth]
    congr 3
    linarith

variable {ε : ℝ} (hdε : d < ε) (hN : IsProductNearMarks P glue N q)
  (hε : M.graph.IsStraightBelow M.toBordismB.outCollar true S.marks ε)
include hdε hN hε

/-- In the gluing the coloured points of the filling inside are met at the images, cut over the
centres. -/
theorem figure_fst_absorbMap
    (hsupp : X.graph.support = j₁ '' M.graph.support ∪ j₂ '' N.graph.support)
    (hfig : {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ M.toBordismB.outEnd)} =
      (M.graph.figure.map j₁).1 ∪ (N.graph.figure.map j₂).1)
    {s : ℝ} (hs4 : absorbDepth d s = 1 / 4) :
    X.graph.figure.1 = (BordismFigure.map (absorbMap M q j₁ j₂ d) ({z ∈ M.graph.figure.1 |
      z.1 ∉ M.toBordismB.outCollar '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}}, ∅)).1 := by
  set Q := absorbMap M q j₁ j₂ d with hQ
  set Ψ := extendedCylinder M q j₁ j₂ with hΨ
  set c := M.toBordismB.outCollar with hc
  have hm := strictMono_absorbDepth hd
  have hΦε : absorbDepth d ε = ε + 1 := absorbDepth_of_ge hd (by linarith)
  have hsε : s < ε := hm.lt_iff_lt.1 (by linarith)
  -- the ribbons in the collar
  have hcol : ∀ z, z ∈ M.graph.figure.1 → z.1 ∈ c '' {p | halfLineCoord p.1 < ε} →
      ∃ p ∈ S.marks, ∃ v ∈ Ioo (-ε) 0, z ∈ coreFigure (DGGPR.collarLine c true) p v := by
    intro z hz hzc
    obtain ⟨p, hp, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 (hε.2.1.le ⟨hz, hzc⟩)
    simp only [mem_ofPred_eq, outward, ↓reduceIte, neg_mul, one_mul, mem_Ioo] at hv
    exact ⟨p, hp, v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, hzv⟩
  have hcol' : ∀ p ∈ S.marks, ∀ v ∈ Ioo (-ε) 0, ∀ z ∈ coreFigure (DGGPR.collarLine c true) p v,
      z ∈ M.graph.figure.1 ∧ (z.1 ∈ c '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres} ↔
        -v < s ∧ p.pt ∈ P.centres) := by
    intro p hp v hv z hz
    refine ⟨(hε.2.1.ge (mem_ribbonsOver_iff.2 ⟨p, hp, v, ?_, hz⟩)).1, ?_⟩
    · simp only [mem_ofPred_eq, outward, ↓reduceIte, neg_mul, one_mul, mem_Ioo]
      exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
    · rw [fst_of_mem_coreFigure hz, DGGPR.collarLine,
        show -outward true * v = -v by simp [outward],
        M.toBordismB.injective_outCollar.mem_set_image, mem_ofPred_eq,
        halfLineCoord_mk_of_nonneg (by linarith [hv.2])]
  have hfar : ∀ z : Σ x : M.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C,
      z.1 ∉ c '' {p | halfLineCoord p.1 < ε} →
      (BordismFigure.map Q ({z}, ∅)).1 = (BordismFigure.map j₁ ({z}, ∅)).1 := by
    intro z hz
    refine congrArg Prod.fst (figure_map_congr (fun w hw => ?_) (fun w hw => hw.elim))
    obtain rfl : w = z := hw
    exact absorbMap_eventuallyEq hd (by linarith : 2 * d / 3 ≤ d)
      fun ⟨p, hp, e⟩ => hz ⟨p, hp.trans_lt hdε, e⟩
  -- all the parameters come from the collar
  have key : ∀ p ∈ S.marks, ∀ u ∈ Ioo (-ε) 1, (3 / 4 < u → p.pt ∉ P.centres) →
      coreFigure Ψ p u ⊆ (BordismFigure.map Q ({z ∈ M.graph.figure.1 |
        z.1 ∉ c '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}}, ∅)).1 := by
    intro p hp u hu hcut z hz
    obtain ⟨t, ht, ht0⟩ := exists_absorbDepth_eq hd (1 - u)
    have htε : t < ε := hm.lt_iff_lt.1 (by rw [ht, hΦε]; linarith [hu.1])
    have htpos : 0 < t := hm.lt_iff_lt.1 (by
      rw [ht, absorbDepth_of_le hd (by linarith)]; linarith [hu.2])
    have hv : -t ∈ Ioo (-ε) 0 := ⟨by linarith, by linarith⟩
    rw [show u = 1 - absorbDepth d (- -t) by rw [neg_neg, ht]; ring,
      ← h.map_absorbMap_coreFigure hg (hN.1 p hp) hd hv.2] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨hwM, hiff⟩ := hcol' p hp _ hv w hw
    refine ⟨w, ⟨hwM, fun hm' => ?_⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hiff.1 hm'
    have := hm (show t < s by linarith)
    exact hcut (by linarith) h2
  have hseam := DGGPR.DecoratedCobordism.figure_seam hg X.graph hsupp hfig
  refine Subset.antisymm (fun z hz => ?_) ?_
  · by_cases hzs : z.1 ∈ range (j₁ ∘ M.toBordismB.outEnd)
    · obtain ⟨p, hp, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 (hseam.le ⟨hz, hzs⟩)
      obtain rfl : v = 0 := hv
      rw [← coreFigure_congr (h.extendedCylinder_eventuallyEq_bicollar hg (hN.1 p hp))] at hzv
      exact key p hp 0 ⟨by linarith, one_pos⟩ (fun h' => by linarith) hzv
    rcases hfig.le ⟨hz, hzs⟩ with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · by_cases hwc : w.1 ∈ c '' {p | halfLineCoord p.1 < ε}
      · obtain ⟨p, hp, v, hv, hwv⟩ := hcol w hw hwc
        refine key p hp v ⟨hv.1, hv.2.trans one_pos⟩ (fun h' => by linarith [hv.2]) ?_
        rw [hΨ, ← h.map_left_coreFigure hg (hN.1 p hp) hv.2]
        exact ⟨w, hwv, rfl⟩
      · obtain ⟨w', rfl, e⟩ := (hfar w hwc).ge ⟨w, rfl, rfl⟩
        refine ⟨w', ⟨hw, fun ⟨p, hp, e'⟩ => hwc ⟨p, hp.1.trans hsε, e'⟩⟩, e⟩
    · rw [h.figure_fst_eq] at hw
      obtain ⟨p, hp, v, hv, hwv⟩ :
          ∃ p ∈ S.marks, ∃ v ∈ P.heights p.pt, w ∈ coreFigure (cylinderLift q) p v := by
        simpa using hw
      refine key p hp v ⟨by linarith [hv.1.1], hv.1.2⟩ hv.2 ?_
      rw [hΨ, ← h.map_right_coreFigure hg (hN.1 p hp) hv.1]
      exact ⟨w, hwv, rfl⟩
  · rintro _ ⟨w, ⟨hw, hkeep⟩, rfl⟩
    by_cases hwc : w.1 ∈ c '' {p | halfLineCoord p.1 < ε}
    swap
    · obtain ⟨w', rfl, e⟩ := (hfar w hwc).le ⟨w, rfl, rfl⟩
      exact (hfig.ge (Or.inl ⟨w', hw, e⟩)).1
    obtain ⟨p, hp, v, hv, hwv⟩ := hcol w hw hwc
    obtain ⟨-, hiff⟩ := hcol' p hp v hv w hwv
    have hz := (h.map_absorbMap_coreFigure hg (hN.1 p hp) hd hv.2).le ⟨w, hwv, rfl⟩
    rcases lt_trichotomy (1 - absorbDepth d (-v)) 0 with hu | hu | hu
    · rw [← h.map_left_coreFigure hg (hN.1 p hp) hu] at hz
      obtain ⟨w', hw', e⟩ := hz
      have hu' : 1 - absorbDepth d (-v) ∈ Ioo (-ε) 0 :=
        ⟨by linarith [hm (show -v < ε by linarith [hv.1])], hu⟩
      exact (hfig.ge (Or.inl ⟨w', (hcol' p hp _ hu' w' hw').1, e⟩)).1
    · rw [hu, coreFigure_congr (h.extendedCylinder_eventuallyEq_bicollar hg (hN.1 p hp))] at hz
      exact (hseam.ge (mem_ribbonsOver_iff.2 ⟨p, hp, 0, rfl, hz⟩)).1
    · have hu1 : 1 - absorbDepth d (-v) < 1 := by linarith [le_absorbDepth d (-v), hv.2]
      rw [← h.map_right_coreFigure hg (hN.1 p hp) ⟨hu, hu1⟩] at hz
      obtain ⟨w', hw', e⟩ := hz
      refine (hfig.ge (Or.inr ⟨w', ?_, e⟩)).1
      rw [h.figure_fst_eq]
      exact mem_iUnion₂.2 ⟨p, hp, mem_iUnion₂.2 ⟨_, ⟨⟨hu, hu1⟩, fun h34 hcen =>
        hkeep (hiff.2 ⟨hm.lt_iff_lt.1 (by linarith), hcen⟩)⟩, hw'⟩⟩

omit hN in
/-- In the gluing the coupons are those of the filling and the new ones. -/
theorem figure_snd_absorbMap
    (hfig : X.graph.figure.2 = (M.graph.figure.map j₁).2 ∪ (N.graph.figure.map j₂).2)
    {s : ℝ} (hs : 0 < s) (hs4 : absorbDepth d s = 1 / 4) :
    X.graph.figure.2 = (M.graph.figure.map (absorbMap M q j₁ j₂ d)).2 ∪
      {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧
        IsSameCoupon (P.absorbedSquare M (absorbMap M q j₁ j₂ d) s δ i) w.1} := by
  rw [hfig]
  refine congrArg₂ (· ∪ ·) (image_congr fun w hw => Prod.ext (funext fun a => ?_) rfl) ?_
  · exact (absorbMap_of_notMem hd fun ⟨p, hp, e⟩ => disjoint_left.1 (hε.2.2 w hw)
      (mem_range_self a) ⟨p,
      (show halfLineCoord p.1 < 2 * d / 3 from hp).trans (by linarith), e⟩).symm
  show _ '' N.graph.figure.2 = _
  rw [h.figure_snd]
  refine Set.ext fun w => ⟨?_, fun ⟨i, hi, hw⟩ => ?_⟩
  · rintro ⟨w, ⟨i, hi, hw⟩, rfl⟩
    exact ⟨i, hi, (h.isSameCoupon_absorbedSquare hg hd hs hs4 i).trans (hw.comp_left j₂)⟩
  · obtain ⟨ρ, hρ, hb, hl⟩ := (h.isSameCoupon_absorbedSquare hg hd hs hs4 i).symm.trans hw
    exact ⟨(P.couponSquare q δ i ∘ ρ, w.2), ⟨i, hi, ρ, fun _ => rfl, hb, hl⟩,
      Prod.ext (funext fun a => (hρ a).symm) rfl⟩

omit h hg hd hdε hN hε in
/-- The points of the graph of the gluing, read off its figure. -/
theorem support_absorbMap (hQ : Continuous (absorbMap M q j₁ j₂ d)) {s : ℝ} (hs : 0 < s)
    (hfst : X.graph.figure.1 = (BordismFigure.map (absorbMap M q j₁ j₂ d) ({z ∈ M.graph.figure.1 |
      z.1 ∉ M.toBordismB.outCollar '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}}, ∅)).1)
    (hsnd : X.graph.figure.2 = (M.graph.figure.map (absorbMap M q j₁ j₂ d)).2 ∪
      {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧
        IsSameCoupon (P.absorbedSquare M (absorbMap M q j₁ j₂ d) s δ i) w.1}) :
    X.graph.support = absorbMap M q j₁ j₂ d '' M.graph.support ∪
      ⋃ i, range (P.absorbedSquare M (absorbMap M q j₁ j₂ d) s δ i) := by
  set Q := absorbMap M q j₁ j₂ d
  have hsq : ∀ i, range (P.absorbedSquare M Q s δ i) ⊆ X.graph.support := fun i x hx => by
    refine Or.inl (Or.inl ?_)
    rw [X.graph.iUnion_chart_image_support_eq]
    exact Or.inr (mem_iUnion₂.2 ⟨(P.absorbedSquare M Q s δ i, Arrow.mk (P.coupon i)),
      hsnd.ge (Or.inr ⟨i, rfl, IsSameCoupon.refl _⟩), hx⟩)
  refine Subset.antisymm (X.graph.support_subset_of_isClosed ?_ (fun z hz => ?_) fun w hw => ?_)
    (union_subset (image_subset_iff.2 (M.graph.support_subset_of_isClosed
      (X.graph.isClosed_support.preimage hQ) (fun z hz => ?_) fun w hw => ?_)) (iUnion_subset hsq))
  · refine (M.graph.isClosed_support.isCompact.image hQ).isClosed.union
      (isClosed_iUnion_of_finite fun i => ?_)
    have : CompactSpace unitSquare :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    exact (isCompact_range (X.graph.continuous_of_mem_figure_snd
      (w := (P.absorbedSquare M Q s δ i, Arrow.mk (P.coupon i)))
      (hsnd.ge (Or.inr ⟨i, rfl, IsSameCoupon.refl _⟩)))).isClosed
  · obtain ⟨w, hw, rfl⟩ := hfst.le hz
    exact Or.inl ⟨w.1, (M.graph.fst_mem_of_mem_figure hw.1).1, rfl⟩
  · rcases hsnd.le hw with ⟨w, hw', rfl⟩ | ⟨i, -, hi⟩
    · rintro _ ⟨a, rfl⟩
      refine Or.inl ⟨w.1 a, Or.inl (Or.inl ?_), rfl⟩
      rw [M.graph.iUnion_chart_image_support_eq]
      exact Or.inr (mem_iUnion₂.2 ⟨w, hw', mem_range_self a⟩)
    · exact hi.range_eq.le.trans
        ((subset_iUnion (fun i => range (P.absorbedSquare M Q s δ i)) i).trans subset_union_right)
  · by_cases hk : z.1 ∈ M.toBordismB.outCollar '' {p | halfLineCoord p.1 < s ∧ p.2 ∈ P.centres}
    swap
    · exact (X.graph.fst_mem_of_mem_figure (hfst.ge ⟨z, ⟨hz, hk⟩, rfl⟩)).1
    obtain ⟨⟨t, y⟩, ⟨ht, ⟨i, b⟩, hy⟩, e⟩ := hk
    obtain rfl : P.cap i b (pole b) = y := hy
    have ht0 : 0 < halfLineCoord t :=
      lt_of_le_of_ne (halfLineCoord_nonneg t) fun e0 => by
        refine (M.graph.fst_mem_of_mem_figure hz).2.2 ⟨_, ?_, e⟩
        exact e0.symm
    set σ : ℝ := side b * halfLineCoord t with hσ
    have hσb : |σ| = halfLineCoord t ∧ decide (0 ≤ σ) = b := by
      cases b <;> simp [hσ, side, abs_of_pos ht0, ht0.le, ht0]
    refine hsq i ⟨⟨(1 / 2, (1 + σ / s) / 2), ⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_⟩
    · linarith [(le_div_iff₀ hs).2 (show -1 * s ≤ σ by linarith [neg_abs_le σ, hσb.1, ht])]
    · linarith [(div_le_one hs).2 (show σ ≤ s by linarith [le_abs_self σ, hσb.1, ht])]
    · show Q _ = Q _
      refine congrArg Q (Eq.trans ?_ e)
      rw [ArcPairs.signedCollar]
      simp only [show s * (2 * ((1 + σ / s) / 2) - 1) = σ by field_simp; ring, hσb,
        halfLineMk_coord, show δ * ((1 / 2 : ℝ) - 1 / 2) = 0 by ring, meridianPt, zero_smul,
        ArcPairs.capCoord_zero]
  · intro x hx
    refine Or.inl (Or.inl ?_)
    rw [X.graph.iUnion_chart_image_support_eq]
    obtain ⟨a, rfl⟩ := hx
    exact Or.inr (mem_iUnion₂.2 ⟨(Q ∘ w.1, w.2), hsnd.ge (Or.inl ⟨w, hw, rfl⟩),
      mem_range_self a⟩)

omit hε hN hdε hd h hg

/-- **Absorbing a gluing cobordism.**  For a normalised parametrisation the gluing of a filling
with the gluing cobordism is the filling with the gluing cobordism absorbed in a collar of any
given depth. -/
theorem exists_absorption (hN : IsNormal P glue N q δ) (hG : M.IsGluing N X)
    {D₀ : ℝ} (hD₀ : 0 < D₀) :
    ∃ j k, BordismB.IsGluing M.toBordismB N.toBordismB X.toBordismB j k ∧
      ∃ Q D s, 0 < s ∧ s < D ∧ D < D₀ ∧ IsAbsorption P glue δ M X j Q D s := by
  obtain ⟨h, hN, hdisc⟩ := hN
  obtain ⟨j₁, j₂, hg, hsupp, hfig1, hfig2, -⟩ := hG
  obtain ⟨ε, hε0, hε⟩ := M.graph.exists_isStraightBelow_outCollar
  obtain ⟨d, hd, hdlt⟩ := exists_between (lt_min (lt_min hD₀ hε0) one_pos)
  simp only [lt_min_iff] at hdlt
  obtain ⟨⟨hdD, hdε⟩, hd1⟩ := hdlt
  have hm := strictMono_absorbDepth hd
  obtain ⟨s, hs4, hs0⟩ := exists_absorbDepth_eq hd (1 / 4)
  have hs : 0 < s := hm.lt_iff_lt.1 (by
    rw [hs4, absorbDepth_of_le hd (by linarith)]; norm_num)
  have hsd : s < d := hm.lt_iff_lt.1 (by
    rw [hs4, absorbDepth_of_ge hd (by linarith)]; linarith)
  have hfst := h.figure_fst_absorbMap hg hd hdε hN hε hsupp hfig1 hs4
  have hsnd := h.figure_snd_absorbMap hg hd hdε hε hfig2 hs hs4
  refine ⟨j₁, j₂, hg, absorbMap M q j₁ j₂ d, d, s, hs, hsd, hdD,
    h.continuous_absorbMap hd hg, h.surjective_absorbMap hd hg, h.absorbMap_eq_iff hd hg,
    fun y hy => h.absorbMap_outEnd hd hg hy,
    fun x hx => absorbMap_eventuallyEq hd (by linarith) hx,
    fun p hp => h.absorbMap_product hd hg (hN.2 p hp), fun x hx hxb => ?_,
    fun i x hx w hw => ?_,
    support_absorbMap (h.continuous_absorbMap hd hg) hs hfst hsnd,
    hfst, hsnd⟩
  · by_cases hxc : x ∈ M.toBordismB.outCollar '' {p | halfLineCoord p.1 ≤ d}
    swap
    · exact (hg.isLocalDiffeomorphAt_left x fun ⟨p, hp, e⟩ =>
        hxc ⟨p, (show halfLineCoord p.1 = 0 from hp).le.trans hd.le, e⟩).congr_of_eventuallyEq
          (absorbMap_eventuallyEq hd (by linarith) hxc)
    obtain ⟨⟨t, y⟩, ht, rfl⟩ := hxc
    obtain ⟨p, hp, rfl⟩ := (hε.1 (t, y) (lt_of_le_of_lt ht hdε)).1 hx
    have ht0 : 0 < halfLineCoord t :=
      lt_of_le_of_ne (halfLineCoord_nonneg t) fun e0 => hxb (by
        rw [← halfLineMk_coord t, ← e0]
        exact BordismB.outEnd_mem_boundary _ _)
    rw [← halfLineMk_coord t]
    exact h.isLocalDiffeomorphAt_absorbMap_collar hd hg ht0 fun _ => hN.1 p hp
  · have := hm.monotone (abs_le.2 hx)
    exact h.isLocalDiffeomorphAt_signedCollar hd hg (discSegment_subset_ball h.width hw)
      (by linarith) (by linarith) fun _ => hdisc.isLocalDiffeomorphAt_signedSide i hw

end IsGluingParam

end DefectTQFT.FRS

end
