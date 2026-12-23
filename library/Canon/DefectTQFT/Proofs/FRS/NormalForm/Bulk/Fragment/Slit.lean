/-
The bend of the fragments pushed below the insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Squares
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SlabAgree
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SliceMove
import Canon.DefectTQFT.Proofs.FRS.Realisation.Contents
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.BendShear
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Points
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Basic

/-!
# The bend pushed down

The shear of the plane which pushes the bend down is read in all frames, and cut off below the
vertical ribbons where they run over it.  It moves the network with the fragments along the bend
of the chart to the one with the fragments along the bend below the insertions, with equal
vectors.

## Main results

* `DefectTQFT.FRS.exists_bendMotion`: the isotopy of the world sheet and the height of the cut-off.
* `DefectTQFT.FRS.haveEqualVectors_slit`: the two networks have equal vectors.
-/

open CategoryTheory Set
open RibbonGraphB (unitSquare)
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

/-- A network whose ribbons and coupons are ribbons and coupons of another has a smaller
figure. -/
theorem Network.figures_subset_of_eqOn {N N' : Network X} {h : X.carrier → ℝ}
    (hr : ∀ r, ∃ r', EqOn (N.strand r) (N'.strand r') (Icc 0 1) ∧
      EqOn (N.framing r) (N'.framing r') (Icc 0 1) ∧
      N.colouring.ribbon r = N'.colouring.ribbon r')
    (hc : ∀ c, ∃ c', EqOn (N.plaque c) (N'.plaque c') unitSquare ∧
      Arrow.mk (N.colouring.coupon c) = Arrow.mk (N'.colouring.coupon c')) :
    N.strandFigure h ⊆ N'.strandFigure h ∧ N.couponFigure ⊆ N'.couponFigure := by
  refine ⟨?_, ?_⟩
  · rintro z ⟨r, s, hs, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨r', e1, e2, e3⟩ := hr r
    refine ⟨r', s, hs, by rwa [← e1 hs], a, ha, b, hb, c, ?_⟩
    have hv : (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
        curveVelocity (N'.strand r') s :=
      congrArg (fun L => L (1 : ℝ)) (mfderivWithin_congr (I := 𝓘(ℝ, ℝ))
        (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (f₁ := N.strand r) (f := N'.strand r') (s := Icc (0 : ℝ) 1)
        e1 (e1 hs))
    exact figurePoint_ext (e1 hs) (congrArg (a • ·) hv)
      (congrArg₂ (fun v w => b • v + c • w) (e2 hs) hv) |>.trans (by rw [e3])
  · rintro w ⟨c, hw, hsame⟩
    obtain ⟨c', e1, e2⟩ := hc c
    refine ⟨c', hw.trans e2, ?_⟩
    rwa [show (fun q : unitSquare => (N'.plaque c' (q : ℝ × ℝ), (0 : ℝ))) =
      fun q : unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ)) from
        funext fun q => by rw [e1 q.2]]

/-- The levels of the ribbons in the slice, save that of the bend, are above the shear. -/
theorem ExitRibbon.above_shear {r : ExitRibbon} (h : r.side = none) (hr : r ≠ .into) {y : ℝ}
    (hy : y ∈ Icc r.modelSpan.1 r.modelSpan.2) : 1 - 53 / 10 * chartEps < y := by
  have := chartEps_pos
  have := chartEps_le
  cases r <;> simp [ExitRibbon.side] at h hr <;>
    simp only [ExitRibbon.modelSpan, ExitRibbon.levels, mem_Icc] at hy <;> linarith [hy.1]

omit [RightRigidCategory C] in
/-- **The isotopy of the world sheet which pushes the bends down**, with a height of cut-off below
the double and below the vertical ribbons where they are over it. -/
theorem exists_bendMotion (h₀ : IsColumnData D F m κ) :
    ∃ (Ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) (t : ℝ), 0 < t ∧
      Ψ.support ⊆ fragmentRegion F ∧ (∀ x ∈ Ψ.support, t ^ 2 < D.height x) ∧
      (∀ b, ∀ q ∈ frameRect, F b q ∈ Ψ.support →
        q ∈ Icc (8 / 5) 9 ×ˢ Icc (-8) (1 - 53 / 10 * chartEps)) ∧
      (∀ b y, y ∈ Icc (-10 : ℝ) (49 / 10) →
        Ψ.toFun 1 (F b (chartBend y, y)) = F b (slitBend y, y)) ∧
      ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, columnProfile s ≤ 1 - 53 / 10 * chartEps →
        t < columnHeight (Real.sqrt (D.height (X.bulkPt b))) (m b) s := by
  obtain ⟨ψ, hψs, hψ⟩ := exists_bendShear
  have := chartEps_pos
  have := chartEps_le
  set S := Icc (8 / 5 : ℝ) 9 ×ˢ Icc (-8 : ℝ) (1 - 53 / 10 * chartEps)
  have hS : S ⊆ Ioo (-6) 10 ×ˢ Ioo (-9) 7 := prod_mono
    (Icc_subset_Ioo (by norm_num) (by norm_num)) (Icc_subset_Ioo (by norm_num) (by linarith))
  have hR : Ioo (-6 : ℝ) 10 ×ˢ Ioo (-9 : ℝ) 7 ⊆ frameRect := prod_mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))
  choose Ψb hΨs hΨb using fun b => (F b).exists_implant ψ
    (hψs.trans (hS.trans (hR.trans (F b).rect_subset)))
  have hsupp : ∀ b, (Ψb b).support ⊆ F b '' S := fun b => hΨs b ▸ image_mono hψs
  have hdom : ∀ b, F b '' S ⊆ F b '' (F b).dom := fun b =>
    image_mono (hS.trans (hR.trans (F b).rect_subset))
  obtain ⟨Ψ, hΨsupp, hΨ⟩ := Clasper.SupportedIsotopy.exists_disjointUnion Ψb fun i j hij =>
    (h₀.disjoint i j hij).mono ((hsupp i).trans (hdom i)) ((hsupp j).trans (hdom j))
  have hat : ∀ b, ∀ q ∈ frameRect, F b q ∈ Ψ.support → q ∈ S ∧ F b q ∈ (Ψb b).support := by
    intro b q hq hm
    rw [hΨsupp] at hm
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hm
    rcases eq_or_ne b' b with rfl | hne
    · obtain ⟨q', hq', e⟩ := hsupp b' hb'
      obtain rfl := (F b').injOn (hS.trans (hR.trans (F b').rect_subset) hq')
        ((F b').rect_subset hq) e
      exact ⟨hq', hb'⟩
    · exact absurd (mem_image_of_mem _ ((F b).rect_subset hq))
        (disjoint_left.1 (h₀.disjoint b' b hne) (hdom b' (hsupp b' hb')))
  have hmove : ∀ b, ∀ q ∈ frameRect, Ψ.toFun 1 (F b q) = F b (ψ.toFun 1 q) := fun b q hq => by
    rw [← hΨb b 1 q ((F b).rect_subset hq)]
    by_cases hm : F b q ∈ Ψ.support
    · exact hΨ b _ (hat b q hq hm).2 1
    · rw [Ψ.fixed 1 _ hm, (Ψb b).fixed 1 _ fun h => hm (hΨsupp ▸ mem_iUnion.2 ⟨b, h⟩)]
  obtain ⟨_, t₀, ha₀, hab₀, ht₀⟩ := Network.IsSliceMove.exists_height D Ψ
  have hlow : ∀ b, ∃ t > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      columnProfile s ≤ 1 - 53 / 10 * chartEps →
        t < columnHeight (Real.sqrt (D.height (X.bulkPt b))) (m b) s := fun b => by
    set K := Icc (0 : ℝ) 1 ∩ columnProfile ⁻¹' Iic (1 - 53 / 10 * chartEps)
    have hK : IsCompact K :=
      isCompact_Icc.inter_right (isClosed_Iic.preimage contDiff_columnProfile.continuous)
    obtain ⟨t, ht, hle⟩ := hK.exists_forall_le'
      (contDiff_columnHeight (Real.sqrt (D.height (X.bulkPt b))) (m b)).continuous.continuousOn
      (a := (0 : ℝ)) fun s hs => columnHeight_pos (h₀.pos b)
        (BulkFrame.bound_le_sqrt D (F b) (h₀.below b)) (hs.1.2.lt_of_ne fun e => by
          have h : columnProfile s ≤ _ := hs.2
          rw [e, columnProfile_one] at h
          linarith)
    exact ⟨t / 2, half_pos ht, fun s hs hg => (half_lt_self ht).trans_le (hle s ⟨hs, hg⟩)⟩
  choose t ht htlt using hlow
  obtain ⟨u, hu, hut⟩ : ∃ u > (0 : ℝ), ∀ b, u ≤ t b := by
    rcases isEmpty_or_nonempty X.Bulk with h | h
    · exact ⟨1, one_pos, fun b => isEmptyElim b⟩
    · obtain ⟨b, hb⟩ := Finite.exists_min t
      exact ⟨t b, ht b, hb⟩
  refine ⟨Ψ, min t₀ u, lt_min (ha₀.trans hab₀) hu, ?_, fun x hx => ?_,
    fun b q hq h => (hat b q hq h).1, fun b y hy => ?_,
    fun b s hs hg => ((min_le_right _ _).trans (hut b)).trans_lt (htlt b s hs hg)⟩
  · rw [hΨsupp, iUnion_subset_iff]
    exact fun b => (hsupp b).trans ((image_mono hS).trans
      (subset_iUnion_of_subset b Subset.rfl))
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (lt_min (ha₀.trans hab₀) hu).le (min_le_left _ _) 2)
      (ht₀ x hx)
  · obtain ⟨h1, h2⟩ := isBend_chartBend.mem y
    rw [hmove b _ ⟨⟨by linarith, by linarith⟩, by linarith [hy.1], by linarith [hy.2]⟩, hψ]

/-- **The isotopy moves the one model to the other.** -/
theorem agreeOn_slabMotion_fragmentModel (h₀ : IsColumnData D F m κ)
    {Ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier} {a t : ℝ} (ha : 0 < a) (hat : a < t)
    (hsq : ∀ b, ∀ q ∈ frameRect, F b q ∈ Ψ.support →
      q ∈ Icc (8 / 5) 9 ×ˢ Icc (-8) (1 - 53 / 10 * chartEps))
    (hbend : ∀ b y, y ∈ Icc (-10 : ℝ) (49 / 10) →
      Ψ.toFun 1 (F b (chartBend y, y)) = F b (slitBend y, y))
    (hcol : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, columnProfile s ≤ 1 - 53 / 10 * chartEps →
      t < columnHeight (Real.sqrt (D.height (X.bulkPt b))) (m b) s) :
    Network.AgreeOn D.height ((fragmentModel isBend_chartBend h₀).slabMotion Ψ ha hat).moved
      (fragmentModel isBend_slitBend h₀) univ := by
  set M := (fragmentModel isBend_chartBend h₀).slabMotion Ψ ha hat
  set Φ := slabLift Ψ (heightCutoff a t) (contDiff_heightCutoff a t) 1
  have hzero : heightCutoff a t 0 = 1 :=
    heightCutoff_of_abs_le ha.le hat (by rw [abs_zero]; exact ha.le)
  have hp := chartEps_pos
  have hl := chartEps_le
  have hfix : ∀ b, ∀ q ∈ frameRect, 1 - 53 / 10 * chartEps < q.2 → Ψ.toFun 1 (F b q) = F b q :=
    fun b q hq hlt => Ψ.fixed 1 _ fun h => (hsq b q hq h).2.2.not_gt hlt
  have hplane : ∀ b (r : ExitRibbon), r.side = none → ∀ s ∈ Icc (0 : ℝ) 1,
      Ψ.toFun 1 (F b (r.modelCurve chartBend s)) = F b (r.modelCurve slitBend s) := by
    intro b r hr s hs
    have hy := r.modelLevel_mem hs
    by_cases he : r = .into
    · subst he
      simp only [ExitRibbon.modelSpan] at hy
      exact hbend b _ hy
    · rw [hfix b _ (r.modelCurve_mem_frameRect isBend_chartBend hs) (r.above_shear hr he hy)]
      cases r <;> first | exact absurd rfl he | rfl
  have hcolumn : ∀ b above, ∀ s ∈ Icc (0 : ℝ) 1,
      (Φ : X.carrier × ℝ → X.carrier × ℝ) =ᶠ[𝓝 ((F b).columnStrand
        (Real.sqrt (D.height (X.bulkPt b))) (m b) above s)] id := by
    intro b above s hs
    set p := (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s
    by_cases hS : p.1 ∈ Ψ.support
    · have hg := columnProfile_mem_Icc hs
      have hsl := columnSlot_mem above
      obtain ⟨hx, hy⟩ := hsq b (columnSlot above * columnProfile s, columnProfile s)
        ⟨⟨by nlinarith [hg.1, hsl.1], by nlinarith [hg.2, hsl.2, hg.1]⟩,
          by linarith [hg.1], by linarith [hg.2]⟩ hS
      have hab : t < |p.2| := by
        show t < |columnSide above * columnHeight _ _ s|
        rw [abs_mul, abs_columnSide, _root_.one_mul]
        exact (hcol b s hs hy.2).trans_le (le_abs_self _)
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds
        (show t < |p.2| from hab)] with z hz
      exact slabLift_eq_self Ψ _ (contDiff_heightCutoff a t) 1
        (Or.inr (heightCutoff_of_le_abs ha.le hat (le_of_lt hz)))
    · filter_upwards [(Ψ.isCompact_support.isClosed.isOpen_compl.preimage
        continuous_fst).mem_nhds (show p ∈ Prod.fst ⁻¹' Ψ.supportᶜ from hS)] with z hz
      exact slabLift_eq_self Ψ _ (contDiff_heightCutoff a t) 1 (Or.inl hz)
  have hribbon : ∀ b r,
      EqOn (M.moved.strand (fragmentRibbon isBend_chartBend h₀ b r))
        ((fragmentModel isBend_slitBend h₀).strand (fragmentRibbon isBend_slitBend h₀ b r))
        (Icc 0 1) ∧
      EqOn (M.moved.framing (fragmentRibbon isBend_chartBend h₀ b r))
        ((fragmentModel isBend_slitBend h₀).framing (fragmentRibbon isBend_slitBend h₀ b r))
        (Icc 0 1) := by
    intro b r
    obtain ⟨e1, f1, -⟩ := fragmentModel_strand isBend_chartBend h₀ b r
    obtain ⟨e2, f2, -⟩ := fragmentModel_strand isBend_slitBend h₀ b r
    rw [e2, f2]
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · show Φ ((fragmentModel isBend_chartBend h₀).strand _ s) = _
      rw [e1]
      cases hr : r.side with
      | none =>
        simp only [BulkFrame.fragmentStrand, hr]
        rw [slabLift_apply, hzero, _root_.one_mul]
        exact Prod.ext (hplane b r hr s hs) rfl
      | some above =>
        simp only [BulkFrame.fragmentStrand, hr]
        exact (hcolumn b above s hs).self_of_nhds
    · show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        ((fragmentModel isBend_chartBend h₀).strand _ s)
        ((fragmentModel isBend_chartBend h₀).framing _ s) : EuclideanSpace ℝ (Fin 2) × ℝ) = _
      rw [e1, f1]
      have key : ∀ (p p' : X.carrier × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ), p = p' →
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p w :
              EuclideanSpace ℝ (Fin 2) × ℝ) =
            mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p' w := by
        rintro p _ w rfl
        rfl
      cases hr : r.side with
      | none =>
        refine (key ((F b).fragmentStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) chartBend r s)
          (F b (r.modelCurve chartBend s), (0 : ℝ)) _
          (by simp only [BulkFrame.fragmentStrand, hr])).trans ?_
        simp only [BulkFrame.fragmentFraming, hr]
        rw [mfderiv_slabLift_one Ψ (contDiff_heightCutoff a t)
          (p := (F b (r.modelCurve chartBend s), (0 : ℝ)))
          (heightCutoff_eventuallyEq ha.le hat (by simpa using ha))]
        exact Prod.ext (ContinuousLinearMap.map_zero _) rfl
      | some above =>
        refine (key ((F b).fragmentStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) chartBend r s)
          ((F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s) _
          (by simp only [BulkFrame.fragmentStrand, hr])).trans ?_
        simp only [BulkFrame.fragmentFraming, hr]
        rw [(hcolumn b above s hs).mfderiv_eq, mfderiv_id]
        rfl
  have hcoupon : ∀ b c, EqOn (M.moved.plaque (fragmentCoupon isBend_chartBend h₀ b c))
      ((fragmentModel isBend_slitBend h₀).plaque (fragmentCoupon isBend_slitBend h₀ b c))
      unitSquare := fun b c q hq => by
    show Ψ.toFun 1 ((fragmentModel isBend_chartBend h₀).plaque _ q) = _
    rw [(fragmentModel_plaque isBend_chartBend h₀ b c).1,
      (fragmentModel_plaque isBend_slitBend h₀ b c).1]
    refine hfix b _ (c.modelSquare_mem_frameRect hq) ?_
    obtain ⟨-, hy⟩ := c.modelSquare_mem hq
    cases c <;> simp only [ExitCoupon.rect, mem_Icc] at hy ⊢ <;> linarith [hy.1]
  have hcolour : ∀ b r,
      M.moved.colouring.ribbon (fragmentRibbon isBend_chartBend h₀ b r) =
        (fragmentModel isBend_slitBend h₀).colouring.ribbon
          (fragmentRibbon isBend_slitBend h₀ b r) := fun b r =>
    (fragmentModel_strand isBend_chartBend h₀ b r).2.2.trans
      (fragmentModel_strand isBend_slitBend h₀ b r).2.2.symm
  have hmorph : ∀ b c,
      Arrow.mk (M.moved.colouring.coupon (fragmentCoupon isBend_chartBend h₀ b c)) =
        Arrow.mk ((fragmentModel isBend_slitBend h₀).colouring.coupon
          (fragmentCoupon isBend_slitBend h₀ b c)) := fun b c =>
    (fragmentModel_coupon isBend_chartBend h₀ b c).trans
      (fragmentModel_coupon isBend_slitBend h₀ b c).symm
  obtain ⟨h1, h2⟩ := Network.figures_subset_of_eqOn (h := D.height) (N := M.moved)
    (N' := fragmentModel isBend_slitBend h₀) (fun ρ => by
      obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon isBend_chartBend h₀ ρ
      exact ⟨_, (hribbon b r).1, (hribbon b r).2, hcolour b r⟩) fun c => by
      obtain ⟨b, d, rfl⟩ := exists_fragmentCoupon isBend_chartBend h₀ c
      exact ⟨_, hcoupon b d, hmorph b d⟩
  obtain ⟨h3, h4⟩ := Network.figures_subset_of_eqOn (h := D.height) (N' := M.moved)
    (N := fragmentModel isBend_slitBend h₀) (fun ρ => by
      obtain ⟨b, r, rfl⟩ := exists_fragmentRibbon isBend_slitBend h₀ ρ
      exact ⟨_, (hribbon b r).1.symm, (hribbon b r).2.symm, (hcolour b r).symm⟩) fun c => by
      obtain ⟨b, d, rfl⟩ := exists_fragmentCoupon isBend_slitBend h₀ c
      exact ⟨_, (hcoupon b d).symm, (hmorph b d).symm⟩
  exact ⟨by rw [h1.antisymm h3], by rw [h2.antisymm h4]⟩

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

/-- **The bend is pushed down by an isotopy of the slice**: the networks with the fragments along
the two bends have equal vectors. -/
theorem haveEqualVectors_slit {N H₀ H₁ : Network X} (hN : N.IsPrepared D depth proj F)
    (h₀ : IsColumnData D F m κ)
    (e₀ : Network.IsSplice (fragmentRegion F) (fragmentModel isBend_chartBend h₀) N.unpaired H₀)
    (e₁ : Network.IsSplice (fragmentRegion F) (fragmentModel isBend_slitBend h₀) N.unpaired H₁) :
    HaveEqualVectors Z.map Z.unit D H₀ H₁ := by
  obtain ⟨Ψ, t, ht, hΨO, hΨh, hsq, hbend, hcol⟩ := exists_bendMotion h₀
  set O := fragmentRegion F
  have hout := hN.plaque_unpaired_subset_or_disjoint
  have hcases : ∀ c, H₀.plaque c '' unitSquare ⊆ O ∨ Disjoint (H₀.plaque c '' unitSquare) O :=
    fun c => (e₀.coupon c).imp (fun h => h.1) fun h => h.1.mono_right subset_closure
  set H := (H₀.slabMotion Ψ (half_pos ht) (half_lt_self ht)).moved
  have hin : Network.AgreeOn D.height H H₁ O :=
    (((e₀.agreeOn_in fun c => Or.inl (fragmentModel_plaque_subset _ h₀ c)).slabMotion hΨO
      hΨh).trans ((agreeOn_slabMotion_fragmentModel h₀ (half_pos ht) (half_lt_self ht) hsq hbend
        hcol).mono (subset_univ O))).trans
      (e₁.agreeOn_in fun c => Or.inl (fragmentModel_plaque_subset _ h₀ c)).symm
  have houtside : Network.AgreeOn D.height H H₁ Oᶜ :=
    ((Network.agreeOn_slabMotion_compl hΨO hcases hΨh).trans (e₀.agreeOn_out hout)).trans
      (e₁.agreeOn_out hout).symm
  have hall : Network.AgreeOn D.height H H₁ univ :=
    Network.AgreeOn.of_inter_of_sdiff (O := O) (hin.mono inter_subset_right)
      (houtside.mono fun x hx => hx.2)
  refine (H₀.haveEqualVectors_slabMotion Z Ψ (half_pos ht) (half_lt_self ht) hΨh).trans ?_
  exact ⟨⟨fun ⟨M, hM⟩ => ⟨M, hM.of_agreeOn_univ hall⟩,
      fun ⟨M, hM⟩ => ⟨M, hM.of_agreeOn_univ hall.symm⟩⟩,
    fun M M' hM hM' => (hM.of_agreeOn_univ hall).fillingVector_eq Z hM'⟩

end DefectTQFT.FRS

end
