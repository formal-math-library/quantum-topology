/-
The regions after a slide at a site inside an open set of the surface.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.BandRegion
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Faces
import Mathlib.Analysis.Complex.Norm

/-!
# The regions after a slide

Let a slide take place at a site inside an open set `O`, the marked regions being those whose
closure leaves `O` and the others open discs.  The regions off the band are pieces of old discs
cut by the new circle or old marked regions.  The one through the band is the region across the
edge that is slid with the band and one strip joined to it.  So again the regions with closure in
`O` are discs, and those that leave it are the marked ones of the slid map.

## Main results

* `Sutured.Nice.IsSlideIn.not_closure_region_iff`: the regions which leave the open set are the
  marked ones of the slid map;
* `Sutured.Nice.IsSlideIn.disc_slid`: the others are open discs.
-/

noncomputable section

open Set Filter Function Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Slide
open Canon.Floer.Heegaard.Nice (sgn sgn_true sgn_false)
open Canon (squeezeLine strictMono_squeezeLine squeezeLine_zero)
open scoped Manifold ContDiff

namespace Sutured.Nice

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

/-- A point of a set in the closure of a component of it is in that component. -/
theorem closure_connectedComponentIn_inter_subset {X : Type*} [TopologicalSpace X] {U : Set X}
    {x : X} : closure (connectedComponentIn U x) ∩ U ⊆ connectedComponentIn U x := by
  rintro y ⟨hy, hyU⟩
  by_cases hx : x ∈ U
  · have := (isPreconnected_connectedComponentIn (F := U) (x := x)).subset_closure
      (subset_insert y _) (insert_subset hy subset_closure)
    exact this.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hx))
      (insert_subset hyU (connectedComponentIn_subset U x)) (mem_insert y _)
  · simp [connectedComponentIn_eq_empty hx] at hy

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- A point of the complement has a region, which is the component of the point. -/
theorem exists_regionSet_eq {z : S} (hz : z ∈ H.complement) :
    ∃ R, z ∈ H.regionSet R ∧ H.regionSet R = connectedComponentIn H.complement z :=
  ⟨_, mem_regionSet.2 ⟨hz, rfl⟩, regionSet_eq_connectedComponentIn (mem_regionSet.2 ⟨hz, rfl⟩)⟩

/-- The setting: a slide at a site inside an open set, marked by the regions that leave it. -/
structure IsSlideIn (site : H.SlideSite o) (F : H.CurveFrame o) (t e : H.Dart) (O : Set S) :
    Prop where
  ends : site.AreEnds F t e
  canSlide : F.toSquareMap.CanSlide t e
  marked_iff : ∀ d, F.toSquareMap.marked d ↔
    ¬ closure (H.regionSet (dartRegion F.isTransverse d)) ⊆ O
  disc : ∀ z ∈ H.complement, closure (connectedComponentIn H.complement z) ⊆ O →
    Nonempty (connectedComponentIn H.complement z ≃ₜ Metric.ball (0 : ℂ) 1)
  subset : site.map '' bridgeDomain site.width ⊆ O

variable {site : H.SlideSite o} {F : H.CurveFrame o} {t e : H.Dart} {O : Set S}
  (hs : IsSlideIn site F t e O)
include hs

theorem IsSlideIn.times_over_nonempty : (F.times false site.over).Nonempty := by
  obtain ⟨-, s, σ, -, -, h⟩ := hs.ends.onEdge_over
  exact ⟨s, h.mem_times⟩

/-- The regions on the side slid over do not leave the open set. -/
theorem IsSlideIn.closure_below {d : H.Dart} (hd : site.IsBelow F d) :
    closure (H.regionSet (dartRegion F.isTransverse d)) ⊆ O :=
  not_not.1 (mt (hs.marked_iff d).2
    (hs.canSlide.not_marked_side d ((SlideSite.mem_side_iff hs.ends).2 hd)))

/-- The new circle avoids the regions which leave the open set. -/
theorem IsSlideIn.disjoint_slidCircle {z : S}
    (hm : ¬ closure (connectedComponentIn H.complement z) ⊆ O) :
    Disjoint (connectedComponentIn H.complement z) site.slidCircle := by
  refine Set.disjoint_left.2 fun y hy hL => hm ?_
  have hyc := connectedComponentIn_subset _ _ hy
  obtain ⟨q, hq, rfl⟩ := site.slidCircle_subset hL
  obtain ⟨n, s, hs'⟩ := (site.mem_slidCircle_iff hq).1 hL
  have hyI := loopY_mem_Icc site.width s
  rw [show loopY site.width s = q.2 from congrArg Prod.snd hs'] at hyI
  have h0 : 0 < q.2 := hyI.1.lt_of_ne fun h0 => hyc (Or.inr (mem_iUnion.2 ⟨site.src, by
    rw [show q = (q.1, 0) from Prod.ext rfl h0.symm]; exact site.map_mem_beta_src⟩))
  obtain ⟨d, hd, hdq⟩ := site.exists_below_of_mem F hs.ends.hasFootBands hs.times_over_nonempty h0
    (by linarith [hyI.2])
    ((site.column_or_high_of_mem_slidCircle hq hL).imp_right fun h => h.resolve_left h0.ne') hyc
  rw [connectedComponentIn_eq hy, ← regionSet_eq_connectedComponentIn hdq]
  exact hs.closure_below hd

omit hs [T2Space S] in
/-- Off the new circle an old point of the complement is in the new one. -/
theorem diff_slidCircle_subset :
    H.complement \ site.slidCircle ⊆ site.slidSystem.complement := fun _ hz =>
  site.mem_complement_slidSystem.2
    ⟨fun h => hz.1 (Or.inl h), hz.2, fun l _ hl => hz.1 (Or.inr (mem_iUnion.2 ⟨l, hl⟩))⟩

/-- A region which leaves the open set stays within one new region. -/
theorem IsSlideIn.subset_slidComponent {z : S} (hz : z ∈ H.complement)
    (hm : ¬ closure (connectedComponentIn H.complement z) ⊆ O) :
    connectedComponentIn H.complement z ⊆ connectedComponentIn site.slidSystem.complement z :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz)
    fun _ hy => diff_slidCircle_subset
      ⟨connectedComponentIn_subset _ _ hy, Set.disjoint_left.1 (hs.disjoint_slidCircle hm) hy⟩

omit hs [T2Space S] in
/-- A new region off the band is a piece of an old region cut by the new circle. -/
theorem slidComponent_eq {z : S} (hz : z ∈ site.slidSystem.complement)
    (hb : site.belowBridge ∉ connectedComponentIn site.slidSystem.complement z) :
    z ∈ H.complement ∧ connectedComponentIn site.slidSystem.complement z =
      connectedComponentIn (connectedComponentIn H.complement z \ site.slidCircle) z := by
  obtain ⟨R', hzR, hR⟩ := exists_regionSet_eq (H := site.slidSystem) hz
  have hsrc : ∀ y ∈ connectedComponentIn site.slidSystem.complement z, y ∉ H.beta site.src :=
    fun y hy hys => hb (hR ▸ site.exists_regionSet_of_mem_src (connectedComponentIn_subset _ _ hy)
      hys (hR.symm ▸ hy))
  have hH : connectedComponentIn site.slidSystem.complement z ⊆ H.complement := fun y hy =>
    site.mem_complement_of_notMem_src (connectedComponentIn_subset _ _ hy) (hsrc y hy)
  have hzH := hH (mem_connectedComponentIn hz)
  refine ⟨hzH, Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hz) fun y hy => ⟨?_, ?_⟩) ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) hH hy
  · exact (site.mem_complement_slidSystem.1 (connectedComponentIn_subset _ _ hy)).2.1
  · exact connectedComponentIn_mono z
      fun y hy => diff_slidCircle_subset ⟨connectedComponentIn_subset _ _ hy.1, hy.2⟩

/-- Off the band a new region leaves the open set exactly when the old one does. -/
theorem IsSlideIn.closure_slidComponent_iff {z : S} (hz : z ∈ site.slidSystem.complement)
    (hb : site.belowBridge ∉ connectedComponentIn site.slidSystem.complement z) :
    closure (connectedComponentIn site.slidSystem.complement z) ⊆ O ↔
      closure (connectedComponentIn H.complement z) ⊆ O := by
  obtain ⟨hzH, he⟩ := slidComponent_eq hz hb
  constructor
  · intro hcl
    by_contra hm
    exact hm ((closure_mono (hs.subset_slidComponent hzH hm)).trans hcl)
  · rw [he]
    exact (closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset)).trans

omit hs in
/-- Each point of the new circle in a region is joined along it to the outside of the region. -/
theorem exists_arc_out (F : H.CurveFrame o) (z : S) {g : S}
    (hg : g ∈ connectedComponentIn H.complement z ∩ site.slidCircle) :
    ∃ Q : Set S, IsPreconnected Q ∧ g ∈ Q ∧
      Q ⊆ connectedComponentIn H.complement z ∩ site.slidCircle ∧
      ¬ closure Q ⊆ connectedComponentIn H.complement z := by
  set R := connectedComponentIn H.complement z
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨hgR, u, rfl⟩ := hg
  -- the loop meets the circle that is slid
  have hsrc : site.slidParam (-(1 / 4)) ∈ H.beta site.src := by
    have hr := site.width_pos
    rw [SlideSite.slidParam, show 2 * Real.pi * (-(1 / 4)) = -(Real.pi / 2) by ring,
      show loop site.width (-(Real.pi / 2)) = (loopX site.width (-(Real.pi / 2)), 0) from
        Prod.ext rfl (by
          show loopY site.width _ = 0
          rw [loopY, Real.sin_neg, Real.sin_pi_div_two, step_eq_zero, mul_zero]
          rw [div_le_iff₀ hr]
          linarith [site.width_le])]
    exact site.map_mem_beta_src
  have hout : ∃ v, u ≤ v ∧ site.slidParam v ∉ R := by
    obtain ⟨n, hn⟩ := exists_nat_ge (u + 1 / 4)
    refine ⟨-(1 / 4) + n, by linarith, fun h => ?_⟩
    have hper := site.periodic_slidParam.nat_mul n (-(1 / 4))
    rw [mul_one] at hper
    rw [hper] at h
    exact connectedComponentIn_subset _ _ h (Or.inr (mem_iUnion.2 ⟨_, hsrc⟩))
  obtain ⟨v, huv, hv⟩ := hout
  have hc : Continuous site.slidParam := site.contMDiff_slidParam.continuous
  have hRo : IsOpen R := F.isOpen_complement.connectedComponentIn
  set A := Icc u v ∩ site.slidParam ⁻¹' Rᶜ
  have hA : IsClosed A := isClosed_Icc.inter (hRo.isClosed_compl.preimage hc)
  have hAb : BddBelow A := ⟨u, fun x hx => hx.1.1⟩
  have hm := hA.csInf_mem ⟨v, ⟨huv, le_rfl⟩, hv⟩ hAb
  set b := sInf A
  have hub : u < b := hm.1.1.lt_of_ne fun he => hm.2 (he ▸ hgR)
  refine ⟨site.slidParam '' Ico u b, isPreconnected_Ico.image _ hc.continuousOn,
    ⟨u, ⟨le_rfl, hub⟩, rfl⟩, ?_, fun h => hm.2 (h ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨by_contra fun hxR => (csInf_le hAb ⟨⟨hx.1, hx.2.le.trans hm.1.2⟩, hxR⟩).not_gt hx.2,
      x, rfl⟩
  · exact image_closure_subset_closure_image hc
      ⟨b, by rw [closure_Ico hub.ne]; exact ⟨hub.le, le_rfl⟩, rfl⟩

/-- Off the band a region with closure in the open set is a disc. -/
theorem IsSlideIn.disc_slidComponent {z : S} (hz : z ∈ site.slidSystem.complement)
    (hb : site.belowBridge ∉ connectedComponentIn site.slidSystem.complement z)
    (hcl : closure (connectedComponentIn site.slidSystem.complement z) ⊆ O) :
    Nonempty (connectedComponentIn site.slidSystem.complement z ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨hzH, he⟩ := slidComponent_eq hz hb
  rw [he]
  exact nonempty_homeomorph_ball_of_cut (hs.disc z hzH ((hs.closure_slidComponent_iff hz hb).1 hcl))
    (F.isOpen_complement.connectedComponentIn.sdiff site.slidCurve.isCompact_range.isClosed)
    (fun g hg => exists_arc_out F z hg)
    ⟨mem_connectedComponentIn hzH, (site.mem_complement_slidSystem.1 hz).2.1⟩

/-- The point below the bridge is in the region across the edge that is slid. -/
theorem IsSlideIn.belowBridge_mem :
    site.belowBridge ∈ H.regionSet (dartRegion F.isTransverse (H.flipDart false t)) :=
  site.belowBridge_mem_regionSet hs.ends.hasFootBands (hs.ends.onEdge_betaEnd true true)

omit hs [T2Space S] in
theorem belowBridge_mem_complement : site.belowBridge ∈ site.slidSystem.complement :=
  (site.column_subset_complement site.belowBridge_mem_column).2

omit hs [T2Space S] in
theorem belowBridge_notMem_slidCircle : site.belowBridge ∉ site.slidCircle :=
  (site.mem_complement_slidSystem.1 belowBridge_mem_complement).2.1

/-- The component of the point below the bridge in the region before the slide. -/
theorem IsSlideIn.belowComponent_eq :
    connectedComponentIn H.complement site.belowBridge =
      H.regionSet (dartRegion F.isTransverse (H.flipDart false t)) :=
  (regionSet_eq_connectedComponentIn hs.belowBridge_mem).symm

/-- The region through the band leaves the open set when the one across the edge slid is
marked. -/
theorem IsSlideIn.not_closure_bandComponent (hm : F.toSquareMap.marked (H.flipDart false t)) :
    ¬ closure (connectedComponentIn site.slidSystem.complement site.belowBridge) ⊆ O := fun hcl =>
  (hs.marked_iff _).1 hm (hs.belowComponent_eq ▸
    (closure_mono (hs.subset_slidComponent
      (site.column_subset_complement site.belowBridge_mem_column).1
      (hs.belowComponent_eq ▸ (hs.marked_iff _).1 hm))).trans hcl)

/-- Otherwise its closure is in the open set. -/
theorem IsSlideIn.closure_bandComponent (hm : ¬ F.toSquareMap.marked (H.flipDart false t)) :
    closure (connectedComponentIn site.slidSystem.complement site.belowBridge) ⊆ O := by
  obtain ⟨R', hB, hR'⟩ := exists_regionSet_eq (H := site.slidSystem)
    (belowBridge_mem_complement (site := site))
  rw [← hR']
  have hr := site.width_pos
  have hsrc : IsClosed (H.beta site.src) := (F.isCompact_circle false site.src).isClosed
  refine (closure_mono (site.regionSet_subset_of_belowBridge_mem F hB hs.belowBridge_mem)).trans ?_
  rw [closure_union, closure_union, hsrc.closure_eq]
  refine union_subset (union_subset (not_not.1 (mt (hs.marked_iff _).2 hm)) ?_) ?_
  · exact ((closure_mono site.stripSet_subset_pantsImage).trans
      site.isClosed_pantsImage.closure_subset).trans
        ((image_mono site.pants_subset_bridgeDomain).trans hs.subset)
  · rw [← site.range_src]
    rintro _ ⟨x, rfl⟩
    exact hs.subset (mem_image_of_mem _ (Or.inl (by norm_num)))

omit hs in
/-- The window of the edge at the end of the bridge on the circle slid over. -/
theorem exists_bandWindow (hf : site.HasFootBands F)
    (hne : (F.times false site.over).Nonempty) :
    ∃ a b, IsBandWindow site.width a b ∧ site.map (a, 3) ∈ H.alphaUnion ∧
      site.map (b, 3) ∈ H.alphaUnion ∧ ∀ x ∈ Ioo a b, site.map (x, 3) ∉ H.alphaUnion := by
  obtain ⟨a, ha, hax, hfa⟩ := F.exists_next hne 0 false
  obtain ⟨b, hb, hbx, hfb⟩ := F.exists_next hne 0 true
  simp only [sgn_false, sgn_true, one_mul, neg_mul, sub_zero] at hax hbx
  have hfree : ∀ x ∈ Ioo a b, x ∉ F.times false site.over := by
    intro x hx hxt
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact hfa x (by simp; linarith) (by simp; linarith [hx.1]) hxt
    · exact (site.alpha_notMem 0 (by simpa using site.width_pos)).2
        ((site.mem_times_foot hf true 0).1 hxt)
    · exact hfb x (by simp; linarith) (by simp; linarith [hx.2]) hxt
  have hα : ∀ x, x ∈ F.times false site.over ↔ site.map (x, 3) ∈ H.alphaUnion := fun x =>
    site.mem_times_foot hf true x
  have hw : ∀ x ∈ F.times false site.over, ∀ n : ℤ, site.width ≤ |x - n| := fun x hx =>
    site.width_le_of_mem_alpha (b := true) ((hα x).1 hx)
  have hadd : ∀ x ∈ F.times false site.over, ∀ n : ℤ, x + n ∈ F.times false site.over :=
    fun x hx n => (F.times_add_int n).2 hx
  have ha0 := hw a ha 0
  have hb0 := hw b hb 0
  rw [Int.cast_zero, sub_zero, abs_of_neg (by linarith)] at ha0
  rw [Int.cast_zero, sub_zero, abs_of_pos hbx] at hb0
  have hab : b ≤ a + 1 := by
    by_contra! h
    have h1 := hadd a ha 1
    push_cast at h1
    exact hfree (a + 1) ⟨by linarith, h⟩ h1
  have hr := site.width_pos
  refine ⟨a, b, ⟨hr, site.width_le, by linarith, hb0, ?_, ?_, hab⟩, (hα a).1 ha, (hα b).1 hb,
    fun x hx h => hfree x hx ((hα x).2 h)⟩
  · by_contra! h
    have h1 := hw a ha (-1)
    push_cast at h1
    rcases le_or_gt a (-1) with h2 | h2
    · rw [abs_of_nonpos (by linarith)] at h1
      linarith [hab]
    · rw [abs_of_pos (by linarith)] at h1
      linarith
  · by_contra! h
    have h1 := hw b hb 1
    push_cast at h1
    rcases le_or_gt 1 b with h2 | h2
    · rw [abs_of_nonneg (by linarith)] at h1
      linarith [hab]
    · rw [abs_of_neg (by linarith)] at h1
      linarith

omit hs [T2Space S] in
/-- In a window the site is injective. -/
theorem injOn_bandRegion {a b : ℝ} (hw : IsBandWindow site.width a b) :
    InjOn site.map (bandRegion site.width a b) := by
  intro p hp q hq he
  obtain ⟨h2, n, hn⟩ := site.injective_mod p (bandRegion_subset_bridgeDomain hw hp) q
    (bandRegion_subset_bridgeDomain hw hq) he
  obtain ⟨hp1, hp2⟩ := hw.fst_mem hp
  obtain ⟨hq1, hq2⟩ := hw.fst_mem hq
  have := hw.right_le_add
  obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by
    exact_mod_cast (abs_lt.2 ⟨by linarith, by linarith⟩ : |(n : ℝ)| < 1))
  exact Prod.ext (by simpa using hn.symm) h2

/-- **The region through the band is a disc.** -/
theorem IsSlideIn.disc_bandComponent (hm : ¬ F.toSquareMap.marked (H.flipDart false t)) :
    Nonempty (connectedComponentIn site.slidSystem.complement site.belowBridge ≃ₜ
      Metric.ball (0 : ℂ) 1) := by
  classical
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hr := site.width_pos
  have hbH : site.belowBridge ∈ H.complement :=
    (site.column_subset_complement site.belowBridge_mem_column).1
  obtain ⟨a, b, hw, hαa, hαb, hfree⟩ :=
    exists_bandWindow hs.ends.hasFootBands hs.times_over_nonempty
  set T := bandRegion site.width a b
  set B := Ioo (-site.width) site.width ×ˢ Ioo (-(1 / 2) : ℝ) 0
  set R := connectedComponentIn H.complement site.belowBridge
  set U₁ := connectedComponentIn (R \ site.slidCircle) site.belowBridge
  set U₂ := site.map '' T
  set N := connectedComponentIn site.slidSystem.complement site.belowBridge
  have hTd := bandRegion_subset_bridgeDomain hw
  have hTi := injOn_bandRegion (site := site) hw
  have hBT : B ⊆ T := fun q hq => ⟨Or.inr ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩, fun hc => by
    linarith [hq.2.2, show loopLow site.width q.1 ≤ q.2 from hc.2.1,
      (loopLow_mem_Icc hr q.1).1]⟩
  have h0B : ((0 : ℝ), (-(1 / 4) : ℝ)) ∈ B := ⟨⟨by linarith, hr⟩, by norm_num, by norm_num⟩
  have hbelow : site.map '' (Ioo (-site.width) site.width ×ˢ Iio 0) ⊆ U₁ := by
    refine site.isPreconnected_column.subset_connectedComponentIn site.belowBridge_mem_column
      fun z hz => ⟨?_, (site.mem_complement_slidSystem.1 (site.column_subset_complement hz).2).2.1⟩
    exact site.isPreconnected_column.subset_connectedComponentIn site.belowBridge_mem_column
      (fun w hw' => (site.column_subset_complement hw').1) hz
  have hB₁ : site.map '' B ⊆ U₁ := by
    refine (image_mono ?_).trans hbelow
    exact Set.prod_mono Subset.rfl fun y hy => hy.2
  have hU₁H : U₁ ⊆ R \ site.slidCircle := connectedComponentIn_subset _ _
  have hU₁c : U₁ ⊆ site.slidSystem.complement := fun z hz =>
    diff_slidCircle_subset ⟨connectedComponentIn_subset _ _ (hU₁H hz).1, (hU₁H hz).2⟩
  have hbp : site.belowBridge ∉ site.pantsImage 0 := by
    rintro ⟨q, hq, he⟩
    obtain ⟨h', -⟩ := site.injective_mod q (site.pants_subset_bridgeDomain hq) _
      (Or.inl (show (-(1 / 4) : ℝ) < 1 by norm_num)) he
    have h0 : (0 : ℝ) ≤ q.2 := by have := hq.1.1; simpa using this
    linarith [show q.2 = -(1 / 4) from h']
  have hU₁p : Disjoint U₁ (site.pantsImage 0) := by
    have hsub : U₁ ⊆ (site.pantsImage 0)ᶜ := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        site.isClosed_pantsImage.isOpen_compl site.isOpen_stripSet
        (Set.disjoint_left.2 fun y hy hy' => hy (site.stripSet_subset_pantsImage hy'))
        (fun y hy => ?_) ⟨_, mem_connectedComponentIn ⟨mem_connectedComponentIn hbH,
          belowBridge_notMem_slidCircle⟩, hbp⟩
      by_cases hp : y ∈ site.pantsImage 0
      · exact Or.inr ((site.mem_stripSet_or_src (hU₁c hy) hp).resolve_right fun h =>
          connectedComponentIn_subset _ _ (hU₁H hy).1 (Or.inr (mem_iUnion.2 ⟨_, h⟩)))
      · exact Or.inl hp
    exact Set.disjoint_left.2 fun y hy => hsub hy
  have hhigh : ∀ q ∈ T, 0 ≤ q.2 → site.map q ∈ site.pantsImage 0 := fun q hq h0 =>
    ⟨q, ⟨⟨by simpa using h0, (snd_mem_bandRegion hq).2.le⟩, fun ho =>
      hq.2 ((mem_closedHole_iff hr site.width_le).2 (Or.inl ho))⟩, rfl⟩
  have hlowB : ∀ q ∈ T, q.2 < 0 → q ∈ B := fun q hq hy => by
    rcases hq.1 with ⟨-, h1, -⟩ | ⟨hx, h1, -⟩
    exacts [absurd h1 hy.le.not_gt, ⟨hx, h1, hy⟩]
  -- the band region is in the complement
  have hU₂c : U₂ ⊆ site.slidSystem.complement := by
    rintro _ ⟨q, hq, rfl⟩
    refine site.mem_complement_slidSystem.2 ⟨fun hα => ?_, fun hL => ?_, fun l hl hβ => ?_⟩
    · rcases lt_or_ge |q.1| site.width with hx | hx
      · exact site.alpha_notMem_column (hTd hq) (n := 0) (by simpa using hx) hα
      rcases hw.low_or_high hq (by linarith) with hy | hy
      · exact absurd (abs_lt.2 (hlowB q hq hy).1) hx.not_gt
      · rcases (site.alpha_iff q (hTd hq)).1 hα with ⟨h1, -⟩ | ⟨-, h3⟩
        exacts [by linarith, hfree q.1 (hw.fst_mem hq) h3]
    · obtain ⟨n, s, hs'⟩ := (site.mem_slidCircle_iff (hTd hq)).1 hL
      exact hq.2 ((mem_closedHole_iff hr site.width_le).2 (Or.inr ⟨n, s, hs'⟩))
    · rcases (site.beta_iff q (hTd hq)).1 (mem_iUnion.2 ⟨l, hβ⟩) with h | h
      · refine Set.disjoint_left.1 (F.disjoint false hl) hβ
          (show site.map q ∈ H.beta site.src from ?_)
        rw [show q = (q.1, 0) from Prod.ext rfl h]
        exact site.map_mem_beta_src
      · linarith [(snd_mem_bandRegion hq).2]
  have hU₂N : U₂ ⊆ N :=
    ((isConnected_bandRegion hw).isPreconnected.image _
      (site.continuousOn_map.mono hTd)).subset_connectedComponentIn ⟨_, hBT h0B, rfl⟩ hU₂c
  have hU₁N : U₁ ⊆ N := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨mem_connectedComponentIn hbH, belowBridge_notMem_slidCircle⟩) hU₁c
  -- the two parts are closed in the complement
  have hU₂o : IsOpen U₂ := site.isOpen_image (isOpen_bandRegion hw) hTd
  have hU₁o : IsOpen U₁ := (F.isOpen_complement.connectedComponentIn.sdiff
    site.slidCurve.isCompact_range.isClosed).connectedComponentIn
  have hcl₁ : ∀ z ∈ closure U₁, z ∈ site.slidSystem.complement → z ∈ U₁ ∪ U₂ := by
    intro z hz hzc
    by_cases hzs : z ∈ H.beta site.src
    · obtain ⟨X, hX, hcl, rfl⟩ := site.exists_gap_of_mem_src hzc hzs
      obtain ⟨h1, h2⟩ := abs_lt.1 hX
      exact Or.inr ⟨(X, 0), ⟨Or.inr ⟨⟨by linarith, by linarith⟩, by norm_num⟩, hcl⟩, rfl⟩
    · exact Or.inl (closure_connectedComponentIn_inter_subset ⟨hz,
        closure_connectedComponentIn_inter_subset ⟨closure_mono (fun y hy => (hU₁H hy).1) hz,
          site.mem_complement_of_notMem_src hzc hzs⟩, (site.mem_complement_slidSystem.1 hzc).2.1⟩)
  have hcl₂ : ∀ z ∈ closure U₂, z ∈ site.slidSystem.complement → z ∈ U₁ ∪ U₂ := by
    intro z hz hzc
    set K : Set (ℝ × ℝ) := Icc (-(site.width / 2)) (site.width / 2) ×ˢ Icc (-(1 / 2) : ℝ) 3 ∪
      Icc (-site.width) site.width ×ˢ Icc (-(1 / 2) : ℝ) 0 ∪ Icc a b ×ˢ Icc (5 / 2 : ℝ) 3
    have hKd : K ⊆ bridgeDomain site.width := by
      rintro ⟨x, y⟩ ((⟨hx, -⟩ | ⟨-, hy⟩) | ⟨-, hy⟩)
      · exact Or.inr (Or.inr ⟨0, by
          rw [Int.cast_zero, sub_zero, abs_lt]; constructor <;> linarith [hx.1, hx.2]⟩)
      · exact Or.inl (by linarith [hy.2] : y < 1)
      · exact Or.inr (Or.inl (by linarith [hy.1] : 2 < y))
    have hTK : T ⊆ K := fun q hq => by
      obtain ⟨hy0, hy3⟩ := snd_mem_bandRegion hq
      rcases le_or_gt |q.1| (site.width / 2) with hx | hx
      · exact Or.inl (Or.inl ⟨abs_le.1 hx, hy0.le, hy3.le⟩)
      rcases hw.low_or_high hq hx.le with hy | hy
      · exact Or.inl (Or.inr ⟨Ioo_subset_Icc_self (hlowB q hq hy).1, hy0.le, hy.le⟩)
      · exact Or.inr ⟨Ioo_subset_Icc_self (hw.fst_mem hq), hy.le, hy3.le⟩
    have hKc : IsClosed (site.map '' K) :=
      (((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).union
        (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
          (site.continuousOn_map.mono hKd) |>.isClosed
    obtain ⟨q, hq, rfl⟩ := hKc.closure_subset_iff.2 (image_mono hTK) hz
    by_cases hqT : q ∈ T
    · exact Or.inr ⟨q, hqT, rfl⟩
    obtain ⟨hzα, hzL, hzβ⟩ := site.mem_complement_slidSystem.1 hzc
    rcases lt_or_ge q.2 0 with hy | hy
    · refine hcl₁ _ (closure_mono hbelow ?_) hzc
      have hx : q.1 ∈ closure (Ioo (-site.width) site.width) := by
        rw [closure_Ioo (by linarith)]
        rcases hq with (⟨hx, -⟩ | ⟨hx, -⟩) | ⟨-, hy'⟩
        exacts [⟨by linarith [hx.1], by linarith [hx.2]⟩, hx, absurd hy'.1 (by linarith)]
      refine mem_closure_image (site.contMDiffAt q (hKd hq)).continuousAt ?_
      rw [closure_prod_eq]
      exact ⟨hx, subset_closure hy⟩
    have hy3 : q.2 < 3 := by
      refine lt_of_le_of_ne (by rcases hq with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩ <;> linarith [h.2])
        fun he => hzβ site.over site.src_ne_over.symm ?_
      rw [show q = (q.1, 3) from Prod.ext rfl he]
      exact site.map_mem_beta_over
    by_cases hh : q ∈ closedHole site.width
    · exfalso
      rcases (mem_closedHole_iff hr site.width_le).1 hh with ho | ⟨n, s, hs'⟩
      · have hop : IsOpen (site.map '' (openHole site.width ∩ bridgeDomain site.width)) :=
          site.isOpen_image (((isOpen_lt ((continuous_loopLow site.width_le).comp continuous_fst)
            continuous_snd).inter (isOpen_lt continuous_snd
              ((continuous_loopHigh site.width_le).comp continuous_fst))).inter
            (isOpen_bridgeDomain _)) inter_subset_right
        obtain ⟨_, ⟨p, hp, rfl⟩, p', hp', he⟩ :=
          mem_closure_iff.1 hz _ hop ⟨q, ⟨ho, hKd hq⟩, rfl⟩
        obtain ⟨h2, l, hl⟩ := site.injective_mod p hp.2 p' (hTd hp') he.symm
        refine hp'.2 ((mem_closedHole_iff hr site.width_le).2 (Or.inl ?_))
        rw [show p' = (p.1 + l, p.2) from Prod.ext hl h2.symm]
        exact (add_int_mem_openHole l).2 hp.1
      · exact hzL ((site.mem_slidCircle_iff (hKd hq)).2 ⟨n, s, hs'⟩)
    refine absurd ⟨?_, hh⟩ hqT
    rcases hq with (⟨hx, -⟩ | ⟨hx, hy'⟩) | ⟨hx, hy'⟩
    · exact Or.inr ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, hy3⟩
    · refine Or.inr ⟨⟨lt_of_le_of_ne hx.1 fun he => hh ?_, lt_of_le_of_ne hx.2 fun he => hh ?_⟩,
        by linarith, hy3⟩ <;>
      · have hq1 : |q.1| = site.width := by
          first
            | rw [← he, abs_neg, abs_of_pos hr]
            | rw [he, abs_of_pos hr]
        obtain ⟨hhi, hlo⟩ := loopHigh_eq_of_forall hr site.width_le (x := q.1) fun n => by
          rcases eq_or_ne n 0 with rfl | hn
          · rw [Int.cast_zero, sub_zero, hq1]; linarith
          · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
            have h2 := abs_sub_abs_le_abs_sub (n : ℝ) q.1
            rw [abs_sub_comm] at h2
            linarith [site.width_le]
        refine ⟨?_, by rw [hlo]; exact hy, by rw [hhi]; linarith [hy'.2]⟩
        first
          | (rw [← he, Int.fract_neg (by
              rw [Int.fract_eq_self.2 ⟨hr.le, by linarith [site.width_le]⟩]; exact hr.ne'),
              Int.fract_eq_self.2 ⟨hr.le, by linarith [site.width_le]⟩]
             constructor <;> linarith [site.width_le])
          | (rw [he, Int.fract_eq_self.2 ⟨hr.le, by linarith [site.width_le]⟩]
             constructor <;> linarith [site.width_le])
    · refine Or.inl ⟨⟨lt_of_le_of_ne hx.1 fun he => hzα ?_, lt_of_le_of_ne hx.2 fun he => hzα ?_⟩,
        by linarith [hy'.1], hy3⟩
      · exact (site.alpha_iff q (hKd (Or.inr ⟨hx, hy'⟩))).2
          (Or.inr ⟨by linarith [hy'.1], he ▸ hαa⟩)
      · exact (site.alpha_iff q (hKd (Or.inr ⟨hx, hy'⟩))).2
          (Or.inr ⟨by linarith [hy'.1], he ▸ hαb⟩)
  have hN : N = U₁ ∪ U₂ := by
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (hU₁o.union hU₂o) ⟨_, mem_connectedComponentIn belowBridge_mem_complement,
        Or.inr ⟨_, hBT h0B, rfl⟩⟩ ?_) (union_subset hU₁N hU₂N)
    rintro z ⟨hz, hzN⟩
    rw [closure_union] at hz
    exact hz.elim (fun h => hcl₁ z h (connectedComponentIn_subset _ _ hzN))
      fun h => hcl₂ z h (connectedComponentIn_subset _ _ hzN)
  have hcap : U₁ ∩ U₂ = site.map '' B := by
    refine Subset.antisymm ?_ fun z hz => ⟨hB₁ hz, image_mono hBT hz⟩
    rintro _ ⟨hz, q, hq, rfl⟩
    rcases lt_or_ge q.2 0 with hy | hy
    exacts [⟨q, hlowB q hq hy, rfl⟩, absurd (hhigh q hq hy) (Set.disjoint_left.1 hU₁p hz)]
  -- the chart of the band
  let g : OpenPartialHomeomorph (ℝ × ℝ) S :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict hTi.toPartialEquiv
      (site.continuousOn_map.mono hTd) (fun V hV => by
        obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
        show IsOpen (T.domRestrict site.map '' (Subtype.val ⁻¹' W))
        rw [Set.domRestrict_eq, image_comp, image_preimage_eq_inter_range, Subtype.range_coe]
        exact site.isOpen_image (hW.inter (isOpen_bandRegion hw))
          (inter_subset_right.trans hTd)) (isOpen_bandRegion hw)
  let L := Complex.equivRealProdCLM.toHomeomorph
  have hcut : Nonempty (U₁ ≃ₜ Metric.ball (0 : ℂ) 1) :=
    nonempty_homeomorph_ball_of_cut (hs.disc _ hbH
        (hs.belowComponent_eq ▸ not_not.1 (mt (hs.marked_iff _).2 hm)))
      (F.isOpen_complement.connectedComponentIn.sdiff site.slidCurve.isCompact_range.isClosed)
      (fun y hy => exists_arc_out F _ hy)
      ⟨mem_connectedComponentIn hbH, belowBridge_notMem_slidCircle⟩
  -- the push into the region across the edge slid
  obtain ⟨φ⟩ := hs.disc _ hbH (hs.belowComponent_eq ▸ not_not.1 (mt (hs.marked_iff _).2 hm))
  let kk : S → ℂ := fun z => if hz : z ∈ R then (φ ⟨z, hz⟩ : ℂ) else 0
  let Ψ : S → S := fun z => if z ∈ U₂ then site.map (bandPush site.width (g.symm z)) else z
  have hgsrc : g.source = T := rfl
  have hgtgt : g.target = U₂ := rfl
  have hΨ₂ : ∀ q ∈ T, Ψ (site.map q) = site.map (bandPush site.width q) := fun q hq => by
    simp only [Ψ]
    rw [if_pos (show site.map q ∈ U₂ from mem_image_of_mem site.map hq),
      show g.symm (site.map q) = q from g.left_inv hq]
  have hΨB : ∀ z ∈ U₂, Ψ z ∈ site.map '' B := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hΨ₂ q hq]
    exact mem_image_of_mem _ (bandPush_mem hw hq)
  have hΨR : ∀ z ∈ N, Ψ z ∈ R := fun z hz => by
    by_cases hz2 : z ∈ U₂
    · exact (hU₁H (hB₁ (hΨB z hz2))).1
    · simp only [Ψ, if_neg hz2]
      rw [hN] at hz
      exact (hU₁H (hz.resolve_right hz2)).1
  have hΨi : InjOn Ψ N := by
    intro z hz z' hz' he
    by_cases h₁ : z ∈ U₂ <;> by_cases h₂ : z' ∈ U₂
    · obtain ⟨q, hq, rfl⟩ := h₁
      obtain ⟨q', hq', rfl⟩ := h₂
      rw [hΨ₂ q hq, hΨ₂ q' hq'] at he
      rw [injective_bandPush hw (hTi (hBT (bandPush_mem hw hq)) (hBT (bandPush_mem hw hq')) he)]
    · exact absurd (image_mono hBT (he ▸ hΨB z h₁))
        (show Ψ z' ∉ U₂ by simp only [Ψ, if_neg h₂]; exact h₂)
    · exact absurd (image_mono hBT (he ▸ hΨB z' h₂))
        (show Ψ z ∉ U₂ by simp only [Ψ, if_neg h₁]; exact h₁)
    · simpa [Ψ, h₁, h₂] using he
  set Kc := site.pantsImage 0 ∪ site.map ''
    (Icc (-(3 * site.width / 4)) (3 * site.width / 4) ×ˢ Icc (-(1 / 4) : ℝ) 0) with hKc
  have hKcc : IsClosed Kc := site.isClosed_pantsImage.union
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (site.continuousOn_map.mono
      fun q hq => Or.inl (by linarith [hq.2.2] : q.2 < 1))).isClosed
  have hΨc : ContinuousOn Ψ N := by
    intro z hz
    by_cases hz2 : z ∈ U₂
    · have hc : ContinuousOn (fun y => site.map (bandPush site.width (g.symm y))) U₂ :=
        site.continuousOn_map.comp ((continuous_bandPush _).comp_continuousOn g.continuousOn_symm)
          fun y hy => hTd (hBT (bandPush_mem hw (g.map_target hy)))
      refine (((hc z hz2).continuousAt (hU₂o.mem_nhds hz2)).congr ?_).continuousWithinAt
      filter_upwards [hU₂o.mem_nhds hz2] with y hy
      simp [Ψ, hy]
    · have hzK : z ∉ Kc := by
        rintro (hp | ⟨q, hq, rfl⟩)
        · rw [hN] at hz
          exact hz.elim (fun h => Set.disjoint_left.1 hU₁p h hp) hz2
        · have hx : q.1 ∈ Ioo (-site.width) site.width :=
            ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
          rcases hq.2.2.lt_or_eq with hy | hy
          · exact hz2 (image_mono hBT ⟨q, ⟨hx, by linarith [hq.2.1], hy⟩, rfl⟩)
          · rw [hN] at hz
            refine hz.elim (fun h => ?_) hz2
            refine connectedComponentIn_subset _ _ (hU₁H h).1 (Or.inr (mem_iUnion.2 ⟨site.src, ?_⟩))
            rw [show q = (q.1, 0) from Prod.ext rfl hy]
            exact site.map_mem_beta_src
      refine (ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_id ?_
        (by simp [Ψ, hz2]))
      filter_upwards [nhdsWithin_le_nhds (hKcc.isOpen_compl.mem_nhds hzK)] with y hy
      by_cases hy2 : y ∈ U₂
      · obtain ⟨q, hq, rfl⟩ := hy2
        rw [hΨ₂ q hq, bandPush_eq_self hw ?_]
        · rfl
        have hy0 : q.2 < 0 := not_le.1 fun h0 => hy (Or.inl (hhigh q hq h0))
        rcases le_or_gt q.2 (-(1 / 4)) with h4 | h4
        · exact Or.inl h4
        · refine Or.inr ⟨by linarith, ?_⟩
          by_contra! hx
          exact hy (Or.inr ⟨q, ⟨abs_le.1 hx.le, h4.le, hy0.le⟩, rfl⟩)
      · simp [Ψ, hy2]
  have hkc : ContinuousOn kk R := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.domRestrict kk = fun y => (φ y : ℂ) := funext fun y => by simp [kk]
    rw [he]
    exact continuous_subtype_val.comp φ.continuous
  refine nonempty_homeomorph_ball_of_union hcut (L.toOpenPartialHomeomorph ≫ₕ g)
    (T := L ⁻¹' T) ((isOpen_bandRegion hw).preimage L.continuous) ?_ ?_ (fun x hx => by
      simpa [hgsrc] using hx) ?_ ?_ hN
    (hcap ▸ ((isConnected_Ioo (by linarith)).prod (isConnected_Ioo (by norm_num))).image _
      (site.continuousOn_map.mono (hBT.trans hTd))) (kk ∘ Ψ) (hkc.comp hΨc hΨR) ?_ ?_
  · rw [← Complex.equivRealProdCLM.toHomeomorph.image_symm]
    exact (Complex.equivRealProdCLM.symm.toContinuousLinearMap.lipschitz.isBounded_image
      (isBounded_bandRegion hw))
  · rw [← L.image_symm]
    exact (isConnected_bandRegion hw).isPreconnected.image _ L.symm.continuous.continuousOn
  · rw [← preimage_compl, ← L.image_symm]
    exact (isPreconnected_compl_bandRegion hw).image _ L.symm.continuous.continuousOn
  · show site.map '' T = (fun x => site.map (L x)) '' (L ⁻¹' T)
    rw [← image_image site.map L, image_preimage_eq _ L.surjective]
  · intro z hz z' hz' he
    refine hΨi hz hz' ?_
    simpa [kk, hΨR z hz, hΨR z' hz', Subtype.ext_iff] using φ.injective (Subtype.ext (by
      simpa [kk, hΨR z hz, hΨR z' hz'] using he))
  · refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset
      (Set.image_subset_iff.2 fun z hz => ?_)
    simp only [mem_preimage, comp_apply, kk, dif_pos (hΨR z hz)]
    exact (φ _).2

/-- A region through the band leaves the open set exactly when the one across the edge slid is
marked. -/
theorem IsSlideIn.closure_region_iff_of_band {R' : site.slidSystem.Region}
    (hB : site.belowBridge ∈ site.slidSystem.regionSet R') :
    closure (site.slidSystem.regionSet R') ⊆ O ↔
      ¬ F.toSquareMap.marked (H.flipDart false t) := by
  rw [regionSet_eq_connectedComponentIn hB]
  exact ⟨fun hcl hm => hs.not_closure_bandComponent hm hcl, hs.closure_bandComponent⟩

/-- A new region sharing a point off the strips with an old one leaves the open set exactly when
that one does. -/
theorem IsSlideIn.closure_region_iff_of_mem {R' : site.slidSystem.Region} {z : S} {d : H.Dart}
    (hz : z ∈ site.slidSystem.regionSet R')
    (hzd : z ∈ H.regionSet (dartRegion F.isTransverse d)) (hzs : z ∉ site.stripSet) :
    closure (site.slidSystem.regionSet R') ⊆ O ↔ ¬ F.toSquareMap.marked d := by
  by_cases hB : site.belowBridge ∈ site.slidSystem.regionSet R'
  · rw [hs.closure_region_iff_of_band hB, hs.marked_iff, hs.marked_iff]
    rcases site.regionSet_subset_of_belowBridge_mem F hB hs.belowBridge_mem hz with (h | h) | h
    · rw [eq_of_mem_regionSet hzd h]
    · exact absurd h hzs
    · exact absurd (Or.inr (mem_iUnion.2 ⟨_, h⟩)) (regionSet_subset_complement _ hzd)
  · rw [regionSet_eq_connectedComponentIn hz] at hB ⊢
    rw [hs.closure_slidComponent_iff (regionSet_subset_complement _ hz) hB,
      ← regionSet_eq_connectedComponentIn hzd, hs.marked_iff, not_not]

/-- A dart which is not below the circle slid over has, before and after the slide, a common
point of its regions off the strips. -/
theorem IsSlideIn.exists_mem_oldDart_notMem_stripSet {x : H.Dart} (hx : ¬ site.IsBelow F x) :
    ∃ z, z ∈ site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.oldDart F x)) ∧
      z ∈ H.regionSet (dartRegion F.isTransverse x) ∧ z ∉ site.stripSet := by
  have hf := hs.ends.hasFootBands
  have hr := site.width_pos
  by_cases hl : (F.sideOf false x).1 = site.src
  · obtain ⟨a, σ, v, ha, hd⟩ := site.exists_dartAt_foot hf (b := false) hl
    have haw := site.width_le_of_mem_alpha ((site.mem_times_foot hf false a).1 hd.mem_times)
    have hlim : Tendsto (fun u : ℝ => (a + sgn σ * u, sgn v * u)) (𝓝[>] 0) (𝓝 (a, (0 : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
    obtain ⟨u, ⟨hu, hu'⟩, hu0, hu1⟩ := ((hlim.eventually
      ((site.eventually_mem_regionSet_foot hf (b := false) hd).and
        (site.eventually_mem_regionSet_oldDart hf ha hd))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < site.width / 2 by linarith))).exists
    have h1 : 0 < sgn σ * (a + sgn σ * u - a) := by cases σ <;> simp <;> linarith
    have h2 : 0 < sgn v * (sgn v * u) := by cases v <;> simp <;> linarith
    refine ⟨_, hu' h1 h2, hu h1 (by simpa [SlideSite.footHeight] using h2), ?_⟩
    have hy1 : sgn v * u < 1 := by cases v <;> simp <;> linarith [site.width_le]
    cases v
    · rintro ⟨q, hq, he⟩
      obtain ⟨h', -⟩ := site.injective_mod q (pantsInterior_subset hr site.width_le 0 hq) _
        (Or.inl hy1) he
      have := hq.1.1
      simp at h'
      linarith
    · refine site.notMem_stripSet_of_openHole (Or.inl hy1) (site.mem_openHole_of_forall
        (fun n => ?_) (by simpa using hu0) (by linarith))
      have h3 := abs_sub_abs_le_abs_sub (a - n : ℝ) (a + sgn σ * u - n)
      have h4 : |(a - n) - (a + sgn σ * u - n)| = u := by
        rw [show (a - n : ℝ) - (a + sgn σ * u - n) = -(sgn σ * u) by ring, abs_neg]
        cases σ <;> simp [abs_of_pos hu0]
      linarith [haw n]
  · obtain ⟨l, a, σ, v, hd⟩ := F.exists_dartAt false x
    rw [hd.sideOf_eq] at hl
    suffices hout : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ᶠ w in 𝓝[>] (0 : ℝ),
        F.band false l (a + u, sgn v * w) ∉ site.stripSet by
      obtain ⟨u, ⟨hu, hu'⟩, hpos⟩ := (((CurveFrame.tendsto_sgn_mul σ).eventually
        ((site.eventually_band_mem_regionSet_oldDart hl hd).and hout)).and
          (CurveFrame.eventually_sgn_mul_pos σ)).exists
      obtain ⟨w, hw, hw'⟩ := ((hu hpos).and hu').exists
      exact ⟨_, hw.2, hw.1, hw'⟩
    by_cases hlo : l = site.over
    · subst hlo
      obtain rfl : v = true := (Bool.not_eq_false _).mp fun hv => hx (hd.sideOf_eq.trans (by rw [hv]))
      refine Eventually.of_forall fun u => ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
      rw [show F.band false site.over = site.levelBand (SlideSite.footHeight true) from hf true]
      rintro ⟨q, hq, he⟩
      have hpos := strictMono_squeezeLine (w := 1 / 2) (by norm_num)
        (show (0 : ℝ) < sgn true * w by simpa using hw)
      rw [squeezeLine_zero] at hpos
      obtain ⟨h', -⟩ := site.injective_mod q (pantsInterior_subset hr site.width_le 0 hq)
        (a + u, SlideSite.footHeight true + squeezeLine (1 / 2) (sgn true * w))
        (Or.inr (Or.inl (by
          show (2 : ℝ) < SlideSite.footHeight true + _
          simp only [SlideSite.footHeight, cond_true]; linarith))) he
      have h3 := hq.1.2
      simp [SlideSite.footHeight] at h'
      simp at hpos
      linarith
    · have hp : F.band false l (a, 0) ∉ site.pantsImage 0 := by
        rintro ⟨q, hq, he⟩
        have hqb : site.map q ∈ H.beta l := he ▸ F.core_mem_circle false l a
        rcases (site.beta_iff q (site.pants_subset_bridgeDomain hq)).1
          (mem_iUnion.2 ⟨l, hqb⟩) with h | h <;>
          rw [show q = (q.1, q.2) from rfl, h] at hqb
        · exact Set.disjoint_left.1 (F.disjoint false hl) hqb site.map_mem_beta_src
        · exact Set.disjoint_left.1 (F.disjoint false hlo) hqb site.map_mem_beta_over
      have hev : ∀ᶠ p in 𝓝 (a, (0 : ℝ)), F.band false l p ∉ site.pantsImage 0 :=
        (F.continuous_band false l).continuousAt.eventually
          (site.isClosed_pantsImage.isOpen_compl.mem_nhds hp)
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.1 hev
      have hP' : ∀ᶠ u in 𝓝[≠] (0 : ℝ), a + u ∈ P :=
        (tendsto_nhdsWithin_of_tendsto_nhds
          (Continuous.tendsto' (by fun_prop) 0 a (add_zero a))).eventually hP
      have hQ' : ∀ᶠ w in 𝓝[>] (0 : ℝ), sgn v * w ∈ Q :=
        (tendsto_nhdsWithin_of_tendsto_nhds
          (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero _))).eventually hQ
      filter_upwards [hP'] with u hu
      filter_upwards [hQ'] with w hw hws
      exact hPQ (mk_mem_prod hu hw) (site.stripSet_subset_pantsImage hws)

/-- A dart on the parallel under which a dart below the circle slid over lies has, with that
dart, a common point of the regions off the strips. -/
theorem IsSlideIn.exists_mem_topDart_notMem_stripSet {x : H.Dart} (hx : site.IsBelow F x) :
    ∃ z, z ∈ site.slidSystem.regionSet (dartRegion (site.slidFrame F).isTransverse
        (site.topDart hs.ends.hasFootBands x hx.fst_eq)) ∧
      z ∈ H.regionSet (dartRegion F.isTransverse x) ∧ z ∉ site.stripSet := by
  have hf := hs.ends.hasFootBands
  have hr := site.width_pos
  obtain ⟨a, σ, ha, hd⟩ := site.exists_dartAt_over F hf hx
  have haw := site.width_le_of_mem_alpha ((site.mem_times_foot hf true a).1 hd.mem_times)
  have hl : ∀ c : ℝ, Tendsto (fun u : ℝ => (a + sgn σ * u, c - u)) (𝓝[>] 0) (𝓝 (a, c)) :=
    fun c => tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
  obtain ⟨u, ⟨hu, hu'⟩, hu0, hu1⟩ := ((((hl 3).eventually
    (site.eventually_mem_regionSet_foot hf (b := true) hd)).and ((hl (5 / 2)).eventually
      (site.eventually_mem_regionSet_topDart hf ha hd))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < site.width / 2 by linarith))).exists
  have hX : 0 < sgn σ * (a + sgn σ * u - a) := by cases σ <;> simp <;> linarith
  have hz3 : site.map (a + sgn σ * u, 3 - u) ∈ H.regionSet (dartRegion F.isTransverse x) :=
    hu hX (by simp [SlideSite.footHeight]; linarith)
  have hw := site.width_le
  have hdom : ∀ w : ℝ, 2 < w → (a + sgn σ * u, w) ∈ bridgeDomain site.width := fun w hw =>
    Or.inr (Or.inl hw)
  refine ⟨_, hu' hX (by simp; linarith), subset_regionSet_of_isPreconnected
    (T := (fun w => site.map (a + sgn σ * u, w)) '' Icc (5 / 2 - u) (3 - u))
    (isPreconnected_Icc.image _ (site.continuousOn_map.comp (by fun_prop)
      fun w hw' => hdom w (by linarith [hw'.1]))) ?_ ⟨3 - u, ⟨by linarith, le_rfl⟩, rfl⟩ hz3
    ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩,
    site.notMem_stripSet_of_openHole (hdom _ (by linarith))
      (site.mem_openHole_of_forall (fun n => ?_) (by linarith) (by linarith))⟩
  · rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ (hα | hβ)
    · refine regionSet_subset_complement _ hz3
        (Or.inl ((site.alpha_iff _ (hdom _ (by linarith))).2 (Or.inr ⟨?_, ?_⟩)))
      · show 2 < 3 - u
        linarith
      · rcases (site.alpha_iff _ (hdom w (by linarith))).1 hα with ⟨h', -⟩ | ⟨-, h'⟩
        · linarith [show w < 1 from h']
        · exact h'
    · rcases (site.beta_iff _ (hdom w (by linarith))).1 hβ with h' | h' <;>
        linarith [show w = _ from h']
  · have h3 := abs_sub_abs_le_abs_sub (a - n : ℝ) (a + sgn σ * u - n)
    have h4 : |(a - n) - (a + sgn σ * u - n)| = u := by
      rw [show (a - n : ℝ) - (a + sgn σ * u - n) = -(sgn σ * u) by ring, abs_neg]
      cases σ <;> simp [abs_of_pos hu0]
    linarith [haw n]

/-- After the slide an old dart has a region which leaves the open set exactly when it is marked
in the slid map. -/
theorem IsSlideIn.not_closure_oldDart_iff (x : H.Dart) :
    ¬ closure (site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.oldDart F x))) ⊆ O ↔
      (F.toSquareMap.slide t e hs.canSlide).marked (.inl x) := by
  show _ ↔ ((x = e ∨ x = F.edgeStep false e) ∧ F.toSquareMap.marked (H.flipDart false t)) ∨
    F.toSquareMap.marked x
  by_cases hend : x = e ∨ x = F.edgeStep false e
  · have hx : ¬ F.toSquareMap.marked x := hs.canSlide.not_marked_side x (by
      rcases hend with rfl | rfl
      exacts [SquareMap.self_mem_side _, (SquareMap.sB_mem_side (M := F.toSquareMap) e).2
        (SquareMap.self_mem_side _)])
    have hband := SlideSite.sameFace_band hs.ends hs.canSlide
    rw [(show (site.slidFrame F).SameFace (site.oldDart F x)
        (site.oldDart F (H.flipDart false t)) by
      rcases hend with rfl | rfl
      exacts [hband.2.1, hband.2.2]).dartRegion_eq,
      hs.closure_region_iff_of_band
        (show site.belowBridge ∈ site.slidSystem.regionSet
            (dartRegion (site.slidFrame F).isTransverse (site.oldDart F (H.flipDart false t))) from
          SlideSite.belowBridge_mem_oldDart hs.ends (hs.ends.onEdge_betaEnd true true))]
    simp only [hend, true_and, not_not, hx, or_false]
  · simp only [hend, false_and, false_or]
    by_cases hb : site.IsBelow F x
    · obtain ⟨hsub, -⟩ := SlideSite.regionSet_strip hs.ends hb (fun h => hend (Or.inl h))
        fun h => hend (Or.inr h)
      refine iff_of_false (not_not.2 ?_)
        (hs.canSlide.not_marked_side x ((SlideSite.mem_side_iff hs.ends).2 hb))
      exact ((closure_mono (hsub.trans site.stripSet_subset_pantsImage)).trans
        site.isClosed_pantsImage.closure_subset).trans
          ((image_mono site.pants_subset_bridgeDomain).trans hs.subset)
    · obtain ⟨z, hz, hzx, hzs⟩ := hs.exists_mem_oldDart_notMem_stripSet hb
      rw [hs.closure_region_iff_of_mem hz hzx hzs, not_not]

/-- **The regions which leave the open set after the slide are the marked ones of the slid
map.** -/
theorem IsSlideIn.not_closure_region_iff (X : F.toSquareMap.SlideDart t e) :
    ¬ closure (site.slidSystem.regionSet (dartRegion (site.slidFrame F).isTransverse
        (site.slideEquiv hs.ends X))) ⊆ O ↔
      (F.toSquareMap.slide t e hs.canSlide).marked X := by
  rcases X with x | ⟨⟨x, hx⟩, _ | _⟩
  · exact hs.not_closure_oldDart_iff x
  · refine iff_of_false (not_not.2 ?_) id
    obtain ⟨z, hz, hzx, hzs⟩ :=
      hs.exists_mem_topDart_notMem_stripSet ((SlideSite.mem_side_iff hs.ends).1 hx)
    exact (hs.closure_region_iff_of_mem hz hzx hzs).2 (hs.canSlide.not_marked_side x hx)
  · have h1 := (SlideSite.sameFace_slideEquiv hs.ends hs.canSlide (.inl x)).1
    rw [SquareMap.slide_sA_inl hs.canSlide hx] at h1
    rw [← h1.dartRegion_eq]
    refine (hs.not_closure_oldDart_iff x).trans ?_
    show _ ∨ F.toSquareMap.marked x ↔ _
    simp only [hs.canSlide.not_marked_side x hx, or_false]
    rfl

/-- **After the slide a region with closure in the open set is an open disc.** -/
theorem IsSlideIn.disc_slid {z : S} (hz : z ∈ site.slidSystem.complement)
    (hcl : closure (connectedComponentIn site.slidSystem.complement z) ⊆ O) :
    Nonempty (connectedComponentIn site.slidSystem.complement z ≃ₜ Metric.ball (0 : ℂ) 1) := by
  by_cases hb : site.belowBridge ∈ connectedComponentIn site.slidSystem.complement z
  · rw [connectedComponentIn_eq hb] at hcl ⊢
    exact hs.disc_bandComponent fun hm => hs.not_closure_bandComponent hm hcl
  · exact hs.disc_slidComponent hz hb hcl

end Sutured.Nice

end
