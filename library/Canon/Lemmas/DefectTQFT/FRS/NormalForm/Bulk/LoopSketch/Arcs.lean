/-
The two rays across a sheared loop.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Middle
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Network
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Arc

/-!
# A loop across its rays

In the middle levels of the disc the drawn loop is the circle of radius `31 / 10`, so each of the
two rays of slope `± 59 / 100` meets it in one point, where it runs along the circle: upwards on
both sides, so in the positive sense on the right and in the negative sense on the left.

## Main definitions

* `DefectTQFT.FRS.loopAngle`: the angle of the ray for a sense.

## Main results

* `DefectTQFT.FRS.BulkFrame.loopPoint_crossing`: one point on the ray.
* `DefectTQFT.FRS.BulkFrame.isArcAt_loopNetwork`: the arc and its sign there.
-/

open CategoryTheory MonoidalCategory Set Real Metric Clasper Filter
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The angle of the radius across which the loop of the sense `σ` is read. -/
def loopAngle (σ : ℝ) : ℝ :=
  if 0 < σ then arctan (59 / 100) else π - arctan (59 / 100)

theorem loopAngle_spec {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    sin (loopAngle σ) = 59 / 100 * |cos (loopAngle σ)| ∧ 0 < σ * cos (loopAngle σ) := by
  have hc := cos_arctan_pos (59 / 100)
  have hs : sin (arctan (59 / 100)) = 59 / 100 * cos (arctan (59 / 100)) := by
    rw [sin_arctan, cos_arctan]
    ring
  rcases hσ with rfl | rfl
  · rw [loopAngle, if_pos one_pos, abs_of_pos hc]
    exact ⟨hs, by rwa [one_mul]⟩
  · rw [loopAngle, if_neg (by norm_num), sin_pi_sub, cos_pi_sub, abs_neg, abs_of_pos hc]
    exact ⟨hs, by linarith⟩

/-- The side of the loop with the sense `σ`. -/
theorem exists_arm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ r ∈ LoopRibbon.loop, (r.loopStart < 11 / 10 ∧ 5 / 2 < r.levels.2) ∧
      ∀ y, r.place y - 2 = σ * loopWidth y := by
  have := chartEps_pos
  rcases hσ with rfl | rfl
  · refine ⟨.armRight, (fun b h => nomatch h), ⟨?_, ?_⟩,
      fun y => by simp [LoopRibbon.place]⟩ <;>
      simp only [LoopRibbon.loopStart, LoopRibbon.levels] <;> linarith
  · refine ⟨.armLeft, (fun b h => nomatch h), ⟨?_, ?_⟩,
      fun y => by simp [LoopRibbon.place]⟩ <;>
      simp only [LoopRibbon.loopStart, LoopRibbon.levels] <;> linarith

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  (F : BulkFrame X b) {φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} (hφ : IsLoopShear φ)
  {U V : C} (f : (U ⊗ A) ⊗ V ⟶ A)

namespace BulkFrame

open GraphSketch (planePoint)

omit [RightRigidCategory C] in
theorem rebend_mem_dom {w : ℝ × ℝ} (h : w.1 ^ 2 + w.2 ^ 2 ≤ 25) : rebend w ∈ F.dom :=
  F.rect_subset (mem_frameRect_of_discSq (by
    rwa [show discSq (rebend w) = w.1 ^ 2 + w.2 ^ 2 by simp [discSq, rebend]]))

/-- The points of the coupons are drawn places of rectangles of the loop. -/
theorem plaque_loopNetwork_subset (i : Fin (F.loopNetwork hφ f).graph.coupons) :
    (F.loopNetwork hφ f).plaque i '' unitSquare ⊆ F.loopPoint φ ''
      {p | ∃ c ∈ LoopCoupon.loop,
        p.1 ∈ Icc c.rect.1.1 c.rect.1.2 ∧ p.2 ∈ Icc c.rect.2.1 c.rect.2.2} := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := (loopPart A f).exists_couponIndex _ _ _ _ _ _ _ _ i
  rintro _ ⟨q, hq, rfl⟩
  unfold loopNetwork
  erw [((loopPart A f).drawnNetwork_coupon _ _ _ _ _ _ _ _ ⟨c, hc⟩).1]
  obtain ⟨hp, hy⟩ := GraphSketch.PlaneSelection.rect_mem (S := loopSketch A f) c hq
  obtain ⟨x, hx⟩ := exists_loopPlace
    (p := (loopSketch A f).left c + q.1 * ((loopSketch A f).right c - (loopSketch A f).left c))
  rw [hx] at hp
  dsimp only
  rw [hx, F.loopDrawing_planePoint]
  exact ⟨(x, _), ⟨c, hc, ⟨loopPlace_le.1 hp.1, loopPlace_le.1 hp.2⟩, hy⟩, rfl⟩

/-- **In the middle levels the drawn loop is the circle.** -/
theorem mem_trace_middle {w : ℝ × ℝ} (hw : w.1 ^ 2 + w.2 ^ 2 ≤ 25)
    (hv : w.2 ∈ Ioo (11 / 10 : ℝ) (5 / 2)) :
    F (rebend w) ∈ (F.loopNetwork hφ f).trace ↔ w.1 ^ 2 + w.2 ^ 2 = 961 / 100 := by
  rw [F.trace_loopNetwork hφ f]
  constructor
  · rintro ⟨p, hp, he⟩
    have e : φ.toFun 1 (unbend (warp p)) = w := by
      have := congrArg unbend
        (F.injOn (F.loopPoint_mem_dom hφ hp) (F.rebend_mem_dom hw) he)
      simpa only [unbend_rebend] using this
    rcases hp with ⟨r, hr, hy, hx⟩ | ⟨c, hc, -, hy⟩
    · rw [← Prod.mk.eta (p := p), hx] at e
      obtain ⟨hy', h⟩ := hφ.ribbon_middle hr hy (e.symm ▸ hv)
      have hs := sq_sqrt (show 0 ≤ 961 / 100 - p.2 ^ 2 by nlinarith [hy'.1, hy'.2])
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [← e, h] <;> simp [hs]
    · exact absurd (e.symm ▸ hv) (hφ.coupon_middle hc hy)
  · intro h
    obtain ⟨σ, hσ, hu⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ w.1 = σ * √(961 / 100 - w.2 ^ 2) := by
      rw [show 961 / 100 - w.2 ^ 2 = w.1 ^ 2 by linarith, sqrt_sq_eq_abs]
      rcases le_total 0 w.1 with h' | h'
      · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h', one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h']; ring⟩
    obtain ⟨r, hr, ⟨h1, h2⟩, hpl⟩ := exists_arm hσ
    refine ⟨(r.place w.2, w.2), Or.inl ⟨r, hr, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩, ?_⟩
    rw [loopPoint, unbend_warp_of_one_le (by linarith [hv.1]),
      hφ.apply_of_one_le (by show (1 : ℝ) ≤ w.2; linarith [hv.1]), hpl,
      loopWidth_circle hv.1.le (by linarith [hv.2]),
      show ((31 : ℝ) / 10) ^ 2 = 961 / 100 by norm_num, ← hu]

/-- The radius meets the loop once between the bands. -/
theorem loopPoint_crossing {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (29 / 10 : ℝ) (47 / 10)) :
    F.insertionDisc.coord.symm (Net.polar F.insertionDisc.centre ρ (loopAngle σ)) ∈
      (F.loopNetwork hφ f).trace ↔ ρ = 31 / 10 := by
  rw [F.coord_symm_polar ⟨by linarith [hρ.1], by linarith [hρ.2]⟩]
  obtain ⟨hs, hc⟩ := loopAngle_spec hσ
  set α := loopAngle σ
  have hsq : (ρ * cos α) ^ 2 + (ρ * sin α) ^ 2 = ρ ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  have h25 : (ρ * cos α) ^ 2 + (ρ * sin α) ^ 2 ≤ 25 := by nlinarith [hρ.1, hρ.2]
  have hv : ρ * sin α = 59 / 100 * |ρ * cos α| := by
    rw [abs_mul, abs_of_pos (show 0 < ρ by linarith [hρ.1]), hs]
    ring
  constructor
  · intro h
    have hmid : ρ * sin α ∈ Ioo (11 / 10 : ℝ) (5 / 2) := by
      refine middle_of_slope (w := (ρ * cos α, ρ * sin α)) hv ?_
      rw [F.trace_loopNetwork hφ f] at h
      obtain ⟨p, hp, he⟩ := h
      have e : φ.toFun 1 (unbend (warp p)) = (ρ * cos α, ρ * sin α) := by
        have := congrArg unbend
          (F.injOn (F.loopPoint_mem_dom hφ hp) (F.rebend_mem_dom h25) he)
        simpa only [unbend_rebend] using this
      rcases hp with ⟨r, hr, hy, hx⟩ | ⟨c, hc', hx, hy⟩
      · rw [← Prod.mk.eta (p := p), hx] at e
        rcases LoopRibbon.radius_drawn (fun _ => hφ.apply_of_one_le) hφ.fst hφ.drop hφ.mem_of_mem
          hr hy with ⟨h0, -⟩ | h0
        · rw [e] at h0
          rcases mul_eq_zero.1 (congrArg Prod.fst h0 : ρ * cos α = 0) with h0 | h0
          · linarith [hρ.1]
          · rw [h0, mul_zero] at hc
            exact absurd hc (lt_irrefl 0)
        · rwa [e] at h0
      · have h0 := LoopCoupon.radius_drawn (fun _ => hφ.apply_of_one_le) hφ.drop hc' hx hy
        rwa [Prod.mk.eta, e] at h0
    rw [F.mem_trace_middle hφ f h25 hmid] at h
    rw [hsq] at h
    nlinarith [hρ.1]
  · rintro rfl
    refine (F.mem_trace_middle hφ f h25 ?_).2 (by rw [hsq]; norm_num)
    refine middle_of_slope (w := (_, _)) hv ?_
    rw [hsq]
    norm_num

/-- There the loop is an arc of the sense `σ`. -/
theorem isArcAt_loopNetwork {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ} (hR : 31 / 10 < R)
    (hR' : R ≤ F.insertionDisc.radius) (hR0 : 0 < R) :
    (F.loopNetwork hφ f).IsArcAt (F.insertionDisc.shrink R hR0 hR')
        (F.insertionDisc.coord.symm
          (Net.polar F.insertionDisc.centre (31 / 10) (loopAngle σ))) ∧
      (F.loopNetwork hφ f).Heads (F.insertionDisc.shrink R hR0 hR')
        (F.insertionDisc.coord.symm
          (Net.polar F.insertionDisc.centre (31 / 10) (loopAngle σ))) σ := by
  rw [F.coord_symm_polar ⟨by norm_num, by norm_num⟩]
  obtain ⟨hs, hc⟩ := loopAngle_spec hσ
  set w : ℝ × ℝ := (31 / 10 * cos (loopAngle σ), 31 / 10 * sin (loopAngle σ)) with hwdef
  have hsq : w.1 ^ 2 + w.2 ^ 2 = 961 / 100 := by
    rw [hwdef, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq]
    norm_num
  have hσw : 0 < σ * w.1 := by
    rw [hwdef, mul_left_comm]
    positivity
  have hmid : w.2 ∈ Ioo (11 / 10 : ℝ) (5 / 2) := by
    refine middle_of_slope ?_ (by rw [hsq]; norm_num)
    rw [hwdef, abs_mul, hs]
    norm_num
    ring
  have hd : w.1 ^ 2 + w.2 ^ 2 ≤ 576 / 25 := by rw [hsq]; norm_num
  have hdq : discSq (rebend w) = w.1 ^ 2 + w.2 ^ 2 := by simp [discSq, rebend]
  have hdom : rebend w ∈ F.dom := F.rebend_mem_dom (by rw [hsq]; norm_num)
  obtain ⟨hcc, hRad, hcar, -, -⟩ := F.insertionDisc_spec
  obtain ⟨hxcar, hxco⟩ := F.coord_rebend hd
  have hmem : F (rebend w) ∈ (F.insertionDisc.shrink R hR0 hR').openPart := by
    refine ((F.mem_shrink_insertionDisc hR0 hR' hdom).2.1).2 ?_
    rw [hdq, hsq]
    nlinarith
  have hdist : dist (F.insertionDisc.coord (F (rebend w))) F.insertionDisc.centre = 31 / 10 := by
    rw [F.dist_coord_rebend hd, hsq, show (961 / 100 : ℝ) = (31 / 10) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  constructor
  · refine ⟨hmem, fun h => ?_, ⟨univ, isOpen_univ, trivial,
      F.isPlanarIn_loopNetwork hφ f fun _ _ _ _ _ => trivial⟩, fun ⟨i, e⟩ he => ?_,
      fun i hi => ?_, ?_⟩
    · change F.insertionDisc.coord (F (rebend w)) = F.insertionDisc.centre at h
      rw [h, dist_self] at hdist
      norm_num at hdist
    · exfalso
      obtain ⟨r, hr, hstr, -⟩ := F.loopNetwork_strand hφ f i
      rw [hstr] at he
      have hy : r.loopStart + level e * (r.levels.2 - r.loopStart) ∈
          Icc r.loopStart r.levels.2 := by
        have := (LoopRibbon.loopStart_spec hr).2.1
        cases e <;> constructor <;> simp [level] <;> linarith
      have h' := congrArg unbend (F.injOn
        (F.loopPoint_mem_dom hφ (p := (_, _)) (Or.inl ⟨r, hr, hy, rfl⟩)) hdom he)
      simp only [unbend_rebend] at h'
      obtain ⟨hy', h⟩ := hφ.ribbon_middle hr hy (h'.symm ▸ hmid)
      have := chartEps_pos
      have := chartEps_le
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases e <;>
        simp [level, LoopRibbon.loopStart, LoopRibbon.levels] at hy' <;>
        linarith [hy'.1, hy'.2]
    · obtain ⟨p, ⟨c, hc', hx, hy⟩, he⟩ := F.plaque_loopNetwork_subset hφ f i hi
      have h' := congrArg unbend
        (F.injOn (F.loopPoint_mem_dom hφ (Or.inr ⟨c, hc', hx, hy⟩)) hdom he)
      simp only [unbend_rebend] at h'
      exact hφ.coupon_middle hc' hy (h'.symm ▸ hmid)
    · have hco : ContinuousAt F.insertionDisc.coord (F (rebend w)) :=
        (F.insertionDisc.chart.contMDiffAt_extend (I := 𝓡∂ 2) (n := ∞) F.insertionDisc.chart_mem
          hxcar.1).continuousAt
      have hband : ∀ᶠ y in 𝓝 (F (rebend w)),
          F.insertionDisc.coord y 1 ∈ Ioo (11 / 10 : ℝ) (5 / 2) := by
        refine (hco.eventually ((isOpen_Ioo.preimage
          (EuclideanSpace.proj (1 : Fin 2) : Net.Plane →L[ℝ] ℝ).continuous).mem_nhds ?_))
        rw [hxco]
        simpa using hmid
      filter_upwards [hband, F.insertionDisc.isOpen_openPart.mem_nhds
        (show F (rebend w) ∈ F.insertionDisc.openPart from
          ((F.mem_insertionDisc hdom).2.1).2 (by rw [hdq, hsq]; norm_num))] with y hy hyo
      have hyc : y ∈ F '' {q | discSq q ≤ 576 / 25} :=
        hcar ▸ Net.Disc.openPart_subset_carrier _ hyo
      obtain ⟨q, hq, rfl⟩ := hyc
      have hq' : (unbend q).1 ^ 2 + (unbend q).2 ^ 2 ≤ 576 / 25 := hq
      rw [← rebend_unbend q] at hy ⊢
      rw [(F.coord_rebend hq').2] at hy
      rw [F.mem_trace_middle hφ f (hq'.trans (by norm_num)) (by simpa using hy)]
      change _ ↔ dist (F.insertionDisc.coord _) F.insertionDisc.centre =
        dist (F.insertionDisc.coord _) F.insertionDisc.centre
      rw [F.dist_coord_rebend hq', hdist, sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
      norm_num
  · obtain ⟨r, hr, ⟨h1, h2⟩, hpl⟩ := exists_arm hσ
    have hlt := (LoopRibbon.loopStart_spec hr).2.1
    obtain ⟨i, hstr⟩ : ∃ i, (F.loopNetwork hφ f).strand i =
        fun s => (F.loopDrawing φ ((loopPart A f).curve (-1) 6 r s), (0 : ℝ)) :=
      ⟨_, ((loopPart A f).drawnNetwork_ribbon (loopKind A X) (-1)
        (by norm_num : (0 : ℝ) < 6) (F.isDrawingMap_loopDrawing (fun _ hq => F.shear_mem_dom hφ hq)
          hφ.fst hφ.deriv_pos) (fun _ hz _ _ hab =>
          F.isPositivePair_loopDrawing (fun _ hq => F.shear_mem_dom hφ hq) hφ.fst hφ.deriv_pos
            hz hab)
        (F.mapsTo_loopDrawing fun _ hq => F.shear_mem_dom hφ hq)
        (loopPart_mem A f loopBox_mem).1 (loopPart_mem A f loopBox_mem).2 ⟨r, hr⟩).1⟩
    set h : ℝ → ℝ := fun s => r.loopStart + s * (r.levels.2 - r.loopStart) with hh
    set s₀ := (w.2 - r.loopStart) / (r.levels.2 - r.loopStart) with hs₀
    have hh0 : h s₀ = w.2 := by
      simp only [hh, hs₀, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
      ring
    have hs₀mem : s₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hmid.1]) (sub_pos.2 hlt),
        (div_lt_one (sub_pos.2 hlt)).2 (by linarith [hmid.2])⟩
    set g : ℝ → ℝ := fun y => σ * √(961 / 100 - y ^ 2) with hg
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hroot : √(961 / 100 - w.2 ^ 2) = σ * w.1 := by
      rw [show 961 / 100 - w.2 ^ 2 = (σ * w.1) ^ 2 by linear_combination -hsq - w.1 ^ 2 * hσ2]
      exact sqrt_sq hσw.le
    have hgw : g w.2 = w.1 := by
      simp only [hg]
      rw [hroot, ← mul_assoc, hσ2, one_mul]
    have hpt : ∀ y ∈ Ioo (11 / 10 : ℝ) (5 / 2),
        F.loopPoint φ (r.place y, y) = F (rebend (g y, y)) := fun y hy => by
      rw [loopPoint, unbend_warp_of_one_le (by linarith [hy.1]),
        hφ.apply_of_one_le (by show (1 : ℝ) ≤ y; linarith [hy.1]), hpl,
        loopWidth_circle hy.1.le (by linarith [hy.2])]
      norm_num [hg]
    refine ⟨i, s₀, hs₀mem, ?_, ?_⟩
    · refine (congrArg Prod.fst (congrFun hstr s₀)).trans ?_
      show F.loopDrawing φ (planePoint (-1) 6 (loopPlace (r.place (h s₀))) (h s₀)) = _
      rw [F.loopDrawing_planePoint, hh0, hpt _ hmid, hgw]
    · have hev : (F.insertionDisc.coord ∘ fun s =>
          ((F.loopNetwork hφ f).strand i s).1) =ᶠ[𝓝 s₀]
          fun s => (!₂[g (h s) + 6, h s] : Net.Plane) := by
        have hcont : Continuous h := by fun_prop
        filter_upwards [hcont.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (hh0.symm ▸ hmid))] with s hs
        simp only [Function.comp_def, hstr]
        show F.insertionDisc.coord
          (F.loopDrawing φ (planePoint (-1) 6 (loopPlace (r.place (h s))) (h s))) = _
        rw [F.loopDrawing_planePoint, hpt _ hs, (F.coord_rebend ?_).2]
        have hs' : (961 / 100 - h s ^ 2) ≥ 0 := by nlinarith [hs.1, hs.2]
        simp only [hg, mul_pow, sq_sqrt hs', sq σ, hσ2, one_mul]
        norm_num
      have hgd : HasDerivAt g (-(w.2 / w.1)) w.2 := by
        have hpos : 961 / 100 - w.2 ^ 2 ≠ 0 := by nlinarith [hmid.1, hmid.2]
        refine ((((hasDerivAt_pow 2 w.2).const_sub _).sqrt hpos).const_mul σ).congr_deriv ?_
        rw [hroot]
        have hw1 : w.1 ≠ 0 := fun e => by rw [e, mul_zero] at hσw; exact lt_irrefl 0 hσw
        rcases hσ with rfl | rfl <;> field_simp <;> ring
      have hhd : HasDerivAt h (r.levels.2 - r.loopStart) s₀ := by
        simpa only [hh, one_mul] using ((hasDerivAt_id' s₀).mul_const _).const_add _
      have hcurve : HasDerivAt (fun s => (!₂[g (h s) + 6, h s] : Net.Plane))
          ((r.levels.2 - r.loopStart) • !₂[-(w.2 / w.1), 1]) s₀ := by
        have hx : HasDerivAt (fun s => g (h s) + 6)
            (-(w.2 / w.1) * (r.levels.2 - r.loopStart)) s₀ :=
          ((hgd.comp_of_eq s₀ hhd hh0.symm).add_const 6)
        have e : (fun s => (!₂[g (h s) + 6, h s] : Net.Plane)) = fun s =>
            (g (h s) + 6) • (!₂[1, 0] : Net.Plane) + h s • (!₂[0, 1] : Net.Plane) := by
          funext t
          ext i
          fin_cases i <;> simp
        rw [e]
        refine ((hx.smul_const _).add (hhd.smul_const _)).congr_deriv ?_
        ext i
        fin_cases i <;> simp
        ring
      have hx0 : F.insertionDisc.coord ((F.loopNetwork hφ f).strand i s₀).1 =
          !₂[g (h s₀) + 6, h s₀] := hev.self_of_nhds
      change 0 < σ * ⟪deriv (F.insertionDisc.coord ∘
        fun u => ((F.loopNetwork hφ f).strand i u).1) s₀,
        Net.turn (π / 2) (F.insertionDisc.coord ((F.loopNetwork hφ f).strand i s₀).1 -
          F.insertionDisc.centre)⟫
      rw [(hcurve.congr_of_eventuallyEq hev).deriv, hx0, hh0, hgw, hcc]
      simp [PiLp.inner_apply, Fin.sum_univ_two, Net.turn, discCentre, inner_smul_left]
      have hw1 : w.1 ≠ 0 := fun e => by rw [e, mul_zero] at hσw; exact lt_irrefl 0 hσw
      have key : 0 < σ * w.1 * (r.levels.2 - r.loopStart) * (961 / 100) / w.1 ^ 2 :=
        div_pos (mul_pos (mul_pos hσw (sub_pos.2 hlt)) (by norm_num)) (by positivity)
      refine key.trans_eq ?_
      rw [← hsq]
      field_simp
      ring

end BulkFrame

end DefectTQFT.FRS

end
