/-
A sheared loop moved back into the chart of its sketch.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.LoopBase
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SlabAgree
import Canon.DefectTQFT.Proofs.FRS.Mark.SlabFigures
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Middle

/-!
# A loop moved back

A network with a sheared loop around the fragment of an insertion, moved back by the shear below
the heights of the two columns, shows inside the radius `47 / 10` the columns and the sketch with
a loop, and outside it is the network itself.

## Main results

* `DefectTQFT.FRS.BulkFrame.exists_loopCutoff`: heights below the columns and the double.
* `DefectTQFT.FRS.figure_loopMoved`, `DefectTQFT.FRS.coupons_loopMoved`,
  `DefectTQFT.FRS.agreeOn_loopMoved`: the moved network.
-/

open CategoryTheory MonoidalCategory Set Filter Function Clasper
open RibbonGraphB (unitSquare IsSameCoupon level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The slice ribbons of the sketch without the loop are above the levels of the shear. -/
theorem BaseRibbon.high {r : BaseRibbon} (hr : r.side = none) {y : ℝ}
    (hy : y ∈ Icc r.levels.1 r.levels.2) : 1 - 101 / 20 * chartEps < y := by
  have := chartEps_pos
  have := chartEps_le
  cases r <;> simp only [side, reduceCtorEq] at hr <;>
    simp only [levels, toExit, ExitRibbon.levels, mem_Icc] at hy <;> linarith [hy.1]

/-- The rectangles without the loop lie above the levels of the shear, near the insertion. -/
theorem BaseCoupon.high (c : BaseCoupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    1 - 101 / 20 * chartEps < (c.toExit.modelSquare q).2 ∧
      discSq (c.toExit.modelSquare q) < 841 / 100 := by
  have := chartEps_pos
  have := chartEps_le
  have hbox := c.toExit.modelSquare_mem hq
  refine ⟨?_, ?_⟩
  · obtain ⟨-, h, -⟩ := hbox
    cases c <;> simp only [toExit, ExitCoupon.rect] at h ⊢ <;> linarith
  · have h := c.toExit.discSq_rectSet hbox
    cases c <;> exact h

/-- A loop ribbon has no column. -/
theorem LoopRibbon.side_of_mem_loop {r : LoopRibbon} (hr : r ∈ loop) : r.side = none := by
  rcases r with b | _ | _ | _ | _ | _ | _
  case base => rw [hr b rfl]; rfl
  all_goals rfl

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- The warped places of the sketch with a loop. -/
theorem frameCurve_loopSketch {U V : C} (f : (U ⊗ A) ⊗ V ⟶ A) (r : LoopRibbon) :
    (loopSketch A f).frameCurve 5 r = fun y => (warp (r.place y, y)).1 := by
  funext y
  simp only [GraphSketch.frameCurve, loopSketch, loopPlace_plane]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- Below the level `59 / 20` the two sketches have the same slice ribbons of the fragment. -/
theorem frameCurve_loop_base {U V : C} (f : (U ⊗ A) ⊗ V ⟶ A) (r : BaseRibbon) {y : ℝ}
    (hy : y < 59 / 20) :
    (loopSketch A f).frameCurve 5 (LoopRibbon.base r) =ᶠ[𝓝 y]
      (baseSketch A f).frameCurve 5 r :=
  mem_of_superset (Iio_mem_nhds hy) fun z hz => by
    show _ = _
    rw [frameCurve_loopSketch]
    simp only [GraphSketch.frameCurve, baseSketch, loopPlace_plane, LoopRibbon.place,
      BaseRibbon.place_eq r (le_of_lt hz)]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- A square of the sketch with a loop. -/
theorem frameSquare_loopSketch {U V : C} (f : (U ⊗ A) ⊗ V ⟶ A) (c : LoopCoupon) (q : ℝ × ℝ) :
    (loopSketch A f).frameSquare 5 c q =
      (c.rect.1.1 + q.1 * (c.rect.1.2 - c.rect.1.1),
        c.rect.2.1 + q.2 * (c.rect.2.2 - c.rect.2.1)) := by
  simp only [GraphSketch.frameSquare, loopSketch, loopPlace]
  exact Prod.ext (by ring) rfl

/-- The rectangles of the loop are kept by the warp and lie in the disc of radius `47 / 10`. -/
theorem LoopCoupon.warp_rect {c : LoopCoupon} (hc : c ∈ loop) {x y : ℝ}
    (hx : x ∈ Icc c.rect.1.1 c.rect.1.2) (hy : y ∈ Icc c.rect.2.1 c.rect.2.2) :
    warp (x, y) = (x, y) ∧ discSq (x, y) < 2209 / 100 := by
  have := chartEps_pos
  have := chartEps_le
  rcases c with b | _ | _ | _ | _ | _
  case base => exact absurd rfl (hc b)
  all_goals
    simp only [rect, mem_Icc] at hx hy
    refine ⟨?_, ?_⟩
    rotate_left
    · simp only [discSq, lineShift_of_ge (show 1 / 2 ≤ y by linarith)]
      nlinarith
  case loopPair =>
    exact warp_of_weight (weights_of_far (x := x) (le_abs.2 (Or.inl (by linarith)))
      (le_abs.2 (Or.inr (by linarith)))).1
  all_goals exact warp_of_gain (warpGain_eq_zero (Or.inr (by simp only; linarith)))

omit [RightRigidCategory C] in
/-- A diffeomorphism which is the identity near a point keeps what stands there. -/
theorem movePoint_of_eventuallyEq
    {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}
    {z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C}
    (h : ⇑Φ =ᶠ[𝓝 z.1] id) : movePoint Φ z = z := by
  have hid : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ,
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ z.1 v :
        EuclideanSpace ℝ (Fin 2) × ℝ) = v := fun v => by
    rw [h.mfderiv_eq, mfderiv_id]
    rfl
  exact Network.figurePoint_ext h.self_of_nhds (hid _) (hid _)

namespace BulkFrame

variable {b : X.Bulk} (F : BulkFrame X b) {φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
  (hφ : IsLoopShear φ) {ψ : SupportedIsotopy (𝓡∂ 2) X.carrier}
  (hψ : ∀ t, ∀ q ∈ F.dom, rebend (φ.toFun t (unbend q)) ∈ F.dom ∧
    ψ.toFun t (F q) = F (rebend (φ.toFun t (unbend q))))

omit [RightRigidCategory C] in
include hψ in
/-- The reversed shear takes a sheared point back. -/
theorem invFun_loopShear {q : ℝ × ℝ} (hq : q ∈ F.dom) (t : ℝ) :
    ψ.invFun t (F (rebend (φ.toFun t (unbend q)))) = F q := by
  rw [← (hψ t q hq).2]
  exact ψ.left_inv t _

omit [RightRigidCategory C] in
include hφ hψ in
/-- Near points above its levels, and at heights beyond the cut-off, the reversed shear of a slab
does nothing. -/
theorem eventuallyEq_slabLift_loop {p : X.carrier × ℝ} {q : ℝ × ℝ} (hq : q ∈ F.dom)
    (hp : p.1 = F q) {a c : ℝ} (ha : 0 < a) (hac : a < c)
    (h : 1 - 101 / 20 * chartEps < q.2 ∨ c < |p.2|) :
    ⇑(slabLift ψ.symm (heightCutoff a c) (contDiff_heightCutoff a c) 1) =ᶠ[𝓝 p] id := by
  rcases h with h | h
  · have hO : IsOpen (F '' {q ∈ F.dom | 1 - 101 / 20 * chartEps < q.2}) :=
      F.chart.isOpen_image (F.isOpen_dom.inter (isOpen_lt continuous_const continuous_snd))
        fun q hq => hq.1
    filter_upwards [(hO.preimage continuous_fst).mem_nhds
      (show p.1 ∈ F '' _ from ⟨q, ⟨hq, h⟩, hp.symm⟩)] with p' hp'
    obtain ⟨q', ⟨hq', h'⟩, e⟩ := hp'
    have hfix : ∀ t, φ.toFun t (unbend q') = unbend q' := fun t =>
      φ.fixed t _ fun hs => (not_le.2 h') (hφ.support hs).2.2
    refine Prod.ext ?_ rfl
    show ψ.invFun _ p'.1 = p'.1
    rw [← e]
    have h2 := F.invFun_loopShear hψ hq' (1 * heightCutoff a c p'.2)
    rwa [hfix, rebend_unbend] at h2
  · filter_upwards [((continuous_abs.comp continuous_snd).tendsto p).eventually
      (eventually_gt_nhds h)] with p' hp'
    exact slabLift_eq_self _ _ (contDiff_heightCutoff a c) 1
      (Or.inr (heightCutoff_of_le_abs ha.le hac (le_of_lt hp')))

omit [RightRigidCategory C] in
/-- **A cut-off below the columns over the shear and below the double over its support.** -/
theorem exists_loopCutoff {m : ℝ} (hm : 0 < m) (hbelow : ∀ q ∈ frameRect, m ^ 2 < D.height (F q))
    (hs : ψ.support ⊆ F '' {q | discSq q ≤ 85 / 4}) :
    ∃ a c, 0 < a ∧ a < c ∧ (∀ x ∈ ψ.symm.support, c ^ 2 < D.height x) ∧
      ∀ above, ∀ s ∈ Icc (0 : ℝ) 1, columnProfile s ≤ 1 - 101 / 20 * chartEps →
        c < |(F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s).2| := by
  have := chartEps_pos
  have := chartEps_le
  set R := Real.sqrt (D.height (X.bulkPt b)) with hR
  have hmR : m ≤ R := Real.le_sqrt_of_sq_le ((hbelow (0, 0)
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩).le.trans_eq (by
      rw [show F (0, 0) = X.bulkPt b from F.map_zero]))
  set yT := 1 - 101 / 20 * chartEps with hyT
  have hyT0 : 0 < yT := by rw [hyT]; linarith
  have hyT1 : yT < 1 := by rw [hyT]; linarith
  obtain ⟨t0, t1⟩ := columnTime_mem hyT0 hyT1.le
  set sT := columnTime yT with hsT
  have hprof : columnProfile sT = yT := columnProfile_columnTime hyT0 hyT1.le
  have hsT1 : sT < 1 := by
    refine t1.lt_of_ne fun e => ?_
    rw [e] at hprof
    have h1 : columnProfile 1 = 1 := by
      rw [columnProfile]
      norm_num [(expNegInvGlue.pos_of_pos one_pos).ne']
    linarith
  have hH : 0 < columnHeight R m sT := columnHeight_pos hm hmR hsT1
  set c := min m (columnHeight R m sT) / 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c / 2, c, by linarith, by linarith, fun x hx => ?_, fun above s hs' hle => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hs hx
    have := hbelow q (mem_frameRect_of_discSq (le_trans (show discSq q ≤ _ from hq) (by norm_num)))
    nlinarith [min_le_left m (columnHeight R m sT)]
  · have hle' : s ≤ sT := by
      by_contra hlt
      replace hlt := not_le.1 hlt
      have hmono : columnProfile sT ≤ columnProfile s :=
        div_le_div_of_nonneg_right (expNegInvGlue.monotone (by linarith))
          (expNegInvGlue.pos_of_pos one_pos).le
      have e : columnProfile s = yT := le_antisymm hle (hprof ▸ hmono)
      have := columnTime_columnProfile (s := s) ⟨by linarith, hs'.2⟩
      rw [e, ← hsT] at this
      linarith
    have hh : columnHeight R m sT ≤ columnHeight R m s := by
      rcases hle'.eq_or_lt with rfl | h
      exacts [le_rfl, (columnHeight_lt hm hmR h hsT1).le]
    show c < |columnSide above * columnHeight R m s|
    rw [abs_mul, abs_columnSide, one_mul, abs_of_pos (lt_of_lt_of_le hH hh)]
    linarith [min_le_right m (columnHeight R m sT)]

variable {U V : C} (f : (U ⊗ A) ⊗ V ⟶ A)

/-- The ribbons of the loop with their names. -/
theorem exists_loopNetwork_index {r : LoopRibbon} (hr : r ∈ LoopRibbon.loop) :
    ∃ i, (F.loopNetwork hφ f).strand i = (fun s =>
        (F.loopPoint φ (r.place (r.loopStart + s * (r.levels.2 - r.loopStart)),
          r.loopStart + s * (r.levels.2 - r.loopStart)), (0 : ℝ))) := by
  refine ⟨(loopPart A f).ribbonIndex _ _ _ _ _ _ _ _ ⟨r, hr⟩,
    ((loopPart A f).drawnNetwork_ribbon _ _ _ _ _ _ _ _ ⟨r, hr⟩).1.trans (funext fun s => ?_)⟩
  rw [← F.loopDrawing_planePoint]
  rfl

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- The places of the loop in the plane of the frame. -/
theorem mem_framePlaces_loop {r : LoopRibbon} (hr : r ∈ LoopRibbon.loop) {y : ℝ}
    (hy : y ∈ Icc r.loopStart r.levels.2) :
    (((loopSketch A f).frameCurve 5 r y, y), deriv ((loopSketch A f).frameCurve 5 r) y) ∈
      (loopSketch A f).framePlaces 5 9 LoopRibbon.side := by
  obtain ⟨h1, -, h2, h3⟩ := LoopRibbon.loopStart_spec hr
  have := chartEps_pos
  exact ⟨r, LoopRibbon.side_of_mem_loop hr, y, ⟨⟨h1.trans hy.1, hy.2⟩,
    by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩

include hψ in
/-- **The ribbons of the loop moved back** are the warped places of the sketch. -/
theorem strandFigure_movedLoop {a c : ℝ} (ha : 0 < a) (hac : a < c)
    (z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :
    z ∈ ((F.loopNetwork hφ f).slabMotion ψ.symm ha hac).moved.strandFigure D.height ↔
      ∃ r ∈ LoopRibbon.loop, ∃ y ∈ Icc r.loopStart r.levels.2, z ∈ F.planarClass
        (((loopSketch A f).frameCurve 5 r y, y), deriv ((loopSketch A f).frameCurve 5 r) y) := by
  set L := F.loopNetwork hφ f
  set M := L.slabMotion ψ.symm ha hac with hM
  have hcl : ∀ i, ∀ r ∈ LoopRibbon.loop, L.strand i = (fun s =>
      (F.loopPoint φ (r.place (r.loopStart + s * (r.levels.2 - r.loopStart)),
        r.loopStart + s * (r.levels.2 - r.loopStart)), (0 : ℝ))) → ∀ s ∈ Icc (0 : ℝ) 1,
      (M.moved.strand i s).2 ^ 2 < D.height (M.moved.strand i s).1 ∧
      pointClass (M.moved.strand i s) (curveVelocity (M.moved.strand i) s) (M.moved.framing i s)
          (M.moved.colouring.ribbon i) =
        F.planarClass (((loopSketch A f).frameCurve 5 r (r.loopStart + s * (r.levels.2 -
            r.loopStart)), r.loopStart + s * (r.levels.2 - r.loopStart)),
          deriv ((loopSketch A f).frameCurve 5 r)
            (r.loopStart + s * (r.levels.2 - r.loopStart))) := by
    intro i r hr hstr s hs
    obtain ⟨-, hL0, -, -⟩ := LoopRibbon.loopStart_spec hr
    set g := (loopSketch A f).frameCurve 5 r with hg
    set l := r.levels.2 - r.loopStart with hl
    have hl0 : 0 < l := sub_pos.2 hL0
    have hlev : ∀ t ∈ Icc (0 : ℝ) 1, r.loopStart + t * l ∈ Icc r.loopStart r.levels.2 :=
      fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hdom : ∀ t ∈ Icc (0 : ℝ) 1, (g (r.loopStart + t * l), r.loopStart + t * l) ∈ F.dom :=
      fun t ht => (F.framePlaces_mem (m := 0) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (mem_framePlaces_loop f hr (hlev t ht))).1
    have hpt : EqOn (M.moved.strand i)
        (fun t => (F (g (r.loopStart + t * l), r.loopStart + t * l), (0 : ℝ))) (Icc 0 1) :=
      fun t ht => by
      rw [hM, L.slabMotion_strand ψ.symm ha hac i t, hstr,
        heightCutoff_of_abs_le ha.le hac (by simpa using ha.le)]
      refine Prod.ext ?_ rfl
      have hw : warp (r.place (r.loopStart + t * l), r.loopStart + t * l) =
          (g (r.loopStart + t * l), r.loopStart + t * l) :=
        Prod.ext (congrFun (frameCurve_loopSketch f r) _).symm (warp_snd _)
      show ψ.invFun 1 (F.loopPoint φ _) = _
      rw [loopPoint, hw]
      exact F.invFun_loopShear hψ (hdom t ht) 1
    have hd : HasDerivAt (fun t => ((g (r.loopStart + t * l), r.loopStart + t * l) : ℝ × ℝ))
        (deriv g (r.loopStart + s * l) * l, l) s := by
      have h1 : HasDerivAt (fun t => r.loopStart + t * l) l s := by
        simpa using ((hasDerivAt_id' s).mul_const l).const_add r.loopStart
      exact ((((loopSketch A f).contDiff_frameCurve 5 r).differentiable (by simp) _).hasDerivAt.comp
        s h1).prodMk h1
    have hm := hdom s hs
    have hv : curveVelocity (M.moved.strand i) s =
        l • ((F.diff (g (r.loopStart + s * l), r.loopStart + s * l)
          (deriv g (r.loopStart + s * l), 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
      rw [curveVelocity_congr hpt hs, curveVelocity_slice
        (f := fun t => F (g (r.loopStart + t * l), r.loopStart + t * l)) hs
        ((((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hm)).mdifferentiableAt
          (by simp)).comp s hd.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt)]
      erw [F.mfderivWithin_curve hs hd hm]
      rw [Prod.smul_mk, smul_zero, ← map_smul]
      simp [mul_comm]
      rfl
    obtain ⟨r', -, -, hf, hc⟩ := F.loopNetwork_strand hφ f i
    have hfr : M.moved.framing i s = ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
      show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (slabLift ψ.symm (heightCutoff a c) (contDiff_heightCutoff a c) 1) (L.strand i s)
        (L.framing i s) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1)
      rw [hf]
      exact (mfderiv_slabLift_one ψ.symm (contDiff_heightCutoff a c)
        (heightCutoff_eventuallyEq ha.le hac (by rw [hstr]; simpa using ha)) _).trans
        (Prod.ext (ContinuousLinearMap.map_zero _) rfl)
    refine ⟨?_, ?_⟩
    · rw [hpt hs]
      simpa using F.height_pos D hm
    · rw [hv, hfr, show M.moved.colouring.ribbon i = A from hc, hpt hs, planarClass]
      simpa using pointClass_congr (F (g (r.loopStart + s * l), r.loopStart + s * l), (0 : ℝ))
        ((F.diff (g (r.loopStart + s * l), r.loopStart + s * l)
          (deriv g (r.loopStart + s * l), 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ)
        ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) A hl0 one_pos 0
  constructor
  · rintro ⟨i, s, hs, hlt, hz⟩
    obtain ⟨r, hr, hstr, -, -⟩ := F.loopNetwork_strand hφ f i
    obtain ⟨-, hL0, -, -⟩ := LoopRibbon.loopStart_spec hr
    refine ⟨r, hr, r.loopStart + s * (r.levels.2 - r.loopStart),
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
    rw [← (hcl i r hr hstr s hs).2]
    exact hz
  · rintro ⟨r, hr, y, hy, hz⟩
    obtain ⟨i, hstr⟩ := F.exists_loopNetwork_index hφ f hr
    obtain ⟨-, hL0, -, -⟩ := LoopRibbon.loopStart_spec hr
    set s := (y - r.loopStart) / (r.levels.2 - r.loopStart)
    have hl := sub_pos.2 hL0
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hy.1) hl.le, (div_le_one hl).2 (sub_le_sub_right hy.2 _)⟩
    obtain ⟨hlt, he⟩ := hcl i r hr hstr s hs
    refine Network.pointClass_subset (K := M.moved) i hs hlt ?_
    rw [he, show r.loopStart + s * (r.levels.2 - r.loopStart) = y by
      simp only [s, div_mul_cancel₀ _ hl.ne']; ring]
    exact hz

omit [RightRigidCategory C] in
include hφ in
/-- Apart from the low exit the drawn loop is in the ring. -/
theorem loopPoint_ribbon_mem {r : LoopRibbon} (hr : r ∈ LoopRibbon.loop) {y : ℝ}
    (hy : y ∈ Icc r.loopStart r.levels.2) (hlow : r = .base .exit → 2915 / 1000 < y)
    (hhigh : discSq (warp (r.place y, y)) < 2209 / 100) :
    F.loopPoint φ (r.place y, y) ∈
      F '' {q | (291 / 100) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2} := by
  have hd : ∀ w, discSq (rebend w) = w.1 ^ 2 + w.2 ^ 2 := fun w => by simp [discSq, rebend]
  refine mem_image_of_mem _ ?_
  show _ < discSq _ ∧ discSq _ < _
  rw [hd]
  rcases LoopRibbon.radius_drawn (φ := φ.toFun 1) (fun p hp => hφ.apply_of_one_le hp) hφ.fst hφ.drop
    hφ.mem_of_mem hr hy with ⟨e, he⟩ | ⟨h1, h2⟩
  · have hy' : 2915 / 1000 < y := by
      rcases he with rfl | rfl
      · exact hlow rfl
      · simp only [LoopRibbon.loopStart, LoopRibbon.levels] at hy
        linarith [hy.1]
    have hs : φ.toFun 1 (unbend (warp (r.place y, y))) = unbend (warp (r.place y, y)) :=
      hφ.apply_of_one_le (by
        rw [show (unbend (warp (r.place y, y))).2 = y from warp_snd _]
        linarith)
    rw [e] at hs ⊢
    have hh : (0 : ℝ) ^ 2 + y ^ 2 < 2209 / 100 := by
      have : discSq (warp (r.place y, y)) =
        (unbend (warp (r.place y, y))).1 ^ 2 + (unbend (warp (r.place y, y))).2 ^ 2 := rfl
      rw [← hs] at this
      rw [← this]
      exact hhigh
    constructor <;> nlinarith
  · constructor <;> linarith [show ((291 : ℝ) / 100) ^ 2 < (293 / 100) ^ 2 by norm_num,
      show ((46 : ℝ) / 10) ^ 2 < (47 / 10) ^ 2 by norm_num]

/-- **The rectangles of the loop**, with their morphisms, lie in the ring. -/
theorem exists_loopNetwork_plaque :
    (∀ i, ∃ c ∈ LoopCoupon.loop,
      (∀ q, (F.loopNetwork hφ f).plaque i q = F.loopPoint φ ((loopSketch A f).frameSquare 5 c q)) ∧
        Arrow.mk ((F.loopNetwork hφ f).colouring.coupon i) = Arrow.mk ((loopSketch A f).morph c)) ∧
    (∀ c ∈ LoopCoupon.loop, ∃ i,
      (∀ q, (F.loopNetwork hφ f).plaque i q = F.loopPoint φ ((loopSketch A f).frameSquare 5 c q)) ∧
        Arrow.mk ((F.loopNetwork hφ f).colouring.coupon i) = Arrow.mk ((loopSketch A f).morph c)) ∧
    ∀ c ∈ LoopCoupon.loop, ∀ q ∈ unitSquare, F.loopPoint φ ((loopSketch A f).frameSquare 5 c q) ∈
      F '' {q | (291 / 100) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2} := by
  have key : ∀ (c : LoopCoupon) (hc : c ∈ (loopPart A f).coupons) (q : ℝ × ℝ),
      F.loopDrawing φ (GraphSketch.planePoint (-1) 6
        ((loopSketch A f).left c + q.1 * ((loopSketch A f).right c - (loopSketch A f).left c))
        ((loopSketch A f).bot c + q.2 * ((loopSketch A f).top c - (loopSketch A f).bot c))) =
      F.loopPoint φ ((loopSketch A f).frameSquare 5 c q) := fun c _ q => by
    rw [frameSquare_loopSketch, show (loopSketch A f).left c + q.1 *
      ((loopSketch A f).right c - (loopSketch A f).left c) =
        loopPlace (c.rect.1.1 + q.1 * (c.rect.1.2 - c.rect.1.1)) by
          simp only [loopSketch, loopPlace]; ring]
    exact F.loopDrawing_planePoint _ _
  refine ⟨fun i => ?_, fun c hc => ?_, fun c hc q hq => mem_image_of_mem _ ?_⟩
  · obtain ⟨⟨c, hc⟩, rfl⟩ := (loopPart A f).exists_couponIndex _ _ _ _ _ _ _ _ i
    exact ⟨c, hc, fun q =>
      (congrFun ((loopPart A f).drawnNetwork_coupon _ _ _ _ _ _ _ _ ⟨c, hc⟩).1 q).trans
        (key c hc q), ((loopPart A f).drawnNetwork_coupon _ _ _ _ _ _ _ _ ⟨c, hc⟩).2.2.1⟩
  · refine ⟨(loopPart A f).couponIndex _ _ _ _ _ _ _ _ ⟨c, hc⟩, fun q => ?_,
      ((loopPart A f).drawnNetwork_coupon _ _ _ _ _ _ _ _ ⟨c, hc⟩).2.2.1⟩
    exact (congrFun ((loopPart A f).drawnNetwork_coupon _ _ _ _ _ _ _ _ ⟨c, hc⟩).1 q).trans
      (key c hc q)
  · have h1 : c.rect.1.1 ≤ c.rect.1.2 := loopPlace_le.1 ((loopSketch A f).left_lt_right c).le
    have h2 : c.rect.2.1 ≤ c.rect.2.2 := ((loopSketch A f).bot_lt_top c).le
    show _ < discSq _ ∧ discSq _ < _
    rw [frameSquare_loopSketch, show ∀ w, discSq (rebend w) = w.1 ^ 2 + w.2 ^ 2 from
      fun w => by simp [discSq, rebend]]
    obtain ⟨e1, e2⟩ := LoopCoupon.radius_drawn (φ := φ.toFun 1) (fun p hp => hφ.apply_of_one_le hp)
      hφ.drop hc (x := c.rect.1.1 + q.1 * (c.rect.1.2 - c.rect.1.1))
      (y := c.rect.2.1 + q.2 * (c.rect.2.2 - c.rect.2.1))
      ⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩ ⟨by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩
    constructor <;> linarith [show ((291 : ℝ) / 100) ^ 2 < (293 / 100) ^ 2 by norm_num,
      show ((46 : ℝ) / 10) ^ 2 < (47 / 10) ^ 2 by norm_num]

end BulkFrame

variable {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ} (b : X.Bulk)
  {φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} (hφ : IsLoopShear φ)
  {ψ : SupportedIsotopy (𝓡∂ 2) X.carrier} (hψs : ψ.support ⊆ F b '' {q | discSq q ≤ 85 / 4})
  (hψ : ∀ t, ∀ q ∈ (F b).dom, rebend (φ.toFun t (unbend q)) ∈ (F b).dom ∧
    ψ.toFun t (F b q) = F b (rebend (φ.toFun t (unbend q))))
  {a c : ℝ} (ha : 0 < a) (hac : a < c) (hc : ∀ x ∈ ψ.symm.support, c ^ 2 < D.height x)

omit [RightRigidCategory C] in
include hψs in
/-- The isotopy keeps the disc of radius `47 / 10`. -/
theorem loopShear_fst_mem_iff (p : X.carrier × ℝ) :
    (slabLift ψ.symm (heightCutoff a c) (contDiff_heightCutoff a c) 1 p).1 ∈
        F b '' {q | discSq q < 2209 / 100} ↔ p.1 ∈ F b '' {q | discSq q < 2209 / 100} :=
  Network.slabLift_fst_mem_iff ((show ψ.symm.support ⊆ F b '' _ from hψs).trans
    (image_mono fun q hq => lt_of_le_of_lt (show discSq q ≤ 85 / 4 from hq) (by norm_num))) p

include hφ hψ hψs hc in
/-- **The figure of the moved network** inside the radius `47 / 10`. -/
theorem figure_loopMoved
    (hcol : ∀ above, ∀ s ∈ Icc (0 : ℝ) 1, columnProfile s ≤ 1 - 101 / 20 * chartEps →
      c < |((F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s).2|)
    {N K : Network X}
    (hN : {z ∈ N.strandFigure D.height | z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {z ∈ (F b).contents D (m b) (κ b)
          ((baseSketch A (X.bulkField b)).framePlaces 5 9 BaseRibbon.side) |
        z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}})
    (hI : Network.AgreeOn D.height K N (F b '' {q | discSq q < (292 / 100) ^ 2}))
    (hR : Network.AgreeOn D.height K ((F b).loopNetwork hφ (X.bulkField b))
      (F b '' {q | (291 / 100) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2})) :
    {z ∈ (K.slabMotion ψ.symm ha hac).moved.strandFigure D.height |
        z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {z ∈ (F b).contents D (m b) (κ b)
          ((loopSketch A (X.bulkField b)).framePlaces 5 9 LoopRibbon.side) |
        z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}} := by
  have := chartEps_pos
  have := chartEps_le
  set G := F b
  set f := X.bulkField b
  set Φ := slabLift ψ.symm (heightCutoff a c) (contDiff_heightCutoff a c) 1
  have hmove := fun M : Network X => M.strandFigure_slabMotion (D := D) ψ.symm ha hac hc
  have hIT : G '' {q | discSq q < (292 / 100) ^ 2} ⊆ G '' {q | discSq q < 2209 / 100} :=
    image_mono fun q hq => lt_trans (show discSq q < _ from hq) (by norm_num)
  have hdom : ∀ {q : ℝ × ℝ}, discSq q < 2209 / 100 → q ∈ G.dom := fun h =>
    G.rect_subset (mem_frameRect_of_discSq (by linarith))
  -- what the reversed shear keeps
  have hcolfix : ∀ (above : Bool), ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z ∈ G.columnClass D (m b) (κ b) above s,
      movePoint Φ z = z ∧ z.1.1 ∈ G '' {q | discSq q < (292 / 100) ^ 2} := fun above s hs z hz => by
    have hs' := Ioc_subset_Icc_self hs
    have e := fst_of_mem_pointClass hz
    refine ⟨movePoint_of_eventuallyEq (G.eventuallyEq_slabLift_loop hφ hψ
      (G.columnPoint_mem_dom above hs') (congrArg Prod.fst e) ha hac ?_), ?_⟩
    · rcases lt_or_ge (1 - 101 / 20 * chartEps) (columnProfile s) with h | h
      exacts [Or.inl h, Or.inr (e ▸ hcol above s hs' h)]
    · rw [e]
      exact ⟨_, lt_of_le_of_lt (discSq_slot above (columnProfile_mem_Icc hs')) (by norm_num), rfl⟩
  -- a place of the fragment below the radius `29/10`
  have hbase : ∀ (r : BaseRibbon) (y : ℝ), r.side = none → y ∈ Icc r.levels.1 r.levels.2 →
      discSq ((baseSketch A f).frameCurve 5 r y, y) < (292 / 100) ^ 2 →
      ∀ z ∈ G.planarClass (((baseSketch A f).frameCurve 5 r y, y),
        deriv ((baseSketch A f).frameCurve 5 r) y),
      movePoint Φ z = z ∧ y ∈ Icc (LoopRibbon.base r).levels.1 (LoopRibbon.base r).levels.2 ∧
        z ∈ G.planarClass (((loopSketch A f).frameCurve 5 (LoopRibbon.base r) y, y),
          deriv ((loopSketch A f).frameCurve 5 (LoopRibbon.base r)) y) := by
    intro r y hr hy hd z hz
    have e := fst_of_mem_pointClass hz
    have hy' : y < 292 / 100 := by
      have : y ^ 2 < (292 / 100) ^ 2 := lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hd
      nlinarith
    refine ⟨movePoint_of_eventuallyEq (G.eventuallyEq_slabLift_loop hφ hψ
      (hdom (hd.trans (by norm_num))) (congrArg Prod.fst e) ha hac (Or.inl (r.high hr hy))),
      ?_, ?_⟩
    · cases r
      case exit =>
        simp only [LoopRibbon.levels, BaseRibbon.levels, mem_Icc] at hy ⊢
        exact ⟨hy.1, by linarith⟩
      all_goals exact hy
    · have he := frameCurve_loop_base (A := A) f r (y := y) (by linarith)
      rw [he.self_of_nhds, he.deriv_eq]
      exact hz
  ext z
  constructor
  · rintro ⟨hz, hzT⟩
    refine ⟨?_, hzT⟩
    rw [hmove K] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    obtain ⟨q, hq, hzq⟩ := (loopShear_fst_mem_iff b hψs z₀.1).1 hzT
    replace hq : discSq q < 2209 / 100 := hq
    by_cases hI' : discSq q < (292 / 100) ^ 2
    · have hz₀I : z₀.1.1 ∈ G '' {q | discSq q < (292 / 100) ^ 2} := ⟨q, hI', hzq⟩
      have h1 := ((Set.ext_iff.1 hI.1 z₀).1 ⟨hz₀, hz₀I⟩).1
      rcases ((Set.ext_iff.1 hN z₀).1 ⟨h1, hIT hz₀I⟩).1 with ⟨p, hp, hzp⟩ | ⟨above, s, hs, hzs⟩
      · have hpd := (G.framePlaces_mem (m := m b) ⟨by norm_num, by norm_num⟩
          ⟨by norm_num, by norm_num⟩ hp).1
        obtain rfl : p.1 = q := G.injOn hpd (hdom hq)
          ((congrArg Prod.fst (fst_of_mem_pointClass hzp)).symm.trans hzq.symm)
        obtain ⟨r, hr, y, ⟨hy, hyw⟩, rfl⟩ := hp
        obtain ⟨e, hy', hzl⟩ := hbase r y hr hy hI' z₀ hzp
        rw [e]
        exact Or.inl ⟨_, ⟨LoopRibbon.base r, hr, y, ⟨hy', hyw⟩, rfl⟩, hzl⟩
      · rw [(hcolfix above s hs z₀ hzs).1]
        exact Or.inr ⟨above, s, hs, hzs⟩
    · have hz₀R : z₀.1.1 ∈ G '' {q | (291 / 100) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2} :=
        ⟨q, ⟨lt_of_lt_of_le (by norm_num) (not_lt.1 hI'), lt_of_lt_of_eq hq (by norm_num)⟩, hzq⟩
      have h1 := ((Set.ext_iff.1 hR.1 z₀).1 ⟨hz₀, hz₀R⟩).1
      obtain ⟨r, hr, y, hy, hz'⟩ := (G.strandFigure_movedLoop hφ hψ f ha hac (D := D) _).1
        ((hmove _).symm ▸ mem_image_of_mem _ h1)
      exact Or.inl ⟨_, BulkFrame.mem_framePlaces_loop f hr hy, hz'⟩
  · rintro ⟨hz, hzT⟩
    refine ⟨?_, hzT⟩
    rw [hmove K]
    obtain ⟨q, hq, hzq⟩ := id hzT
    replace hq : discSq q < 2209 / 100 := hq
    rcases hz with ⟨p, hp, hzp⟩ | ⟨above, s, hs, hzs⟩
    swap
    · obtain ⟨e, hzI⟩ := hcolfix above s hs z hzs
      have h1 := ((Set.ext_iff.1 hN z).2 ⟨Or.inr ⟨above, s, hs, hzs⟩, hzT⟩).1
      exact ⟨z, ((Set.ext_iff.1 hI.1 z).2 ⟨h1, hzI⟩).1, e⟩
    have hpd := (G.framePlaces_mem (m := m b) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ hp).1
    obtain rfl : p.1 = q := G.injOn hpd (hdom hq)
      ((congrArg Prod.fst (fst_of_mem_pointClass hzp)).symm.trans hzq.symm)
    obtain ⟨r, hr, y, ⟨hy, hyw⟩, rfl⟩ := hp
    change LoopRibbon at r
    replace hy : y ∈ Icc r.levels.1 r.levels.2 := hy
    -- the fragment, or the loop
    have hsplit : (∃ r' : BaseRibbon, r = .base r' ∧ y ∈ Icc r'.levels.1 r'.levels.2 ∧
        discSq ((baseSketch A f).frameCurve 5 r' y, y) < (292 / 100) ^ 2) ∨
        (r ∈ LoopRibbon.loop ∧ y ∈ Icc r.loopStart r.levels.2 ∧
          (r = .base .exit → 2915 / 1000 < y)) := by
      rcases r with r' | _ | _ | _ | _ | _ | _
      case base =>
        have hlv : y ∈ Icc r'.levels.1 r'.levels.2 := by
          obtain ⟨e1, e2⟩ := LoopRibbon.levels_base_le r'
          exact ⟨e1 ▸ hy.1, hy.2.trans e2⟩
        have hev := frameCurve_baseSketch (A := A) b (r := r') hr hlv
        rcases BaseRibbon.discSq_place r' hlv hr with rfl | ⟨-, hd⟩
        · rcases le_or_gt y (2915 / 1000) with h | h
          · refine Or.inl ⟨_, rfl, hlv, ?_⟩
            rw [hev.self_of_nhds]
            simp only [BaseRibbon.place, discSq,
              lineShift_of_ge (show 1 / 2 ≤ y by linarith [hlv.1, show (2 : ℝ) ≤ y from hlv.1])]
            nlinarith [show (2 : ℝ) ≤ y from hlv.1]
          · exact Or.inr ⟨fun b h => (LoopRibbon.base.inj h).symm, ⟨by
              simp only [LoopRibbon.loopStart]; linarith, hy.2⟩, fun _ => h⟩
        · exact Or.inl ⟨_, rfl, hlv, by rw [hev.self_of_nhds]; linarith⟩
      all_goals exact Or.inr ⟨fun b h => (nomatch h), hy, fun h => (nomatch h)⟩
    rcases hsplit with ⟨r', rfl, hlv, hd⟩ | ⟨hrl, hyl, hlow⟩
    · have he := frameCurve_loop_base (A := A) f r' (y := y) (by
        have : y ^ 2 < (292 / 100) ^ 2 := lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hd
        nlinarith)
      have hzp' : z ∈ G.planarClass (((baseSketch A f).frameCurve 5 r' y, y),
          deriv ((baseSketch A f).frameCurve 5 r') y) := by
        rw [← he.self_of_nhds, ← he.deriv_eq]
        exact hzp
      obtain ⟨e, -, -⟩ := hbase r' y hr hlv hd z hzp'
      have h1 := ((Set.ext_iff.1 hN z).2
        ⟨Or.inl ⟨_, ⟨r', hr, y, ⟨hlv, hyw⟩, rfl⟩, hzp'⟩, hzT⟩).1
      exact ⟨z, ((Set.ext_iff.1 hI.1 z).2
        ⟨h1, ⟨_, hd, (congrArg Prod.fst (fst_of_mem_pointClass hzp')).symm⟩⟩).1, e⟩
    · have h1 := (G.strandFigure_movedLoop hφ hψ f ha hac (D := D) z).2 ⟨r, hrl, y, hyl, hzp⟩
      rw [hmove] at h1
      obtain ⟨z₁, hz₁, rfl⟩ := h1
      refine mem_image_of_mem _ ((Set.ext_iff.1 hR.1 z₁).2 ⟨hz₁, ?_⟩).1
      have hw : warp (r.place y, y) = ((loopSketch A f).frameCurve 5 r y, y) :=
        Prod.ext (congrFun (frameCurve_loopSketch f r) _).symm (warp_snd _)
      have hmem := G.loopPoint_ribbon_mem hφ hrl hyl hlow (hw.symm ▸ hq)
      have e2 : z₁.1.1 = G.loopPoint φ (r.place y, y) := by
        have e3 := congrArg Prod.fst (fst_of_mem_pointClass hzp)
        obtain ⟨i, s, hs, -, hz₁'⟩ := id hz₁
        have e4 : z₁.1.2 = 0 := by
          obtain ⟨_, _, hstr, -, -⟩ := G.loopNetwork_strand hφ f i
          rw [fst_of_mem_pointClass hz₁', hstr]
        change ψ.invFun (1 * heightCutoff a c z₁.1.2) z₁.1.1 =
          G ((loopSketch A f).frameCurve 5 r y, y) at e3
        rw [e4, heightCutoff_of_abs_le ha.le hac (by simpa using ha.le), one_mul] at e3
        rw [BulkFrame.loopPoint, hw, ← (hψ 1 _ (hdom hq)).2, ← e3, ψ.right_inv]
      rw [e2]
      exact hmem

include hφ hψ hψs in
/-- The rectangles of a network with the loop which meet the disc lie in it, and move back to
those of the sketch. -/
theorem coupons_loopMoved {N K : Network X}
    (hN : {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {w | ∃ c, w.2 = Arrow.mk ((baseSketch A (X.bulkField b)).morph c) ∧ IsSameCoupon
        (fun q : unitSquare =>
          (F b ((baseSketch A (X.bulkField b)).frameSquare 5 c (q : ℝ × ℝ)), (0 : ℝ))) w.1})
    (hI : Network.AgreeOn D.height K N (F b '' {q | discSq q < (292 / 100) ^ 2}))
    (hR : Network.AgreeOn D.height K ((F b).loopNetwork hφ (X.bulkField b))
      (F b '' {q | (291 / 100) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2})) :
    {w ∈ (K.slabMotion ψ.symm ha hac).moved.couponFigure |
        ∃ q, (w.1 q).1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {w | ∃ c, w.2 = Arrow.mk ((loopSketch A (X.bulkField b)).morph c) ∧ IsSameCoupon
        (fun q : unitSquare =>
          (F b ((loopSketch A (X.bulkField b)).frameSquare 5 c (q : ℝ × ℝ)), (0 : ℝ))) w.1} ∧
    ∀ i, K.plaque i '' unitSquare ⊆ F b '' {q | discSq q < 2209 / 100} ∨
      Disjoint (K.plaque i '' unitSquare) (F b '' {q | discSq q < 2209 / 100}) := by
  set G := F b
  set f := X.bulkField b
  set T := G '' {q | discSq q < 2209 / 100} with hT
  set I := G '' {q | discSq q < (292 / 100) ^ 2} with hIdef
  set R := G '' {q | (291 / 100) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2} with hRdef
  set Φ := slabLift ψ.symm (heightCutoff a c) (contDiff_heightCutoff a c) 1
  obtain ⟨hfrom, hto, hring⟩ := G.exists_loopNetwork_plaque hφ f
  have hIT : I ⊆ T := image_mono fun q hq => lt_trans (show discSq q < _ from hq) (by norm_num)
  have hRT : R ⊆ T := image_mono fun q hq => lt_of_lt_of_eq hq.2 (by norm_num)
  have hsquare : ∀ (d : BaseCoupon) (q : ℝ × ℝ),
      (baseSketch A f).frameSquare 5 d q = d.toExit.modelSquare q := fun d q => by
    simp only [GraphSketch.frameSquare, baseSketch, ExitCoupon.modelSquare, loopPlace]
    exact Prod.ext (by ring) (by ring)
  have hbaseI : ∀ (d : BaseCoupon), ∀ q ∈ unitSquare,
      G ((baseSketch A f).frameSquare 5 d q) ∈ I ∧
        Φ (G ((baseSketch A f).frameSquare 5 d q), 0) =
          (G ((baseSketch A f).frameSquare 5 d q), (0 : ℝ)) := fun d q hq => by
    rw [hsquare]
    obtain ⟨h1, h2⟩ := d.high hq
    exact ⟨mem_image_of_mem _ (lt_trans h2 (by norm_num)),
      (G.eventuallyEq_slabLift_loop hφ hψ (G.rect_subset (mem_frameRect_of_discSq (by linarith)))
        (p := (G (d.toExit.modelSquare q), 0)) rfl ha hac (Or.inl h1)).self_of_nhds⟩
  have hloopT : ∀ d ∈ LoopCoupon.loop, ∀ q ∈ unitSquare,
      Φ (G.loopPoint φ ((loopSketch A f).frameSquare 5 d q), 0) =
        (G ((loopSketch A f).frameSquare 5 d q), (0 : ℝ)) := fun d hd q hq => by
    have hl : d.rect.1.1 ≤ d.rect.1.2 := loopPlace_le.1 ((loopSketch A f).left_lt_right d).le
    have ht : d.rect.2.1 ≤ d.rect.2.2 := ((loopSketch A f).bot_lt_top d).le
    rw [frameSquare_loopSketch]
    obtain ⟨e1, e2⟩ := LoopCoupon.warp_rect hd (x := d.rect.1.1 + q.1 * (d.rect.1.2 - d.rect.1.1))
      (y := d.rect.2.1 + q.2 * (d.rect.2.2 - d.rect.2.1))
      ⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩ ⟨by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩
    show slabLift ψ.symm _ (contDiff_heightCutoff a c) 1 _ = _
    rw [slabLift_apply, one_mul, heightCutoff_of_abs_le ha.le hac (by simpa using ha.le),
      BulkFrame.loopPoint, e1]
    exact Prod.ext
      (G.invFun_loopShear hψ (G.rect_subset (mem_frameRect_of_discSq (by linarith))) 1) rfl
  -- the two kinds
  have hcases : ∀ w ∈ K.couponFigure, (∃ q, (w.1 q).1 ∈ T) →
      (∃ d, w.2 = Arrow.mk ((baseSketch A f).morph d) ∧ IsSameCoupon (fun q : unitSquare =>
        (G ((baseSketch A f).frameSquare 5 d (q : ℝ × ℝ)), (0 : ℝ))) w.1) ∨
      ∃ d ∈ LoopCoupon.loop, w.2 = Arrow.mk ((loopSketch A f).morph d) ∧
        IsSameCoupon (fun q : unitSquare =>
          (G.loopPoint φ ((loopSketch A f).frameSquare 5 d (q : ℝ × ℝ)), (0 : ℝ))) w.1 := by
    rintro w hw ⟨q, p, hp, he⟩
    by_cases hp' : discSq p < (292 / 100) ^ 2
    · have hqI : (w.1 q).1 ∈ I := ⟨p, hp', he⟩
      have h1 := ((Set.ext_iff.1 hI.2 w).1 ⟨hw, q, hqI⟩).1
      exact Or.inl ((Set.ext_iff.1 hN w).1 ⟨h1, q, hIT hqI⟩)
    · have hqR : (w.1 q).1 ∈ R := ⟨p, ⟨lt_of_lt_of_le (by norm_num) (not_lt.1 hp'),
        lt_of_lt_of_eq hp (by norm_num)⟩, he⟩
      obtain ⟨i, hwm, hsame⟩ := ((Set.ext_iff.1 hR.2 w).1 ⟨hw, q, hqR⟩).1
      obtain ⟨d, hd, hpl, hmor⟩ := hfrom i
      exact Or.inr ⟨d, hd, hwm.trans hmor, by simpa only [hpl] using hsame⟩
  refine ⟨Set.ext fun w => ⟨?_, ?_⟩, fun i => ?_⟩
  · rintro ⟨hw, q, hq⟩
    rw [(K.slabMotion ψ.symm ha hac).couponFigure_moved] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    rcases hcases w₀ hw₀ ⟨q, (loopShear_fst_mem_iff b hψs _).1 hq⟩ with
      ⟨d, hm, ρ, hρ, hrest⟩ | ⟨d, hd, hm, ρ, hρ, hrest⟩
    · refine ⟨LoopCoupon.base d, hm.trans (by cases d <;> rfl), ρ, fun q' => ?_, hrest⟩
      show Φ (w₀.1 q') = (G ((loopSketch A f).frameSquare 5 (LoopCoupon.base d) _), (0 : ℝ))
      rw [hρ q', (hbaseI d _ (ρ q').2).2]
      refine Prod.ext (congrArg G ?_) rfl
      rw [frameSquare_loopSketch]
      refine (hsquare d _).trans ?_
      simp only [LoopCoupon.rect, ExitCoupon.modelSquare]
    · refine ⟨d, hm, ρ, fun q' => ?_, hrest⟩
      show Φ (w₀.1 q') = _
      rw [hρ q', hloopT d hd _ (ρ q').2]
  · rintro ⟨d, hm, hsame⟩
    change LoopCoupon at d
    obtain ⟨ρ, hρ, hrest⟩ := hsame
    let q₀ : unitSquare := ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    rw [(K.slabMotion ψ.symm ha hac).couponFigure_moved]
    rcases em (d ∈ LoopCoupon.loop) with hd | hd
    · obtain ⟨i, hpl, hmor⟩ := hto d hd
      let w₀ : (unitSquare → X.carrier × ℝ) × Arrow C := (fun q' =>
        (G.loopPoint φ ((loopSketch A f).frameSquare 5 d (ρ q' : ℝ × ℝ)), (0 : ℝ)), w.2)
      have hw₀ : w₀ ∈ K.couponFigure := ((Set.ext_iff.1 hR.2 w₀).2 ⟨⟨i, hm.trans hmor.symm,
        ρ, fun q' => by simp only [hpl]; rfl, hrest⟩, q₀, hring d hd _ (ρ q₀).2⟩).1
      refine ⟨⟨w₀, hw₀, Prod.ext (funext fun q' => ?_) rfl⟩, q₀, ?_⟩
      · show Φ (w₀.1 q') = w.1 q'
        rw [hρ q']
        exact hloopT d hd _ (ρ q').2
      · rw [hρ q₀]
        show (G ((loopSketch A f).frameSquare 5 d _)) ∈ T
        have h := (loopShear_fst_mem_iff (a := a) (c := c) b hψs
          (G.loopPoint φ ((loopSketch A f).frameSquare 5 d (ρ q₀ : ℝ × ℝ)), 0)).2
            (hRT (hring d hd _ (ρ q₀).2))
        have e := congrArg Prod.fst (hloopT d hd _ (ρ q₀).2)
        exact Eq.mp (congrArg (fun x => x ∈ T) e) h
    · obtain ⟨d', rfl⟩ : ∃ d', d = LoopCoupon.base d' := by
        simpa [LoopCoupon.loop] using hd
      have he : ∀ q, (loopSketch A f).frameSquare 5 (LoopCoupon.base d') q =
          (baseSketch A f).frameSquare 5 d' q := fun q => by
        rw [hsquare, frameSquare_loopSketch]
        simp only [LoopCoupon.rect, ExitCoupon.modelSquare]
      have hwN : w ∈ N.couponFigure ∧ ∃ q, (w.1 q).1 ∈ T :=
        (Set.ext_iff.1 hN w).2 ⟨d', hm.trans (by cases d' <;> rfl), ρ, fun q' => by
          rw [hρ q']; simp only [he], hrest⟩
      have hqI : ∀ q', (w.1 q').1 ∈ I ∧ Φ (w.1 q') = w.1 q' := fun q' => by
        rw [hρ q']
        simp only [he]
        exact hbaseI d' _ (ρ q').2
      have hwK := ((Set.ext_iff.1 hI.2 w).2 ⟨hwN.1, q₀, (hqI q₀).1⟩).1
      exact ⟨⟨w, hwK, Prod.ext (funext fun q' => (hqI q').2) rfl⟩, q₀, hIT (hqI q₀).1⟩
  · rw [or_iff_not_imp_right, not_disjoint_iff]
    rintro ⟨_, ⟨p, hp, rfl⟩, hpT⟩ _ ⟨p', hp', rfl⟩
    rcases hcases (fun q : unitSquare => (K.plaque i (q : ℝ × ℝ), (0 : ℝ)),
      Arrow.mk (K.colouring.coupon i)) ⟨i, rfl, IsSameCoupon.refl _⟩ ⟨⟨p, hp⟩, hpT⟩ with
      ⟨d, -, ρ, hρ, -⟩ | ⟨d, hd, -, ρ, hρ, -⟩
    · exact hIT (by
        have e : K.plaque i p' = _ := congrArg Prod.fst (hρ ⟨p', hp'⟩)
        rw [e]; exact (hbaseI d _ (ρ ⟨p', hp'⟩).2).1)
    · exact hRT (by
        have e : K.plaque i p' = _ := congrArg Prod.fst (hρ ⟨p', hp'⟩)
        rw [e]; exact hring d hd _ (ρ ⟨p', hp'⟩).2)

include hφ hψ hψs hc in
/-- **The moved network agrees with the network off the disc.** -/
theorem agreeOn_loopMoved {N K : Network X}
    (hN : {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {w | ∃ c, w.2 = Arrow.mk ((baseSketch A (X.bulkField b)).morph c) ∧ IsSameCoupon
        (fun q : unitSquare =>
          (F b ((baseSketch A (X.bulkField b)).frameSquare 5 c (q : ℝ × ℝ)), (0 : ℝ))) w.1})
    (hI : Network.AgreeOn D.height K N (F b '' {q | discSq q < (292 / 100) ^ 2}))
    (hR : Network.AgreeOn D.height K ((F b).loopNetwork hφ (X.bulkField b))
      (F b '' {q | (291 / 100) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2}))
    (hO : Network.AgreeOn D.height K N (F b '' {q | discSq q < 2209 / 100})ᶜ) :
    Network.AgreeOn D.height (K.slabMotion ψ.symm ha hac).moved N
      (F b '' {q | discSq q < 2209 / 100})ᶜ :=
  (Network.agreeOn_slabMotion_compl ((show ψ.symm.support ⊆ F b '' _ from hψs).trans
    (image_mono fun q hq => lt_of_le_of_lt (show discSq q ≤ 85 / 4 from hq) (by norm_num)))
      (coupons_loopMoved b hφ hψs hψ ha hac hN hI hR).2 hc).trans hO

end DefectTQFT.FRS

end
