/-
The slide of a crossingless diagram of a model as a family of tangles on the surface.
-/
import Canon.Bridge.Proofs.Export.Skein.LeadingTermModel
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Bridge.Proofs.MullerSkein.CornerSide
import Canon.Bridge.Proofs.MullerSkein.EdgeNonzero.Slide
import Canon.Bridge.Proofs.MullerSkein.Lift
import Canon.Export.Skein.ShiftedLift
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Skein.MirrorArc
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# The slide of a diagram as a shifted lift

Curves of a crossingless diagram of a model are joined to their slid curves in the boxes, at
constant heights.  Carried to the surface this is a smooth family of tangles whose ends set out
against the boundary orientation, so the stated tangle over the slid curves is a shifted lift,
for the reversed orientation, of the tangle over the curves at the same heights.

## Main results

* `Export.exists_isOrientedHalfDisc_reflected`: a reversed half-disc at a marked point of a box.
* `Export.exists_shiftedLift_of_slide`: the shifted lift.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Export

open Canon Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes
open _root_.Skein.HomotopicMulticurves (MarkedCurve MarkedCurve.domain)

variable {M : Canon.MarkedSurface} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
  {oS : _root_.Manifold.Orientation (𝓡∂ 2) S}

/-- A half-disc for the reversed orientation at the point of a box, carried to the surface: its
boundary coordinate is the negative of the coordinate of the box, squeezed. -/
theorem exists_isOrientedHalfDisc_reflected (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hΦ : (_root_.Manifold.Orientation.ofOther M.orientation).Preserves oS Φ) {p : M.carrier}
    (K : BoundaryBox M p) :
    ∃ ψ : EuclideanHalfSpace 2 → S, _root_.Skein.IsOrientedHalfDisc (-oS) ψ ∧ ∀ v, ∃ q ∈ K.nbhd,
      ψ v = Φ q ∧ K.coord q = !₂[Real.arctan (v.1 0) / 2, Real.arctan (-v.1 1) / 2] := by
  obtain ⟨φ, hφ, -, hmem⟩ := K.exists_halfPlaneChart
  obtain ⟨hs, hp, -, hb⟩ := isOrientedHalfDisc_of_isPositiveHalfPlaneChart
    (o := _root_.Manifold.Orientation.ofOther M.orientation) hφ
  have hd : ∀ z, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ z := fun z => hs.mdifferentiableAt (by simp)
  refine ⟨fun v => Φ (φ (_root_.Skein.mirror v)), ⟨Φ.contMDiff.comp
    (hs.comp _root_.Skein.contMDiff_mirror), fun v => ?_, ?_, fun v => ?_⟩, fun v =>
      ⟨_, (hmem _).1, rfl, by
        rw [(hmem _).2, _root_.Skein.mirror_val_zero, _root_.Skein.mirror_val_one]⟩⟩
  · exact _root_.Manifold.Orientation.PreservesAt.comp (f := _root_.Skein.mirror) (g := Φ ∘ φ)
      (_root_.Manifold.Orientation.PreservesAt.comp (hΦ _) (hp _)
        (Φ.mdifferentiable (by simp) _) (hd _)).neg
      (_root_.Skein.preserves_neg_mirror _ v)
      ((Φ.contMDiff.comp hs).mdifferentiableAt (by simp))
      (_root_.Skein.contMDiff_mirror.mdifferentiableAt (by simp))
  · exact (Φ.injective.comp (hφ.1.injective.comp _root_.Skein.mirror_injective)).injOn
  · rw [show Φ (φ (_root_.Skein.mirror v)) ∈ (𝓡∂ 2).boundary S ↔ _ from
      Canon.Skein.isBoundaryPoint_diffeomorph Φ _]
    exact (hb _).trans (by rw [_root_.Skein.mirror_val_zero])

/-- A path that leaves the marked point of a box up the landing piece leaves positively for the
reversed orientation. -/
theorem leavesPositively_tailPath (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hΦ : (_root_.Manifold.Orientation.ofOther M.orientation).Preserves oS Φ) (B : ShiftBoxes M)
    (p : M.marked) {e : ℝ} (he : e ∈ Ioc (0 : ℝ) (1 / 5)) {w : ℝ → S}
    (hw : ∀ u, w u = Φ (B.tailPath p (Real.smoothTransition u * e))) :
    LeavesPositively (-oS) w := by
  obtain ⟨ψ, hψ, hq⟩ := exists_isOrientedHalfDisc_reflected Φ hΦ (B.box p)
  set bpt := _root_.Skein.HalfPlaneBoundary.bpt
  have hval : ∀ u, ψ (bpt (-Real.tan (2 * (Real.smoothTransition u * e)))) = w u := fun u => by
    set z := Real.smoothTransition u * e
    have hz : z ∈ Icc (0 : ℝ) (1 / 5) := ⟨mul_nonneg (Real.smoothTransition.nonneg u) he.1.le,
      (mul_le_of_le_one_left he.1.le (Real.smoothTransition.le_one u)).trans he.2⟩
    obtain ⟨q, hqn, hqv, hqc⟩ := hq (bpt (-Real.tan (2 * z)))
    rw [hw, hqv]
    congr 1
    rw [← (B.box p).point_coord q hqn, hqc, tailPath]
    congr 1
    have hpi := Real.pi_gt_three
    ext k
    fin_cases k
    · simp [bpt, _root_.Skein.HalfPlaneBoundary.bpt_val_zero]
    · simp [bpt, _root_.Skein.HalfPlaneBoundary.bpt_val_one,
        Real.arctan_tan (by linarith [hz.1] : -(Real.pi / 2) < 2 * z)
          (by linarith [hz.2] : 2 * z < Real.pi / 2), z]
  refine ⟨ψ, hψ, bpt (-Real.tan (2 * (Real.smoothTransition 0 * e))),
    _root_.Skein.HalfPlaneBoundary.bpt_mem_standardHalfDisc (by simp),
    _root_.Skein.HalfPlaneBoundary.bpt_val_zero _, hval 0, ?_⟩
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), |-Real.tan (2 * (Real.smoothTransition u * e))| ≤ 3 := by
    have hc : ContinuousAt (fun u : ℝ => |-Real.tan (2 * (Real.smoothTransition u * e))|) 0 :=
      ((Real.continuousAt_tan.2 (by simp)).comp
        (continuousAt_const.mul (Real.smoothTransition.continuous.continuousAt.mul
          continuousAt_const))).neg.abs
    exact (hc.eventually (eventually_le_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with u hu hu0
  refine ⟨_, _root_.Skein.HalfPlaneBoundary.bpt_mem_standardHalfDisc hu,
    _root_.Skein.HalfPlaneBoundary.bpt_val_zero _, ?_, hval u⟩
  simp only [bpt, _root_.Skein.HalfPlaneBoundary.bpt_val_one, Real.smoothTransition.zero,
    zero_mul, mul_zero, Real.tan_zero, neg_zero]
  have hpos : 0 < Real.smoothTransition u := Real.smoothTransition.pos_of_pos hu0
  have h1 : Real.smoothTransition u * e ≤ 1 / 5 :=
    (mul_le_of_le_one_left he.1.le (Real.smoothTransition.le_one u)).trans he.2
  exact neg_lt_zero.2 (Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [he.1])
    (by linarith [Real.pi_gt_three]))

section Slide

variable (B : ShiftBoxes M) (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
  (D : CurveDiagram M)

/-- The slide of the curves of a diagram carried to the surface, by a smooth profile: at the time
zero the curves, from the time one on the slid curves. -/
def slideMove (i : Fin D.numCurves) (u t : ℝ) : S :=
  Φ (B.unslideSegment D i (1 - Real.smoothTransition u, t))

/-- The profile stays in the unit interval. -/
theorem one_sub_smoothTransition_mem (u : ℝ) : 1 - Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one u), by
    linarith [Real.smoothTransition.nonneg u]⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The slide begins at the curves. -/
theorem slideMove_zero (i : Fin D.numCurves) (t : ℝ) :
    slideMove B Φ D i 0 t = Φ (D.curve i t) := by
  simp [slideMove, B.unslideSegment_one]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The slide ends at the slid curves. -/
theorem slideMove_one (i : Fin D.numCurves) {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) :
    slideMove B Φ D i 1 t = Φ (B.slidePunctured D i t) := by
  simp [slideMove, B.unslideSegment_zero_param D ht, slidePunctured]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The slide is smooth. -/
theorem contMDiffOn_slideMove (i : Fin D.numCurves) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => slideMove B Φ D i q.1 q.2)
      (univ ×ˢ paramDomain (D.isArc i)) :=
  Φ.contMDiff.comp_contMDiffOn ((B.contMDiffOn_unslideSegment D).comp
    (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst))).prodMk
      contDiff_snd).contMDiff.contMDiffOn fun q hq => ⟨one_sub_smoothTransition_mem q.1, hq.2⟩)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The curve of one time is smooth. -/
theorem contMDiffOn_slideMove_curve (i : Fin D.numCurves) (u : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (slideMove B Φ D i u) (paramDomain (D.isArc i)) :=
  (contMDiffOn_slideMove B Φ D i).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
    fun _ ht => ⟨mem_univ _, ht⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The curves of the slide are immersed. -/
theorem mfderivWithin_slideMove_ne_zero (i : Fin D.numCurves) (u : ℝ) {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (slideMove B Φ D i u) (paramDomain (D.isArc i)) t ≠ 0 := by
  intro h0
  set g : ℝ → M.carrier := fun s => B.unslideSegment D i (1 - Real.smoothTransition u, s)
  have hg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (paramDomain (D.isArc i)) :=
    (B.contMDiffOn_unslideSegment D).comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun s hs => ⟨one_sub_smoothTransition_mem u, hs⟩
  refine B.mfderivWithin_unslideSegment_ne_zero D (one_sub_smoothTransition_mem u) ht ?_
  rw [show slideMove B Φ D i u = Φ ∘ g from rfl,
    mfderiv_comp_mfderivWithin t (Φ.mdifferentiable (by simp) _)
      ((hg t ht).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_paramDomain (D.isArc i) t ht).uniqueMDiffWithinAt] at h0
  refine ContinuousLinearMap.ext fun r => ?_
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective
    ((DFunLike.congr_fun h0 r).trans (map_zero _).symm)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The slide of a loop has period one. -/
theorem periodic_slideMove {i : Fin D.numCurves} (hi : D.isArc i = false) (u : ℝ) :
    Periodic (slideMove B Φ D i u) 1 := fun t => by
  have hin : ∀ s : ℝ, s ∈ innerDomain (D.isArc i) := fun s => by rw [hi]; exact mem_univ s
  have hc := D.isTransverse.periodic hi t
  simp only [slideMove]
  by_cases h : ∃ p, D.curve i t ∈ (B.box p).nbhd
  · obtain ⟨p, hp⟩ := h
    rw [B.unslideSegment_eq D (q := (_, t + 1)) (show D.curve i (t + 1) ∈ _ by rwa [hc]),
      B.unslideSegment_eq D (q := (_, t)) hp]
    simp only [B.slideCurve_inner D (hin _), hc]
  · push Not at h
    rw [B.unslideSegment_of_forall_notMem D (q := (_, t + 1)) (by simpa [hc] using h),
      B.unslideSegment_of_forall_notMem D (q := (_, t)) h]
    exact congrArg Φ hc

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The slide is on the boundary at the ends of the arcs only. -/
theorem slideMove_mem_boundary_iff (i : Fin D.numCurves) (u : ℝ) {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) :
    slideMove B Φ D i u t ∈ (𝓡∂ 2).boundary S ↔ D.isArc i = true ∧ ∃ b, t = endParam b := by
  refine (Canon.Skein.isBoundaryPoint_diffeomorph Φ _).trans
    ((B.unslideSegment_mem_boundary_iff_curve D (one_sub_smoothTransition_mem u) ht).trans
      ⟨fun h => (mem_innerDomain_or_eq_endParam ht).resolve_left
        fun hin => notMem_boundary_inner D hin h, ?_⟩)
  rintro ⟨hi, b, rfl⟩
  exact B.mem_boundary (D.isTransverse.end_mem_marked hi b)

/-- The marked point of an end of an arc. -/
abbrev endPt {i : Fin D.numCurves} (hi : D.isArc i = true) (b : Bool) : M.marked :=
  ⟨_, D.isTransverse.end_mem_marked hi b⟩

/-- The place on the landing piece where an end of a slid arc stops. -/
abbrev endPlace {i : Fin D.numCurves} (hi : D.isArc i = true) (b : Bool) : ℝ :=
  B.endCoord (endPt D hi b) (endVelocity M (D.curve i) b)

/-- The parameter of an end of an arc is a parameter of the arc. -/
theorem endParam_mem_paramDomain {i : Fin D.numCurves} (hi : D.isArc i = true) (b : Bool) :
    endParam b ∈ paramDomain (D.isArc i) := by
  rw [hi]
  cases b <;> simp [endParam, paramDomain]

/-- The places of the ends lie on the landing pieces. -/
theorem endPlace_mem {i : Fin D.numCurves} (hi : D.isArc i = true) (b : Bool) :
    endPlace B D hi b ∈ Ioc (0 : ℝ) (1 / 5) :=
  have h := Skein.Shift.shiftAngle_mem _
  ⟨h.1, h.2.le⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The ends of the slide run up the landing pieces. -/
theorem slideMove_end {i : Fin D.numCurves} (hi : D.isArc i = true) (b : Bool) (u : ℝ) :
    slideMove B Φ D i u (endParam b) =
      Φ (B.tailPath (endPt D hi b) (Real.smoothTransition u * endPlace B D hi b)) := by
  simp only [slideMove, B.unslideSegment_end D hi, sub_sub_cancel]

/-- The scaled place of an end is on the landing piece past the marked point. -/
theorem smoothTransition_mul_endPlace_mem {i : Fin D.numCurves} (hi : D.isArc i = true)
    (b : Bool) {u : ℝ} (hu : 0 < u) :
    Real.smoothTransition u * endPlace B D hi b ∈ Ioc (0 : ℝ) 2 :=
  ⟨mul_pos (Real.smoothTransition.pos_of_pos hu) (endPlace_mem B D hi b).1,
    (mul_le_of_le_one_left (endPlace_mem B D hi b).1.le (Real.smoothTransition.le_one u)).trans
      ((endPlace_mem B D hi b).2.trans (by norm_num))⟩

end Slide

section Piece

variable (B : ShiftBoxes M) (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The carried surface has the punctured surface as the points off the marked points. -/
theorem mem_opens_iff_notMem_marked (himg : Φ '' (M.punctured : Set M.carrier) = U)
    (z : M.carrier) : Φ z ∈ U ↔ z ∉ M.marked := by
  rw [← SetLike.mem_coe, ← himg]
  exact ⟨fun ⟨_, hw, e⟩ => Φ.injective e ▸ hw, fun h => ⟨z, h, rfl⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The landing piece past the marked point is in the boundary of the punctured surface. -/
theorem tailPath_mem_opens (himg : Φ '' (M.punctured : Set M.carrier) = U) (p : M.marked) {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 2) :
    Φ (B.tailPath p z) ∈ U ∧ Φ (B.tailPath p z) ∈ (𝓡∂ 2).boundary S :=
  ⟨(mem_opens_iff_notMem_marked Φ himg _).2 (B.tailPath_notMem_marked p hz),
    (Canon.Skein.isBoundaryPoint_diffeomorph Φ _).2
      (B.tailPath_mem_boundary p (Ioc_subset_Icc_self hz))⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The landing piece past the marked point is in one boundary component of the punctured
surface. -/
theorem connectedComponentIn_tail_eq (himg : Φ '' (M.punctured : Set M.carrier) = U)
    (p : M.marked) {x x' : U} {z z' : ℝ} (hz : z ∈ Ioc (0 : ℝ) 2) (hz' : z' ∈ Ioc (0 : ℝ) 2)
    (hx : (x : S) = Φ (B.tailPath p z)) (hx' : (x' : S) = Φ (B.tailPath p z')) :
    connectedComponentIn ((𝓡∂ 2).boundary U) x = connectedComponentIn ((𝓡∂ 2).boundary U) x' := by
  set g : Ioc (0 : ℝ) 2 → U := fun w => ⟨_, (tailPath_mem_opens B Φ himg p w.2).1⟩
  have hg : Continuous g := Continuous.subtype_mk (Φ.continuous.comp
    (continuousOn_iff_continuous_domRestrict.1
      ((B.continuousOn_tailPath p).mono Ioc_subset_Icc_self))) _
  have : PreconnectedSpace (Ioc (0 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Ioc
  exact connectedComponentIn_eq ((isPreconnected_range hg).subset_connectedComponentIn
    ⟨⟨z, hz⟩, Subtype.ext hx.symm⟩ (by
      rintro _ ⟨w, rfl⟩
      exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        (tailPath_mem_opens B Φ himg p w.2).2)
    ⟨⟨z', hz'⟩, Subtype.ext hx'.symm⟩)

end Piece

section Gap

variable {B : ShiftBoxes M} {Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} {D : CurveDiagram M}
  {η : Fin D.numCurves → ℝ → ℝ} {ρ : ℝ} {y : Fin D.numCurves → ℝ → U}
  {T' : _root_.Skein.StatedSurfaceTangle (𝓡∂ 2) U}

/-- Bands of a tangle over slid curves whose ends lie over one boundary component of the
punctured surface are more than a width apart there. -/
theorem end_gap_of_slid (hρ : 0 < ρ)
    (hy : ∀ i, ∀ t ∈ paramDomain (D.isArc i), (y i t : S) = Φ (B.slidePunctured D i t))
    (hT' : T'.1.1 = ⋃ i, _root_.Skein.verticalBand (y i) (η i) ρ ''
      (paramDomain (D.isArc i) ×ˢ Icc (-1) 1))
    {i : Fin D.numCurves} (hi : D.isArc i = true) {a : Bool} {j : Fin D.numCurves}
    (hj : D.isArc j = true) {b : Bool} (hne : ¬(i = j ∧ a = b))
    (hcc : connectedComponentIn ((𝓡∂ 2).boundary U) (y i (endParam a)) =
      connectedComponentIn ((𝓡∂ 2).boundary U) (y j (endParam b))) :
    ρ + ρ < |η i (endParam a) - η j (endParam b)| := by
  by_contra hle
  rw [not_lt, abs_le] at hle
  obtain ⟨n', m', c', a', σ, hpar, hB, -⟩ := T'.2
  set d := (η j (endParam b) - η i (endParam a)) / (2 * ρ) with hd
  have hdI : d ∈ Icc (-1 : ℝ) 1 ∧ -d ∈ Icc (-1 : ℝ) 1 := by
    have h1 : -1 ≤ d := by rw [hd, le_div_iff₀ (by positivity)]; linarith
    have h2 : d ≤ 1 := by rw [hd, div_le_one (by positivity)]; linarith
    exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
  have hdk : ∀ k, D.isArc k = true → ∀ c, endParam c ∈ paramDomain (D.isArc k) :=
    fun k hk c => endParam_mem_paramDomain D hk c
  have hmem : ∀ k (hk : D.isArc k = true) c, ∀ s ∈ Icc (-1 : ℝ) 1,
      _root_.Skein.verticalBand (y k) (η k) ρ (endParam c, s) ∈
          _root_.Skein.bandSystemSet c' a' ∧
        _root_.Skein.verticalBand (y k) (η k) ρ (endParam c, s) ∈
          ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (U × ℝ) := fun k hk c s hs => by
    refine ⟨?_, _root_.Skein.TangleStack.mem_boundary_prod_real_iff.2 ?_⟩
    · rw [← hB, hT']
      exact mem_iUnion.2 ⟨k, _, ⟨hdk k hk c, hs⟩, rfl⟩
    · refine (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 ?_
      show ((y k (endParam c) : U) : S) ∈ (𝓡∂ 2).boundary S
      rw [hy k _ (hdk k hk c), ← slideMove_one B Φ D k (hdk k hk c)]
      exact (slideMove_mem_boundary_iff B Φ D k 1 (hdk k hk c)).2 ⟨hk, c, rfl⟩
  have he := hpar.2.2.2 _ (hmem i hi a d hdI.1).1 _ (hmem j hj b (-d) hdI.2).1
    (hmem i hi a d hdI.1).2 (hmem j hj b (-d) hdI.2).2 hcc
    (show η i (endParam a) + ρ * d = η j (endParam b) + ρ * -d by
      rw [hd]
      field_simp
      ring)
  have hs := congrArg Subtype.val (Prod.mk.inj he).1
  rw [hy i _ (hdk i hi a), hy j _ (hdk j hj b)] at hs
  rcases B.slideCurve_meet D (hdk i hi a) (hdk j hj b) (Φ.injective hs) with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact hne ⟨h1, by cases a <;> cases b <;> simp_all [endParam]⟩
  · exact notMem_boundary_inner D h1 (B.mem_boundary (D.isTransverse.end_mem_marked hi a))

/-- Bands over curves that meet are more than a width apart, also at the marked points. -/
theorem separated_slideMove (hD : D.IsCrossingless)
    (himg : Φ '' (M.punctured : Set M.carrier) = U) (hρ : 0 < ρ)
    (hy : ∀ i, ∀ t ∈ paramDomain (D.isArc i), (y i t : S) = Φ (B.slidePunctured D i t))
    (hT' : T'.1.1 = ⋃ i, _root_.Skein.verticalBand (y i) (η i) ρ ''
      (paramDomain (D.isArc i) ×ˢ Icc (-1) 1))
    {i j : Fin D.numCurves} {u s t : ℝ} (hs : s ∈ paramDomain (D.isArc i))
    (ht : t ∈ paramDomain (D.isArc j))
    (e : slideMove B Φ D i u s = slideMove B Φ D j u t) :
    (i = j ∧ ∃ k : ℤ, t = s + k ∧ (D.isArc i = true → t = s)) ∨
      ρ + ρ < |η i s - η j t| := by
  rcases B.unslideSegment_meet D (one_sub_smoothTransition_mem u) hs ht (Φ.injective e) with
    ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨-, hi, hj, a, b, hne, rfl, rfl, h3⟩
  · exact .inl ⟨h1, 0, by simp [h2], fun _ => h2.symm⟩
  · obtain ⟨rfl, k, hk⟩ := hD i j s h1 t h2 h3
    refine .inl ⟨rfl, k, hk, fun hi => ?_⟩
    rw [hi] at h1 h2
    have a1 : (-1 : ℝ) < k := by linarith [h1.2, h2.1]
    have a2 : (k : ℝ) < 1 := by linarith [h1.1, h2.2]
    have : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    obtain rfl : k = 0 := by omega
    simpa using hk
  · refine .inr (end_gap_of_slid hρ hy hT' hi hj hne ?_)
    have hz := fun (k : Fin D.numCurves) (hk : D.isArc k = true) c =>
      smoothTransition_mul_endPlace_mem B D hk c zero_lt_one
    have hyv : ∀ k (hk : D.isArc k = true) c, (y k (endParam c) : S) =
        Φ (B.tailPath (endPt D hk c) (Real.smoothTransition 1 * endPlace B D hk c)) :=
      fun k hk c => by
        have hd : endParam c ∈ paramDomain (D.isArc k) := endParam_mem_paramDomain D hk c
        rw [hy k _ hd, ← slideMove_one B Φ D k hd, slideMove_end B Φ D hk]
    refine connectedComponentIn_tail_eq B Φ himg (endPt D hi a) (hz i hi a) (hz j hj b)
      (hyv i hi a) ?_
    rw [hyv j hj b, show endPt D hj b = endPt D hi a from Subtype.ext h3.symm]

end Gap

section Lift

variable (B : ShiftBoxes M) (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) {D : CurveDiagram M}
  (hD : D.IsCrossingless) (η : Fin D.numCurves → ℝ → ℝ) (ρ : ℝ)

/-- The closed bands of the slide. -/
abbrev liftedSlideLoop (u : ℝ) (i : Fin (Fintype.card (LoopIndex hD.flatLink))) : ℝ × ℝ → S × ℝ :=
  _root_.Skein.verticalBand (slideMove B Φ D (loopOf hD.flatLink i) u)
    (η (loopOf hD.flatLink i)) ρ

/-- The bands with ends of the slide. -/
abbrev slideArc (u : ℝ) (i : Fin (Fintype.card (ArcIndex hD.flatLink))) : ℝ × ℝ → S × ℝ :=
  _root_.Skein.verticalBand (slideMove B Φ D (arcOf hD.flatLink i) u)
    (η (arcOf hD.flatLink i)) ρ

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points of the bands of the slide. -/
theorem bandSystemSet_slide (u : ℝ) :
    _root_.Skein.bandSystemSet (liftedSlideLoop B Φ hD η ρ u) (slideArc B Φ hD η ρ u) = ⋃ i,
      _root_.Skein.verticalBand (slideMove B Φ D i u) (η i) ρ ''
        (paramDomain (D.isArc i) ×ˢ Icc (-1) 1) := by
  ext p
  constructor
  · rintro (⟨i, t, s, hs, rfl⟩ | hp)
    · exact mem_iUnion.2 ⟨_, (t, s),
        ⟨IsLiftHeight.mem_univ_param hD.flatLink i t, abs_le.1 hs⟩, rfl⟩
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2
        ⟨_, q, ⟨IsLiftHeight.mem_icc_param hD.flatLink j hq.1, hq.2⟩, rfl⟩
  · intro hp
    obtain ⟨i, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 hp
    rcases hi : D.isArc i
    · refine .inl ⟨Fintype.equivFin (LoopIndex hD.flatLink) ⟨i, hi⟩, t, s, abs_le.2 hs, ?_⟩
      simp [liftedSlideLoop, loopOf]
    · refine .inr (mem_iUnion.2
        ⟨Fintype.equivFin (ArcIndex hD.flatLink) ⟨i, hi⟩, (t, s), ?_, ?_⟩)
      · rw [hi] at ht
        exact ⟨ht, hs⟩
      · simp [slideArc, arcOf]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The bands of the slide are a tangle as soon as their ends are in the end locus and apart on
its components. -/
theorem isTangleParam_slide (hρ : 0 < ρ)
    (hη : ∀ i, ContDiffOn ℝ ∞ (η i) (paramDomain (D.isArc i)))
    (hηp : ∀ i, D.isArc i = false → Periodic (η i) 1)
    (hsep : ∀ i j (u s t : ℝ), s ∈ paramDomain (D.isArc i) → t ∈ paramDomain (D.isArc j) →
      slideMove B Φ D i u s = slideMove B Φ D j u t →
      (i = j ∧ ∃ k : ℤ, t = s + k ∧ (D.isArc i = true → t = s)) ∨ ρ + ρ < |η i s - η j t|)
    (u : ℝ) (X : Set S)
    (hX : ∀ i, D.isArc i = true → ∀ b, slideMove B Φ D i u (endParam b) ∈ X)
    (hXgap : ∀ i, D.isArc i = true → ∀ a j, D.isArc j = true → ∀ b, ¬(i = j ∧ a = b) →
      connectedComponentIn X (slideMove B Φ D i u (endParam a)) =
        connectedComponentIn X (slideMove B Φ D j u (endParam b)) →
      ρ + ρ < |η i (endParam a) - η j (endParam b)|) :
    _root_.Skein.IsTangleParam (𝓡∂ 2) X (liftedSlideLoop B Φ hD η ρ u) (slideArc B Φ hD η ρ u) := by
  have hl : ∀ i, D.isArc (loopOf hD.flatLink i) = false := loopOf_isArc hD.flatLink
  have ha : ∀ i, D.isArc (arcOf hD.flatLink i) = true := arcOf_isArc hD.flatLink
  have hml : ∀ i t, t ∈ paramDomain (D.isArc (loopOf hD.flatLink i)) := fun i t =>
    IsLiftHeight.mem_univ_param hD.flatLink i t
  have hma : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ paramDomain (D.isArc (arcOf hD.flatLink i)) :=
    fun i t ht => IsLiftHeight.mem_icc_param hD.flatLink i ht
  have hpa : ∀ i, paramDomain (D.isArc (arcOf hD.flatLink i)) = Icc 0 1 := fun i => by
    rw [ha]; rfl
  have hpl : ∀ i, paramDomain (D.isArc (loopOf hD.flatLink i)) = univ := fun i => by
    rw [hl]; rfl
  have hΓv := fun (i : Fin D.numCurves) (t : ℝ) (ht : t ∈ paramDomain (D.isArc i)) =>
    mfderivWithin_slideMove_ne_zero B Φ D i u ht
  have hbool : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → ∃ b, t = endParam b := by
    rintro t (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  refine _root_.Skein.isTangleParam_verticalArcs (I := 𝓡∂ 2) ?_ ?_ ?_ ?_ ?_
    (fun _ => hρ) ?_ ?_ ?_ ?_
  · refine _root_.Skein.isBandFamily_verticalBand (fun _ => hρ) (fun i => ?_) (fun i => ?_)
      (fun i => periodic_slideMove B Φ D (hl i) u) (fun i => hηp _ (hl i)) (fun i t h0 => ?_)
      (fun i j s t e => ?_) fun i t => ?_
    · exact contMDiffOn_univ.1 (hpl i ▸ contMDiffOn_slideMove_curve B Φ D _ u)
    · exact contDiffOn_univ.1 (hpl i ▸ hη _)
    · refine hΓv _ t (hml i t) ?_
      rw [hpl, mfderivWithin_univ]
      exact h0
    · rcases hsep _ _ u s t (hml i s) (hml j t) e with ⟨hij, k, hk, -⟩ | hg
      · exact .inl ⟨IsLiftHeight.loopOf_injective hD.flatLink hij, k, hk⟩
      · exact .inr hg
    · rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun h => Bool.false_ne_true
        ((hl i).symm.trans ((slideMove_mem_boundary_iff B Φ D _ u (hml i t)).1 h).1)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨i, s, σ, hσ, rfl⟩ hmem
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 hmem
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    rcases hsep _ _ u p.1 s (hma j p.1 hp.1) (hml i s) e1 with ⟨hij, -⟩ | hg
    · exact Bool.false_ne_true ((hl i).symm.trans (hij ▸ ha j))
    · exact absurd (_root_.Skein.abs_sub_le_of_verticalArc_eq hρ.le hρ.le hp.2
        (abs_le.1 hσ) e2) (not_le.2 hg)
  · exact fun j => hpa j ▸ contMDiffOn_slideMove_curve B Φ D _ u
  · exact fun j t ht => hpa j ▸ hΓv _ t (hma j t ht)
  · exact fun j => hpa j ▸ hη _
  · intro j j' t ht t' ht' e
    rcases hsep _ _ u t t' (hma j t ht) (hma j' t' ht') e with ⟨hij, -, -, htt⟩ | hg
    · exact .inl ⟨IsLiftHeight.arcOf_injective hD.flatLink hij, (htt (ha j)).symm⟩
    · exact .inr hg
  · intro j t ht
    refine (slideMove_mem_boundary_iff B Φ D _ u (hma j t ht)).trans ⟨?_, ?_⟩
    · rintro ⟨-, b, rfl⟩
      cases b <;> simp [endParam]
    · rintro (rfl | rfl)
      exacts [⟨ha j, false, rfl⟩, ⟨ha j, true, rfl⟩]
  · exact fun j => ⟨hX _ (ha j) false, hX _ (ha j) true⟩
  · intro j j' t ht t' ht' hcc
    obtain ⟨a, rfl⟩ := hbool ht
    obtain ⟨b, rfl⟩ := hbool ht'
    by_cases hd : arcOf hD.flatLink j = arcOf hD.flatLink j' ∧ a = b
    · exact .inl ⟨IsLiftHeight.arcOf_injective hD.flatLink hd.1, by rw [hd.2]⟩
    · exact .inr (hXgap _ (ha j) a _ (ha j') b hd hcc)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The bands of the slide move smoothly. -/
theorem isSmoothBandDeformation_slide
    (hη : ∀ i, ContDiffOn ℝ ∞ (η i) (paramDomain (D.isArc i))) :
    _root_.Skein.IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (liftedSlideLoop B Φ hD η ρ)
      (slideArc B Φ hD η ρ) := by
  have hη' : ∀ i (s : Set (ℝ × ℝ × ℝ)), (∀ q ∈ s, q.2.1 ∈ paramDomain (D.isArc i)) →
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => η i q.2.1 + ρ * q.2.2) s := fun i s hs =>
    ((hη i).comp (contDiff_fst.comp contDiff_snd).contDiffOn hs).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hm : ∀ t, t ∈ paramDomain (D.isArc (loopOf hD.flatLink i)) :=
      IsLiftHeight.mem_univ_param hD.flatLink i
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞
        (fun q : ℝ × ℝ × ℝ => slideMove B Φ D (loopOf hD.flatLink i) q.1 q.2.1) univ :=
      (contMDiffOn_slideMove B Φ D (loopOf hD.flatLink i)).comp
        (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
        fun q _ => ⟨mem_univ _, hm _⟩
    exact contMDiffOn_univ.1 (h1.prodMk
      (contMDiffOn_iff_contDiffOn.2 (hη' (loopOf hD.flatLink i) univ fun q _ => hm _)))
  · have hm : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ paramDomain (D.isArc (arcOf hD.flatLink j)) :=
      fun t ht => IsLiftHeight.mem_icc_param hD.flatLink j ht
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞
        (fun q : ℝ × ℝ × ℝ => slideMove B Φ D (arcOf hD.flatLink j) q.1 q.2.1)
        (univ ×ˢ _root_.Skein.bandRect) :=
      (contMDiffOn_slideMove B Φ D (arcOf hD.flatLink j)).comp
        (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hm _ hq.2.1⟩
    exact h1.prodMk (contMDiffOn_iff_contDiffOn.2
      (hη' (arcOf hD.flatLink j) _ fun q hq => hm _ hq.2.1))

end Lift

/-- **The slide as a shifted lift.**  The plus stated vertical bands over the slid curves of a
crossingless diagram, carried to the surface, are a shifted lift for the reversed orientation of
the tangle of bands of the same width and heights over the carried curves. -/
theorem exists_shiftedLift_of_slide [T2Space S] (B : ShiftBoxes M) (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hΦ : (_root_.Manifold.Orientation.ofOther M.orientation).Preserves oS Φ)
    (himg : Φ '' (M.punctured : Set M.carrier) = U) {D : CurveDiagram M} (hD : D.IsCrossingless)
    {loop : Fin D.numCurves → Bool} {x : Fin D.numCurves → ℝ → S}
    {T : _root_.Skein.MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ}
    (hT : IsSimpleDiagramTangle T loop x) (hloop : ∀ i, loop i = !D.isArc i)
    (hx : ∀ i, EqOn (x i) (Φ ∘ D.curve i) (paramDomain (D.isArc i)))
    {η : Fin D.numCurves → ℝ → ℝ} (hη : ∀ i, ContDiffOn ℝ ∞ (η i) (paramDomain (D.isArc i)))
    (hηp : ∀ i, D.isArc i = false → Periodic (η i) 1) {ρ : ℝ} (hρ : 0 < ρ)
    (y : Fin D.numCurves → ℝ → U)
    (hy : ∀ i, ∀ t ∈ paramDomain (D.isArc i), (y i t : S) = Φ (B.slidePunctured D i t))
    {T' : _root_.Skein.StatedSurfaceTangle (𝓡∂ 2) U} (hplus : IsPlusStated T')
    (hT' : T'.1.1 = ⋃ i, _root_.Skein.verticalBand (y i) (η i) ρ ''
      (MarkedCurve.domain (loop i) ×ˢ Icc (-1) 1)) :
    ∃ Th : _root_.Skein.MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ,
      IsSimpleDiagramTangle Th loop x ∧ IsShiftedLift (-oS) Th T' := by
  have hdom : ∀ i, MarkedCurve.domain (loop i) = paramDomain (D.isArc i) := fun i => by
    rw [hloop]
    cases D.isArc i <;> rfl
  simp only [hdom] at hT'
  have hsep := fun i j (u s t : ℝ) (hs : s ∈ paramDomain (D.isArc i))
      (ht : t ∈ paramDomain (D.isArc j)) (e : slideMove B Φ D i u s = slideMove B Φ D j u t) =>
    separated_slideMove hD himg hρ hy hT' hs ht e
  have hdend : ∀ i, D.isArc i = true → ∀ b, endParam b ∈ paramDomain (D.isArc i) :=
    fun i hi b => endParam_mem_paramDomain D hi b
  have hc : (U : Set S)ᶜ = Φ '' (M.marked : Set M.carrier) := by
    ext z
    obtain ⟨w, rfl⟩ : ∃ w, Φ w = z := ⟨Φ.symm z, Φ.apply_symm_apply z⟩
    rw [mem_compl_iff, SetLike.mem_coe, mem_opens_iff_notMem_marked Φ himg, not_not]
    exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨_, h, e⟩ => Φ.injective e ▸ h⟩
  have hpar0 : _root_.Skein.IsTangleParam (𝓡∂ 2) (U : Set S)ᶜ (liftedSlideLoop B Φ hD η ρ 0)
      (slideArc B Φ hD η ρ 0) := by
    have hmem : ∀ i, D.isArc i = true → ∀ b,
        slideMove B Φ D i 0 (endParam b) ∈ Φ '' (M.marked : Set M.carrier) := fun i hi b =>
      ⟨_, D.isTransverse.end_mem_marked hi b, (slideMove_zero B Φ D i _).symm⟩
    refine isTangleParam_slide B Φ hD η ρ hρ hη hηp hsep 0 _ (fun i hi b => hc ▸ hmem i hi b)
      fun i hi a j hj b hne hcc => ?_
    rw [hc] at hcc
    have h1 := mem_connectedComponentIn (F := Φ '' (M.marked : Set M.carrier)) (hmem i hi a)
    rw [hcc] at h1
    have e : slideMove B Φ D i 0 (endParam a) = slideMove B Φ D j 0 (endParam b) := by
      by_contra hne'
      exact IsPreconnected.infinite_of_nontrivial isPreconnected_connectedComponentIn
        ⟨_, h1, _, mem_connectedComponentIn (hmem j hj b), hne'⟩
        ((M.marked.finite_toSet.image Φ).subset (connectedComponentIn_subset _ _))
    refine (hsep i j 0 _ _ (hdend i hi a) (hdend j hj b) e).resolve_left ?_
    rintro ⟨hij, k, -, htt⟩
    have := htt hi
    exact hne ⟨hij, by cases a <;> cases b <;> simp_all [endParam]⟩
  have hparu : ∀ u, 0 < u → _root_.Skein.IsTangleParam (𝓡∂ 2)
      ((U : Set S) ∩ (𝓡∂ 2).boundary S) (liftedSlideLoop B Φ hD η ρ u) (slideArc B Φ hD η ρ u) := by
    intro u hu
    have hmem : ∀ i (hi : D.isArc i = true) b,
        slideMove B Φ D i u (endParam b) ∈ (U : Set S) ∩ (𝓡∂ 2).boundary S := fun i hi b => by
      rw [slideMove_end B Φ D hi]
      exact tailPath_mem_opens B Φ himg _ (smoothTransition_mul_endPlace_mem B D hi b hu)
    refine isTangleParam_slide B Φ hD η ρ hρ hη hηp hsep u _ hmem
      fun i hi a j hj b hne hcc => end_gap_of_slid hρ hy hT' hi hj hne ?_
    have hyv : ∀ k (hk : D.isArc k = true) c,
        connectedComponentIn ((𝓡∂ 2).boundary U) (y k (endParam c)) =
          connectedComponentIn ((𝓡∂ 2).boundary U) ⟨_, (hmem k hk c).1⟩ := fun k hk c =>
      connectedComponentIn_tail_eq B Φ himg (endPt D hk c)
        (smoothTransition_mul_endPlace_mem B D hk c zero_lt_one)
        (smoothTransition_mul_endPlace_mem B D hk c hu)
        (by rw [hy k _ (hdend k hk c), ← slideMove_one B Φ D k (hdend k hk c),
          slideMove_end B Φ D hk])
        (slideMove_end B Φ D hk c u)
    rw [hyv i hi a, hyv j hj b]
    set W := connectedComponentIn ((U : Set S) ∩ (𝓡∂ 2).boundary S)
      (slideMove B Φ D i u (endParam a))
    have hW : W ⊆ range (Subtype.val : U → S) := fun z hz =>
      ⟨⟨z, (connectedComponentIn_subset _ _ hz).1⟩, rfl⟩
    have hpre : IsPreconnected ((Subtype.val : U → S) ⁻¹' W) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert isPreconnected_connectedComponentIn using 1
      exact image_preimage_eq_of_subset hW
    refine connectedComponentIn_eq (hpre.subset_connectedComponentIn
      (show slideMove B Φ D i u (endParam a) ∈ W from mem_connectedComponentIn (hmem i hi a))
      (fun z hz => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        (connectedComponentIn_subset _ _ hz).2) ?_)
    show slideMove B Φ D j u (endParam b) ∈ W
    rw [show W = _ from hcc]
    exact mem_connectedComponentIn (hmem j hj b)
  refine ⟨_root_.Skein.StatedTangle.ofParam hpar0 fun _ _ => (), ⟨hT.1, η, ρ, hρ,
    fun i => ⟨(hdom i).symm ▸ hη i, fun h => hηp i (by simpa [hloop] using h)⟩, ?_⟩,
    hplus, _, _, liftedSlideLoop B Φ hD η ρ, slideArc B Φ hD η ρ,
    isSmoothBandDeformation_slide B Φ hD η ρ hη, hpar0, rfl,
    fun u hu => ⟨hparu u hu.1, ?_⟩, fun j t ht => ⟨?_, fun u _ s _ => rfl⟩, ?_⟩
  · show _root_.Skein.bandSystemSet (liftedSlideLoop B Φ hD η ρ 0) (slideArc B Φ hD η ρ 0) = _
    rw [bandSystemSet_slide]
    refine iUnion_congr fun i => ?_
    rw [hdom]
    exact image_congr fun q hq =>
      Prod.ext ((slideMove_zero B Φ D i q.1).trans (hx i hq.1).symm) rfl
  · intro p hp
    rw [bandSystemSet_slide] at hp
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    rcases mem_innerDomain_or_eq_endParam hq.1 with h | ⟨hi, b, e⟩
    · refine (mem_opens_iff_notMem_marked Φ himg _).2 fun hm =>
        notMem_boundary_inner D h ?_
      exact (B.unslideSegment_mem_boundary_iff_curve D (one_sub_smoothTransition_mem u) hq.1).1
        (B.mem_boundary hm)
    · show slideMove B Φ D i u q.1 ∈ U
      rw [e, slideMove_end B Φ D hi]
      exact (tailPath_mem_opens B Φ himg _ (smoothTransition_mul_endPlace_mem B D hi b hu.1)).1
  · have ha : D.isArc (arcOf hD.flatLink j) = true := arcOf_isArc hD.flatLink j
    obtain ⟨b, rfl⟩ : ∃ b, t = endParam b := by
      rcases ht with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    exact leavesPositively_tailPath Φ hΦ B _ (endPlace_mem B D ha b)
      fun u => slideMove_end B Φ D ha b u
  · rw [hT', bandSystemSet_slide, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image]
    exact image_congr fun q hq =>
      Prod.ext ((hy i q.1 hq.1).trans (slideMove_one B Φ D i hq.1).symm) rfl

end Export

end
