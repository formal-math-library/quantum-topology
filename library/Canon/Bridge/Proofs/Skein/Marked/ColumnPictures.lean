/-
The raised picture of a tangle in the ball of a crossing in a column.
-/
import Canon.Bridge.Proofs.Skein.Marked.ColumnStrips
import Canon.Bridge.Proofs.Skein.Marked.SmoothingProfiles

/-!
# Tangles in the ball of a column

The crossing cube at a quarter of the scale composed with the chart of a column is an oriented
ball of the thickened surface.  Curves raised from a tangle which is a flat picture in the column
meet this ball exactly in the picture, framed vertically, and two pictures with the same part
outside the middle give the same curves outside the ball.

## Main results

* `Skein.MarkedBridge.isOrientedBall_columnBall`: the ball.
* `Skein.MarkedBridge.exists_proj_eq_columnBall_iff`: the points in the ball.
* `Skein.MarkedBridge.exists_vector_eq_columnBall`: the framing in the ball.
* `Skein.MarkedBridge.support_outside_ball_eq`: the curves outside the ball.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open Skein.OtherBridge (alongCoord acrossCoord smoothingCores)
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- A model of a column which is low and which outside the middle consists of the two axes. -/
def IsAxialOutside (M : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ q ∈ M, |q 2| ≤ 1 / 8) ∧ ∀ q, 3 / 4 < |q 0| ∨ 3 / 4 < |q 1| →
    (q ∈ M ↔ q 2 = 0 ∧ (q 0 = 0 ∨ q 1 = 0))

/-- The model of a crossing is axial outside the middle. -/
theorem isAxialOutside_crossingModel : IsAxialOutside crossingModel := by
  have hb : ∀ x : ℝ, 3 / 4 < |x| → bend (x ^ 2) = 0 := fun x hx =>
    Canon.Skein.bend_eq_zero (by nlinarith [sq_abs x, abs_nonneg x])
  refine ⟨fun q hq => ?_, fun q h => ⟨?_, ?_⟩⟩
  · rcases hq with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e, abs_of_nonneg (bend_nonneg _)]
      linarith [bend_le (q 0 ^ 2)]
    · simp [e]
  · rintro (⟨a, e⟩ | ⟨a, e⟩)
    · refine ⟨?_, .inr a⟩
      rcases h with h | h
      · exact e.trans (hb _ h)
      · simp [a] at h; linarith
    · exact ⟨e, .inl a⟩
  · rintro ⟨e, a | a⟩
    · exact .inr ⟨a, e⟩
    · refine .inl ⟨a, ?_⟩
      rcases h with h | h
      · rw [e, hb _ h]
      · simp [a] at h; linarith

/-- The arcs of a standard smoothing in the cube are axial outside the middle. -/
theorem isAxialOutside_profileModel {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) {k : ℝ} (hk : 1 / 8 ≤ k)
    (hk' : k ≤ 1 / 3) : IsAxialOutside (profileModel κ (cubeExcess k) (cubePlane k)) := by
  have hP := isProfile_cube hk hk'
  refine ⟨fun q hq => ?_, fun q h => ⟨?_, ?_⟩⟩
  · obtain ⟨-, e⟩ := hq
    rw [e, cubePlane, abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 32 by norm_num)]
    linarith [abs_cubeShift_le k (q 0 / k) (q 1 / k)]
  · rintro ⟨e, eh⟩
    have hbig : 1 / 2 ≤ |alongCoord κ (q 0) (q 1)| := by
      by_contra hlt
      have h1 := hP.excess_le (alongCoord κ (q 0) (q 1))
      have h2 : alongCoord κ (q 0) (q 1) ^ 2 < 1 / 4 := by
        nlinarith [sq_abs (alongCoord κ (q 0) (q 1)), abs_nonneg (alongCoord κ (q 0) (q 1))]
      have h3 : acrossCoord κ (q 0) (q 1) ^ 2 + alongCoord κ (q 0) (q 1) ^ 2 =
          2 * (q 0 ^ 2 + q 1 ^ 2) := by
        rcases hκ with rfl | rfl <;> simp [acrossCoord, alongCoord] <;> ring
      rcases h with h | h
      · nlinarith [sq_abs (q 0), sq_nonneg (q 1)]
      · nlinarith [sq_abs (q 1), sq_nonneg (q 0)]
    rw [hP.excess_eq_zero _ hbig, add_zero] at e
    have hxy : q 0 * q 1 = 0 := by
      rcases hκ with rfl | rfl <;> simp only [acrossCoord, alongCoord] at e <;> linarith
    refine ⟨?_, mul_eq_zero.1 hxy⟩
    rw [eh, hP.height_eq_zero _ _ (mul_eq_zero.1 hxy)]
    rcases h with h | h <;> linarith [abs_nonneg (q 0), abs_nonneg (q 1)]
  · rintro ⟨e, hax⟩
    have hab : |alongCoord κ (q 0) (q 1)| = |q 0| + |q 1| := by
      rcases hκ with rfl | rfl <;> rcases hax with a | a <;> simp [alongCoord, a]
    have hbig : 1 / 2 ≤ |q 0| + |q 1| := by
      rcases h with h | h <;> linarith [abs_nonneg (q 0), abs_nonneg (q 1)]
    refine ⟨?_, e.trans (hP.height_eq_zero _ _ hax hbig).symm⟩
    rw [hP.excess_eq_zero _ (hbig.trans hab.ge), add_zero]
    rcases hax with a | a <;> rcases hκ with rfl | rfl <;> simp [acrossCoord, alongCoord, a]

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- The framed points of the raised curves of a tangle. -/
theorem support_curvesOf (hB : IsDual S B) (α : Canon.Skein.StatedTangle S.punctured)
    (h : EndsOver S B α) : (curvesOf hB α h).support =
      (fun z => raisePoint (inclPoint z)) '' α.support := by
  simp only [MarkedCurves.support, Canon.Skein.Tangle.support, curvesOf, image_union,
    image_iUnion, ← range_comp, image_image, comp_def]

variable {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured} {c r : ℝ}

/-- A raised point is a point of the chart of the column exactly when the point is the squeezed
one in the column. -/
theorem raise_eq_columnChart_iff (hr : 0 < r) (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1)
    {z : FramedPoint S.punctured} (hh : z.height ∈ Ioo (0 : ℝ) 1)
    {v : EuclideanSpace ℝ (Fin 3)} :
    (raisePoint (inclPoint z)).proj = columnChart ψ c r v ↔
      z.proj = column (ψ ∘ planePoint) c r !₂[v 0, v 1, StatedClosed.squeeze (v 2)] := by
  have hv2 : c + r * StatedClosed.squeeze (v 2) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨a, b⟩ := abs_lt.1 (StatedClosed.abs_squeeze_lt (v 2))
    exact ⟨by nlinarith, by nlinarith⟩
  have ep : Canon.Skein.planePoint !₂[v 0, v 1, StatedClosed.squeeze (v 2)] =
      Canon.Skein.planePoint v := by
    ext i
    fin_cases i <;> simp [Canon.Skein.planePoint]
  constructor
  · intro e
    have e2 : Real.log (z.proj.2 / (1 - z.proj.2)) = Real.log ((c + r *
        StatedClosed.squeeze (v 2)) / (1 - (c + r * StatedClosed.squeeze (v 2)))) :=
      congrArg Prod.snd e
    refine Prod.ext (Subtype.ext ?_) ?_
    · show (z.proj.1 : S.carrier) = ψ (Canon.Skein.planePoint _)
      rw [ep]
      exact congrArg Prod.fst e
    · rw [show z.proj.2 = Real.sigmoid (Real.log (z.proj.2 / (1 - z.proj.2))) from
        (sigmoid_log_div hh).symm, e2, sigmoid_log_div hv2]
      simp [column]
  · intro e
    show ((z.proj.1 : S.carrier), Real.log (z.proj.2 / (1 - z.proj.2))) = _
    rw [e]
    refine Prod.ext (congrArg (fun x => ((ψ x : S.punctured) : S.carrier)) ep) ?_
    simp [column, columnChart]

variable (hψ : IsPlaneChartMap ψ) {K : Set (FramedPoint S.punctured)}
  {E : Set ((S.punctured × ℝ) × ℤˣ)} (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
  {M : Set (EuclideanSpace ℝ (Fin 3))} {α : Canon.Skein.StatedTangle S.punctured}
  (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E M ∅ α)

omit hψ hK hα in
/-- The framed points of a tangle have heights between `0` and `1`. -/
theorem height_mem_of_mem_support {z : FramedPoint S.punctured} (hz : z ∈ α.support) :
    z.height ∈ Ioo (0 : ℝ) 1 := by
  rcases hz with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
  · obtain ⟨t, rfl⟩ := hi; exact α.isTangleBand.loop_height i t
  · obtain ⟨t, ht, rfl⟩ := hi; exact α.isTangleBand.arc_height i t ht

include hψ hK hα

/-- **A raised point over the cube of the column** is a squeezed point of the model, with
vertical framing. -/
theorem raise_mem_chart {z : FramedPoint S.punctured} (hz : z ∈ α.support)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ∀ i, |v i| < 1)
    (e : (raisePoint (inclPoint z)).proj = columnChart ψ c r v) :
    (!₂[v 0, v 1, StatedClosed.squeeze (v 2)] : EuclideanSpace ℝ (Fin 3)) ∈ M ∧
      ∃ d : ℝ, d ≠ 0 ∧ (raisePoint (inclPoint z)).vector = (0, d) := by
  obtain ⟨hr, h0, h1, hdisj⟩ := id hK
  have ez := (raise_eq_columnChart_iff hr h0 h1 (height_mem_of_mem_support hz)).1 e
  have hbox : (!₂[v 0, v 1, StatedClosed.squeeze (v 2)] : EuclideanSpace ℝ (Fin 3)) ∈ modelBox := by
    intro i
    fin_cases i
    · simpa using hv 0
    · simpa using hv 1
    · simpa using StatedClosed.abs_squeeze_lt (v 2)
  rcases hα.1.subset hz with hzK | ⟨q', hq', rfl⟩
  · exact absurd ⟨_, ⟨z, hzK, rfl⟩, _, hbox, ez.symm⟩ (not_disjoint_iff.2 · hdisj)
  · have := column_injective hψ hr.ne'
      (show column (ψ ∘ planePoint) c r q' = column (ψ ∘ planePoint) c r _ from ez)
    exact ⟨this ▸ hq'.1, _, (div_pos hr (squashSpeed_pos _)).ne', rfl⟩

/-- **The raised points in the ball** are those of the model, pulled back. -/
theorem exists_proj_eq_columnBall_iff {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    (∃ y ∈ (fun z => raisePoint (inclPoint z)) '' α.support,
        y.proj = (columnChart ψ c r ∘ cubeMap (1 / 4)) p) ↔
      !₂[cubeMap (1 / 4) p 0, cubeMap (1 / 4) p 1,
        StatedClosed.squeeze (cubeMap (1 / 4) p 2)] ∈ M := by
  obtain ⟨hr, h0, h1, hdisj⟩ := id hK
  have hv : ∀ i, |cubeMap (1 / 4) p i| < 1 :=
    abs_cubeMap_quarter_lt fun i => lt_of_le_of_lt (hp i) (by norm_num)
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    exact (raise_mem_chart hψ hK hα hz hv e).1
  · intro hM
    set v := cubeMap (1 / 4) p
    have hbox : (!₂[v 0, v 1, StatedClosed.squeeze (v 2)] : EuclideanSpace ℝ (Fin 3)) ∈
        modelBox := by
      intro i
      fin_cases i
      · simpa using hv 0
      · simpa using hv 1
      · simpa using StatedClosed.abs_squeeze_lt (v 2)
    have hz : _ ∈ α.support := hα.1.symm.subset (.inr ⟨_, ⟨hM, hbox⟩, rfl⟩)
    exact ⟨_, mem_image_of_mem _ hz,
      (raise_eq_columnChart_iff hr h0 h1 (height_mem_of_mem_support hz)).2 rfl⟩

omit hψ hK hα in
/-- **Curves with pictures which are axial outside the middle agree outside the ball.** -/
theorem support_outside_ball_eq (hr : 0 < r) (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1)
    {β : Canon.Skein.StatedTangle S.punctured} {M' : Set (EuclideanSpace ℝ (Fin 3))}
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E M ∅ α)
    (hβ : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E M' ∅ β)
    (hM : IsAxialOutside M) (hM' : IsAxialOutside M') :
    ((fun z => raisePoint (inclPoint z)) '' α.support) \
        Bundle.TotalSpace.proj ⁻¹' ((columnChart ψ c r ∘ cubeMap (1 / 4)) '' standardBall) ⊆
      (fun z => raisePoint (inclPoint z)) '' β.support := by
  rintro _ ⟨⟨z, hz, rfl⟩, hout⟩
  rcases hα.1.subset hz with hzK | ⟨q, ⟨hq, hbox⟩, rfl⟩
  · exact mem_image_of_mem _ (hβ.1.symm.subset (.inl hzK))
  · have hfar : 3 / 4 < |q 0| ∨ 3 / 4 < |q 1| := by
      by_contra hh
      rw [not_or, not_lt, not_lt] at hh
      refine hout ?_
      rw [mem_preimage, image_comp, cubeMap_image_standardBall (by norm_num)]
      refine ⟨q, fun i => ?_,
        ((raise_eq_columnChart_iff hr h0 h1 (height_mem_of_mem_support hz)).2 ?_).symm⟩
      · have := hM.1 q hq
        fin_cases i <;> norm_num <;>
          first | exact hh.1 | exact hh.2 | exact this.trans (by norm_num)
      · have hq2 : StatedClosed.squeeze (q 2) = q 2 :=
          StatedClosed.squeeze_eq_self (lt_of_le_of_lt (hM.1 q hq) (by norm_num))
        show column (ψ ∘ planePoint) c r q = _
        congr 1
        ext i
        fin_cases i <;> simp [hq2]
    exact mem_image_of_mem _ (hβ.1.symm.subset
      (.inr ⟨q, ⟨(hM'.2 q hfar).2 ((hM.2 q hfar).1 hq), hbox⟩, rfl⟩))

omit hψ hK hα

variable (o : Manifold.Orientation (𝓡∂ 2) S.carrier)

/-- **The ball of a column**: an oriented ball, injective everywhere, which carries verticals to
verticals. -/
theorem isOrientedBall_columnBall
    (hψ : IsPositivePlaneChart (o.toOther.restrict S.punctured) ψ) (hr : 0 < r) (h0 : 0 ≤ c - r)
    (h1 : c + r ≤ 1) :
    IsOrientedBall (thickenedOrientation o) (columnChart ψ c r ∘ cubeMap (1 / 4)) ∧
      Topology.IsOpenEmbedding (columnChart ψ c r ∘ cubeMap (1 / 4)) ∧
      ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel (columnChart ψ c r ∘ cubeMap (1 / 4)) p) ∧
        ∃ d : ℝ, d ≠ 0 ∧ (mfderiv (𝓡 3) thickeningModel (columnChart ψ c r ∘ cubeMap (1 / 4)) p
          Canon.Skein.vertical : Vec3) = (0, d) := by
  have hk : (1 : ℝ) / 8 ≤ 1 / 4 := by norm_num
  obtain ⟨hχ, hχv⟩ := isVerticalChart_columnChart o hψ hr h0 h1
  have hc := isPositiveEmbedding_cubeMap hk
  set χ := columnChart ψ c r
  refine ⟨⟨hχ.2.1.comp hc.2.1, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
    (hχ.1.injective.comp hc.1.injective).injOn⟩, hχ.1.comp hc.1, fun p => ?_⟩
  · rw [Manifold.Orientation.toOther_euclidean]
    exact hχ.isOrientationPreserving.comp hc.isOrientationPreserving
      (hχ.2.1.mdifferentiable (by simp))
      (hc.2.1.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  · have hd := mfderiv_comp p (g := χ) (f := cubeMap (1 / 4))
      (hχ.2.1.mdifferentiableAt (by simp)) (hc.2.1.mdifferentiableAt (by simp))
    rw [hd]
    refine ⟨(hχ.bijective_mfderiv _).comp (hc.bijective_mfderiv p), ?_⟩
    obtain ⟨d, hd0, hd'⟩ := exists_fderiv_cubeMap_vertical hk p
    obtain ⟨d', hd1, hd''⟩ := hχv (cubeMap (1 / 4) p)
    refine ⟨d * d', mul_ne_zero hd0.ne' hd1.ne', ?_⟩
    have e : mfderiv (𝓡 3) (𝓡 3) (cubeMap (1 / 4)) p Canon.Skein.vertical =
        d • Canon.Skein.vertical := by
      rw [mfderiv_eq_fderiv]
      exact hd'
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 :=
      mfderiv (𝓡 3) thickeningModel χ (cubeMap (1 / 4) p)
    show L (mfderiv (𝓡 3) (𝓡 3) (cubeMap (1 / 4)) p Canon.Skein.vertical) = _
    refine ((congrArg L e).trans ((L.map_smul d _).trans
      (congrArg (fun v : Vec3 => d • v) hd''))).trans ?_
    simp [Prod.smul_mk]

/-- **The framing in the ball** is along its verticals. -/
theorem exists_vector_eq_columnBall
    (hψ : IsPositivePlaneChart (o.toOther.restrict S.punctured) ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E M ∅ α)
    {y : FramedPoint S.carrier} (hy : y ∈ (fun z => raisePoint (inclPoint z)) '' α.support)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    (e : y.proj = (columnChart ψ c r ∘ cubeMap (1 / 4)) p) :
    ∃ d : ℝ, d ≠ 0 ∧ (y.vector : Vec3) =
      d • (mfderiv (𝓡 3) thickeningModel (columnChart ψ c r ∘ cubeMap (1 / 4)) p
        Canon.Skein.vertical : Vec3) := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨-, d, hd0, hdv⟩ := raise_mem_chart hψ.isPlaneChartMap hK hα hz
    (abs_cubeMap_quarter_lt fun i => lt_of_le_of_lt (hp i) (by norm_num)) e
  obtain ⟨-, d', hd1, hdv'⟩ :=
    (isOrientedBall_columnBall o hψ hK.1 hK.2.1 hK.2.2.1).2.2 p
  refine ⟨d / d', div_ne_zero hd0 hd1, hdv.trans ?_⟩
  have hscale : ((0, d) : Vec3) = (d / d') • ((0, d') : Vec3) :=
    Prod.ext (smul_zero _).symm (div_mul_cancel₀ d hd1).symm
  exact hscale.trans (congrArg (fun v : Vec3 => (d / d') • v) hdv'.symm)

/-- A squeezed point of the cube is on a standard smoothing exactly when it comes from a core. -/
theorem squeeze_cubeMap_mem_profileModel_iff {κ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    (!₂[cubeMap (1 / 4) p 0, cubeMap (1 / 4) p 1,
        StatedClosed.squeeze (cubeMap (1 / 4) p 2)] : EuclideanSpace ℝ (Fin 3)) ∈
        profileModel κ (cubeExcess (1 / 4)) (cubePlane (1 / 4)) ↔ p ∈ smoothingCores κ := by
  set v := cubeMap (1 / 4) p with hv
  have hsq : Injective StatedClosed.squeeze := by
    refine (strictMono_of_deriv_pos fun x => ?_).injective
    obtain ⟨d, hd0, hd'⟩ := StatedClosed.exists_hasDerivAt_squeeze x
    rwa [hd'.deriv]
  have hs : |cubePlane (1 / 4) (v 0, v 1)| < 1 / 4 := by
    rw [cubePlane, abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 32 by norm_num)]
    linarith [abs_cubeShift_le (1 / 4) (v 0 / (1 / 4)) (v 1 / (1 / 4))]
  rw [← (bijective_cubeMap (k := 1 / 4) (by norm_num)).1.mem_set_image (s := smoothingCores κ),
    cubeMap_image_smoothingCores (by norm_num), ← hv]
  simp only [profileModel, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
  · exact hsq (e.trans (StatedClosed.squeeze_eq_self hs).symm)
  · rw [e, StatedClosed.squeeze_eq_self hs]

end Skein.MarkedBridge
