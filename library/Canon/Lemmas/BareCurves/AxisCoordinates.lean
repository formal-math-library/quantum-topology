/-
Coordinates in which a curve is an axis.
-/
import Canon.Lemmas.Analysis.HolderDbar.Curves
import Canon.Lemmas.BareCurves.AlongCharts
import Canon.Lemmas.BareCurves.CoordinateStructure
import Canon.Lemmas.BareCurves.HolomorphicCoordinate

/-!
# A curve as an axis

Near a point with one preimage, an immersed holomorphic curve is the first axis of coordinates in
`ℂ × ℂ²`, and its first coordinate is holomorphic.

## Main definitions

* `BareCurves.axisDisc`, `BareCurves.lineCoord`, `BareCurves.axisDeriv`: the part of a curve in a
  ball, its first coordinate and the derivative.
* `BareCurves.IsAxis`: coordinates in which a curve is the first axis.
* `BareCurves.dilated`: the coordinates `Φ / r`.

## Main results

* `BareCurves.exists_isAxis`: existence of such coordinates.
* `BareCurves.IsAxis.isCurveIn`: holomorphic curves are curves in the coordinates.
-/

open Complex EuclideanHalfSpace Filter Manifold Metric Set SkeinCount Topology
open HolderDbar
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The points of the curve `u` in the ball of radius `r` in the coordinates `Φ`. -/
def axisDisc (Φ : OpenPartialHomeomorph X Along) (u : S → X) (r : ℝ) : Set S :=
  {p | u p ∈ Φ.source ∧ ‖Φ (u p)‖ < r}

omit [ChartedSpace E X] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The parts of a curve in open balls are open. -/
theorem isOpen_axisDisc {Φ : OpenPartialHomeomorph X Along} {u : S → X} (hu : Continuous u)
    (r : ℝ) : IsOpen (axisDisc Φ u r) := by
  have h1 := (Φ.isOpen_inter_preimage (isOpen_ball (x := (0 : Along)) (ε := r))).preimage hu
  simpa [axisDisc, preimage, ofPred_and] using h1

omit [ChartedSpace E X] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The parts of a curve in closed shells are closed. -/
theorem isClosed_shell [T2Space X] {Φ : OpenPartialHomeomorph X Along} {R : ℝ}
    (hΦ : ball 0 R ⊆ Φ.target) {u : S → X} (hu : Continuous u)
    (a : ℝ) {b : ℝ} (hb : b < R) :
    IsClosed {p | u p ∈ Φ.source ∧ a ≤ ‖Φ (u p)‖ ∧ ‖Φ (u p)‖ ≤ b} := by
  have h1 : closedBall (0 : Along) b ⊆ Φ.target := (closedBall_subset_ball hb).trans hΦ
  have h2 : IsClosed (Φ.symm '' (closedBall 0 b ∩ {y | a ≤ ‖y‖})) :=
    (((isCompact_closedBall 0 b).inter_right (isClosed_le continuous_const
      continuous_norm)).image_of_continuousOn (Φ.continuousOn_symm.mono
        (inter_subset_left.trans h1))).isClosed
  convert! h2.preimage hu using 1
  ext p
  constructor
  · rintro ⟨h3, h4, h5⟩
    exact ⟨Φ (u p), ⟨mem_closedBall_zero_iff.2 h5, h4⟩, Φ.left_inv h3⟩
  · rintro ⟨y, hy, h3⟩
    rw [mem_ofPred_eq, ← h3, Φ.right_inv (h1 hy.1)]
    exact ⟨Φ.map_target (h1 hy.1), hy.2, mem_closedBall_zero_iff.1 hy.1⟩

/-- The first coordinate of the curve `u`. -/
def lineCoord (Φ : OpenPartialHomeomorph X Along) (u : S → X) (p : S) : ℂ :=
  (Φ (u p)).1

/-- The derivative of the first coordinate of the curve `u`. -/
def axisDeriv (Φ : OpenPartialHomeomorph X Along) (u : S → X) (p : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (lineCoord Φ u) p

variable (E) in
/-- In the ball of radius `R` of the coordinates `Φ` the curve `u` is the first axis, with the
holomorphic parameter `κ` on `H`, and the set `L` is empty or the real part. -/
structure IsAxis (L : Set X) (u : S → X) (H : Set ℂ) (R : ℝ) (Φ : OpenPartialHomeomorph X Along)
    (κ : ℂ → S) : Prop where
  isHalf : HolderDbar.IsHalf H
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Along) ∞ Φ Φ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, Along) 𝓘(ℝ, E) ∞ Φ.symm Φ.target
  ball_subset : ball 0 R ⊆ Φ.target
  contMDiffOn_param : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ (H ∩ ball 0 R)
  apply_param : ∀ z ∈ H ∩ ball 0 R, u (κ z) = Φ.symm (z, 0)
  exists_param : ∀ p ∈ axisDisc Φ u R, ∃ z ∈ H ∩ ball 0 R, κ z = p
  mem_boundary_iff : ∀ z ∈ H ∩ ball 0 R, κ z ∈ (𝓡∂ 2).boundary S ↔ z ∈ frontier H
  axisDeriv_turn : ∀ p ∈ axisDisc Φ u R, ∀ v, axisDeriv Φ u p (turn v) = I * axisDeriv Φ u p v
  mem_iff : ∀ x ∈ Φ.source, ‖Φ x‖ < R → (x ∈ L ↔ H = {z | 0 ≤ z.im} ∧ star (Φ x) = Φ x)

variable {L : Set X} {u : S → X} {H : Set ℂ} {R : ℝ} {Φ : OpenPartialHomeomorph X Along}
  {κ : ℂ → S} {p : S} {z : ℂ}

namespace IsAxis

variable (h : IsAxis E L u H R Φ κ)

include h

/-- The curve is the first axis. -/
theorem chart_param (hz : z ∈ H ∩ ball 0 R) : u (κ z) ∈ Φ.source ∧ Φ (u (κ z)) = (z, 0) := by
  have h1 : ((z, 0) : Along) ∈ Φ.target := h.ball_subset (by simpa [Prod.norm_def] using hz.2)
  rw [h.apply_param z hz]
  exact ⟨Φ.map_target h1, Φ.right_inv h1⟩

/-- The norm of the coordinates of a point of the axis. -/
theorem norm_param (hz : z ∈ H ∩ ball 0 R) : ‖Φ (u (κ z))‖ = ‖z‖ := by
  rw [(h.chart_param hz).2]
  simp [Prod.norm_def]

/-- Points of the axis with small parameters. -/
theorem param_mem (hz : z ∈ H ∩ ball 0 R) {r : ℝ} (hr : ‖z‖ < r) : κ z ∈ axisDisc Φ u r :=
  ⟨(h.chart_param hz).1, (h.norm_param hz).trans_lt hr⟩

/-- The first coordinate is the inverse of the parameter. -/
theorem coord_param (hz : z ∈ H ∩ ball 0 R) : lineCoord Φ u (κ z) = z :=
  congrArg Prod.fst (h.chart_param hz).2

/-- The other coordinates of the curve vanish. -/
theorem chart_eq (hp : p ∈ axisDisc Φ u R) : Φ (u p) = (lineCoord Φ u p, 0) := by
  obtain ⟨z, hz, rfl⟩ := h.exists_param p hp
  rw [h.coord_param hz, (h.chart_param hz).2]

/-- The norm of the first coordinate. -/
theorem norm_coord (hp : p ∈ axisDisc Φ u R) : ‖lineCoord Φ u p‖ = ‖Φ (u p)‖ := by
  rw [h.chart_eq hp]
  simp [Prod.norm_def]

/-- The first coordinate is a parameter. -/
theorem coord_mem (hp : p ∈ axisDisc Φ u R) : lineCoord Φ u p ∈ H ∩ ball 0 R := by
  obtain ⟨z, hz, rfl⟩ := h.exists_param p hp
  rwa [h.coord_param hz]

/-- The parameter is the inverse of the first coordinate. -/
theorem param_coord (hp : p ∈ axisDisc Φ u R) : κ (lineCoord Φ u p) = p := by
  obtain ⟨z, hz, rfl⟩ := h.exists_param p hp
  rw [h.coord_param hz]

/-- The first coordinate is smooth. -/
theorem contMDiffAt_coord (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hp : u p ∈ Φ.source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (lineCoord Φ u) p :=
  contDiff_fst.contMDiff.contMDiffAt.comp p
    ((h.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hp)).comp p (hu p))

/-- The derivative of a function of the coordinate. -/
theorem hasMFDerivAt_comp (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hp : p ∈ axisDisc Φ u R)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℂ → F} {G' : ℂ →L[ℝ] F}
    (hG : HasFDerivWithinAt G G' H (lineCoord Φ u p)) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, F) (fun q => G (lineCoord Φ u q)) p
      (G'.comp (axisDeriv Φ u p)) :=
  (HasMFDerivWithinAt.comp p hG.hasMFDerivWithinAt ((h.contMDiffAt_coord hu
    hp.1).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt fun _ hq =>
      (h.coord_mem hq).1).hasMFDerivAt ((isOpen_axisDisc hu.continuous R).mem_nhds hp)

/-- The coordinate is a local diffeomorphism. -/
theorem exists_axisDeriv_eq (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hp : p ∈ axisDisc Φ u R) :
    ∃ v, axisDeriv Φ u p v = 1 ∧ axisDeriv Φ u p (turn v) = I := by
  set z := lineCoord Φ u p with hz
  have hzR : z ∈ H ∩ ball 0 R := h.coord_mem hp
  have hp' : κ z = p := h.param_coord hp
  let K : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) κ (H ∩ ball 0 R) z
  have hT : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (lineCoord Φ u) (κ z)
      (axisDeriv Φ u p) := by
    rw [hp']
    exact ((h.contMDiffAt_coord hu hp.1).mdifferentiableAt (by simp)).hasMFDerivAt
  have hK : HasMFDerivWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) κ (H ∩ ball 0 R) z K :=
    ((h.contMDiffOn_param z hzR).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h1 : HasFDerivWithinAt (lineCoord Φ u ∘ κ) ((axisDeriv Φ u p).comp K) (H ∩ ball 0 R) z :=
    (hT.comp_hasMFDerivWithinAt z hK).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (lineCoord Φ u ∘ κ) (ContinuousLinearMap.id ℝ ℂ) (H ∩ ball 0 R) z :=
    (hasFDerivWithinAt_id z _).congr (fun w hw => h.coord_param hw) (h.coord_param hzR)
  have h3 : axisDeriv Φ u p (K 1) = 1 :=
    DFunLike.congr_fun ((h.isHalf.uniqueDiffOn.inter isOpen_ball z hzR).eq h1 h2) 1
  exact ⟨K 1, h3, (h.axisDeriv_turn p hp _).trans ((congrArg (I * ·) h3).trans (mul_one I))⟩

/-- The derivative of the first coordinate is injective. -/
theorem injective_axisDeriv (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hp : p ∈ axisDisc Φ u R) :
    Function.Injective (axisDeriv Φ u p) := by
  obtain ⟨v, hv, hv'⟩ := h.exists_axisDeriv_eq hu hp
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [finrank_real_complex]) (f := (axisDeriv Φ u p).toLinearMap)).2 fun z =>
      ⟨z.re • v + z.im • turn v, ?_⟩
  simp [hv, hv', re_add_im]

/-- A map of the surface as a map of the coordinate. -/
theorem mfderiv_eq_fderivWithin (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hp : p ∈ axisDisc Φ u R)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : S → F}
    (hg : DifferentiableWithinAt ℝ (fun z => g (κ z)) H (lineCoord Φ u p))
    (v : EuclideanSpace ℝ (Fin 2)) : (show F from mfderiv (𝓡∂ 2) 𝓘(ℝ, F) g p v) =
      fderivWithin ℝ (fun z => g (κ z)) H (lineCoord Φ u p) (axisDeriv Φ u p v) := by
  have h1 : g =ᶠ[𝓝 p] fun q => g (κ (lineCoord Φ u q)) := by
    filter_upwards [(isOpen_axisDisc hu.continuous R).mem_nhds hp] with q hq
    rw [h.param_coord hq]
  exact DFunLike.congr_fun ((h.hasMFDerivAt_comp hu hp
    hg.hasFDerivWithinAt).congr_of_eventuallyEq h1).mfderiv v

/-- Holomorphic curves are curves in the coordinates. -/
theorem isCurveIn (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {f : S → X} {J' : EndoField E X} {Q : Set ℂ}
    (hQ : IsOpen Q) (hQR : Q ⊆ ball 0 R)
    (hf : ∀ z ∈ H ∩ Q, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ f (κ z) ∧ f (κ z) ∈ Φ.source ∧
      ‖Φ (f (κ z))‖ < R ∧ ∀ v, curveDeriv (E := E) f (κ z) (turn v) =
        structureAt J' (f (κ z)) (curveDeriv f (κ z) v))
    (hfb : ∀ z ∈ H ∩ Q, κ z ∈ (𝓡∂ 2).boundary S → f (κ z) ∈ L) :
    IsCurveIn (structureIn Φ J') H Q fun z => Φ (f (κ z)) := by
  have hR {z : ℂ} (hz : z ∈ H ∩ Q) : z ∈ H ∩ ball 0 R := ⟨hz.1, hQR hz.2⟩
  have hΦ {x : X} (hx : x ∈ Φ.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Along) ∞ Φ x :=
    h.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx)
  have h1 : ContDiffOn ℝ ∞ (fun z => Φ (f (κ z))) (H ∩ Q) := fun z hz =>
    (((hΦ (hf z hz).2.1).comp (κ z) (hf z hz).1).comp_contMDiffWithinAt z
      ((h.contMDiffOn_param z (hR hz)).mono (inter_subset_inter_right H hQR))).contDiffWithinAt
  refine ⟨h1, fun z hz => ?_, fun z hz => ?_⟩
  · have hκ : κ z ∈ axisDisc Φ u R := h.param_mem (hR hz) (mem_ball_zero_iff.1 (hR hz).2)
    obtain ⟨v, hv, hv'⟩ := h.exists_axisDeriv_eq hu hκ
    have h2 : DifferentiableWithinAt ℝ (fun z => Φ (f (κ z))) H (lineCoord Φ u (κ z)) := by
      rw [h.coord_param (hR hz)]
      exact ((h1 z hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin H (hQ.mem_nhds hz.2))
    have h3 := h.mfderiv_eq_fderivWithin hu hκ (g := fun p => Φ (f p)) h2
    let D : E →L[ℝ] Along := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ (f (κ z))
    have h4 (v : EuclideanSpace ℝ (Fin 2)) :
        (show Along from mfderiv (𝓡∂ 2) 𝓘(ℝ, Along) (fun p => Φ (f p)) (κ z) v) =
          D (curveDeriv f (κ z) v) :=
      DFunLike.congr_fun (mfderiv_comp (κ z) ((hΦ (hf z hz).2.1).mdifferentiableAt (by simp))
        ((hf z hz).1.mdifferentiableAt (by simp))) v
    simp only [h4] at h3
    have h5 := h3 v
    have h6 := h3 (turn v)
    rw [hv, h.coord_param (hR hz)] at h5
    rw [hv', h.coord_param (hR hz), (hf z hz).2.2.2] at h6
    rw [← h5, ← h6]
    exact (structureIn_mfderiv h.contMDiffOn h.contMDiffOn_symm (hf z hz).2.1 _).symm
  · have h2 : z ∈ H ∩ Q := ⟨h.isHalf.isClosed.frontier_subset hz.1, hz.2⟩
    exact ((h.mem_iff _ (hf z h2).2.1 (hf z h2).2.2.1).1 (hfb z h2
      ((h.mem_boundary_iff z (hR h2)).2 hz.1))).2

end IsAxis

/-- The coordinates `Φ / r`. -/
def dilated (Φ : OpenPartialHomeomorph X Along) {r : ℝ} (hr : r ≠ 0) :
    OpenPartialHomeomorph X Along :=
  Φ.transHomeomorph (Homeomorph.smulOfNeZero r hr).symm

omit [ChartedSpace E X] in
/-- The values of the dilated coordinates. -/
theorem dilated_apply {r : ℝ} (hr : r ≠ 0) (x : X) : dilated Φ hr x = r⁻¹ • Φ x := rfl

omit [ChartedSpace E X] in
/-- The inverse of the dilated coordinates. -/
theorem dilated_symm_apply {r : ℝ} (hr : r ≠ 0) (y : Along) :
    (dilated Φ hr).symm y = Φ.symm (r • y) := rfl

omit [ChartedSpace E X] in
/-- The norm of the dilated coordinates. -/
theorem norm_dilated {r : ℝ} (hr : 0 < r) (x : X) : ‖dilated Φ hr.ne' x‖ = ‖Φ x‖ / r := by
  rw [dilated_apply, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]

omit [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Discs in the dilated coordinates. -/
theorem axisDisc_dilated {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    axisDisc (dilated Φ hr.ne') u ρ = axisDisc Φ u (r * ρ) := by
  ext p
  change _ ∧ _ ↔ _ ∧ _
  rw [norm_dilated hr, div_lt_iff₀' hr]
  rfl

/-- The derivative of the first dilated coordinate. -/
theorem axisDeriv_dilated {r : ℝ} (hr : r ≠ 0) {p : S}
    (hp : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (lineCoord Φ u) p) :
    axisDeriv (dilated Φ hr) u p = r⁻¹ • axisDeriv Φ u p :=
  const_smul_mfderiv hp r⁻¹

section Dilated

variable {r : ℝ} (hr : r ≠ 0) (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Along) ∞ Φ Φ.source)
  (hΦ' : ContMDiffOn 𝓘(ℝ, Along) 𝓘(ℝ, E) ∞ Φ.symm Φ.target)

include hΦ in
/-- The dilated coordinates are smooth. -/
theorem contMDiffOn_dilated : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Along) ∞ (dilated Φ hr) Φ.source :=
  (contDiff_const_smul r⁻¹).contMDiff.comp_contMDiffOn hΦ

include hΦ' in
/-- The inverse of the dilated coordinates is smooth. -/
theorem contMDiffOn_dilated_symm :
    ContMDiffOn 𝓘(ℝ, Along) 𝓘(ℝ, E) ∞ (dilated Φ hr).symm (dilated Φ hr).target :=
  hΦ'.comp (contDiff_const_smul r).contMDiff.contMDiffOn fun _ hy => hy

include hΦ hΦ'

/-- Structures in the dilated coordinates. -/
theorem structureIn_dilated {J : EndoField E X} {y : Along} (hy : r • y ∈ Φ.target) :
    structureIn (dilated Φ hr) J y = structureIn Φ J (r • y) := by
  have hx : Φ.symm (r • y) ∈ Φ.source := Φ.map_target hy
  have hΦx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ (Φ.symm (r • y)) :=
    (hΦ.contMDiffAt (Φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  let A : E →L[ℝ] Along := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ (Φ.symm (r • y))
  let A' : E →L[ℝ] Along := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) (dilated Φ hr) (Φ.symm (r • y))
  let B : Along →L[ℝ] E := mfderiv 𝓘(ℝ, Along) 𝓘(ℝ, E) Φ.symm (r • y)
  let B' : Along →L[ℝ] E := mfderiv 𝓘(ℝ, Along) 𝓘(ℝ, E) (dilated Φ hr).symm y
  have hA : A' = r⁻¹ • A := const_smul_mfderiv hΦx r⁻¹
  have hB : HasMFDerivAt 𝓘(ℝ, Along) 𝓘(ℝ, E) Φ.symm (r • y) B :=
    ((hΦ'.contMDiffAt (Φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hB' : B' = B.comp (r • ContinuousLinearMap.id ℝ Along) :=
    (hB.comp y ((hasFDerivAt_id y).const_smul r).hasMFDerivAt).mfderiv
  refine ContinuousLinearMap.ext fun v => ?_
  change A' (structureAt J (Φ.symm (r • y)) (B' v)) = A (structureAt J (Φ.symm (r • y)) (B v))
  rw [hA, hB']
  simp [hr]

end Dilated

/-- The coordinates may be dilated. -/
theorem IsAxis.dilate (h : IsAxis E L u H R Φ κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {r : ℝ}
    (hr : 0 < r) : IsAxis E L u H (R / r) (dilated Φ hr.ne') fun z => κ (r * z) := by
  have hH {z : ℂ} : (r * z ∈ H ↔ z ∈ H) ∧ (r * z ∈ frontier H ↔ z ∈ frontier H) := by
    simpa using h.isHalf.mem_scale (x := 0) hr z
  have hz {z : ℂ} (hz : z ∈ H ∩ ball 0 (R / r)) : r * z ∈ H ∩ ball 0 R := by
    refine ⟨hH.1.2 hz.1, mem_ball_zero_iff.2 ?_⟩
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le, mul_comm, ← lt_div_iff₀ hr]
    exact mem_ball_zero_iff.1 hz.2
  have hD : axisDisc (dilated Φ hr.ne') u (R / r) = axisDisc Φ u R := by
    rw [axisDisc_dilated hr, mul_div_cancel₀ _ hr.ne']
  refine ⟨h.isHalf, contMDiffOn_dilated hr.ne' h.contMDiffOn,
    contMDiffOn_dilated_symm hr.ne' h.contMDiffOn_symm, fun y hy => ?_, ?_, fun z hzR => ?_,
    fun p hp => ?_, fun z hzR => ?_, fun p hp v => ?_, fun x hx hxR => ?_⟩
  · refine h.ball_subset (mem_ball_zero_iff.2 ?_)
    change ‖r • y‖ < R
    rw [norm_smul, Real.norm_of_nonneg hr.le, ← lt_div_iff₀' hr]
    exact mem_ball_zero_iff.1 hy
  · exact h.contMDiffOn_param.comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn
      fun z => hz
  · rw [h.apply_param _ (hz hzR), dilated_symm_apply, Prod.smul_mk, smul_zero, real_smul]
  · rw [hD] at hp
    obtain ⟨z, hzR, rfl⟩ := h.exists_param p hp
    have h1 : (r : ℂ) * (z / r) = z := mul_div_cancel₀ z (ofReal_ne_zero.2 hr.ne')
    refine ⟨z / r, ⟨hH.1.1 (by rw [h1]; exact hzR.1), mem_ball_zero_iff.2 ?_⟩, by rw [h1]⟩
    rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]
    exact div_lt_div_of_pos_right (mem_ball_zero_iff.1 hzR.2) hr
  · exact (h.mem_boundary_iff _ (hz hzR)).trans hH.2
  · rw [hD] at hp
    rw [axisDeriv_dilated hr.ne' ((h.contMDiffAt_coord hu hp.1).mdifferentiableAt (by simp))]
    simp only [smul_apply, h.axisDeriv_turn p hp, mul_smul_comm]
  · rw [norm_dilated hr, div_lt_div_iff_of_pos_right hr] at hxR
    rw [h.mem_iff x hx hxR, dilated_apply, star_smul, star_trivial r⁻¹,
      (smul_right_injective Along (inv_ne_zero hr.ne')).eq_iff]

section Existence

variable [BorderedRiemannSurface S] [CompactSpace S] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {J : EndoField E X}

/-- A holomorphic curve is an axis near each point with one preimage. -/
theorem exists_isAxis (hE : Module.finrank ℝ E = 6)
    (hJ : (J (u p)).comp (J (u p)) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (u p)))
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hc : IsClosed (range i))
    (ht : ∀ m, i m = u p → ∀ v w,
      mfderiv (𝓡 3) 𝓘(ℝ, E) i m v = J (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m w) → v = 0)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hh : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ)) =
      J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))
    (hui : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p))
    (hb : MapsTo u ((𝓡∂ 2).boundary S) (range i)) (hp : u p ∈ range i → p ∈ (𝓡∂ 2).boundary S)
    (hinj : ∀ q, u q = u p → q = p) :
    ∃ (H : Set ℂ) (R : ℝ) (Φ : OpenPartialHomeomorph X Along) (κ : ℂ → S), 0 < R ∧
      IsAxis E (range i) u H R Φ κ ∧ u p ∈ Φ.source ∧ Φ (u p) = 0 ∧
      ∀ v, (show Along from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ (u p) (J (u p) v)) =
        I • (show Along from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ (u p) v) := by
  obtain ⟨Φ, hpΦ, hΦ, hΦ', hΦu, hΦJ, hΦi⟩ := exists_adapted_chart hE hJ hi hc ht hu hh hui hb hp
  set c := chartAt (EuclideanHalfSpace 2) p with hc
  have hca : c ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ p
  have hpc : p ∈ c.source := mem_chart_source _ p
  set x₀ := toComplex (c p) with hx₀
  have h0 : Φ (u p) = 0 := by
    rw [hΦu.self_of_nhds, sub_self]
    rfl
  -- the parameter
  let κ (z : ℂ) : S := c.symm (ofComplex (z + x₀))
  have hκ0 : κ 0 = p := by
    simp only [κ, zero_add, x₀, ofComplex_toComplex, c.left_inv hpc]
  -- the half-plane
  obtain ⟨H, hH, hHb, R₀, hR₀, hHR⟩ : ∃ H, HolderDbar.IsHalf H ∧
      (p ∈ (𝓡∂ 2).boundary S ↔ H = {z | 0 ≤ z.im}) ∧ ∃ R₀ > 0, ∀ z, ‖z‖ < R₀ →
        (z ∈ H ↔ 0 ≤ (z + x₀).im) ∧ (z ∈ frontier H ↔ (z + x₀).im = 0) := by
    have h1 := Double.im_toComplex_eq_zero hca hpc
    by_cases hpb : p ∈ (𝓡∂ 2).boundary S
    · refine ⟨{z | 0 ≤ z.im}, .inr rfl, by simp [hpb], 1, one_pos, fun z _ => ?_⟩
      simp [frontier_setOfPred_le_im, x₀, h1.2 hpb]
    · have h2 : 0 < x₀.im := lt_of_le_of_ne (c p).2 fun h => hpb (h1.1 h.symm)
      refine ⟨univ, .inl rfl, iff_of_false hpb fun h => ?_, x₀.im, h2, fun z hz => ?_⟩
      · have h3 : (-I : ℂ) ∈ (univ : Set ℂ) := mem_univ _
        rw [h] at h3
        norm_num at h3
      · have h3 := (abs_lt.1 ((abs_im_le_norm z).trans_lt hz)).1
        have h4 : 0 < z.im + x₀.im := by linarith
        simp [h4.le, h4.ne']
  -- the neighbourhood in which the curve is the axis
  let V : Set S := {q | q ∈ c.source ∧ u q ∈ Φ.source ∧ Φ (u q) = (toComplex (c q) - x₀, 0)}
  have hV : V ∈ 𝓝 p := by
    filter_upwards [c.open_source.mem_nhds hpc, hu.continuous.continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hpΦ), hΦu] with q h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨R₁, hR₁, hκV⟩ : ∃ R₁ > 0, ∀ z, ‖z‖ < R₁ → ofComplex (z + x₀) ∈ c.target ∧ κ z ∈ V := by
    have h1 : Tendsto (fun z => ofComplex (z + x₀)) (𝓝 0) (𝓝 (c p)) :=
      (continuous_ofComplex.comp (continuous_id.add_const x₀)).tendsto' _ _ (by
        simp [x₀, ofComplex_toComplex])
    have h2 : Tendsto κ (𝓝 0) (𝓝 p) := by
      have h3 := (c.continuousAt_symm (c.map_source hpc)).tendsto.comp h1
      rwa [c.left_inv hpc] at h3
    obtain ⟨R₁, hR₁, h3⟩ := Metric.eventually_nhds_iff.1
      ((h1.eventually (c.open_target.mem_nhds (c.map_source hpc))).and (h2.eventually hV))
    exact ⟨R₁, hR₁, fun z hz => h3 (by simpa using hz)⟩
  obtain ⟨R₂, hR₂, hR₂V⟩ : ∃ R₂ > 0, ball 0 R₂ ⊆ Φ.target ∧
      ∀ q, u q ∈ Φ.source → ‖Φ (u q)‖ < R₂ → q ∈ V := by
    have h1 : IsClosed (u '' (interior V)ᶜ) :=
      (isOpen_interior.isClosed_compl.isCompact.image hu.continuous).isClosed
    have h2 : u p ∉ u '' (interior V)ᶜ := by
      rintro ⟨q, hq, hqp⟩
      rw [hinj q hqp] at hq
      exact hq (mem_interior_iff_mem_nhds.2 hV)
    have h3 : Φ.target ∩ Φ.symm ⁻¹' (u '' (interior V)ᶜ)ᶜ ∈ 𝓝 0 :=
      (Φ.isOpen_inter_preimage_symm h1.isOpen_compl).mem_nhds
        ⟨h0 ▸ Φ.map_source hpΦ, by rwa [← h0, mem_preimage, Φ.left_inv hpΦ]⟩
    obtain ⟨R₂, hR₂, h4⟩ := Metric.mem_nhds_iff.1 h3
    refine ⟨R₂, hR₂, fun y hy => (h4 hy).1, fun q hq hqR => ?_⟩
    have h5 := (h4 (mem_ball_zero_iff.2 hqR)).2
    rw [mem_preimage, Φ.left_inv hq] at h5
    by_contra h6
    exact h5 ⟨q, fun h7 => h6 (interior_subset h7), rfl⟩
  have hκc {z : ℂ} (hz : ‖z‖ < R₁) (hzH : 0 ≤ (z + x₀).im) : toComplex (c (κ z)) = z + x₀ := by
    rw [c.right_inv (hκV z hz).1, toComplex_ofComplex hzH]
  have hR : 0 < min R₀ (min R₁ R₂) := by positivity
  refine ⟨H, min R₀ (min R₁ R₂), Φ, κ, hR, ?_, hpΦ, h0, hΦJ⟩
  have hz {z : ℂ} (hz : z ∈ H ∩ ball 0 (min R₀ (min R₁ R₂))) :
      ‖z‖ < R₀ ∧ ‖z‖ < R₁ ∧ ‖z‖ < R₂ ∧ 0 ≤ (z + x₀).im := by
    have h1 := mem_ball_zero_iff.1 hz.2
    simp only [lt_min_iff] at h1
    exact ⟨h1.1, h1.2.1, h1.2.2, (hHR z h1.1).1.1 hz.1⟩
  have hqV {q : S} (hq : q ∈ axisDisc Φ u (min R₀ (min R₁ R₂))) : q ∈ V :=
    hR₂V.2 q hq.1 (hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨hH, hΦ, hΦ',
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hR₂V.1, ?_,
    fun z hzR => ?_, fun q hq => ?_, fun z hzR => ?_, fun q hq v => ?_, fun x hx hxR => ?_⟩
  · refine contMDiffOn_symm_symm (Θ := (Homeomorph.subRight x₀).toOpenPartialHomeomorph)
      (IsManifold.subset_maximalAtlas hca) (contDiff_id.add contDiff_const).contDiffOn
      (subset_univ _) (fun z => ⟨fun h => ⟨mem_ball_zero_iff.1 h.2, (hz h).2.2.2⟩, fun h => ?_⟩)
      fun z h => (hκV z (hz h).2.1).1
    exact ⟨(hHR z (h.1.trans_le (min_le_left _ _))).1.2 h.2, mem_ball_zero_iff.2 h.1⟩
  · obtain ⟨-, h1, -, h2⟩ := hz hzR
    have h3 := (hκV z h1).2
    rw [← Φ.left_inv h3.2.1, h3.2.2, hκc h1 h2, add_sub_cancel_right]
  · obtain ⟨h1, -, h2⟩ := hqV hq
    have h3 : toComplex (c q) - x₀ ∈ ball 0 (min R₀ (min R₁ R₂)) := by
      have h4 := hq.2
      rw [h2] at h4
      simpa [Prod.norm_def] using h4
    refine ⟨toComplex (c q) - x₀, ⟨(hHR _ ((mem_ball_zero_iff.1 h3).trans_le
      (min_le_left _ _))).1.2 ?_, h3⟩, ?_⟩
    · rw [sub_add_cancel]
      exact (c q).2
    · simp only [κ, sub_add_cancel, ofComplex_toComplex, c.left_inv h1]
  · obtain ⟨h0, h1, -, h2⟩ := hz hzR
    rw [← Double.im_toComplex_eq_zero hca (hκV z h1).2.1, hκc h1 h2, (hHR z h0).2]
  · have h1 : lineCoord Φ u =ᶠ[𝓝 q] fun q => planeEquiv (extChartAt (𝓡∂ 2) p q) - x₀ := by
      filter_upwards [(isOpen_axisDisc hu.continuous _).mem_nhds hq] with q hq
      exact congrArg Prod.fst (hqV hq).2.2
    have hqc := (hqV hq).1
    have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) p) q
        (tangentCoordChange (𝓡∂ 2) q p q) := by
      have h3 := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) hqc).hasMFDerivAt
      rwa [mfderiv_extChartAt_eq_tangentCoordChange hqc] at h3
    have h4 (v) : axisDeriv Φ u q v = planeEquiv (tangentCoordChange (𝓡∂ 2) q p q v) :=
      DFunLike.congr_fun (((planeEquiv.hasFDerivAt.sub_const x₀).hasMFDerivAt.comp q
        h2).congr_of_eventuallyEq h1).mfderiv v
    rw [h4, h4, tangentCoordChange_turn (mem_extChartAt_source q) (by rwa [extChartAt_source]),
      planeEquiv_turn]
  · exact (hΦi x hx).trans (and_congr_left' hHb)

end Existence

end BareCurves
