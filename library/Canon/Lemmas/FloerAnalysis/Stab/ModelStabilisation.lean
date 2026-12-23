/-
The model is a stabilisation.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FloerAnalysis.Stab.SquareStretch
import Canon.Lemmas.FloerAnalysis.Stab.StabilisationAt
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian

/-!
# The model is a stabilisation

Outside the unit disc about the point of the connected sum the old surface enters the model by
its piece.  The punctured disc goes onto the torus without the two circles and a small disc: in
the reciprocal coordinate this is the outside of a small disc in the plane, and the plane is the
open square, stretched.  The two maps agree on the overlap.

## Main definitions

* `FloerAnalysis.Stab.neckMap`: the punctured disc into the torus piece.

## Main results

* `FloerAnalysis.Stab.det_mfderiv_pos`: biholomorphisms preserve the orientation.
* `FloerAnalysis.Stab.exists_glue`: two partial homeomorphisms glued to one.
* `FloerAnalysis.Stab.isStabilisation_modelDiagram`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

section Glue

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two partial homeomorphisms that agree where both are defined, and whose common values come
from common points, are restrictions of one. -/
theorem exists_glue (e₁ e₂ : OpenPartialHomeomorph X Y)
    (heq : EqOn e₁ e₂ (e₁.source ∩ e₂.source))
    (hinj : ∀ x ∈ e₁.source, ∀ y ∈ e₂.source, e₁ x = e₂ y → x = y) :
    ∃ f : OpenPartialHomeomorph X Y, f.source = e₁.source ∪ e₂.source ∧
      f.target = e₁.target ∪ e₂.target ∧ EqOn f e₁ e₁.source ∧ EqOn f e₂ e₂.source ∧
      EqOn f.symm e₁.symm e₁.target ∧ EqOn f.symm e₂.symm e₂.target := by
  classical
  have hsymm : EqOn e₁.symm e₂.symm (e₁.target ∩ e₂.target) := fun y hy =>
    hinj _ (e₁.map_target hy.1) _ (e₂.map_target hy.2)
      ((e₁.right_inv hy.1).trans (e₂.right_inv hy.2).symm)
  set F : X → Y := fun x => if x ∈ e₁.source then e₁ x else e₂ x with hF
  set G : Y → X := fun y => if y ∈ e₁.target then e₁.symm y else e₂.symm y with hG
  have hF₁ : EqOn F e₁ e₁.source := fun x hx => if_pos hx
  have hF₂ : EqOn F e₂ e₂.source := fun x hx => by
    by_cases h : x ∈ e₁.source
    · exact (hF₁ h).trans (heq ⟨h, hx⟩)
    · exact if_neg h
  have hG₁ : EqOn G e₁.symm e₁.target := fun y hy => if_pos hy
  have hG₂ : EqOn G e₂.symm e₂.target := fun y hy => by
    by_cases h : y ∈ e₁.target
    · exact (hG₁ h).trans (hsymm ⟨h, hy⟩)
    · exact if_neg h
  exact ⟨{
    toFun := F
    invFun := G
    source := e₁.source ∪ e₂.source
    target := e₁.target ∪ e₂.target
    map_source' := fun x hx => hx.elim (fun h => Or.inl (hF₁ h ▸ e₁.map_source h))
      fun h => Or.inr (hF₂ h ▸ e₂.map_source h)
    map_target' := fun y hy => hy.elim (fun h => Or.inl (hG₁ h ▸ e₁.map_target h))
      fun h => Or.inr (hG₂ h ▸ e₂.map_target h)
    left_inv' := fun x hx => hx.elim
      (fun h => by rw [hF₁ h, hG₁ (e₁.map_source h), e₁.left_inv h])
      fun h => by rw [hF₂ h, hG₂ (e₂.map_source h), e₂.left_inv h]
    right_inv' := fun y hy => hy.elim
      (fun h => by rw [hG₁ h, hF₁ (e₁.map_target h), e₁.right_inv h])
      fun h => by rw [hG₂ h, hF₂ (e₂.map_target h), e₂.right_inv h]
    open_source := e₁.open_source.union e₂.open_source
    open_target := e₁.open_target.union e₂.open_target
    continuousOn_toFun := (e₁.continuousOn.congr hF₁).union_of_isOpen (e₂.continuousOn.congr hF₂)
      e₁.open_source e₂.open_source
    continuousOn_invFun := (e₁.continuousOn_symm.congr hG₁).union_of_isOpen
      (e₂.continuousOn_symm.congr hG₂) e₁.open_target e₂.open_target },
    rfl, rfl, hF₁, hF₂, hG₁, hG₂⟩

end Glue

section Orientation

variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- A biholomorphism preserves the orientation. -/
theorem det_mfderiv_pos (e : OpenPartialHomeomorph Y Z)
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (he' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) {x : Y} (hx : x ∈ e.source) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := by
  have hd := ((he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  have hd' := ((he'.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt
    (by simp))
  set A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) e x
  have hA : A 1 ≠ 0 := by
    intro h0
    have hid : mfderiv 𝓘(ℂ) 𝓘(ℂ) (e.symm ∘ e) x = ContinuousLinearMap.id ℂ ℂ := by
      rw [(Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx)
        (fun y hy => e.left_inv hy) : e.symm ∘ e =ᶠ[𝓝 x] id).mfderiv_eq, mfderiv_id]
      rfl
    rw [mfderiv_comp x hd' hd] at hid
    have key : ∀ B : ℂ →L[ℂ] ℂ, B.comp A = ContinuousLinearMap.id ℂ ℂ → False := fun B hB => by
      have := DFunLike.congr_fun hB 1
      simp [h0] at this
    exact key _ hid
  have hr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x (A.restrictScalars ℝ) :=
    ⟨hd.hasMFDerivAt.1, hd.hasMFDerivAt.2.restrictScalars ℝ⟩
  rw [hr.mfderiv]
  exact det_restrictScalars_pos A hA

end Orientation

/-- The reciprocal, off the origin. -/
def reciprocal : OpenPartialHomeomorph ℂ ℂ where
  toFun z := z⁻¹
  invFun z := z⁻¹
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' _ h := inv_ne_zero h
  map_target' _ h := inv_ne_zero h
  left_inv' z _ := inv_inv z
  right_inv' z _ := inv_inv z
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_inv₀
  continuousOn_invFun := continuousOn_inv₀

/-- The torus without the two circles, as the square of side `8 π`. -/
def torusSquare : OpenPartialHomeomorph AngleTorus ℂ :=
  chartAt ℂ torusCenter ≫ₕ (Homeomorph.mulLeft₀ (4 : ℂ) (by norm_num)).toOpenPartialHomeomorph

/-- The square coordinate extends the coordinate at the puncture. -/
theorem torusSquare_eq_torusCoord {y : AngleTorus}
    (hy : y ∈ (torusCoordinates.coord 0).source) :
    y ∈ torusSquare.source ∧ torusSquare y = torusCoordinates.coord 0 y :=
  ⟨⟨((mem_scaledChart_source _ 0 _ y).1 hy).1, mem_univ _⟩,
    (congrArg (4 * ·) (sub_zero (chartAt ℂ torusCenter y))).symm⟩

/-- The square coordinate is defined off the two circles. -/
theorem torusSquare_source :
    torusSquare.source = (range torusLower ∪ range torusUpper)ᶜ := by
  have key : ∀ u : Circle, ((u / Circle.exp Real.pi : Circle) : ℂ) ∈ Complex.slitPlane ↔ u ≠ 1 := by
    intro u
    rw [Circle.coe_div, Circle.coe_exp, Complex.exp_pi_mul_I, div_neg, div_one,
      Complex.mem_slitPlane_iff]
    constructor
    · rintro h rfl
      norm_num at h
    · intro hu
      by_contra h
      rw [not_or, not_lt, not_ne_iff] at h
      simp only [Complex.neg_re, Complex.neg_im, Left.neg_nonpos_iff, neg_eq_zero] at h
      refine hu (Circle.ext (Complex.ext ?_ h.2))
      have h1 := Circle.normSq_coe u
      rw [Complex.normSq_apply, h.2] at h1
      simp only [Circle.coe_one, Complex.one_re]
      nlinarith [h.1]
  ext q
  show (q ∈ (chartAt ℂ torusCenter).source ∧ _) ↔ _
  simp only [mem_compl_iff, mem_union, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨fun ⟨t, ht⟩ => (key _).1 h2 (congrArg Prod.snd ht).symm,
      fun ⟨t, ht⟩ => (key _).1 h1 (congrArg Prod.fst ht).symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(key _).2 fun h => h2 ⟨q.2, Prod.ext h.symm rfl⟩,
      (key _).2 fun h => h1 ⟨q.1, Prod.ext rfl h.symm⟩⟩, mem_univ _⟩

/-- The image of the square coordinate is the square. -/
theorem torusSquare_target : torusSquare.target = stretchPlane.source := by
  ext w
  show w ∈ univ ∧ (4 : ℂ)⁻¹ * w ∈ (chartAt ℂ torusCenter).target ↔ _
  rw [mem_stretchPlane_source]
  have hre : ((4 : ℂ)⁻¹ * w).re = w.re / 4 := by
    rw [show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; ring
  have him : ((4 : ℂ)⁻¹ * w).im = w.im / 4 := by
    rw [show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]; ring
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    change -Real.pi < ((4 : ℂ)⁻¹ * w).re at h1
    change ((4 : ℂ)⁻¹ * w).re < Real.pi at h2
    change -Real.pi < ((4 : ℂ)⁻¹ * w).im at h3
    change ((4 : ℂ)⁻¹ * w).im < Real.pi at h4
    rw [hre] at h1 h2
    rw [him] at h3 h4
    exact ⟨abs_lt.2 ⟨by rw [halfSide]; linarith, by rw [halfSide]; linarith⟩,
      abs_lt.2 ⟨by rw [halfSide]; linarith, by rw [halfSide]; linarith⟩⟩
  · rintro ⟨h1, h2⟩
    rw [halfSide, abs_lt] at h1 h2
    refine ⟨mem_univ _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show -Real.pi < ((4 : ℂ)⁻¹ * w).re; rw [hre]; linarith
    · show ((4 : ℂ)⁻¹ * w).re < Real.pi; rw [hre]; linarith
    · show -Real.pi < ((4 : ℂ)⁻¹ * w).im; rw [him]; linarith
    · show ((4 : ℂ)⁻¹ * w).im < Real.pi; rw [him]; linarith

/-- The square coordinate is holomorphic both ways. -/
theorem contMDiffOn_torusSquare :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω torusSquare torusSquare.source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω torusSquare.symm torusSquare.target := by
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) torusCenter
  exact ⟨(contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hm).mono inter_subset_left),
    (contMDiffOn_symm_of_mem_maximalAtlas hm).comp
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun _ hz => hz.2⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- The reciprocal of the coordinate at the point of the connected sum. -/
def reciprocalCoord : OpenPartialHomeomorph X ℂ := c.coord 0 ≫ₕ reciprocal

/-- The plane as the torus piece without the two circles. -/
def squarePiece : OpenPartialHomeomorph ℂ (ModelSurface c) := torusSquare.symm ≫ₕ newMap c

/-- The punctured disc into the torus piece of the model. -/
def neckMap : OpenPartialHomeomorph X (ModelSurface c) :=
  reciprocalCoord c ≫ₕ (stretchPlane.symm ≫ₕ squarePiece c)

omit [RiemannSurface X] in
/-- The reciprocal coordinate is holomorphic both ways. -/
theorem contMDiffOn_reciprocalCoord :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (reciprocalCoord c) (reciprocalCoord c).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (reciprocalCoord c).symm (reciprocalCoord c).target :=
  ⟨(contDiffOn_inv ℂ).contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas (c.coord_mem 0)).mono inter_subset_left) fun _ hx => hx.2,
    (contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0)).comp
      ((contDiffOn_inv ℂ).contMDiffOn.mono inter_subset_left) fun _ hx => hx.2⟩

/-- The plane enters the torus piece holomorphically both ways. -/
theorem contMDiffOn_squarePiece :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (squarePiece c) (squarePiece c).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (squarePiece c).symm (squarePiece c).target :=
  ⟨(contMDiffOn_newMap c).1.comp (contMDiffOn_torusSquare.2.mono inter_subset_left)
      fun _ hx => hx.2,
    contMDiffOn_torusSquare.1.comp ((contMDiffOn_newMap c).2.mono inter_subset_left)
      fun _ hx => hx.2⟩

/-- The punctured disc goes smoothly both ways into the model, preserving the orientation. -/
theorem smooth_neckMap :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (neckMap c) (neckMap c).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (neckMap c).symm (neckMap c).target ∧
      IsOrientationPreservingOn (neckMap c) (neckMap c).source := by
  obtain ⟨hK, hK'⟩ := contMDiffOn_reciprocalCoord c
  obtain ⟨hL, hL'⟩ := contMDiffOn_squarePiece c
  have hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ stretchPlane.symm univ := fun w _ =>
    (stretchPlane_symm_deriv w).1.contMDiffAt.contMDiffWithinAt
  refine ⟨(contMDiffOn_real hL).comp (hP.comp ((contMDiffOn_real hK).mono inter_subset_left)
      fun _ _ => mem_univ _) fun _ hx => hx.2.2,
    (contMDiffOn_real hK').comp ((contDiffOn_stretchPlane.contMDiffOn.comp
      ((contMDiffOn_real hL').mono (inter_subset_left.trans inter_subset_left))
        fun _ hx => hx.1.2)) fun _ hx => hx.2, fun x hx => ?_⟩
  have hxK : x ∈ (reciprocalCoord c).source := hx.1
  obtain ⟨-, L, hL0, hdL⟩ := stretchPlane_symm_deriv (reciprocalCoord c x)
  have hmK := ((contMDiffOn_real hK).contMDiffAt
    ((reciprocalCoord c).open_source.mem_nhds hxK)).mdifferentiableAt (by simp)
  have hmP := hdL.differentiableAt.mdifferentiableAt
  have hmL := ((contMDiffOn_real hL).contMDiffAt
    ((squarePiece c).open_source.mem_nhds hx.2.2)).mdifferentiableAt (by simp)
  exact (mul_pos (det_mfderiv_pos _ hL hL' hx.2.2) ((mul_pos
      (by rw [mfderiv_eq_fderiv, hdL.fderiv]; exact hL0) (det_mfderiv_pos _ hK hK' hxK)).trans_eq
        (det_mfderiv_comp hmP hmK).symm)).trans_eq
    (det_mfderiv_comp (g := squarePiece c) (f := stretchPlane.symm ∘ reciprocalCoord c)
      hmL (hmP.comp x hmK)).symm

variable (hc : (c.coord 0).target = ball 0 4)

omit [RiemannSurface X] in
include hc in
/-- The stretched inverse of a point outside the small disc is a point of the torus piece. -/
theorem torusSquare_symm_mem {u : ℂ} (hu : 1 / 4 < ‖u‖) :
    torusSquare.symm (stretchPlane.symm u) ∈ (newMap c).source := by
  have hw : stretchPlane.symm u ∈ torusSquare.target := by
    rw [torusSquare_target]; exact stretchPlane.map_target (stretchPlane_target ▸ mem_univ u)
  rw [newMap_source c hc]
  rintro ⟨v, hv, he⟩
  have hv4 : v ∈ (torusCoordinates.coord 0).target := by
    rw [torusCoordinates_target]; exact closedBall_subset_ball (by norm_num) hv
  obtain ⟨-, h2⟩ := torusSquare_eq_torusCoord ((torusCoordinates.coord 0).map_target hv4)
  rw [(torusCoordinates.coord 0).right_inv hv4, he, torusSquare.right_inv hw] at h2
  rw [mem_closedBall_zero_iff] at hv
  have := (stretchPlane_eq_self (w := v) (by linarith)).2.1
  rw [← h2, stretchPlane.right_inv (stretchPlane_target ▸ mem_univ u), h2] at this
  rw [this] at hu
  linarith

omit [RiemannSurface X] in
include hc in
/-- The domain of the neck map: the punctured disc of radius four. -/
theorem neckMap_source : (neckMap c).source = (c.coord 0).source \ {c.point 0} := by
  ext x
  refine ⟨fun hx => ⟨hx.1.1, fun h => hx.1.2 ?_⟩, fun hx => ?_⟩
  · rw [mem_singleton_iff] at h
    exact mem_singleton_iff.2 (h ▸ c.coord_point 0)
  · have h0 : c.coord 0 x ≠ 0 := fun h => hx.2 ((c.coord 0).injOn hx.1 (c.point_mem 0)
      (h.trans (c.coord_point 0).symm))
    have h4 : ‖c.coord 0 x‖ < 4 := mem_ball_zero_iff.1 (hc ▸ (c.coord 0).map_source hx.1)
    have hu : 1 / 4 < ‖(c.coord 0 x)⁻¹‖ := by
      rw [norm_inv, one_div]
      exact (inv_lt_inv₀ (by norm_num) (norm_pos_iff.2 h0)).2 h4
    refine ⟨⟨hx.1, h0⟩, ?_, ?_, torusSquare_symm_mem c hc hu⟩
    · exact stretchPlane_target ▸ mem_univ _
    · show stretchPlane.symm _ ∈ torusSquare.target
      rw [torusSquare_target]
      exact stretchPlane.map_target (stretchPlane_target ▸ mem_univ _)

include hc in
/-- Off the unit disc the neck map is the old piece. -/
theorem neckMap_eq_oldMap {x : X} (hx : x ∈ (c.coord 0).source) (h1 : 1 < ‖c.coord 0 x‖) :
    neckMap c x = oldMap c x := by
  have hu : ‖(c.coord 0 x)⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ h1.le
  have hxo : x ∈ (oldMap c).source := by
    rw [oldMap_source]
    rintro ⟨v, hv, rfl⟩
    rw [(c.coord 0).right_inv (hc ▸ closedBall_subset_ball (by norm_num) hv)] at h1
    rw [mem_closedBall_zero_iff] at hv
    linarith
  have hut : (c.coord 0 x)⁻¹ ∈ (torusCoordinates.coord 0).target := by
    rw [torusCoordinates_target, mem_ball_zero_iff]; linarith
  rw [oldMap_eq_newMap c hxo hx]
  show newMap c (torusSquare.symm (stretchPlane.symm (c.coord 0 x)⁻¹)) = _
  rw [(stretchPlane_eq_self hu).2.2]
  obtain ⟨hs, he⟩ := torusSquare_eq_torusCoord ((torusCoordinates.coord 0).map_target hut)
  rw [(torusCoordinates.coord 0).right_inv hut] at he
  conv_lhs => rw [← he, torusSquare.left_inv hs]

/-- A value of the neck map in the old piece off the unit disc has the same preimage there. -/
theorem eq_of_oldMap_eq_neckMap {x y : X} (hx : x ∉ (c.coord 0).symm '' closedBall 0 1)
    (hy : y ∈ (neckMap c).source) (h : oldMap c x = neckMap c y) : x = y := by
  have hxo : x ∈ (oldMap c).source := by
    rw [oldMap_source]
    exact fun h' => hx (image_mono (closedBall_subset_closedBall (by norm_num)) h')
  obtain ⟨⟨hyc, hy0⟩, -, hyt, hyn⟩ := hy
  obtain ⟨hxc, hx0, hw, hwv⟩ := coord_of_oldMap_eq_newMap c hxo hyn h
  have hx1 : 1 < ‖c.coord 0 x‖ := not_le.1 fun hle =>
    hx ⟨_, mem_closedBall_zero_iff.2 hle, (c.coord 0).left_inv hxc⟩
  obtain ⟨-, he⟩ := torusSquare_eq_torusCoord hw
  rw [hwv] at he
  change torusSquare (torusSquare.symm (stretchPlane.symm (c.coord 0 y)⁻¹)) = _ at he
  rw [torusSquare.right_inv (x := stretchPlane.symm (c.coord 0 y)⁻¹) hyt] at he
  have hu : ‖(c.coord 0 x)⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ hx1.le
  have h2 := congrArg stretchPlane he
  change stretchPlane (stretchPlane.symm (c.coord 0 y)⁻¹) = _ at h2
  rw [stretchPlane.right_inv (stretchPlane_target ▸ mem_univ _),
    (stretchPlane_eq_self hu).2.1] at h2
  exact (c.coord 0).injOn hxc hyc (inv_injective h2).symm

omit [RiemannSurface X] in
include hc in
/-- A point of the torus piece off the two circles is a value of the neck map. -/
theorem mem_neckMap_target {q : ModelSurface c} (hq : q ∈ (newMap c).target)
    (hl : q ∉ newMap c '' range torusLower) (hu : q ∉ newMap c '' range torusUpper) :
    q ∈ (neckMap c).target := by
  set y := (newMap c).symm q with hy
  have hys : y ∈ (newMap c).source := (newMap c).map_target hq
  have hyT : y ∈ torusSquare.source := by
    rw [torusSquare_source]
    rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact hl ⟨y, ⟨t, ht⟩, (newMap c).right_inv hq⟩
    · exact hu ⟨y, ⟨t, ht⟩, (newMap c).right_inv hq⟩
  set w := torusSquare y with hw
  have hwS : w ∈ stretchPlane.source := torusSquare_target ▸ torusSquare.map_source hyT
  have hgt : 1 / 4 < ‖stretchPlane w‖ := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨hsw, hfix, -⟩ := stretchPlane_eq_self (w := stretchPlane w) (by linarith)
    have hww : stretchPlane w = w := stretchPlane.injOn hsw hwS hfix
    rw [hww] at hle
    have hwt : w ∈ (torusCoordinates.coord 0).target := by
      rw [torusCoordinates_target, mem_ball_zero_iff]; linarith
    obtain ⟨hs, he⟩ := torusSquare_eq_torusCoord ((torusCoordinates.coord 0).map_target hwt)
    rw [(torusCoordinates.coord 0).right_inv hwt] at he
    have hyeq := torusSquare.injOn hs hyT (he.trans hw)
    rw [newMap_source c hc] at hys
    exact hys ⟨w, mem_closedBall_zero_iff.2 hle, hyeq⟩
  have h0 : stretchPlane w ≠ 0 := fun h => by rw [h, norm_zero] at hgt; linarith
  refine ⟨⟨⟨hq, hyT⟩, hwS⟩, h0, ?_⟩
  show (stretchPlane w)⁻¹ ∈ (c.coord 0).target
  rw [hc, mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num), ← one_div]
  exact hgt

omit [RiemannSurface X] in
include hc in
/-- The neck map lands off the two circles. -/
theorem neckMap_target_subset : (neckMap c).target ⊆
    (newMap c '' range torusLower ∪ newMap c '' range torusUpper)ᶜ := by
  rintro q ⟨⟨⟨hq, hyT⟩, -⟩, -⟩
  change (newMap c).symm q ∈ torusSquare.source at hyT
  rw [torusSquare_source] at hyT
  have hsrc : ∀ y, y ∈ range torusLower ∪ range torusUpper → y ∈ (newMap c).source := fun y hy => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates fun h' => hy.elim
      (fun h => Set.disjoint_left.1 disjoint_torusCoord_source.1 h' h)
      fun h => Set.disjoint_left.1 disjoint_torusCoord_source.2 h' h
  rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · rw [(newMap c).left_inv (hsrc y (Or.inl hy))] at hyT
    exact hyT (Or.inl hy)
  · rw [(newMap c).left_inv (hsrc y (Or.inr hy))] at hyT
    exact hyT (Or.inr hy)

include hc in
/-- The surface without the point of the connected sum is diffeomorphic, preserving the
orientation, to the model without the two circles of the torus, by a map which is the old piece
off the unit disc at the point. -/
theorem exists_stabilisation_map :
    ∃ f : OpenPartialHomeomorph X (ModelSurface c),
      f.source = {c.point 0}ᶜ ∧
      f.target = (newMap c '' range torusLower ∪ newMap c '' range torusUpper)ᶜ ∧
      EqOn f (oldMap c) ((c.coord 0).symm '' closedBall 0 1)ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
      IsOrientationPreservingOn f f.source := by
  set K := (c.coord 0).symm '' closedBall 0 1 with hKdef
  have hKc : IsClosed K := isClosed_symm_image_closedBall c 0
  set O := (oldMap c).restrOpen Kᶜ hKc.isOpen_compl with hOdef
  have hO1 : ∀ x, x ∈ O.source ↔ x ∉ K := fun x => by
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [oldMap_source]
    exact fun h' => h (image_mono (closedBall_subset_closedBall (by norm_num)) h')
  have hKs : ∀ x ∈ K, x ∈ (c.coord 0).source := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := hx
    exact (c.coord 0).map_target (c.closedBall_subset 0 hv)
  have hp : c.point 0 ∈ K :=
    ⟨0, mem_closedBall_self zero_le_one, by
      rw [← c.coord_point 0, (c.coord 0).left_inv (c.point_mem 0)]⟩
  obtain ⟨hG, hG', hGo⟩ := smooth_neckMap c
  obtain ⟨f, hsrc, htgt, hf1, hf2, hf1', hf2'⟩ := exists_glue O (neckMap c)
    (fun x hx => by
      rw [neckMap_source c hc] at hx
      refine (neckMap_eq_oldMap c hc hx.2.1 (not_le.1 fun hle => ?_)).symm
      exact (hO1 x).1 hx.1 ⟨_, mem_closedBall_zero_iff.2 hle, (c.coord 0).left_inv hx.2.1⟩)
    fun x hx y hy h => eq_of_oldMap_eq_neckMap c ((hO1 x).1 hx) hy h
  have hsrc' : f.source = {c.point 0}ᶜ := by
    rw [hsrc, neckMap_source c hc]
    ext x
    constructor
    · rintro (h | h) rfl
      exacts [(hO1 _).1 h hp, h.2 rfl]
    · intro hx
      by_cases hK : x ∈ K
      exacts [Or.inr ⟨hKs x hK, hx⟩, Or.inl ((hO1 x).2 hK)]
  refine ⟨f, hsrc', ?_, fun x hx => hf1 ((hO1 x).2 hx), ?_, ?_, ?_⟩
  · rw [htgt]
    refine subset_antisymm (union_subset ?_ (neckMap_target_subset c hc)) fun q hq => ?_
    · rintro q ⟨hqo, -⟩ (h | h)
      · exact oldMap_notMem_newMap_image c ((oldMap c).map_target hqo)
          disjoint_torusCoord_source.1 hc (by rwa [(oldMap c).right_inv hqo])
      · exact oldMap_notMem_newMap_image c ((oldMap c).map_target hqo)
          disjoint_torusCoord_source.2 hc (by rwa [(oldMap c).right_inv hqo])
    · simp only [mem_compl_iff, mem_union, not_or] at hq
      by_cases hn : q ∈ (newMap c).target
      · exact Or.inr (mem_neckMap_target c hc hn hq.1 hq.2)
      · have ho := (mem_oldMap_target_or c q).resolve_right hn
        refine Or.inl ⟨ho, fun h => hn ?_⟩
        have := oldMap_mem_newMap_target c ((oldMap c).map_target ho) (hKs _ h)
        rwa [(oldMap c).right_inv ho] at this
  · rw [hsrc]
    exact (((contMDiffOn_real (contMDiffOn_oldMap c).1).mono inter_subset_left).congr
      hf1).union_of_isOpen (hG.congr hf2) O.open_source (neckMap c).open_source
  · rw [htgt]
    exact (((contMDiffOn_real (contMDiffOn_oldMap c).2).mono inter_subset_left).congr
      hf1').union_of_isOpen (hG'.congr hf2') O.open_target (neckMap c).open_target
  · rw [hsrc]
    rintro x (hx | hx)
    · rw [(Filter.eventuallyEq_of_mem (O.open_source.mem_nhds hx) hf1).mfderiv_eq]
      exact det_mfderiv_pos _ (contMDiffOn_oldMap c).1 (contMDiffOn_oldMap c).2 hx.1
    · rw [(Filter.eventuallyEq_of_mem ((neckMap c).open_source.mem_nhds hx) hf2).mfderiv_eq]
      exact hGo x hx

/-- The model has a map forming the connected sum that is the old map off the disc. -/
theorem exists_isStabilisationMap_modelDiagram (D : PointedDiagram)
    (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) :
    ∃ f, PointedDiagram.IsStabilisationMap D (modelDiagram D c hc hdis) (c.point 0) f ∧
      EqOn f (oldMap c) (c.coord 0).sourceᶜ := by
  obtain ⟨f, hsrc, htgt, hold', hf, hf', hor⟩ := exists_stabilisation_map c hc
  have hold : EqOn f (oldMap c) (c.coord 0).sourceᶜ := hold'.mono <| compl_subset_compl.2 <| by
    rintro _ ⟨v, hv, rfl⟩
    exact (c.coord 0).map_target (c.closedBall_subset 0 hv)
  obtain ⟨hl, hu, hw⟩ := notMem_coord_source D c hdis
  refine ⟨f, ⟨Fin.last _, Fin.last _, newMap c (AngleTorus.mk 1 1), ?_, ?_, hsrc, ?_,
    hf, hf', hor, ?_, ?_⟩, hold⟩
  · rintro (h | ⟨m, hm⟩)
    · exact Set.disjoint_left.1 hdis (c.point_mem 0) (Or.inl h)
    · exact Set.disjoint_left.1 hdis (c.point_mem 0) (Or.inr ⟨m, hm⟩)
  · show range (modelCircles D c D.lower torusLower (Fin.last _)) ∩
      range (modelCircles D c D.upper torusUpper (Fin.last _)) = _
    simp only [modelCircles, Fin.snoc_last]
    ext q
    constructor
    · rintro ⟨⟨s, rfl⟩, t, ht⟩
      have hs : ∀ y, y ∉ (torusCoordinates.coord 0).source → y ∈ (newMap c).source := fun y hy => by
        rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates hy
      have he := (newMap c).injOn (hs _ (mk_notMem_torusCoord_source t).2)
        (hs _ (mk_notMem_torusCoord_source s).1) ht
      have : s = 1 := (congrArg Prod.fst he).symm
      subst this
      rfl
    · rintro rfl
      exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
  · show f.target = (range (modelCircles D c D.lower torusLower (Fin.last _)) ∪
      range (modelCircles D c D.upper torusUpper (Fin.last _)))ᶜ
    simp only [modelCircles, Fin.snoc_last, range_comp]
    exact htgt
  · show range (range ∘ modelCircles D c D.lower torusLower) =
      insert (range (modelCircles D c D.lower torusLower (Fin.last _)))
        (range fun i => range (f ∘ D.lower i))
    ext s
    simp only [mem_range, Function.comp_apply, Fin.exists_fin_succ', modelCircles,
      Fin.snoc_castSucc, Fin.snoc_last, mem_insert_iff]
    have he : ∀ i, oldMap c ∘ D.lower i = f ∘ D.lower i := fun i =>
      funext fun t => (hold (hl i t)).symm
    simp only [he]
    exact ⟨fun h => h.elim Or.inr fun h => Or.inl h.symm,
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩
  · show range (range ∘ modelCircles D c D.upper torusUpper) =
      insert (range (modelCircles D c D.upper torusUpper (Fin.last _)))
        (range fun i => range (f ∘ D.upper i))
    ext s
    simp only [mem_range, Function.comp_apply, Fin.exists_fin_succ', modelCircles,
      Fin.snoc_castSucc, Fin.snoc_last, mem_insert_iff]
    have he : ∀ i, oldMap c ∘ D.upper i = f ∘ D.upper i := fun i =>
      funext fun t => (hold (hu i t)).symm
    simp only [he]
    exact ⟨fun h => h.elim Or.inr fun h => Or.inl h.symm,
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

/-- **The model is a stabilisation** at the point of its coordinate. -/
theorem isStabilisation_modelDiagram (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    {z : Set D.Surface} (hz : Disjoint (c.coord 0).source z) :
    PointedDiagram.IsStabilisationAt D z (modelDiagram D c hc hdis) (oldMap c '' z)
      (c.point 0) := by
  obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram D c hc hdis
  obtain ⟨-, -, hw⟩ := notMem_coord_source D c hdis
  refine (PointedDiagram.isStabilisationAt_iff _ _ _ _).2
    ⟨f, hf, fun h => Set.disjoint_left.1 hz (c.point_mem 0) h, ?_,
      EqOn.image_eq fun x hx => hold fun h => Set.disjoint_left.1 hz h hx⟩
  show f '' range D.w = range (oldMap c ∘ D.w)
  rw [range_comp (oldMap c) D.w]
  exact EqOn.image_eq fun x hx => by
    obtain ⟨m, rfl⟩ := hx
    exact hold (hw m)

end FloerAnalysis.Stab
