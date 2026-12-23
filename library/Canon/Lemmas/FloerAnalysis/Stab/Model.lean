/-
The standard model of a stabilised surface: a surface sewn to the torus of two angles.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SewingType
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Lemmas.RiemannSurface.Sewing.Holomorphic
import Canon.Lemmas.Surface.TorusType
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The standard model of a stabilised surface

A Riemann surface `X` with a coordinate at a point is sewn to the torus of two angles with the
coordinate `4 (z - π - iπ)` at the point opposite to the origin, both coordinates having the disc
of radius four as their image.  The two circles `Im = 0` and `Re = 0` of the torus miss the chart
at the puncture, so they are curves of the sewn surface, and they meet once.  Both pieces keep
their complex structure, and their charts are charts of the sewn surface.

## Main definitions

* `FloerAnalysis.Stab.torusCoordinates`, `FloerAnalysis.Stab.ModelSurface`: the coordinate of the
  torus and the sewn surface.
* `FloerAnalysis.Stab.oldMap`, `FloerAnalysis.Stab.newMap`: the two pieces in it.

## Main results

* `FloerAnalysis.Stab.exists_coordinates`: coordinates inside a given open set.
* `FloerAnalysis.Stab.oldMap_source`, `FloerAnalysis.Stab.newMap_source`: the pieces are the two
  surfaces without closed discs of radius `1/4`.
* `FloerAnalysis.Stab.chartAt_oldMap`, `FloerAnalysis.Stab.chartAt_newMap`: charts are unchanged.
* `FloerAnalysis.Stab.isOfType_modelSurface`: the genus grows by one.
-/

open Set Metric Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The chart `e` followed by `z ↦ k (z - e₀)` and cut down to the disc of radius `4`. -/
def scaledChart (e : OpenPartialHomeomorph X ℂ) (e₀ : ℂ) {k : ℂ} (hk : k ≠ 0) :
    OpenPartialHomeomorph X ℂ :=
  e ≫ₕ ((Homeomorph.subRight e₀).trans (Homeomorph.mulLeft₀ k hk)).toOpenPartialHomeomorph ≫ₕ
    OpenPartialHomeomorph.ofSet (ball 0 4) isOpen_ball

omit [RiemannSurface X] [ChartedSpace ℂ X] in
/-- The value of a scaled chart. -/
theorem scaledChart_apply (e : OpenPartialHomeomorph X ℂ) (e₀ : ℂ) {k : ℂ} (hk : k ≠ 0) (x : X) :
    scaledChart e e₀ hk x = k * (e x - e₀) := rfl

omit [RiemannSurface X] [ChartedSpace ℂ X] in
/-- The domain of a scaled chart. -/
theorem mem_scaledChart_source (e : OpenPartialHomeomorph X ℂ) (e₀ : ℂ) {k : ℂ} (hk : k ≠ 0)
    (x : X) : x ∈ (scaledChart e e₀ hk).source ↔ x ∈ e.source ∧ ‖k * (e x - e₀)‖ < 4 := by
  simp [scaledChart]

omit [RiemannSurface X] [ChartedSpace ℂ X] in
/-- The image of a scaled chart is the disc of radius four, when the chart reaches far enough. -/
theorem scaledChart_target (e : OpenPartialHomeomorph X ℂ) (e₀ : ℂ) {k : ℂ} (hk : k ≠ 0)
    (h : ball e₀ (4 / ‖k‖) ⊆ e.target) : (scaledChart e e₀ hk).target = ball 0 4 := by
  ext z
  simp only [scaledChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
    mem_inter_iff, mem_preimage, mem_ball_zero_iff]
  simp only [OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, id,
    Homeomorph.toOpenPartialHomeomorph_target, mem_univ, OpenPartialHomeomorph.coe_trans_symm,
    and_true]
  refine ⟨fun hz => hz.1, fun hz => ⟨hz, h ?_⟩⟩
  rw [mem_ball_iff_norm, lt_div_iff₀ (norm_pos_iff.2 hk)]
  calc _ = ‖k * ((k⁻¹ * z + e₀) - e₀)‖ := by
        rw [norm_mul, mul_comm]
        rfl
    _ = ‖z‖ := by rw [add_sub_cancel_right, mul_inv_cancel_left₀ hk]
    _ < 4 := hz

/-- A scaled chart of the maximal atlas is in the maximal atlas. -/
theorem scaledChart_mem_maximalAtlas {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (e₀ : ℂ) {k : ℂ} (hk : k ≠ 0) :
    scaledChart e e₀ hk ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · refine ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono ?_)).congr fun x _ => rfl
    exact fun x hx => ((mem_scaledChart_source e e₀ hk x).1 hx).1
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffOn
        (f := fun z : ℂ => k⁻¹ * z + e₀)) ?_).congr fun z _ => rfl
    intro z hz
    simp only [scaledChart, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hz
    exact hz.2

/-- Every point of an open set has a coordinate inside the set whose image is the disc of radius
four. -/
theorem exists_coordinates {s : X} {O : Set X} (hO : IsOpen O) (hs : s ∈ O) :
    ∃ c : BoundaryCoordinates X 1,
      c.point 0 = s ∧ (c.coord 0).target = ball 0 4 ∧ (c.coord 0).source ⊆ O := by
  set e := chartAt ℂ s with he
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' O) := e.isOpen_inter_preimage_symm hO
  have hmem : e s ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨e.map_source (mem_chart_source ℂ s), by
      rw [mem_preimage, e.left_inv (mem_chart_source ℂ s)]; exact hs⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  have hkR : (0 : ℝ) < 4 / δ := by positivity
  have hk : ((4 / δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hkR.ne'
  have hnk : 4 / ‖((4 / δ : ℝ) : ℂ)‖ = δ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hkR.le]
    field_simp
  set f := scaledChart e (e s) hk with hf
  have htarget : f.target = ball 0 4 :=
    scaledChart_target e (e s) hk (by rw [hnk]; exact hball.trans inter_subset_left)
  have hsrc : f.source ⊆ O := by
    intro x hx
    obtain ⟨hxe, hx4⟩ := (mem_scaledChart_source e (e s) hk x).1 hx
    have : e x ∈ ball (e s) δ := by
      rw [mem_ball_iff_norm, ← hnk, lt_div_iff₀ (norm_pos_iff.2 hk), mul_comm, ← norm_mul]
      exact hx4
    simpa [e.left_inv hxe] using (hball this).2
  refine ⟨{ point := fun _ => s, coord := fun _ => f,
            coord_mem := fun _ => scaledChart_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas s) _ hk
            point_mem := fun _ => (mem_scaledChart_source e (e s) hk s).2
              ⟨mem_chart_source ℂ s, by simp⟩
            coord_point := fun _ => by rw [hf, scaledChart_apply, sub_self, mul_zero]
            closedBall_subset := fun _ => htarget ▸ closedBall_subset_ball (by norm_num)
            pairwise_disjoint := fun a b h => absurd (Subsingleton.elim a b) h },
    rfl, htarget, hsrc⟩

/-- The point of the torus opposite to the crossing of the two coordinate circles. -/
def torusCenter : AngleTorus := AngleTorus.mk (Circle.exp π) (Circle.exp π)

/-- The coordinate `4 (z - π - iπ)` of the torus at the point opposite to the origin. -/
def torusCoord : OpenPartialHomeomorph AngleTorus ℂ :=
  scaledChart (chartAt ℂ torusCenter) 0 (k := 4) (by norm_num)

/-- The disc of radius one about the origin lies in the image of every chart of the torus. -/
theorem ball_subset_torus_target :
    ball (0 : ℂ) (4 / ‖(4 : ℂ)‖) ⊆ (chartAt ℂ torusCenter).target := by
  intro z hz
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4, div_self (by norm_num : (4 : ℝ) ≠ 0), mem_ball_zero_iff] at hz
  have hre := abs_le.1 (Complex.abs_re_le_norm z)
  have him := abs_le.1 (Complex.abs_im_le_norm z)
  have hpi := Real.pi_gt_three
  refine ⟨?_, ?_⟩
  · exact ⟨show -π < z.re by linarith, show z.re < π by linarith⟩
  · exact ⟨show -π < z.im by linarith, show z.im < π by linarith⟩

/-- The torus with its coordinate at the puncture. -/
def torusCoordinates : BoundaryCoordinates AngleTorus 1 where
  point _ := torusCenter
  coord _ := torusCoord
  coord_mem _ :=
    scaledChart_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas torusCenter) 0 _
  point_mem _ := (mem_scaledChart_source _ 0 _ torusCenter).2
    ⟨mem_chart_source ℂ torusCenter, by
      simp [torusCenter, AngleTorus.chartAt_mk_apply]⟩
  coord_point _ := by
    rw [torusCoord, scaledChart_apply]
    simp [torusCenter, AngleTorus.chartAt_mk_apply]
  closedBall_subset _ := by
    rw [torusCoord, scaledChart_target _ _ _ ball_subset_torus_target]
    exact closedBall_subset_ball (by norm_num)
  pairwise_disjoint a b h := absurd (Subsingleton.elim a b) h

/-- The image of the coordinate of the torus is the disc of radius four. -/
theorem torusCoordinates_target : (torusCoordinates.coord 0).target = ball 0 4 :=
  scaledChart_target _ _ _ ball_subset_torus_target

/-- The two coordinate circles of the torus miss the chart at the puncture. -/
theorem mk_notMem_torusCoord_source (t : Circle) :
    AngleTorus.mk t 1 ∉ (torusCoordinates.coord 0).source ∧
      AngleTorus.mk 1 t ∉ (torusCoordinates.coord 0).source := by
  have h : ¬ ((((1 : Circle) / Circle.exp π : Circle) : ℂ) ∈ Complex.slitPlane) := by
    rw [Circle.coe_div, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp [Complex.slitPlane]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨⟨hs, -⟩, -⟩ := (mem_scaledChart_source _ 0 _ _).1 ht |>.imp_left (fun x => And.symm x)
    exact h hs
  · obtain ⟨⟨hs, -⟩, -⟩ := (mem_scaledChart_source _ 0 _ _).1 ht
    exact h hs

/-- The surface of the stabilised diagram: `X` sewn to the torus. -/
abbrev ModelSurface (c : BoundaryCoordinates X 1) : Type _ :=
  ConformalSewing c 0 torusCoordinates 0

variable (c : BoundaryCoordinates X 1)

/-- The sewn surface is a Riemann surface. -/
instance riemannSurface_modelSurface : RiemannSurface (ModelSurface c) :=
  (ConformalSewing.sewnSurface c 0 torusCoordinates 0).2

/-- The sewn surface is not empty. -/
instance nonempty_modelSurface : Nonempty (ModelSurface c) :=
  ⟨ConformalSewing.inl ⟨_, c.boundaryParam_mem_discCompl 0 1⟩⟩

/-- The genus of the sewn surface is one more than that of `X`. -/
theorem isOfType_modelSurface {g : ℕ} (h : Surface.IsOfType X g 0 0) :
    Surface.IsOfType (ModelSurface c) (g + 1) 0 0 := by
  have hT : Surface.IsOfType AngleTorus 1 0 0 := Surface.isOfType_torus
  exact isOfType_conformalSewing h hT c 0 torusCoordinates 0

/-- The piece of `X` in the sewn surface, as a partial homeomorphism defined off a closed disc. -/
def oldMap : OpenPartialHomeomorph X (ModelSurface c) :=
  (ConformalSewing.toLeft (c := c) (i := 0) (d := torusCoordinates) (j := 0)).symm

/-- The piece of the torus in the sewn surface. -/
def newMap : OpenPartialHomeomorph AngleTorus (ModelSurface c) :=
  (ConformalSewing.toRight (c := c) (i := 0) (d := torusCoordinates) (j := 0)).symm

omit [RiemannSurface X] in
/-- The part of a surface that one side of a sewing of discs of radius four reads: all but a
closed disc of radius `1/4`. -/
theorem toLeftTarget_eq {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {m : ℕ} (i : Fin 1)
    (d : BoundaryCoordinates Y m) (j : Fin m) (hd : (d.coord j).target = ball 0 4) :
    ConformalSewing.toLeftTarget c i d j = ((c.coord i).symm '' closedBall 0 (1 / 4))ᶜ := by
  rw [ConformalSewing.toLeftTarget]
  congr 2
  ext w
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · simp only [mem_ofPred_eq, hw, false_or, hd, mem_ball_zero_iff, norm_sewingRule,
      mem_closedBall_zero_iff, not_lt]
    rw [le_inv_comm₀ (by norm_num) (norm_pos_iff.2 hw)]
    norm_num

/-- The piece of `X` is all of it but a closed disc of radius `1/4`. -/
theorem oldMap_source :
    (oldMap c).source = ((c.coord 0).symm '' closedBall 0 (1 / 4))ᶜ :=
  toLeftTarget_eq c 0 torusCoordinates 0 torusCoordinates_target

omit [RiemannSurface X] in
/-- A point outside the chart at the puncture belongs to the piece. -/
theorem notMem_small_disc {x : X} (hx : x ∉ (c.coord 0).source) :
    x ∉ (c.coord 0).symm '' closedBall 0 (1 / 4) := by
  rintro ⟨w, hw, rfl⟩
  exact hx ((c.coord 0).map_target
    (c.closedBall_subset 0 (closedBall_subset_closedBall (by norm_num) hw)))

omit [RiemannSurface X] in
/-- The piece of the torus is all of it but a closed disc of radius `1/4`. -/
theorem newMap_source (hc : (c.coord 0).target = ball 0 4) :
    (newMap c).source = ((torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4))ᶜ := by
  rw [newMap, OpenPartialHomeomorph.symm_source]
  simp only [ConformalSewing.toRight, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
  exact toLeftTarget_eq torusCoordinates 0 c 0 hc

/-- The first piece is holomorphic both ways. -/
theorem contMDiffOn_oldMap : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (oldMap c) (oldMap c).source ∧
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (oldMap c).symm (oldMap c).target :=
  ⟨ConformalSewing.contMDiffOn_toLeft_symm, ConformalSewing.contMDiffOn_toLeft⟩

/-- The second piece is holomorphic both ways. -/
theorem contMDiffOn_newMap : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (newMap c) (newMap c).source ∧
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (newMap c).symm (newMap c).target :=
  ⟨ConformalSewing.contMDiffOn_toRight_symm, ConformalSewing.contMDiffOn_toRight⟩

/-- The chart of the sewn surface at a point of the first piece is the chart of `X` there. -/
theorem chartAt_oldMap {x : X} (hx : x ∈ (oldMap c).source) :
    chartAt ℂ (oldMap c x) = (oldMap c).symm ≫ₕ chartAt ℂ x := by
  have h : oldMap c x ∈
      (ConformalSewing.toLeft (c := c) (i := 0) (d := torusCoordinates) (j := 0)).source :=
    (oldMap c).map_source hx
  classical
  show (if oldMap c x ∈ _ then _ else _) = _
  rw [if_pos h]
  show _ ≫ₕ chartAt ℂ ((oldMap c).symm (oldMap c x)) = _
  rw [(oldMap c).left_inv hx]
  rfl

/-- The chart of the sewn surface at a point of the torus outside the chart at the puncture is
the chart of the torus there. -/
theorem chartAt_newMap (hc : (c.coord 0).target = ball 0 4) {y : AngleTorus}
    (hy : y ∉ (torusCoordinates.coord 0).source) :
    chartAt ℂ (newMap c y) = (newMap c).symm ≫ₕ chartAt ℂ y := by
  have hys : y ∈ (newMap c).source := by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates hy
  have hy' : y ∈ torusCoordinates.discCompl 0 := by
    rintro ⟨w, hw, rfl⟩
    exact hy ((torusCoordinates.coord 0).map_target
      (torusCoordinates.closedBall_subset 0 (ball_subset_closedBall hw)))
  have hinr : newMap c y = ConformalSewing.inr ⟨y, hy'⟩ := by
    show ConformalSewing.swap.symm (ConformalSewing.toLeftInv y) = _
    rw [ConformalSewing.toLeftInv_of_mem hy']
    rfl
  have h : newMap c y ∉
      (ConformalSewing.toLeft (c := c) (i := 0) (d := torusCoordinates) (j := 0)).source := by
    rw [hinr]
    exact fun h => hy (ConformalSewing.inr_mem_toLeftSource_iff.1 h)
  classical
  show (if newMap c y ∈ _ then _ else _) = _
  rw [if_neg h]
  show _ ≫ₕ chartAt ℂ ((newMap c).symm (newMap c y)) = _
  rw [(newMap c).left_inv hys]
  rfl

end FloerAnalysis.Stab
