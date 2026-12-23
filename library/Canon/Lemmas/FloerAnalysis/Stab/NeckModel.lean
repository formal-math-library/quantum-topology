/-
A band and a bent torus at the neck of the model of a stabilised surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlanePants
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.Stab.BandNormalForm
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.FloerAnalysis.Stab.PantsModel
import Canon.Lemmas.FloerAnalysis.Stab.TorusStrip

/-!
# The two pairs of pants at a neck on a circle

A band about a circle of a surface, read in `W`, has at `W = 1` the holomorphic coordinate
`u = (1 - W) / (1 + W)`; the surface is sewn to the torus in this coordinate, scaled.  The torus,
read in the bent strip coordinate `V`, meets the band by `u (1 - V) / (1 + V) = - κ`.  So on each
side of the circle the half band and the half of the strip form a pair of pants, bounded by a
parallel of the circle, the coordinate circle of the torus, and their band sum, the middle circle.

## Main definitions

* `FloerAnalysis.Stab.Neck`: the data.
* `FloerAnalysis.Stab.Neck.bandPiece`, `FloerAnalysis.Stab.Neck.torusPiece`: the two coordinates
  in the model.

## Main results

* `FloerAnalysis.Stab.Neck.bandPiece_eq_torusPiece_iff`: how they overlap.
* `FloerAnalysis.Stab.Neck.exists_innerPants`, `FloerAnalysis.Stab.Neck.exists_outerPants`: the
  two pairs of pants.
-/

open Set Metric Topology Real Function
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A real linear map of the plane with positive determinant is injective. -/
theorem injective_of_det_pos {L : ℂ →L[ℝ] ℂ} (h : 0 < L.det) : Injective L :=
  (LinearMap.equivOfDetNeZero L.toLinearMap h.ne').injective

/-- A band of a surface with a holomorphic coordinate at its point `1`, a scale for the sewing
there and a bend of the torus at the puncture. -/
structure Neck (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] where
  /-- The band, read in `W`. -/
  band : ℂ → S
  /-- The coordinate `u` at the point `band 1`. -/
  chart : OpenPartialHomeomorph S ℂ
  /-- The factor of the coordinate of the connected sum. -/
  scale : ℝ
  /-- The slope of the bend. -/
  slope : ℝ
  /-- The diffeomorphism bending the torus. -/
  bend : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus
  contMDiffOn_band : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ band annulus
  injective_mfderiv_band : ∀ W ∈ annulus, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) band W)
  injOn_band : InjOn band annulus
  chart_mem : chart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  forty_le_scale : 40 ≤ scale
  closedBall_subset_target : closedBall 0 (4 / scale) ⊆ chart.target
  band_eq : ∀ u : ℂ, ‖u‖ < 4 / scale →
    (1 - u) / (1 + u) ∈ annulus ∧ band ((1 - u) / (1 + u)) = chart.symm u
  slope_pos : 0 < slope
  slope_le : slope ≤ 1 / 4
  bend_eq_self : ∀ x, x ∉ (chartAt ℂ torusCenter).symm '' closedBall 0 3 → bend x = x
  bend_stripMap : ∀ V : ℂ, V ≠ 0 → |Real.log ‖V‖| < π + 1 → ∀ δ : ℂ, ‖δ‖ ≤ 1 →
    (bend (stripMap V) = (chartAt ℂ torusCenter).symm δ ↔ V * (1 + slope * δ) = 1 - slope * δ)

namespace Neck

variable (N : Neck S)

/-- The scale is positive. -/
theorem scale_pos : 0 < N.scale := by linarith [N.forty_le_scale]

/-- The factor of the coordinate is not zero. -/
theorem neg_scale_ne_zero : (-N.scale : ℂ) ≠ 0 :=
  neg_ne_zero.2 (Complex.ofReal_ne_zero.2 N.scale_pos.ne')

/-- The factor of the coordinate has norm `scale`. -/
theorem norm_neg_scale : ‖(-N.scale : ℂ)‖ = N.scale := by
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg N.scale_pos.le]

/-- The open disc of the coordinate of the connected sum lies in the image of the coordinate. -/
theorem ball_subset_target : ball 0 (4 / N.scale) ⊆ N.chart.target :=
  ball_subset_closedBall.trans N.closedBall_subset_target

/-- The origin lies in the image of the coordinate. -/
theorem zero_mem_target : (0 : ℂ) ∈ N.chart.target :=
  N.ball_subset_target (mem_ball_self (by have := N.scale_pos; positivity))

/-- The coordinate of the connected sum. -/
def coords : BoundaryCoordinates S 1 where
  point _ := N.chart.symm 0
  coord _ := scaledChart N.chart 0 N.neg_scale_ne_zero
  coord_mem _ := scaledChart_mem_maximalAtlas N.chart_mem 0 _
  point_mem _ := (mem_scaledChart_source _ 0 _ _).2
    ⟨N.chart.map_target N.zero_mem_target, by simp [N.chart.right_inv N.zero_mem_target]⟩
  coord_point _ := by simp [scaledChart_apply, N.chart.right_inv N.zero_mem_target]
  closedBall_subset _ := by
    rw [scaledChart_target _ _ _ (by rw [N.norm_neg_scale]; exact N.ball_subset_target)]
    exact closedBall_subset_ball (by norm_num)
  pairwise_disjoint a b h := absurd (Subsingleton.elim a b) h

/-- The image of the coordinate is the disc of radius four. -/
theorem coords_target : (N.coords.coord 0).target = ball 0 4 :=
  scaledChart_target _ _ _ (by rw [N.norm_neg_scale]; exact N.ball_subset_target)

/-- The domain of the coordinate is the image of a small disc of `u`. -/
theorem mem_coords_source {x : S} :
    x ∈ (N.coords.coord 0).source ↔ ∃ u : ℂ, ‖u‖ < 4 / N.scale ∧ x = N.chart.symm u := by
  show x ∈ (scaledChart N.chart 0 N.neg_scale_ne_zero).source ↔ _
  rw [mem_scaledChart_source, sub_zero, norm_mul, N.norm_neg_scale]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨N.chart x, by rw [lt_div_iff₀ N.scale_pos]; linarith, (N.chart.left_inv hx).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' := N.ball_subset_target (mem_ball_zero_iff.2 hu)
    rw [lt_div_iff₀ N.scale_pos] at hu
    exact ⟨N.chart.map_target hu', by rw [N.chart.right_inv hu']; linarith⟩

/-- The value of the coordinate. -/
theorem coords_apply {u : ℂ} (hu : ‖u‖ < 4 / N.scale) :
    N.coords.coord 0 (N.chart.symm u) = -N.scale * u := by
  show scaledChart N.chart 0 N.neg_scale_ne_zero _ = _
  rw [scaledChart_apply, N.chart.right_inv (N.ball_subset_target (mem_ball_zero_iff.2 hu)),
    sub_zero]

/-- The radius in `u` of the disc removed from the band. -/
def bandHole : ℝ := 1 / (4 * N.scale)

/-- The radius in `(1 - V) / (1 + V)` of the disc removed from the strip. -/
def stripHole : ℝ := N.slope / 16

/-- The product of the coordinates on the overlap, up to sign. -/
def neckSize : ℝ := N.slope / (4 * N.scale)

/-- The bounds on the sizes of the neck. -/
theorem sizes : 0 < N.bandHole ∧ N.bandHole < 1 / 5 ∧ 0 < N.stripHole ∧ N.stripHole < 1 / 2 ∧
    0 < N.neckSize ∧ N.neckSize ≤ 1 / 20 ∧ N.bandHole * N.stripHole < N.neckSize ∧
    N.neckSize = N.bandHole * N.slope ∧ 4 / N.scale = N.neckSize / N.stripHole := by
  have h1 := N.scale_pos
  have h2 := N.slope_pos
  have h3 := N.forty_le_scale
  have h4 := N.slope_le
  simp only [bandHole, stripHole, neckSize]
  refine ⟨by positivity, ?_, by positivity, by linarith, by positivity, ?_, ?_, by ring, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [div_mul_div_comm, one_mul, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos h1 h2]
  · field_simp
    ring

/-- A point of the band outside the hole is a point of the old piece. -/
theorem band_mem_oldMap_source {W : ℂ} (hW : W ∈ PantsModel.bandSide N.bandHole) :
    N.band W ∈ (oldMap N.coords).source := by
  rw [oldMap_source]
  rintro ⟨w, hw, he⟩
  rw [mem_closedBall_zero_iff] at hw
  have hwt : w ∈ (N.coords.coord 0).target := by
    rw [N.coords_target, mem_ball_zero_iff]; linarith
  obtain ⟨u, hu, hux⟩ := N.mem_coords_source.1 ((N.coords.coord 0).map_target hwt)
  have hwu : w = -N.scale * u := by
    rw [← (N.coords.coord 0).right_inv hwt, hux, N.coords_apply hu]
  obtain ⟨hua, hub⟩ := N.band_eq u hu
  have hWu : W = (1 - u) / (1 + u) :=
    N.injOn_band ⟨hW.1, hW.2.1⟩ hua (by rw [hub, ← hux, he])
  have hne : 1 + u ≠ 0 := fun h => by
    rw [h, div_zero] at hua
    exact (abs_log_lt_of_mem_annulus hua).1 rfl
  have h3 := hW.2.2
  rw [show 1 + W = 2 / (1 + u) by rw [hWu]; field_simp; ring,
    show 1 - W = u * (2 / (1 + u)) by rw [hWu]; field_simp; ring, norm_mul,
    mul_lt_mul_iff_left₀ (norm_pos_iff.2 (div_ne_zero two_ne_zero hne))] at h3
  rw [hwu, norm_mul, N.norm_neg_scale] at hw
  rw [bandHole, div_lt_iff₀ (by have := N.scale_pos; positivity)] at h3
  nlinarith

/-- The band as a map to the model. -/
def bandPiece (W : ℂ) : ModelSurface N.coords := oldMap N.coords (N.band W)

/-- The bent strip as a map to the model. -/
def torusPiece (V : ℂ) : ModelSurface N.coords := newMap N.coords (N.bend (stripMap V))

/-- The part of the strip outside the hole. -/
def stripSide : Set ℂ :=
  {V | V ≠ 0 ∧ |Real.log ‖V‖| < π + 1 ∧ N.stripHole * ‖1 + V‖ < ‖1 - V‖}

/-- The torus side of the model of pants and its inverse lie in the strip side. -/
theorem torusSide_subset {V : ℂ} (hV : V ∈ PantsModel.torusSide N.stripHole) :
    V ∈ N.stripSide ∧ V⁻¹ ∈ N.stripSide := by
  obtain ⟨h1, h2, h3⟩ := hV
  have h0 : 0 < ‖V‖ := (Real.exp_pos _).trans h1
  have hne : V ≠ 0 := norm_pos_iff.1 h0
  have hl1 := (Real.lt_log_iff_exp_lt h0).2 h1
  have hl2 := (Real.log_lt_iff_lt_exp h0).2 h2
  have hp := Real.pi_pos
  have hlog : |Real.log ‖V‖| < π + 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨⟨hne, hlog, h3⟩, inv_ne_zero hne, by rwa [norm_inv, Real.log_inv, abs_neg], ?_⟩
  rw [show 1 + V⁻¹ = (1 + V) / V by field_simp; ring,
    show 1 - V⁻¹ = -(1 - V) / V by field_simp; ring, norm_div, norm_div, norm_neg,
    ← mul_div_assoc]
  exact div_lt_div_of_pos_right h3 h0

/-- A point of the strip outside the hole is a point of the torus piece. -/
theorem bend_mem_newMap_source {V : ℂ} (hV : V ∈ N.stripSide) :
    N.bend (stripMap V) ∈ (newMap N.coords).source := by
  rw [newMap_source _ N.coords_target]
  rintro ⟨w, hw, he⟩
  rw [mem_closedBall_zero_iff] at hw
  have hwt : w ∈ (torusCoordinates.coord 0).target := by
    rw [torusCoordinates_target, mem_ball_zero_iff]; linarith
  have hsrc := (torusCoordinates.coord 0).map_target hwt
  have hval := (torusCoordinates.coord 0).right_inv hwt
  obtain ⟨hcs, -⟩ := (mem_scaledChart_source _ 0 _ _).1 hsrc
  rw [he] at hsrc hval hcs
  change (4 : ℂ) * (chartAt ℂ torusCenter (N.bend (stripMap V)) - 0) = w at hval
  set δ := chartAt ℂ torusCenter (N.bend (stripMap V))
  have hw4 : 4 * ‖δ‖ = ‖w‖ := by rw [← hval, sub_zero, norm_mul, Complex.norm_ofNat]
  have h := (N.bend_stripMap V hV.1 hV.2.1 δ (by linarith)).1
    ((chartAt ℂ torusCenter).left_inv hcs).symm
  have h3 := hV.2.2
  rw [show 1 - V = N.slope * δ * (1 + V) by linear_combination -h, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg N.slope_pos.le] at h3
  have : N.slope * ‖δ‖ ≤ N.stripHole := by
    rw [stripHole]; nlinarith [N.slope_pos]
  nlinarith [mul_le_mul_of_nonneg_right this (norm_nonneg (1 + V))]

/-- The band piece is smooth and immersive outside the hole. -/
theorem bandPiece_spec :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ N.bandPiece (PantsModel.bandSide N.bandHole) ∧
      (∀ W ∈ PantsModel.bandSide N.bandHole,
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) N.bandPiece W)) ∧
      InjOn N.bandPiece (PantsModel.bandSide N.bandHole) := by
  have hsub : PantsModel.bandSide N.bandHole ⊆ annulus := fun W hW => ⟨hW.1, hW.2.1⟩
  refine ⟨(contMDiffOn_real (contMDiffOn_oldMap N.coords).1).comp
    (N.contMDiffOn_band.mono hsub) fun W hW => N.band_mem_oldMap_source hW, fun W hW => ?_,
    fun W hW W' hW' h => N.injOn_band (hsub hW) (hsub hW')
      ((oldMap N.coords).injOn (N.band_mem_oldMap_source hW) (N.band_mem_oldMap_source hW') h)⟩
  have hx := N.band_mem_oldMap_source hW
  show Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap N.coords ∘ N.band) W)
  rw [mfderiv_comp W (((contMDiffOn_real (contMDiffOn_oldMap N.coords).1).contMDiffAt
      ((oldMap N.coords).open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    ((N.contMDiffOn_band.contMDiffAt
      (isOpen_annulus.mem_nhds (hsub hW))).mdifferentiableAt (by simp))]
  exact (injective_of_det_pos (det_mfderiv_pos _ (contMDiffOn_oldMap N.coords).1
    (contMDiffOn_oldMap N.coords).2 hx)).comp (N.injective_mfderiv_band W (hsub hW))

/-- The torus piece is smooth and immersive outside the hole. -/
theorem contMDiffAt_torusPiece {V : ℂ} (hV : V ∈ N.stripSide) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ N.torusPiece V ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) N.torusPiece V) := by
  obtain ⟨hs, hsd⟩ := contMDiffAt_stripMap hV.1
  have hx := N.bend_mem_newMap_source hV
  have hn : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (newMap N.coords) (N.bend (stripMap V)) :=
    (contMDiffOn_real (contMDiffOn_newMap N.coords).1).contMDiffAt
      ((newMap N.coords).open_source.mem_nhds hx)
  have hbs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (N.bend ∘ stripMap) V :=
    N.bend.contMDiff.contMDiffAt.comp V hs
  refine ⟨hn.comp V hbs, ?_⟩
  show Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap N.coords ∘ (N.bend ∘ stripMap)) V)
  rw [mfderiv_comp V (hn.mdifferentiableAt (by simp)) (hbs.mdifferentiableAt (by simp)),
    mfderiv_comp V (N.bend.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))]
  exact (injective_of_det_pos (det_mfderiv_pos _ (contMDiffOn_newMap N.coords).1
    (contMDiffOn_newMap N.coords).2 hx)).comp ((MOV.injective_mfderiv N.bend _).comp hsd)

/-- The torus piece is injective where the logarithms of the norms differ by less than `2 π`. -/
theorem eq_of_torusPiece_eq {V V' : ℂ} (hV : V ∈ N.stripSide) (hV' : V' ∈ N.stripSide)
    (hlt : |Real.log ‖V'‖ - Real.log ‖V‖| < 2 * π) (h : N.torusPiece V = N.torusPiece V') :
    V = V' :=
  eq_of_stripMap_eq hV.1 hV'.1
    (N.bend.injective ((newMap N.coords).injOn (N.bend_mem_newMap_source hV)
      (N.bend_mem_newMap_source hV') h)) hlt

/-- **The overlap of the band and the strip.** -/
theorem bandPiece_eq_torusPiece_iff {W V : ℂ} (hW : W ∈ PantsModel.bandSide N.bandHole)
    (hV : V ∈ N.stripSide) :
    N.bandPiece W = N.torusPiece V ↔
      V * ((1 - N.neckSize) - (1 + N.neckSize) * W) =
        (1 + N.neckSize) - (1 - N.neckSize) * W := by
  obtain ⟨hr, -, hq, -, hκ, -, -, hκr, hκq⟩ := N.sizes
  have hl : (N.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 N.scale_pos.ne'
  have hκc : (N.neckSize : ℂ) * (4 * N.scale) = N.slope := by
    have hl' := N.scale_pos.ne'
    have : N.neckSize * (4 * N.scale) = N.slope := by rw [neckSize]; field_simp
    exact_mod_cast this
  constructor
  · intro h
    obtain ⟨hxc, hx0, hyc, hy⟩ := coord_of_oldMap_eq_newMap N.coords
      (N.band_mem_oldMap_source hW) (N.bend_mem_newMap_source hV) h
    obtain ⟨u, hu, hux⟩ := N.mem_coords_source.1 hxc
    rw [hux, N.coords_apply hu] at hx0 hy
    obtain ⟨hua, hub⟩ := N.band_eq u hu
    have hWu : W = (1 - u) / (1 + u) := N.injOn_band ⟨hW.1, hW.2.1⟩ hua (by rw [hub, hux])
    have hne : 1 + u ≠ 0 := fun h0 => by
      rw [h0, div_zero] at hua
      exact (abs_log_lt_of_mem_annulus hua).1 rfl
    obtain ⟨hcs, hlt⟩ := (mem_scaledChart_source _ 0 _ _).1 hyc
    change (4 : ℂ) * (chartAt ℂ torusCenter (N.bend (stripMap V)) - 0) = _ at hy
    set δ := chartAt ℂ torusCenter (N.bend (stripMap V))
    rw [sub_zero, norm_mul, Complex.norm_ofNat] at hlt
    have h2 := (N.bend_stripMap V hV.1 hV.2.1 δ (by linarith)).1
      ((chartAt ℂ torusCenter).left_inv hcs).symm
    have h3 : (1 - W) = u * (1 + W) := by rw [hWu]; field_simp; ring
    rw [sub_zero] at hy
    have h4 : (4 : ℂ) * δ * (-N.scale * u) = 1 := by rw [hy]; exact inv_mul_cancel₀ hx0
    have h5 : (1 - V) * (1 - W) = -N.neckSize * ((1 + V) * (1 + W)) := by
      rw [h3]
      refine mul_right_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hl) ?_
      linear_combination (-(u * (1 + W)) * 4 * N.scale) * h2 -
        (N.slope : ℂ) * (1 + V) * (1 + W) * h4 + (1 + V) * (1 + W) * hκc
    linear_combination -h5
  · intro h
    have h5 : (1 - V) * (1 - W) = -N.neckSize * ((1 + V) * (1 + W)) := by
      linear_combination -h
    have hW1 : 1 + W ≠ 0 := fun h0 => by
      rw [show W = -1 by linear_combination h0] at h5
      have hV1 : V = 1 := by linear_combination -(1 / 2 : ℂ) * h5
      have := hV.2.2
      rw [hV1, sub_self, norm_zero] at this
      nlinarith [norm_nonneg ((1 : ℂ) + 1)]
    have hV1 : 1 + V ≠ 0 := fun h0 => by
      rw [show V = -1 by linear_combination h0] at h5
      have hW1' : W = 1 := by linear_combination -(1 / 2 : ℂ) * h5
      have := hW.2.2
      rw [hW1', sub_self, norm_zero] at this
      nlinarith [norm_nonneg ((1 : ℂ) + 1)]
    set u := (1 - W) / (1 + W) with hu_def
    set a := (1 - V) / (1 + V) with ha_def
    have hua : u * a = -(N.neckSize : ℂ) := by
      rw [hu_def, ha_def]; field_simp; linear_combination h5
    have hru : N.bandHole < ‖u‖ := by
      rw [hu_def, norm_div, lt_div_iff₀ (norm_pos_iff.2 hW1)]; exact hW.2.2
    have hqa : N.stripHole < ‖a‖ := by
      rw [ha_def, norm_div, lt_div_iff₀ (norm_pos_iff.2 hV1)]; exact hV.2.2
    have hn : ‖u‖ * ‖a‖ = N.neckSize := by
      rw [← norm_mul, hua, norm_neg, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    have hu : ‖u‖ < 4 / N.scale := by
      rw [hκq, lt_div_iff₀ hq, ← hn]; exact mul_lt_mul_of_pos_left hqa (hr.trans hru)
    have has : ‖a‖ < N.slope := by
      by_contra! hle
      nlinarith [mul_lt_mul_of_pos_right hru (N.slope_pos.trans_le hle),
        mul_le_mul_of_nonneg_left hle hr.le]
    have hs : (N.slope : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 N.slope_pos.ne'
    set δ := a / N.slope with hδ_def
    have hδ : ‖δ‖ < 1 := by
      rw [hδ_def, norm_div, Complex.norm_real, Real.norm_of_nonneg N.slope_pos.le,
        div_lt_one N.slope_pos]
      exact has
    have hbV : N.bend (stripMap V) = (chartAt ℂ torusCenter).symm δ := by
      refine (N.bend_stripMap V hV.1 hV.2.1 δ hδ.le).2 ?_
      rw [hδ_def, mul_div_cancel₀ _ hs, ha_def]
      field_simp
      ring
    have hWu : W = (1 - u) / (1 + u) := by
      rw [hu_def]; field_simp; ring
    have hbW : N.band W = N.chart.symm u := by rw [hWu]; exact (N.band_eq u hu).2
    have hsrc : N.band W ∈ (N.coords.coord 0).source := N.mem_coords_source.2 ⟨u, hu, hbW⟩
    rw [bandPiece, torusPiece, oldMap_eq_newMap N.coords (N.band_mem_oldMap_source hW) hsrc, hbW,
      N.coords_apply hu, hbV]
    congr 1
    have hδt : δ ∈ (chartAt ℂ torusCenter).target :=
      closedBall_three_subset_target (mem_closedBall_zero_iff.2 (by linarith))
    have hys : (chartAt ℂ torusCenter).symm δ ∈ (torusCoordinates.coord 0).source := by
      refine (mem_scaledChart_source _ 0 _ _).2 ⟨(chartAt ℂ torusCenter).map_target hδt, ?_⟩
      rw [(chartAt ℂ torusCenter).right_inv hδt, sub_zero, norm_mul, Complex.norm_ofNat]
      linarith
    have hval : torusCoordinates.coord 0 ((chartAt ℂ torusCenter).symm δ) = 4 * δ := by
      show (4 : ℂ) * (chartAt ℂ torusCenter _ - 0) = _
      rw [(chartAt ℂ torusCenter).right_inv hδt, sub_zero]
    have hinv : (-(N.scale : ℂ) * u)⁻¹ = 4 * δ := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [hδ_def]
      field_simp
      linear_combination (-4 * (N.scale : ℂ)) * hua + hκc
    rw [hinv, ← hval, (torusCoordinates.coord 0).left_inv hys]

/-- The relation of the overlap is unchanged by inverting both coordinates. -/
theorem relation_inv_iff {κ W V : ℂ} (hW : W ≠ 0) (hV : V ≠ 0) :
    V⁻¹ * ((1 - κ) - (1 + κ) * W⁻¹) = (1 + κ) - (1 - κ) * W⁻¹ ↔
      V * ((1 - κ) - (1 + κ) * W) = (1 + κ) - (1 - κ) * W := by
  field_simp
  constructor <;> intro h <;> linear_combination h

/-- The band side is unchanged by inversion. -/
theorem inv_mem_bandSide {W : ℂ} (hW : W ∈ PantsModel.bandSide N.bandHole) :
    W⁻¹ ∈ PantsModel.bandSide N.bandHole := by
  obtain ⟨h1, h2, h3⟩ := hW
  have h0 : 0 < ‖W‖ := (Real.exp_pos _).trans h1
  have hne : W ≠ 0 := norm_pos_iff.1 h0
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.exp_neg, norm_inv, inv_lt_inv₀ (Real.exp_pos _) h0]; exact h2
  · rw [norm_inv, inv_lt_comm₀ h0 (Real.exp_pos _), ← Real.exp_neg]; exact h1
  · rw [show 1 + W⁻¹ = (1 + W) / W by field_simp; ring,
      show 1 - W⁻¹ = -(1 - W) / W by field_simp; ring, norm_div, norm_div, norm_neg,
      ← mul_div_assoc]
    exact div_lt_div_of_pos_right h3 h0

/-- The bent strip sends the circles of radius `exp (±π)` onto the upper coordinate circle. -/
theorem torusPiece_image_sphere {R : ℝ} (hR : R = Real.exp π ∨ R = Real.exp (-π)) :
    N.torusPiece '' {V | ‖V‖ = R} = range (newMap N.coords ∘ torusUpper) := by
  have h2π : Circle.exp (π + π) = 1 := by rw [← two_mul]; exact Circle.exp_two_pi
  ext x
  constructor
  · rintro ⟨V, hV, rfl⟩
    refine ⟨Circle.exp (π - V.arg), ?_⟩
    have h1 : stripMap V = AngleTorus.mk 1 (Circle.exp (π - V.arg)) := by
      rcases hR with h | h <;> rw [stripMap, show ‖V‖ = R from hV, h, Real.log_exp]
      · rw [sub_self, Circle.exp_zero]
      · rw [sub_neg_eq_add, h2π]
    show newMap N.coords (AngleTorus.mk 1 _) = newMap N.coords (N.bend (stripMap V))
    rw [h1, N.bend_eq_self _ (mk_notMem_disc _).2]
  · rintro ⟨t, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    obtain ⟨s, hs, hRs⟩ : ∃ s : ℝ, Circle.exp (π - s) = 1 ∧ R = Real.exp s := by
      rcases hR with h | h
      · exact ⟨π, by rw [sub_self, Circle.exp_zero], h⟩
      · exact ⟨-π, by rw [sub_neg_eq_add, h2π], h⟩
    refine ⟨Complex.exp (s + (π - θ) * Complex.I), ?_, ?_⟩
    · show ‖_‖ = R
      rw [Complex.norm_exp, hRs]; simp
    · show newMap N.coords (N.bend (stripMap _)) = newMap N.coords (AngleTorus.mk 1 _)
      rw [stripMap_exp, ← N.bend_eq_self _ (mk_notMem_disc (Circle.exp θ)).2]
      simp [AngleTorus.proj, hs]

/-- The middle circle, as a set. -/
def middleSet : Set (ModelSurface N.coords) :=
  N.bandPiece '' {W ∈ PantsModel.bandSide N.bandHole | ‖W‖ = 1} ∪
    N.torusPiece '' {V ∈ PantsModel.torusSide N.stripHole | ‖V‖ = 1}

/-- Inversion is an immersion off the origin. -/
theorem injective_fderiv_inv {W : ℂ} (hW : W ≠ 0) :
    Injective (fderiv ℝ (Inv.inv : ℂ → ℂ) W) := by
  rw [((hasDerivAt_inv hW).hasFDerivAt.restrictScalars ℝ).fderiv]
  intro a b hab
  simp only [ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hab
  exact mul_right_cancel₀ (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hW))) hab

/-- The strip side is injectively read where the norms are between `exp (-1)` and `exp (π + 1)`. -/
theorem injOn_torusPiece : InjOn N.torusPiece (PantsModel.torusSide N.stripHole) ∧
    InjOn (N.torusPiece ∘ Inv.inv) (PantsModel.torusSide N.stripHole) := by
  have hlog : ∀ V ∈ PantsModel.torusSide N.stripHole,
      -1 < Real.log ‖V‖ ∧ Real.log ‖V‖ < π + 1 := fun V hV =>
    ⟨(Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hV.1)).2 hV.1,
      (Real.log_lt_iff_lt_exp ((Real.exp_pos _).trans hV.1)).2 hV.2.1⟩
  have hp := Real.pi_gt_three
  refine ⟨fun V hV V' hV' h => N.eq_of_torusPiece_eq (N.torusSide_subset hV).1
    (N.torusSide_subset hV').1 ?_ h, fun V hV V' hV' h => inv_injective
    (N.eq_of_torusPiece_eq (N.torusSide_subset hV).2 (N.torusSide_subset hV').2 ?_ h)⟩ <;>
    (obtain ⟨a, b⟩ := hlog V hV; obtain ⟨a', b'⟩ := hlog V' hV')
  · rw [abs_lt]; constructor <;> linarith
  · rw [norm_inv, norm_inv, Real.log_inv, Real.log_inv, abs_lt]; constructor <;> linarith

/-- The data of a pair of pants on one side of the band. -/
def IsSidePants (c : ℝ) (U : Set ℂ) (P : ℂ → ModelSurface N.coords) : Prop :=
  IsOpen U ∧ Manifold3.discWithHoles 2 ⊆ U ∧ InjOn P U ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U ∧
    (∀ w ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P w)) ∧
    P '' Manifold3.discWithHoles 2 ⊆
      N.bandPiece '' PantsModel.bandSide N.bandHole ∪ N.torusPiece '' N.stripSide ∧
    P '' sphere 0 3 = N.middleSet ∧ P '' sphere 0 (1 / 4) = N.bandPiece '' sphere 0 c ∧
    P '' sphere 1 (1 / 4) = range (newMap N.coords ∘ torusUpper)

/-- **The pants inside the circle.** -/
theorem exists_innerPants : ∃ U P, N.IsSidePants (Real.exp (-(1 / 2))) U P := by
  obtain ⟨hr, hr', hq, hq', hκ, hκ', hqr, -, -⟩ := N.sizes
  obtain ⟨hΓ, hΓd, hΓi⟩ := N.bandPiece_spec
  have hT := fun V (hV : V ∈ PantsModel.torusSide N.stripHole) =>
    N.contMDiffAt_torusPiece (N.torusSide_subset hV).1
  obtain ⟨U, P, hU, hsub, hi, hs, hd, himg, h3, h0, h1⟩ := PantsModel.exists_pants hκ hκ' hr hr'
    hq hq' hqr hΓ hΓd hΓi (fun V hV => (hT V hV).1.contMDiffWithinAt) (fun V hV => (hT V hV).2)
    N.injOn_torusPiece.1
    (fun W hW V hV => N.bandPiece_eq_torusPiece_iff hW (N.torusSide_subset hV).1)
  refine ⟨U, P, hU, hsub, hi, hs, hd, himg.trans (union_subset_union ?_ ?_), ?_⟩
  · exact image_mono fun W hW => hW.1
  · exact image_mono fun V hV => (N.torusSide_subset hV.1).1
  · refine ⟨h3, h0.trans ?_, h1.trans (N.torusPiece_image_sphere (Or.inl rfl))⟩
    congr 1
    ext x; simp

/-- **The pants outside the circle.** -/
theorem exists_outerPants : ∃ U P, N.IsSidePants (Real.exp (1 / 2)) U P := by
  obtain ⟨hr, hr', hq, hq', hκ, hκ', hqr, -, -⟩ := N.sizes
  obtain ⟨hΓ, hΓd, hΓi⟩ := N.bandPiece_spec
  have hbi := fun W (hW : W ∈ PantsModel.bandSide N.bandHole) => N.inv_mem_bandSide hW
  have hW0 : ∀ W ∈ PantsModel.bandSide N.bandHole, W ≠ 0 := fun W hW =>
    norm_pos_iff.1 ((Real.exp_pos _).trans hW.1)
  have hV0 : ∀ V ∈ PantsModel.torusSide N.stripHole, V ≠ 0 := fun V hV =>
    norm_pos_iff.1 ((Real.exp_pos _).trans hV.1)
  have hΓat := fun W (hW : W ∈ PantsModel.bandSide N.bandHole) =>
    hΓ.contMDiffAt ((PantsModel.isOpen_bandSide _).mem_nhds (hbi W hW))
  have hT := fun V (hV : V ∈ PantsModel.torusSide N.stripHole) =>
    N.contMDiffAt_torusPiece (N.torusSide_subset hV).2
  obtain ⟨U, P, hU, hsub, hi, hs, hd, himg, h3, h0, h1⟩ :=
    PantsModel.exists_pants (Γ := N.bandPiece ∘ Inv.inv) (T := N.torusPiece ∘ Inv.inv)
      hκ hκ' hr hr' hq hq' hqr
      (fun W hW => ((hΓat W hW).comp W
        (contDiffAt_inv ℝ (hW0 W hW)).contMDiffAt).contMDiffWithinAt)
      (fun W hW => injective_mfderiv_comp_plane (contDiffAt_inv ℝ (hW0 W hW))
        (injective_fderiv_inv (hW0 W hW)) (hΓat W hW) (hΓd _ (hbi W hW)))
      (fun W hW W' hW' h => inv_injective (hΓi (hbi W hW) (hbi W' hW') h))
      (fun V hV => ((hT V hV).1.comp V
        (contDiffAt_inv ℝ (hV0 V hV)).contMDiffAt).contMDiffWithinAt)
      (fun V hV => injective_mfderiv_comp_plane (contDiffAt_inv ℝ (hV0 V hV))
        (injective_fderiv_inv (hV0 V hV)) (hT V hV).1 (hT V hV).2)
      N.injOn_torusPiece.2
      (fun W hW V hV => (N.bandPiece_eq_torusPiece_iff (hbi W hW) (N.torusSide_subset hV).2).trans
        (relation_inv_iff (hW0 W hW) (hV0 V hV)))
  refine ⟨U, P, hU, hsub, hi, hs, hd, himg.trans (union_subset_union ?_ ?_), ?_⟩
  · rw [image_comp]
    exact image_mono (image_subset_iff.2 fun W hW => hbi W hW.1)
  · rw [image_comp]
    exact image_mono (image_subset_iff.2 fun V hV => (N.torusSide_subset hV.1).2)
  · have hb : Inv.inv '' {W ∈ PantsModel.bandSide N.bandHole | ‖W‖ = 1} =
        {W ∈ PantsModel.bandSide N.bandHole | ‖W‖ = 1} := by
      ext W
      constructor
      · rintro ⟨W, hW, rfl⟩
        exact ⟨hbi W hW.1, by rw [norm_inv, hW.2, inv_one]⟩
      · intro hW
        exact ⟨W⁻¹, ⟨hbi W hW.1, by rw [norm_inv, hW.2, inv_one]⟩, inv_inv W⟩
    have ht : Inv.inv '' {V ∈ PantsModel.torusSide N.stripHole | ‖V‖ = 1} =
        {V ∈ PantsModel.torusSide N.stripHole | ‖V‖ = 1} := by
      have hmem : ∀ V ∈ {V ∈ PantsModel.torusSide N.stripHole | ‖V‖ = 1},
          V⁻¹ ∈ {V ∈ PantsModel.torusSide N.stripHole | ‖V‖ = 1} := by
        rintro V ⟨hV, hn⟩
        exact ⟨⟨by rw [norm_inv, hn, inv_one]; exact hn ▸ hV.1,
          by rw [norm_inv, hn, inv_one]; exact hn ▸ hV.2.1, (N.torusSide_subset hV).2.2.2⟩,
          by rw [norm_inv, hn, inv_one]⟩
      ext V
      exact ⟨fun ⟨V', hV', h⟩ => h ▸ hmem V' hV', fun hV => ⟨V⁻¹, hmem V hV, inv_inv V⟩⟩
    have hinv : ∀ a : ℝ, Inv.inv '' {W : ℂ | ‖W‖ = Real.exp a} = {W | ‖W‖ = Real.exp (-a)} := by
      intro a
      ext W
      constructor
      · rintro ⟨W, hW, rfl⟩
        show ‖W⁻¹‖ = _
        rw [norm_inv, show ‖W‖ = _ from hW, Real.exp_neg]
      · intro hW
        exact ⟨W⁻¹, by show ‖W⁻¹‖ = _; rw [norm_inv, show ‖W‖ = _ from hW, Real.exp_neg, inv_inv],
          inv_inv W⟩
    rw [h3, h0, h1]
    simp only [image_comp, hb, ht, hinv, neg_neg]
    refine ⟨rfl, ?_, N.torusPiece_image_sphere (Or.inr rfl)⟩
    congr 1
    ext x; simp

end Neck

end FloerAnalysis.Stab

end
