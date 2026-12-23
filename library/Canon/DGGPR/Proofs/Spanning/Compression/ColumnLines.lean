/-
The two lines of the column beside the new core.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.Column
import Canon.DGGPR.Proofs.Spanning.Compression.CoreGraph

/-!
# The two lines of the column

The left line of the column runs forwards along the core, the right one forwards along the carried
vertical over the marked point of the band; along both the first coordinate direction points to
the side of the framing.

## Main results

* `DGGPR.Spanning.BandSurgery.columnChart_low`, `DGGPR.Spanning.BandSurgery.columnChart_high`.
* `DGGPR.Spanning.BandSurgery.mfderiv_columnChart_low`,
  `DGGPR.Spanning.BandSurgery.mfderiv_columnChart_high`.
-/

open scoped Manifold ContDiff Topology Real
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- The differential along a curve is its velocity. -/
theorem mfderiv_apply_eq_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {φ : E → X} {c : ℝ → E}
    {v : E} {t : ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ (2 + 1)) φ (c t))
    (hc : HasDerivAt c v t) :
    (mfderiv 𝓘(ℝ, E) (𝓡∂ (2 + 1)) φ (c t) v : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (φ ∘ c) t 1 := by
  rw [mfderiv_comp t hφ hc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hc.hasFDerivAt.fderiv]
  show _ = mfderiv 𝓘(ℝ, E) (𝓡∂ (2 + 1)) φ (c t) (ContinuousLinearMap.toSpanSingleton ℝ v 1)
  rw [ContinuousLinearMap.toSpanSingleton_apply_one]

theorem hasDerivAt_columnAngle (z : ℝ) : HasDerivAt columnAngle (π / 16) z :=
  ((((hasDerivAt_id z).sub_const (1 / 2)).mul_const (π / 16)).const_add (π / 4)).congr_deriv
    (one_mul _)

namespace BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The carried vertical lines, by time and point. -/
def carriedPoint (q : ℝ × S.surface.carrier) : B.manifold.carrier :=
  B.carry (swapPoint S.surface q.1 q.2)

/-- The carried lines over the line through the marked point across the band, by time and
height. -/
def markPlane (q : ℝ × ℝ) : B.manifold.carrier :=
  B.carriedPoint (q.1, B.band (0, q.2))

/-- The time on the right line of the column at a height. -/
def markTime (z : ℝ) : ℝ :=
  1 / 2 + Real.arctan (Real.tan (columnAngle z) / 2) / (2 * π)

theorem markTime_mem (z : ℝ) : markTime z ∈ Ioo (0 : ℝ) 1 := by
  rw [markTime, ← Canon.coe_middleTime]
  exact Ioo_subset_Ioo (by norm_num) (by norm_num) (Canon.middleTime_mem_Ioo _)

theorem hasDerivAt_markTime {z : ℝ} (hz : z ∈ Ioo (-2 : ℝ) 3) :
    ∃ d > (0 : ℝ), HasDerivAt markTime d z := by
  have hc := cos_columnAngle_pos hz
  have ha := hasDerivAt_columnAngle z
  exact ⟨_, by positivity, ((((Real.hasDerivAt_tan hc.ne').comp z ha).div_const 2).arctan.div_const
    (2 * π)).const_add (1 / 2)⟩

theorem mdifferentiableAt_carriedPoint {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : S.surface.carrier}
    (hx : ∀ u : ℝ, x ≠ B.band (u, 0)) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) B.carriedPoint (t, x) :=
  MDifferentiableAt.comp (g := B.carry) (t, x)
    ((B.isLocalDiffeomorphAt_carry (B.mem_exterior hx)).mdifferentiableAt (by simp))
    (mdifferentiableAt_swapPoint S.surface ht x)

theorem mdifferentiableAt_band_vertical (v : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => B.band (0, s)) v :=
  (B.isAnnularBand.contMDiff.mdifferentiableAt (by simp)).comp v
    ((hasDerivAt_const v (0 : ℝ)).prodMk (hasDerivAt_id v)).differentiableAt.mdifferentiableAt

theorem mdifferentiableAt_markPlane {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) B.markPlane (t, v) :=
  MDifferentiableAt.comp (g := B.carriedPoint) (f := fun q : ℝ × ℝ => (q.1, B.band (0, q.2))) (t, v)
    (B.mdifferentiableAt_carriedPoint ht fun u => B.band_ne_core hv u)
    (differentiableAt_fst.mdifferentiableAt.prodMk
      ((B.mdifferentiableAt_band_vertical v).comp (f := Prod.snd) (t, v)
        differentiableAt_snd.mdifferentiableAt))

/-- On the right half of the equatorial plane the coordinates are carried lines over the band. -/
theorem coreMap_eq_markPlane (φ : ℝ) {a : ℝ} (ha : 0 < a) :
    B.coreMap (φ, a, 0) =
      B.markPlane ((Canon.middleTime (Real.sin φ * a) : ℝ), Real.cos φ * a) := by
  rw [B.coreMap_eq_carry φ (Or.inl ha.ne'), mul_zero, neg_zero,
    show Complex.mk a 0 = (a : ℂ) from Complex.ext rfl rfl, Complex.arg_ofReal_of_nonneg ha.le,
    zero_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
  simp only [markPlane, carriedPoint, swapPoint, projIcc_val]

/-- The right line of the column is the vertical over the marked point. -/
theorem columnChart_high {z : ℝ} (hz : z ∈ Ioo (-2 : ℝ) 3) :
    B.columnChart (1 / 2, 3 / 4, z) = B.carriedPoint (markTime z, B.mark.pt) := by
  have hc := cos_columnAngle_pos hz
  rw [show B.columnChart (1 / 2, 3 / 4, z) =
      B.coreMap (columnAngle z, (1 / 2) / Real.cos (columnAngle z), 0) from congrArg B.coreMap
        (by simp only [columnMap]; rw [planeShear_high]; simp), 
    B.coreMap_eq_markPlane _ (by positivity),
    markPlane, mul_div_cancel₀ _ hc.ne', B.band_mark, markTime, ← Canon.coe_middleTime,
    Real.tan_eq_sin_div_cos]
  congr 4
  field_simp

/-- The left line of the column is the core. -/
theorem columnChart_low (z : ℝ) :
    B.columnChart (1 / 2, 1 / 4, z) = B.coreMap (columnAngle z, 0, 0) :=
  congrArg B.coreMap (by simp only [columnMap]; rw [planeShear_low]; simp)

/-- The direction of the carried vertical over the marked point. -/
def markTangent (t : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => B.carriedPoint (s, B.mark.pt)) t 1

/-- The framing of the carried vertical over the marked point. -/
def markNormal (t : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => B.carriedPoint (t, x)) B.mark.pt B.mark.vec

theorem mfderiv_markPlane {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) B.markPlane (t, 1 / 2) ((1 : ℝ), (0 : ℝ)) :
      EuclideanSpace ℝ (Fin (2 + 1))) = B.markTangent t ∧
    ∃ d > (0 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) B.markPlane (t, 1 / 2) ((0 : ℝ), (1 : ℝ)) :
        EuclideanSpace ℝ (Fin (2 + 1))) = d • B.markNormal t := by
  have hd := B.mdifferentiableAt_markPlane ht (v := 1 / 2) (by norm_num)
  constructor
  · have hc : HasDerivAt (fun s : ℝ => (s, (1 / 2 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    refine (mfderiv_apply_eq_velocity (c := fun s : ℝ => (s, (1 / 2 : ℝ))) (t := t) hd hc).trans ?_
    rw [show B.markPlane ∘ (fun s : ℝ => (s, (1 / 2 : ℝ))) =
      fun s => B.carriedPoint (s, B.mark.pt) from funext fun s => by
        simp only [comp_apply, markPlane, B.band_mark]]
    rfl
  · obtain ⟨c, hc0, hc⟩ := B.vec_mark
    refine ⟨c⁻¹, inv_pos.2 hc0, ?_⟩
    have hl : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) t).prodMk (hasDerivAt_id _)
    refine (mfderiv_apply_eq_velocity (c := fun s : ℝ => (t, s)) (t := 1 / 2) hd hl).trans ?_
    have hb : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun x => B.carriedPoint (t, x))
        (B.band (0, 1 / 2)) :=
      (B.mdifferentiableAt_carriedPoint ht fun u => B.band_ne_core (by norm_num) u).comp _
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have hline : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id _)
    rw [show B.markPlane ∘ (fun s : ℝ => (t, s)) =
      (fun x => B.carriedPoint (t, x)) ∘ B.band ∘ fun s : ℝ => ((0 : ℝ), s) from rfl,
      mfderiv_comp (f := B.band ∘ fun s : ℝ => ((0 : ℝ), s)) (1 / 2 : ℝ) hb
        (B.mdifferentiableAt_band_vertical _),
      mfderiv_comp (1 / 2 : ℝ) (B.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
        hline.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hline.hasFDerivAt.fderiv]
    show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => B.carriedPoint (t, x)) (B.band (0, 1 / 2))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.band (0, 1 / 2)
        (ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ), (1 : ℝ)) 1)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, markNormal, hc]
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => B.carriedPoint (t, x)) (B.band (0, 1 / 2)) with hL
    set w : EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.band (0, 1 / 2) ((0 : ℝ), (1 : ℝ))
    have hL' : L = mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => B.carriedPoint (t, x)) B.mark.pt := by
      rw [hL, B.band_mark]
    show L w = c⁻¹ • _
    refine Eq.trans ?_ (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) => c⁻¹ • M (c • w)) hL')
    rw [map_smul, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]

/-- Along the right line the chart runs forwards over the marked point, and its first coordinate
direction points to the side of the framing. -/
theorem mfderiv_columnChart_high {z : ℝ} (hz : z ∈ Ioo (-2 : ℝ) 3) :
    (∃ d > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.columnChart (1 / 2, 3 / 4, z)
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        d • B.markTangent (markTime z)) ∧
    ∃ d > (0 : ℝ), ∃ e : ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.columnChart (1 / 2, 3 / 4, z)
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
          d • B.markNormal (markTime z) + e • B.markTangent (markTime z) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.columnChart (1 / 2, 3 / 4, z) :=
    (B.contMDiffOn_columnChart.contMDiffAt
      (isOpen_columnRegion.mem_nhds hz)).mdifferentiableAt (by simp)
  obtain ⟨hT, d', hd', hN⟩ := B.mfderiv_markPlane (markTime_mem z)
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) B.markPlane (markTime z, 1 / 2)
  have hT' : L ((1 : ℝ), (0 : ℝ)) = B.markTangent (markTime z) := hT
  have hN' : L ((0 : ℝ), (1 : ℝ)) = d' • B.markNormal (markTime z) := hN
  constructor
  · obtain ⟨d, hd0, hτ⟩ := hasDerivAt_markTime hz
    refine ⟨d, hd0, ?_⟩
    have hl : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ), (3 / 4 : ℝ), s))
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) z :=
      (hasDerivAt_const z _).prodMk ((hasDerivAt_const z _).prodMk (hasDerivAt_id z))
    have hc : HasDerivAt (fun s : ℝ => (markTime s, (1 / 2 : ℝ))) (d, (0 : ℝ)) z :=
      hτ.prodMk (hasDerivAt_const z _)
    have he : B.columnChart ∘ (fun s : ℝ => ((1 / 2 : ℝ), (3 / 4 : ℝ), s)) =ᶠ[𝓝 z]
        B.markPlane ∘ fun s : ℝ => (markTime s, (1 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
      simp only [comp_apply, B.columnChart_high hs, markPlane, B.band_mark]
    refine (mfderiv_apply_eq_velocity
      (c := fun s : ℝ => ((1 / 2 : ℝ), (3 / 4 : ℝ), s)) (t := z) hd hl).trans ?_
    rw [he.mfderiv_eq]
    refine (mfderiv_apply_eq_velocity (c := fun s : ℝ => (markTime s, (1 / 2 : ℝ))) (t := z)
      (B.mdifferentiableAt_markPlane (markTime_mem z) (by norm_num)) hc).symm.trans ?_
    show L (d, 0) = _
    rw [show (d, (0 : ℝ)) = d • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, hT']
  · set φ := columnAngle z
    have hcos : 0 < Real.cos φ := cos_columnAngle_pos hz
    set a₀ := (1 / 2) / Real.cos φ with ha₀
    have hpos : (0 : ℝ) < a₀ := by positivity
    obtain ⟨e, hτ⟩ : ∃ e, HasDerivAt (fun a => (Canon.middleTime (Real.sin φ * a) : ℝ)) e a₀ :=
      ⟨_, (((((hasDerivAt_id a₀).const_mul (Real.sin φ)).arctan).div_const (2 * π)).const_add
        (1 / 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun a => by simp [Canon.coe_middleTime])⟩
    have ht : markTime z = (Canon.middleTime (Real.sin φ * a₀) : ℝ) := by
      rw [Canon.coe_middleTime, markTime, ha₀, Real.tan_eq_sin_div_cos]
      congr 3
      simp only [φ]
      field_simp
    have ha : Real.cos φ * a₀ = 1 / 2 := mul_div_cancel₀ _ hcos.ne'
    refine ⟨d', hd', (Real.cos φ)⁻¹ * e, ?_⟩
    -- the differential of the column map sends the first direction away from the core
    have hcol : fderiv ℝ columnMap (1 / 2, 3 / 4, z) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
        ((0 : ℝ), (Real.cos φ)⁻¹, (0 : ℝ)) := by
      have hl : HasDerivAt (fun s : ℝ => (s, (3 / 4 : ℝ), z)) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
          (1 / 2) := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      have hm := ((contDiffOn_columnMap.contDiffAt
        (isOpen_columnRegion.mem_nhds (show ((1 / 2 : ℝ), (3 / 4 : ℝ), z) ∈ columnRegion from
          hz))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) hl
      have hs : HasDerivAt (fun s : ℝ => (φ, s / Real.cos φ,
          (Real.sin (4 * π * s) / (4 * π) - (s - 1 / 2)) / Real.cos φ))
          ((0 : ℝ), (Real.cos φ)⁻¹, (0 : ℝ)) (1 / 2) := by
        refine ((hasDerivAt_const (1 / 2 : ℝ) φ).prodMk
          (((hasDerivAt_id (1 / 2 : ℝ)).div_const (Real.cos φ)).prodMk
            ((((((hasDerivAt_id (1 / 2 : ℝ)).const_mul (4 * π)).sin).div_const (4 * π)).sub
              ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2))).div_const
                (Real.cos φ)))).congr_deriv ?_
        have h2 : Real.cos (4 * π * (1 / 2)) = 1 := by
          rw [show 4 * π * (1 / 2) = 2 * π by ring, Real.cos_two_pi]
        simp only [id, mul_one, h2]
        exact Prod.ext rfl (Prod.ext (one_div _) (by field_simp; ring))
      refine hm.unique (hs.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
      simp [columnMap, planeShear, φ]
    set M : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (columnMap (1 / 2, 3 / 4, z))
    have hcm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) columnMap (1 / 2, 3 / 4, z) :=
      ((contDiffOn_columnMap.contDiffAt (isOpen_columnRegion.mem_nhds hz)).differentiableAt
        (by simp)).mdifferentiableAt
    rw [columnChart, mfderiv_comp (((1 / 2 : ℝ), (3 / 4 : ℝ), z) : ℝ × ℝ × ℝ)
      (B.contMDiff_coreMap.mdifferentiableAt (by simp)) hcm, mfderiv_eq_fderiv]
    show M (fderiv ℝ columnMap (1 / 2, 3 / 4, z) (1, 0, 0)) = _
    have hpt : columnMap (1 / 2, 3 / 4, z) = (φ, a₀, 0) := by
      simp only [columnMap]
      rw [planeShear_high]
      simp [φ, a₀]
    have hM : (M ((0 : ℝ), (1 : ℝ), (0 : ℝ))) = e • L (1, 0) + Real.cos φ • L (0, 1) := by
      have hl : HasDerivAt (fun a : ℝ => (φ, a, (0 : ℝ))) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) a₀ :=
        (hasDerivAt_const a₀ φ).prodMk ((hasDerivAt_id a₀).prodMk (hasDerivAt_const a₀ _))
      have hc : HasDerivAt (fun a : ℝ =>
          ((Canon.middleTime (Real.sin φ * a) : ℝ), Real.cos φ * a)) (e, Real.cos φ) a₀ :=
        hτ.prodMk (by simpa using (hasDerivAt_id a₀).const_mul (Real.cos φ))
      have hM' : M = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (φ, a₀, 0) := by
        simp only [M]
        rw [hpt]
      rw [hM']
      refine (mfderiv_apply_eq_velocity (c := fun a : ℝ => (φ, a, (0 : ℝ)))
        (B.contMDiff_coreMap.mdifferentiableAt (by simp)) hl).trans ?_
      have he : B.coreMap ∘ (fun a : ℝ => (φ, a, (0 : ℝ))) =ᶠ[𝓝 a₀] B.markPlane ∘ fun a : ℝ =>
          ((Canon.middleTime (Real.sin φ * a) : ℝ), Real.cos φ * a) := by
        filter_upwards [Ioi_mem_nhds hpos] with a ha' using B.coreMap_eq_markPlane φ ha'
      rw [he.mfderiv_eq]
      refine (mfderiv_apply_eq_velocity
        (c := fun a : ℝ => ((Canon.middleTime (Real.sin φ * a) : ℝ), Real.cos φ * a)) (t := a₀)
        (B.mdifferentiableAt_markPlane (ht ▸ markTime_mem z) (by positivity))
          hc).symm.trans ?_
      refine (congrArg (fun q : ℝ × ℝ =>
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) B.markPlane q :
          ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) (e, Real.cos φ))
        (Prod.ext ht.symm ha : ((Canon.middleTime (Real.sin φ * a₀) : ℝ), Real.cos φ * a₀) =
          (markTime z, (1 / 2 : ℝ)))).trans ?_
      show L (e, Real.cos φ) = _
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [hcol, show ((0 : ℝ), (Real.cos φ)⁻¹, (0 : ℝ)) =
      (Real.cos φ)⁻¹ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp, map_smul, hM, hT', hN', smul_add,
      smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hcos.ne', one_mul]
    exact add_comm _ _

/-- Along the left line the chart runs forwards along the core, and its first coordinate
direction is that of the framing. -/
theorem mfderiv_columnChart_low {z : ℝ} (hz : z ∈ Ioo (-2 : ℝ) 3) :
    (∃ d > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.columnChart (1 / 2, 1 / 4, z)
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        d • B.coreTangent (columnAngle z)) ∧
    ∃ d > (0 : ℝ), ∃ e : ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.columnChart (1 / 2, 1 / 4, z)
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
          d • B.coreNormal (columnAngle z) + e • B.coreTangent (columnAngle z) := by
  have hcd := ((contDiffOn_columnMap.contDiffAt (isOpen_columnRegion.mem_nhds
    (show ((1 / 2 : ℝ), (1 / 4 : ℝ), z) ∈ columnRegion from hz))).differentiableAt (by simp))
  set φ := columnAngle z
  have hcos : 0 < Real.cos φ := cos_columnAngle_pos hz
  have h3 : fderiv ℝ columnMap (1 / 2, 1 / 4, z) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
      (π / 16) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    have hl : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ), (1 / 4 : ℝ), s))
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) z :=
      (hasDerivAt_const z _).prodMk ((hasDerivAt_const z _).prodMk (hasDerivAt_id z))
    have ha := hasDerivAt_columnAngle z
    refine (hcd.hasFDerivAt.comp_hasDerivAt z hl).unique
      (((ha.prodMk ((hasDerivAt_const z (0 : ℝ)).prodMk
        (hasDerivAt_const z (0 : ℝ)))).congr_deriv (by simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_))
    simp only [comp_apply, columnMap]
    rw [planeShear_low]
    simp
  have h1 : fderiv ℝ columnMap (1 / 2, 1 / 4, z) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
      (Real.cos φ)⁻¹ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    have hl : HasDerivAt (fun s : ℝ => (s, (1 / 4 : ℝ), z)) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
        (1 / 2) := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    refine (hcd.hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) hl).unique
      ((((hasDerivAt_const (1 / 2 : ℝ) φ).prodMk
        ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).div_const (Real.cos φ)).prodMk
          (((((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul (4 * π)).sin).div_const
            (4 * π)).sub ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2))).div_const
              (Real.cos φ)))).congr_deriv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_))
    · simp
    · have : s + 1 / 4 - 3 / 4 = s - 1 / 2 := by ring
      simp only [columnMap, planeShear, comp_apply, this, id, φ, Pi.sub_apply]
  have hpt : columnMap (1 / 2, 1 / 4, z) = (φ, 0, 0) := by
    simp only [columnMap]
    rw [planeShear_low]
    simp [φ]
  have hcomp : ∀ v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.columnChart (1 / 2, 1 / 4, z) v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (φ, 0, 0) :
        ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))
          (fderiv ℝ columnMap (1 / 2, 1 / 4, z) v) := fun v => by
    rw [columnChart, mfderiv_comp (((1 / 2 : ℝ), (1 / 4 : ℝ), z) : ℝ × ℝ × ℝ)
      (B.contMDiff_coreMap.mdifferentiableAt (by simp)) hcd.mdifferentiableAt, mfderiv_eq_fderiv]
    exact congrArg (fun q : ℝ × ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap q :
      ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))
        (fderiv ℝ columnMap (1 / 2, 1 / 4, z) v)) hpt
  set M : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (φ, 0, 0)
  refine ⟨⟨π / 16, by positivity, (hcomp _).trans ?_⟩,
    ⟨(Real.cos φ)⁻¹, inv_pos.2 hcos, 0, (hcomp _).trans ?_⟩⟩
  · rw [h3]
    exact map_smul M _ _
  · rw [h1, zero_smul, add_zero]
    exact map_smul M _ _

end BandSurgery

end DGGPR.Spanning

end
