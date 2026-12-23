/-
A sphere of degree one spliced into the constant disk of the Riemann sphere.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# A sphere of degree one spliced into a constant disk

The Riemann sphere `ℙ¹`, with charts in `Fin 1 → ℂ`, carries the constant strip at `0` and the
strip that goes once over the sphere inside the disc of radius `1/4` about the middle point.  The
tangent bundle along the second is twisted twice, and multiplication by
`-(z - a) (z + a)`, `z = s + i t - 1/2`, for a small real `a`, carries the operator of the first
to that of the second: its two zeros are simple unless `a = 0`.

## Main definitions

* `FloerAnalysis.SphereSumModel.Line`: the Riemann sphere.
* `FloerAnalysis.SphereSumModel.pointRep`, `FloerAnalysis.SphereSumModel.sphereRep`: the two
  representatives.
* `FloerAnalysis.SphereSumModel.twist`: the map between their bundles.
-/

open scoped Manifold ContDiff
open Set Filter Topology HeegaardFloer Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FloerAnalysis.SphereSumModel

/-- The Riemann sphere, with charts in `Fin 1 → ℂ`. -/
def Line : Type := OnePoint ℂ

instance : TopologicalSpace Line := inferInstanceAs (TopologicalSpace (OnePoint ℂ))

/-- The coordinate line as `Fin 1 → ℂ`. -/
def toPi : ℂ ≃ₜ (Fin 1 → ℂ) := (Homeomorph.funUnique (Fin 1) ℂ).symm

/-- The coordinate `z`. -/
def chartFinite : OpenPartialHomeomorph Line (Fin 1 → ℂ) :=
  (show OpenPartialHomeomorph Line ℂ from chartZero).transHomeomorph toPi

/-- The coordinate `1 / z`. -/
def chartAtInfinity : OpenPartialHomeomorph Line (Fin 1 → ℂ) :=
  (show OpenPartialHomeomorph Line ℂ from chartInfty).transHomeomorph toPi

/-- A point of the plane as a point of the sphere. -/
def finite (z : ℂ) : Line := (z : OnePoint ℂ)

/-- The point at infinity of the sphere. -/
def infinity : Line := OnePoint.infty

instance : ChartedSpace (Fin 1 → ℂ) Line where
  atlas := {chartFinite, chartAtInfinity}
  chartAt x := OnePoint.elim (show OnePoint ℂ from x) chartAtInfinity fun _ => chartFinite
  mem_chart_source x := by
    induction x using OnePoint.rec with
    | infty =>
      show OnePoint.infty ∈ chartInfty.source
      simp [chartInfty_source]
    | coe z =>
      show (z : OnePoint ℂ) ∈ chartZero.source
      simp [chartZero_source]
  chart_mem_atlas x := by
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z => exact Or.inl rfl

theorem contDiffOn_toPi_comp {f : ℂ → ℂ} {s : Set ℂ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun w : Fin 1 → ℂ => toPi (f (toPi.symm w))) (toPi.symm ⁻¹' s) :=
  (contDiff_pi.2 fun _ => contDiff_id).comp_contDiffOn
    (hf.comp (contDiff_apply ℝ ℂ (0 : Fin 1)).contDiffOn fun _ h => h)

instance : IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ Line := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Fin 1 → ℂ) ∞ Line fun e e' he he' => ?_
  let _ : ChartedSpace ℂ (OnePoint ℂ) := sphereChartedSpace
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ atlas ℂ (OnePoint ℂ),
      e = (show OpenPartialHomeomorph Line ℂ from d).transHomeomorph toPi := by
    rcases he with rfl | rfl
    · exact ⟨_, chartZero_mem_atlas, rfl⟩
    · exact ⟨_, chartInfty_mem_atlas, rfl⟩
  obtain ⟨d', hd', rfl⟩ : ∃ d ∈ atlas ℂ (OnePoint ℂ),
      e' = (show OpenPartialHomeomorph Line ℂ from d).transHomeomorph toPi := by
    rcases he' with rfl | rfl
    · exact ⟨_, chartZero_mem_atlas, rfl⟩
    · exact ⟨_, chartInfty_mem_atlas, rfl⟩
  have h : ContDiffOn ℝ ∞ (d.symm ≫ₕ d') (d.symm ≫ₕ d').source :=
    ((contDiffOn_sphere_transition d d' hd hd').restrict_scalars ℝ).of_le le_top
  refine ((contDiffOn_toPi_comp h).congr_mono ?_ ?_)
  · intro w _
    rfl
  · intro w hw
    exact ⟨hw.1.1, hw.1.2⟩

theorem chartAt_finite (z : ℂ) : chartAt (Fin 1 → ℂ) (finite z) = chartFinite := rfl

theorem chartAt_infinity : chartAt (Fin 1 → ℂ) infinity = chartAtInfinity := rfl

theorem chartFinite_finite (z : ℂ) : chartFinite (finite z) = fun _ => z := by
  funext k
  show chartZero (z : OnePoint ℂ) = z
  simp

theorem chartAtInfinity_infinity : chartAtInfinity infinity = fun _ => (0 : ℂ) := by
  funext k
  show chartZero (sphereInv OnePoint.infty) = 0
  simp

theorem chartAtInfinity_finite {z : ℂ} (hz : z ≠ 0) :
    chartAtInfinity (finite z) = fun _ => z⁻¹ := by
  funext k
  show chartZero (sphereInv (z : OnePoint ℂ)) = z⁻¹
  simp [sphereInv_coe_of_ne hz]

/-- The complex structure of the sphere. -/
def lineStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) Line :=
  fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))

/-- The middle point of the strip. -/
def middle : ℝ × ℝ := (1 / 2, 0)

/-- The coordinate `s + i t - 1/2` about the middle. -/
def offset (q : ℝ × ℝ) : ℂ :=
  Complex.equivRealProd.symm q - Complex.equivRealProd.symm middle

theorem offset_eq (q : ℝ × ℝ) : offset q = q.1 + q.2 * Complex.I - 1 / 2 := by
  apply Complex.ext <;> simp [offset, middle]

theorem contDiff_offset : ContDiff ℝ ∞ offset :=
  Complex.equivRealProdCLM.symm.contDiff.sub contDiff_const

theorem continuous_offset : Continuous offset := contDiff_offset.continuous

/-- A bump about the middle, one up to the radius `1/12` and zero from the radius `1/4` on. -/
def bump : ContDiffBump (0 : ℂ) :=
  { rIn := 1 / 12, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

theorem bump_eq_one {z : ℂ} (h : ‖z‖ ≤ 1 / 12) : bump z = 1 :=
  bump.one_of_mem_closedBall (by simpa [bump] using h)

theorem bump_eq_zero {z : ℂ} (h : 1 / 4 ≤ ‖z‖) : bump z = 0 :=
  bump.zero_of_le_dist (by simpa [bump] using h)

theorem bump_ne_zero {z : ℂ} (h : ‖z‖ < 1 / 4) : bump z ≠ 0 :=
  (bump.pos_of_mem_ball (by simpa [bump] using h)).ne'

/-- The polynomial whose inverse frames the tangent spaces of the twisted strip. -/
def denominator (a : ℝ) (z : ℂ) : ℂ := z ^ 2 - (a : ℂ) ^ 2 * ((1 - bump z : ℝ) : ℂ)

theorem denominator_ne_zero {a : ℝ} (ha : |a| ≤ 1 / 24) {z : ℂ} (hz : z ≠ 0) :
    denominator a z ≠ 0 := by
  rcases le_or_gt ‖z‖ (1 / 12) with h | h
  · simp [denominator, bump_eq_one h, hz]
  · intro h0
    have h1 : ‖z ^ 2‖ = ‖(a : ℂ) ^ 2 * ((1 - bump z : ℝ) : ℂ)‖ := by
      rw [sub_eq_zero.1 h0]
    have h2 : |1 - bump z| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [bump.nonneg' z, bump.le_one (x := z)]
    rw [norm_pow, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at h1
    nlinarith [abs_nonneg a, abs_nonneg (1 - bump z), norm_nonneg z]

theorem denominator_of_le (a : ℝ) {z : ℂ} (h : 1 / 4 ≤ ‖z‖) :
    denominator a z = z ^ 2 - (a : ℂ) ^ 2 := by
  simp [denominator, bump_eq_zero h]

theorem denominator_of_small (a : ℝ) {z : ℂ} (h : ‖z‖ ≤ 1 / 12) : denominator a z = z ^ 2 := by
  simp [denominator, bump_eq_one h]

theorem contDiff_denominator (a : ℝ) : ContDiff ℝ ∞ (denominator a) :=
  (contDiff_id.pow 2).sub (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub bump.contDiff)))

open Classical in
/-- The map that goes once over the sphere inside the disc. -/
def sphereMap (q : ℝ × ℝ) : Line :=
  if offset q = 0 then infinity else finite ((bump (offset q) : ℂ) / offset q)

open Classical in
/-- The scalar of the frame along the map that goes over the sphere. -/
def frameScalar (a : ℝ) (q : ℝ × ℝ) : ℂ :=
  if offset q = 0 then 1 else -(denominator a (offset q))⁻¹

theorem frameScalar_ne_zero {a : ℝ} (ha : |a| ≤ 1 / 24) (q : ℝ × ℝ) : frameScalar a q ≠ 0 := by
  unfold frameScalar
  split_ifs with h
  · exact one_ne_zero
  · simpa using denominator_ne_zero ha h

/-- The constant strip at `0` with the standard frame. -/
def pointRep : StripRep 1 Line :=
  (fun _ => finite 0, fun _ => ContinuousLinearMap.id ℝ _, fun _ => ContinuousLinearMap.id ℝ _, 0)

/-- The strip that goes once over the sphere. -/
def sphereRep (a : ℝ) : StripRep 1 Line :=
  (sphereMap, fun q => frameScalar a q • ContinuousLinearMap.id ℝ _,
    fun q => (frameScalar a q)⁻¹ • ContinuousLinearMap.id ℝ _, 0)

/-- The map between the two bundles. -/
def twist (a : ℝ) (q : ℝ × ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  (-(offset q ^ 2 - (a : ℂ) ^ 2)) • ContinuousLinearMap.id ℝ _

/-- The two zeros of the map between the bundles. -/
def zeros (a : ℝ) : Fin 2 → ℝ × ℝ := ![(1 / 2 + a, 0), (1 / 2 - a, 0)]

/-- A continuous homotopy of scalars from the attached sphere to the map over the sphere. -/
def blend (a : ℝ × ℝ × ℝ) : ℝ :=
  (1 - a.1) * max (1 / 8 - ‖offset a.2‖) 0 + a.1 * bump (offset a.2)

open Classical in
/-- The homotopy from the attached sphere to the map over the sphere. -/
def homotopy (τ : ℝ) (q : ℝ × ℝ) : Line :=
  if offset q = 0 then infinity else finite ((blend (τ, q) : ℂ) / offset q)

theorem continuousOn_homotopy :
    ContinuousOn (fun a : ℝ × ℝ × ℝ => homotopy a.1 a.2) (Icc 0 1 ×ˢ strip) := by
  have hb : Continuous blend :=
    ((continuous_const.sub continuous_fst).mul (((continuous_const.sub
      (continuous_offset.comp continuous_snd).norm)).max continuous_const)).add
      (continuous_fst.mul (bump.continuous.comp (continuous_offset.comp continuous_snd)))
  have ho : Continuous fun a : ℝ × ℝ × ℝ => offset a.2 := continuous_offset.comp continuous_snd
  have hc : Continuous fun z : ℂ => finite z := OnePoint.continuous_coe
  rintro a ⟨hτ, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne (offset a.2) 0 with h | h
  · have hpos : 0 < blend a := by
      have h1 : blend a = (1 - a.1) * (1 / 8) + a.1 := by
        simp [blend, h, bump_eq_one (show ‖(0 : ℂ)‖ ≤ 1 / 12 by norm_num)]
      rw [h1]
      nlinarith [hτ.1, hτ.2]
    have hne : ∀ᶠ b in 𝓝 a, blend b ≠ 0 := hb.continuousAt.eventually_ne hpos.ne'
    refine ContinuousAt.congr
      (f := fun b => (show Line from sphereInv ((offset b.2 / (blend b : ℂ) : ℂ) : OnePoint ℂ)))
      ?_ ?_
    · exact (continuous_sphereInv.comp OnePoint.continuous_coe).continuousAt.comp
        (ho.continuousAt.div (Complex.continuous_ofReal.comp hb).continuousAt
          (by simpa using hpos.ne'))
    · filter_upwards [hne] with b hb'
      unfold homotopy
      split_ifs with h'
      · simp [h', infinity]
        rfl
      · rw [sphereInv_coe_of_ne (div_ne_zero h' (by simpa using hb')), inv_div]
        rfl
  · refine ContinuousAt.congr (f := fun b => finite ((blend b : ℂ) / offset b.2)) ?_ ?_
    · exact hc.continuousAt.comp ((Complex.continuous_ofReal.comp hb).continuousAt.div
        ho.continuousAt h)
    · filter_upwards [ho.continuousAt.eventually_ne h] with b hb'
      simp [homotopy, hb']

theorem homotopy_one (q : ℝ × ℝ) : homotopy 1 q = sphereMap q := by
  simp [homotopy, sphereMap, blend]

theorem homotopy_of_le {q : ℝ × ℝ} (h : 1 / 4 ≤ ‖offset q‖) (τ : ℝ) :
    homotopy τ q = finite 0 := by
  have h0 : offset q ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 : max (1 / 8 - ‖offset q‖) 0 = 0 := max_eq_right (by linarith)
  have h2 : blend (τ, q) = 0 := by simp only [blend]; rw [h1, bump_eq_zero h]; ring
  simp [homotopy, h0, h2]

theorem sphereMap_of_le {q : ℝ × ℝ} (h : 1 / 4 ≤ ‖offset q‖) : sphereMap q = finite 0 := by
  rw [← homotopy_one, homotopy_of_le h]

theorem sphereMap_ne {q : ℝ × ℝ} (h : ‖offset q‖ < 1 / 4) : sphereMap q ≠ finite 0 := by
  unfold sphereMap
  split_ifs with h0
  · exact OnePoint.infty_ne_coe 0
  · intro he
    have := OnePoint.coe_injective he
    simp [bump_ne_zero h, h0] at this

/-! ### Smoothness of the frames -/

/-- Near the middle the coordinate change carries the frame to the standard one. -/
theorem coordChange_frameScalar (a : ℝ) {q : ℝ × ℝ} (hq : offset q ≠ 0) (h : ‖offset q‖ ≤ 1 / 12)
    (w : Fin 1 → ℂ) :
    (tangentBundleCore 𝓘(ℝ, Fin 1 → ℂ) Line).coordChange
        (achart (Fin 1 → ℂ) (sphereMap q)) (achart (Fin 1 → ℂ) infinity) (sphereMap q)
        (frameScalar a q • w) = w := by
  have hz : sphereMap q = finite (offset q)⁻¹ := by
    simp [sphereMap, hq, bump_eq_one h]
  have hk : frameScalar a q = -(offset q ^ 2)⁻¹ := by
    simp [frameScalar, hq, denominator_of_small a h]
  rw [tangentBundleCore_coordChange_achart, hz]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    fderivWithin_univ, chartAt_finite, chartAt_infinity]
  rw [chartFinite_finite]
  have hev : (chartAtInfinity ∘ chartFinite.symm) =ᶠ[𝓝 fun _ => (offset q)⁻¹]
      fun W : Fin 1 → ℂ => fun _ => (W 0)⁻¹ := by
    filter_upwards [(continuous_apply (0 : Fin 1)).continuousAt.eventually_ne
      (inv_ne_zero hq)] with W hW
    show chartAtInfinity (finite (W 0)) = _
    rw [chartAtInfinity_finite hW]
  have hd : HasFDerivAt (fun W : Fin 1 → ℂ => fun _ : Fin 1 => (W 0)⁻¹)
      (ContinuousLinearMap.pi fun _ : Fin 1 =>
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (-((offset q)⁻¹ ^ 2)⁻¹)).restrictScalars ℝ).comp (ContinuousLinearMap.proj 0))
      fun _ => (offset q)⁻¹ :=
    hasFDerivAt_pi.2 fun _ => HasFDerivAt.comp (fun _ : Fin 1 => (offset q)⁻¹)
      ((hasDerivAt_inv (inv_ne_zero hq)).hasFDerivAt.restrictScalars ℝ)
      (hasFDerivAt_apply (0 : Fin 1) _)
  rw [(hev.fderiv_eq.trans hd.fderiv)]
  funext k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp [hk]
  field_simp

theorem contMDiffWithinAt_sphereMap (q₀ : ℝ × ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℂ) ∞ sphereMap q₀ := by
  have hb : ContDiff ℝ ∞ fun q => ((bump (offset q) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp contDiff_offset)
  refine contMDiffAt_iff_target.2 ⟨?_, contMDiffAt_iff_contDiffAt.2 ?_⟩
  · rcases eq_or_ne (offset q₀) 0 with h | h
    · refine ContinuousAt.congr (f := fun q => (show Line from
        sphereInv ((offset q : ℂ) : OnePoint ℂ))) ?_ ?_
      · exact (continuous_sphereInv.comp (OnePoint.continuous_coe.comp continuous_offset)
          ).continuousAt
      · filter_upwards [continuous_offset.norm.continuousAt.eventually_le_const
          (show ‖offset q₀‖ < 1 / 12 by rw [h]; norm_num)] with q hq
        unfold sphereMap
        split_ifs with h'
        · simp [h', infinity]
          rfl
        · rw [sphereInv_coe_of_ne h', bump_eq_one hq]
          simp [finite]
          rfl
    · refine ContinuousAt.congr (f := fun q => finite ((bump (offset q) : ℂ) / offset q)) ?_ ?_
      · exact OnePoint.continuous_coe.continuousAt.comp
          (hb.continuous.continuousAt.div continuous_offset.continuousAt h)
      · filter_upwards [continuous_offset.continuousAt.eventually_ne h] with q hq
        simp [sphereMap, hq]
  · rcases eq_or_ne (offset q₀) 0 with h | h
    · refine (contDiff_pi.2 fun _ : Fin 1 => contDiff_offset).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_offset.norm.continuousAt.eventually_le_const
          (show ‖offset q₀‖ < 1 / 12 by rw [h]; norm_num)] with q hq
      have hc : sphereMap q₀ = infinity := by simp [sphereMap, h]
      simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
        hc, chartAt_infinity]
      unfold sphereMap
      split_ifs with h'
      · rw [chartAtInfinity_infinity, h']
      · rw [bump_eq_one hq, chartAtInfinity_finite (div_ne_zero (by simp) h')]
        simp
    · refine ((contDiffAt_pi.2 fun _ : Fin 1 => hb.contDiffAt.mul
        (contDiff_offset.contDiffAt.inv h))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_offset.continuousAt.eventually_ne h] with q hq
      simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
      simp only [sphereMap, h, hq, if_false, chartAt_finite, chartFinite_finite, div_eq_mul_inv,
        Pi.inv_apply]

theorem contMDiffOn_sphereRep {e : ℝ} (he : |e| ≤ 1 / 24) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 1 → ℂ)) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => (⟨sphereMap a.1, (frameScalar e a.1 • a.2 : Fin 1 → ℂ)⟩ :
        TangentBundle 𝓘(ℝ, Fin 1 → ℂ) Line))
      (strip ×ˢ univ) := by
  refine fun a _ => ContMDiffAt.contMDiffWithinAt ?_
  refine Bundle.contMDiffAt_totalSpace.2
    ⟨(contMDiffWithinAt_sphereMap a.1).comp a contDiff_fst.contMDiff.contMDiffAt,
      contMDiffAt_iff_contDiffAt.2 ?_⟩
  rcases eq_or_ne (offset a.1) 0 with h | h
  · refine contDiff_snd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_offset.comp continuous_fst).norm.continuousAt.eventually_le_const
      (show ‖offset a.1‖ < 1 / 12 by rw [h]; norm_num)] with b hb
    have hc : sphereMap a.1 = infinity := by simp [sphereMap, h]
    show (tangentBundleCore 𝓘(ℝ, Fin 1 → ℂ) Line).coordChange
        (achart (Fin 1 → ℂ) (sphereMap b.1)) (achart (Fin 1 → ℂ) (sphereMap a.1))
        (sphereMap b.1) (frameScalar e b.1 • b.2) = b.2
    rw [hc]
    rcases eq_or_ne (offset b.1) 0 with h' | h'
    · have hk : frameScalar e b.1 • b.2 = b.2 := by simp [frameScalar, h']
      have hm : sphereMap b.1 = infinity := by simp [sphereMap, h']
      rw [hk, hm]
      exact (tangentBundleCore _ _).coordChange_self _ _ (mem_achart_source _ _) _
    · exact coordChange_frameScalar e h' hb b.2
  · have hk : ContDiffAt ℝ ∞ (fun q => -(denominator e (offset q))⁻¹) a.1 :=
      ((((contDiff_denominator e).comp contDiff_offset).contDiffAt).inv
        (denominator_ne_zero he h)).neg
    refine ((hk.comp a contDiffAt_fst).smul contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_offset.comp continuous_fst).continuousAt.eventually_ne h] with b hb'
    have hb : offset b.1 ≠ 0 := hb'
    have hsource : sphereMap b.1 ∈ (achart (Fin 1 → ℂ) (sphereMap b.1)).1.source :=
      mem_chart_source _ _
    have hc : achart (Fin 1 → ℂ) (sphereMap a.1) = achart (Fin 1 → ℂ) (sphereMap b.1) := by
      apply Subtype.ext
      simp [achart, sphereMap, h, hb, chartAt_finite]
    show (tangentBundleCore 𝓘(ℝ, Fin 1 → ℂ) Line).coordChange
        (achart (Fin 1 → ℂ) (sphereMap b.1)) (achart (Fin 1 → ℂ) (sphereMap a.1))
        (sphereMap b.1) (frameScalar e b.1 • b.2) = _
    rw [hc, (tangentBundleCore _ _).coordChange_self _ _ hsource]
    simp [frameScalar, hb]

theorem contMDiffOn_pointRep :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 1 → ℂ)) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => (⟨finite 0, a.2⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) Line)) (strip ×ˢ univ) := by
  refine fun a _ => ContMDiffAt.contMDiffWithinAt ?_
  refine Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_const,
    contMDiffAt_iff_contDiffAt.2 ?_⟩
  refine contDiff_snd.contDiffAt.congr_of_eventuallyEq (.of_eq (funext fun b => ?_))
  exact (tangentBundleCore 𝓘(ℝ, Fin 1 → ℂ) Line).coordChange_self _ _
    (mem_achart_source _ _) _

theorem sphereRep_complexStructure {a : ℝ} (ha : |a| ≤ 1 / 24) (q : ℝ × ℝ) (w : Fin 1 → ℂ) :
    (sphereRep a).coframe q (lineStructure q.1 ((sphereRep a).map q) ((sphereRep a).frame q w)) =
      Complex.I • w := by
  show (frameScalar a q)⁻¹ • (Complex.I • (frameScalar a q • w)) = Complex.I • w
  rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ (frameScalar_ne_zero ha q), one_mul]

theorem sphereRep_coframe_of_le (a : ℝ) {q : ℝ × ℝ} (h : 1 / 4 ≤ ‖offset q‖) :
    (sphereRep a).coframe q = twist a q := by
  have h0 : offset q ≠ 0 := norm_pos_iff.1 (by linarith)
  show (frameScalar a q)⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) = twist a q
  simp [frameScalar, h0, denominator_of_le a h, twist]

/-! ### The map between the bundles -/

theorem sphereRep_frame_coframe {a : ℝ} (ha : |a| ≤ 1 / 24) (q : ℝ × ℝ) :
    ((sphereRep a).frame q).comp ((sphereRep a).coframe q) = ContinuousLinearMap.id ℝ _ ∧
      ((sphereRep a).coframe q).comp ((sphereRep a).frame q) = ContinuousLinearMap.id ℝ _ := by
  constructor <;> ext w k <;>
    simp [sphereRep, StripRep.frame, StripRep.coframe, frameScalar_ne_zero ha q]

theorem contDiff_twist (a : ℝ) : ContDiff ℝ ∞ (twist a) :=
  ((contDiff_offset.pow 2).sub contDiff_const).neg.smul contDiff_const

theorem twist_apply (a : ℝ) (q : ℝ × ℝ) (w : Fin 1 → ℂ) :
    twist a q w = (-(offset q ^ 2 - (a : ℂ) ^ 2)) • w := rfl

theorem offset_zeros (a : ℝ) : offset (zeros a 0) = a ∧ offset (zeros a 1) = -(a : ℂ) := by
  constructor <;> simp [zeros, offset_eq]

theorem twist_zeros (a : ℝ) (k : Fin 2) : twist a (zeros a k) = 0 := by
  ext w i
  fin_cases k <;> simp [twist_apply, offset_zeros a]

theorem eq_zeros_of_twist_eq_zero {a : ℝ} {q : ℝ × ℝ}
    (h : offset q ^ 2 - (a : ℂ) ^ 2 = 0) : q ∈ range (zeros a) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h) with e | e
  · refine ⟨0, Complex.equivRealProd.symm.injective ?_⟩
    exact sub_left_injective ((offset_zeros a).1.trans e.symm)
  · refine ⟨1, Complex.equivRealProd.symm.injective ?_⟩
    exact sub_left_injective ((offset_zeros a).2.trans e.symm)

theorem bijective_twist {a : ℝ} {q : ℝ × ℝ} (hq : q ∉ range (zeros a)) :
    Function.Bijective (twist a q) := by
  have h : -(offset q ^ 2 - (a : ℂ) ^ 2) ≠ 0 := neg_ne_zero.2 (mt eq_zeros_of_twist_eq_zero hq)
  exact ⟨fun u w e => smul_right_injective _ h e,
    fun u => ⟨(-(offset q ^ 2 - (a : ℂ) ^ 2))⁻¹ • u, by rw [twist_apply, smul_smul,
      mul_inv_cancel₀ h, one_smul]⟩⟩

theorem zeros_mem_strip {a : ℝ} (ha : |a| ≤ 1 / 24) (k : Fin 2) : zeros a k ∈ strip := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  fin_cases k <;> simp [zeros, strip] <;> constructor <;> linarith

theorem twist_complexStructure {a : ℝ} (ha : |a| ≤ 1 / 24) (q : ℝ × ℝ) (w : Fin 1 → ℂ) :
    twist a q (pointRep.coframe q (lineStructure q.1 (pointRep.map q) (pointRep.frame q w))) =
      (sphereRep a).coframe q (lineStructure q.1 ((sphereRep a).map q)
        ((sphereRep a).frame q (twist a q w))) := by
  rw [sphereRep_complexStructure ha]
  exact (smul_comm (-(offset q ^ 2 - (a : ℂ) ^ 2)) Complex.I w)

theorem hasFDerivAt_twistScalar (a : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q => -(offset q ^ 2 - (a : ℂ) ^ 2))
      ((-(2 * offset q)) • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) q := by
  have h : HasFDerivAt offset (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) q :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.sub_const _
  refine ((h.mul h).sub_const ((a : ℂ) ^ 2)).neg.congr_fderiv ?_ |>.congr_of_eventuallyEq
    (.of_eq (funext fun x => by simp [sq]))
  ext <;> simp [two_mul, add_mul]

theorem fderivWithin_twist_comp (a : ℝ) {q : ℝ × ℝ} (hq : q ∈ strip)
    {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : DifferentiableWithinAt ℝ ξ strip q) :
    fderivWithin ℝ (fun x => (-(offset x ^ 2 - (a : ℂ) ^ 2)) • ξ x) strip q =
      (-(offset q ^ 2 - (a : ℂ) ^ 2)) • fderivWithin ℝ ξ strip q +
        ((-(2 * offset q)) • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)).smulRight (ξ q) :=
  ((hasFDerivAt_twistScalar a q).hasFDerivWithinAt.smul hξ.hasFDerivWithinAt).fderivWithin
    (((uniqueDiffOn_Icc (zero_lt_one' ℝ)).prod uniqueDiffOn_univ) q hq)

theorem fderivWithin_twist (a : ℝ) {q : ℝ × ℝ} (hq : q ∈ strip) (e : ℝ × ℝ)
    (w : Fin 1 → ℂ) :
    fderivWithin ℝ (twist a) strip q e w =
      (-(2 * offset q) * Complex.equivRealProd.symm e) • w := by
  have h := ((hasFDerivAt_twistScalar a q).hasFDerivWithinAt (s := strip)).smul_const
    (ContinuousLinearMap.id ℝ (Fin 1 → ℂ))
  show fderivWithin ℝ (fun x => (-(offset x ^ 2 - (a : ℂ) ^ 2)) •
    ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) strip q e w = _
  rw [h.fderivWithin (((uniqueDiffOn_Icc (zero_lt_one' ℝ)).prod uniqueDiffOn_univ) q hq)]
  rfl

theorem operator_twist {a : ℝ} (ha : |a| ≤ 1 / 24) {ξ : ℝ × ℝ → Fin 1 → ℂ}
    (hξ : ξ ∈ stripSections 1) :
    (sphereRep a).operator lineStructure (fun q => twist a q (ξ q)) =
      fun q => twist a q (pointRep.operator lineStructure ξ q) := by
  funext q
  by_cases hq : q ∈ strip
  · have hd : DifferentiableWithinAt ℝ ξ strip q :=
      (hξ.1.2.1 q hq).differentiableWithinAt (by simp)
    have h1 : pointRep.operator lineStructure ξ q = fderivWithin ℝ ξ strip q (1, 0) +
        Complex.I • fderivWithin ℝ ξ strip q (0, 1) := by
      simp only [StripRep.operator, if_pos hq]
      exact add_zero _
    have h2 : (sphereRep a).potential q = 0 := rfl
    have e1 : Complex.equivRealProdCLM.symm ((1, 0) : ℝ × ℝ) = (1 : ℂ) := by
      apply Complex.ext <;> simp
    have e2 : Complex.equivRealProdCLM.symm ((0, 1) : ℝ × ℝ) = Complex.I := by
      apply Complex.ext <;> simp
    rw [h1]
    simp only [StripRep.operator, if_pos hq, sphereRep_complexStructure ha, h2,
      fderivWithin_twist_comp a hq hd, twist_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply,
      ContinuousLinearEquiv.coe_coe, e1, e2, zero_apply, add_zero,
      smul_eq_mul, smul_add, smul_smul]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(2 * offset q) * ξ q k) * Complex.I_mul_I
  · simp [StripRep.operator, hq]

end FloerAnalysis.SphereSumModel
