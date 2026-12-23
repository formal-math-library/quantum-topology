/-
Mollifiers on a manifold, each its own transpose, with kernels that are smooth off parameter zero.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ChartDensity
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.OperatorForm
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Mollifiers

Averaging in coordinate charts, patched together with functions whose weighted squares sum to
one, gives maps `A t` of fields which are their own transposes for the density, depend smoothly
on `t` and on the argument, are the projection to the fields at `t = 0`, have smooth kernels for
`t ≠ 0`, and move supports little when `t` is small.

## Main definitions

* `BVTheory.averagingWeight`: an even bump of total mass one.
* `BVTheory.CubeChart.mollify`: averaging in one chart.

## Main results

* `BVTheory.exists_mollifier`: the maps `A t`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- An even bump on coordinate space with integral one. -/
def averagingWeight (n : ℕ) : (Fin n → ℝ) → ℝ :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : Fin n → ℝ)).normed volume

/-- The bump is smooth. -/
theorem contDiff_averagingWeight (n : ℕ) : ContDiff ℝ ∞ (averagingWeight n) :=
  ContDiffBump.contDiff_normed _

/-- The bump has compact support. -/
theorem hasCompactSupport_averagingWeight (n : ℕ) : HasCompactSupport (averagingWeight n) :=
  ContDiffBump.hasCompactSupport_normed _

/-- The bump is even. -/
theorem averagingWeight_neg (z : Fin n → ℝ) : averagingWeight n (-z) = averagingWeight n z :=
  ContDiffBump.normed_neg _ z

/-- The bump has integral one. -/
theorem integral_averagingWeight (n : ℕ) : ∫ z, averagingWeight n z = 1 :=
  ContDiffBump.integral_normed _

namespace CubeChart

variable (e : CubeChart n M) (w : (Fin n → ℝ) → ℝ) (ρ : M → ℝ)

/-- The weighted reading of a function in the coordinates, zero off the target. -/
def read (f : M → ℝ) : (Fin n → ℝ) → ℝ :=
  e.target.indicator fun z => w z * (ρ (e.param z) * f (e.param z))

/-- The average over the scale `t` in the coordinates of the weighted reading of `f`. -/
def mollify (t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  ρ x * ∫ z, averagingWeight n z * e.read w ρ f (e.coord x - t • z)

/-- The reading vanishes off the image of the support of the cut-off. -/
theorem read_eq_zero (f : M → ℝ) {z : Fin n → ℝ} (hz : z ∉ e.coord '' tsupport ρ) :
    e.read w ρ f z = 0 := by
  by_cases hzt : z ∈ e.target
  · rw [read, indicator_of_mem hzt,
      show ρ (e.param z) = 0 from image_eq_zero_of_notMem_tsupport fun h =>
        hz ⟨_, h, e.coord_param z hzt⟩]
    simp
  · exact indicator_of_notMem hzt _

/-- The reading of a function that vanishes on the support of the cut-off is zero. -/
theorem read_eq_zero_of_forall {f : M → ℝ} (hf : ∀ y ∈ tsupport ρ, f y = 0) (z : Fin n → ℝ) :
    e.read w ρ f z = 0 := by
  by_cases hzt : z ∈ e.target
  · rw [read, indicator_of_mem hzt]
    by_cases h : e.param z ∈ tsupport ρ
    · simp [hf _ h]
    · simp [image_eq_zero_of_notMem_tsupport h]
  · exact indicator_of_notMem hzt _

/-- The reading is linear. -/
theorem read_add_smul (c : ℝ) (f g : M → ℝ) (z : Fin n → ℝ) :
    e.read w ρ (fun y => f y + c * g y) z = e.read w ρ f z + c * e.read w ρ g z := by
  by_cases hzt : z ∈ e.target
  · simp only [read, indicator_of_mem hzt]
    ring
  · simp [read, hzt]

/-- At scale zero the average is a multiplication. -/
theorem mollify_zero (f : M → ℝ) {x : M} (hρ : tsupport ρ ⊆ e.source) :
    e.mollify w ρ 0 f x = ρ x ^ 2 * w (e.coord x) * f x := by
  by_cases hx : x ∈ e.source
  · simp only [mollify, zero_smul, sub_zero, integral_mul_const, integral_averagingWeight, one_mul]
    rw [read, indicator_of_mem (e.coord_mem x hx), e.param_coord x hx]
    ring
  · simp [mollify, image_eq_zero_of_notMem_tsupport fun h => hx (hρ h)]

variable {w ρ} {m : ℕ}

/-- The image of the support of the cut-off is compact and in the target. -/
theorem isCompact_coord_image (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ e.source) :
    IsCompact (e.coord '' tsupport ρ) ∧ e.coord '' tsupport ρ ⊆ e.target :=
  ⟨hρc.image_of_continuousOn (e.contMDiffOn_coord.continuousOn.mono hρs),
    image_subset_iff.mpr fun y hy => e.coord_mem y (hρs hy)⟩

/-- The reading of a smooth family is a smooth family. -/
theorem contDiff_read (hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρs : tsupport ρ ⊆ e.source) (hw : ContDiffOn ℝ ∞ w e.target)
    {Φ : EuclideanSpace ℝ (Fin m) → M → ℝ}
    (hΦ : ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × M => Φ q.1 q.2) :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) => e.read w ρ (Φ q.1) q.2 := by
  obtain ⟨hK, hKt⟩ := e.isCompact_coord_image hρc hρs
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  by_cases hq : q.2 ∈ e.target
  · have hf : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) =>
        ρ (e.param q.2) * Φ q.1 (e.param q.2) :=
      contMDiff_iff_contDiff.mp ((hρ.comp (e.contMDiff_param.comp contDiff_snd.contMDiff)).mul
        (hΦ.comp (contDiff_fst.contMDiff.prodMk
          (e.contMDiff_param.comp contDiff_snd.contMDiff))))
    refine (((hw.contDiffAt (e.isOpen_target.mem_nhds hq)).comp q contDiffAt_snd).mul
      hf.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (e.isOpen_target.mem_nhds hq)] with p hp
    simp [read, indicator_of_mem (show p.2 ∈ e.target from hp)]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds fun h => hq (hKt h))] with p hp
    exact e.read_eq_zero w ρ _ hp

/-- The averages of a smooth family at smoothly varying scales are a smooth family. -/
theorem contMDiff_mollify (hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρs : tsupport ρ ⊆ e.source) (hw : ContDiffOn ℝ ∞ w e.target)
    {s : EuclideanSpace ℝ (Fin m) → ℝ} (hs : ContDiff ℝ ∞ s)
    {Φ : EuclideanSpace ℝ (Fin m) → M → ℝ}
    (hΦ : ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × M => Φ q.1 q.2) :
    ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × M => e.mollify w ρ (s q.1) (Φ q.1) q.2 := by
  obtain ⟨R, hR⟩ := (hasCompactSupport_averagingWeight n).isBounded.subset_closedBall 0
  have hI : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) =>
      ∫ z, averagingWeight n z * e.read w ρ (Φ p.1) (p.2 - s p.1 • z) := by
    refine contDiffOn_univ.mp (AngularForm.contDiffOn_integral
      (f := fun (p : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ)) (z : Fin n → ℝ) =>
        averagingWeight n z * e.read w ρ (Φ p.1) (p.2 - s p.1 • z)) isOpen_univ ?_
      (continuousOn_const (c := R)) fun p _ z hz => ?_)
    · exact (((contDiff_averagingWeight n).comp contDiff_snd).mul
        ((e.contDiff_read hρ hρc hρs hw hΦ).comp ((contDiff_fst.comp contDiff_fst).prodMk
          ((contDiff_snd.comp contDiff_fst).sub
            ((hs.comp (contDiff_fst.comp contDiff_fst)).smul contDiff_snd))))).contDiffOn
    · simpa using hR (subset_tsupport _ (left_ne_zero_of_mul hz))
  intro q
  by_cases hq : q.2 ∈ e.source
  · exact ((hρ.comp contMDiff_snd).contMDiffAt).mul
      (hI.contMDiff.contMDiffAt.comp q (contMDiffAt_fst.prodMk_space
        (((e.contMDiffOn_coord q.2 hq).contMDiffAt (e.isOpen_source.mem_nhds hq)).comp q
          contMDiffAt_snd)))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h => hq (hρs h))] with p hp
    simp [mollify, image_eq_zero_of_notMem_tsupport (show p.2 ∉ tsupport ρ from hp)]

variable [MeasurableSpace M] {μ : Measure M}

/-- An integral against the cut-off is an integral of the reading. -/
theorem integral_mul_eq (hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ) (hρs : tsupport ρ ⊆ e.source)
    (hwμ : ∀ g : M → ℝ, Continuous g →
      ∫ y in e.source, g y ∂μ = ∫ z in e.target, w z * g (e.param z))
    {f : M → ℝ} (hf : Continuous f) {G : (Fin n → ℝ) → ℝ} (hG : Continuous G) :
    ∫ y, ρ y * f y * G (e.coord y) ∂μ = ∫ z, e.read w ρ f z * G z := by
  have hc : Continuous fun y => ρ y * f y * G (e.coord y) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ e.source
    · exact (hρ.continuous.mul hf).continuousAt.mul (hG.continuousAt.comp
        ((e.contMDiffOn_coord.continuousOn y hy).continuousAt (e.isOpen_source.mem_nhds hy)))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds fun h => hy (hρs h)] with p hp
      simp [image_eq_zero_of_notMem_tsupport (show p ∉ tsupport ρ from hp)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source) fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hy (hρs h)],
    hwμ _ hc, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target)
      (f := fun z => e.read w ρ f z * G z) fun z hz => by simp [read, hz]]
  refine setIntegral_congr_fun e.isOpen_target.measurableSet fun z hz => ?_
  simp only [read, indicator_of_mem hz, e.coord_param z hz]
  ring

/-- Averaging in one chart is its own transpose. -/
theorem integral_mollify_comm (hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρs : tsupport ρ ⊆ e.source) (hw : ContDiffOn ℝ ∞ w e.target)
    (hwμ : ∀ g : M → ℝ, Continuous g →
      ∫ y in e.source, g y ∂μ = ∫ z in e.target, w z * g (e.param z))
    (t : ℝ) {f g : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) :
    ∫ x, f x * e.mollify w ρ t g x ∂μ = ∫ x, g x * e.mollify w ρ t f x ∂μ := by
  obtain ⟨hK, -⟩ := e.isCompact_coord_image hρc hρs
  have hr : ∀ h : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h → Continuous (e.read w ρ h) := fun h hh =>
    ((e.contDiff_read hρ hρc hρs hw (Φ := fun _ => h) (hh.comp contMDiff_snd)).comp
      ((contDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contDiff_id)).continuous
  suffices key : ∀ f g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g →
      ∫ x, f x * e.mollify w ρ t g x ∂μ =
        ∫ z, averagingWeight n z * ∫ b, e.read w ρ f b * e.read w ρ g (b - t • z) by
    have hF : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        e.read w ρ f p.1 * (averagingWeight n p.2 * e.read w ρ g (p.1 - t • p.2)) :=
      ((hr f hf).comp continuous_fst).mul (((contDiff_averagingWeight n).continuous.comp
        continuous_snd).mul ((hr g hg).comp (continuous_fst.sub (continuous_snd.const_smul t))))
    rw [key f g hf hg, key g f hg hf, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [averagingWeight_neg, smul_neg, sub_neg_eq_add]
    congr 1
    rw [← integral_add_right_eq_self (fun b => e.read w ρ g b * e.read w ρ f (b - t • z)) (t • z)]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp [mul_comm]
  intro f g hf hg
  have hF : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      e.read w ρ f p.1 * (averagingWeight n p.2 * e.read w ρ g (p.1 - t • p.2)) :=
    ((hr f hf).comp continuous_fst).mul (((contDiff_averagingWeight n).continuous.comp
      continuous_snd).mul ((hr g hg).comp (continuous_fst.sub (continuous_snd.const_smul t))))
  have hFc : HasCompactSupport fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      e.read w ρ f p.1 * (averagingWeight n p.2 * e.read w ρ g (p.1 - t • p.2)) :=
    HasCompactSupport.intro (hK.prod (hasCompactSupport_averagingWeight n)) fun p hp => by
      by_cases h1 : p.1 ∈ e.coord '' tsupport ρ
      · simp [image_eq_zero_of_notMem_tsupport (f := averagingWeight n) fun h2 => hp ⟨h1, h2⟩]
      · simp [e.read_eq_zero w ρ f h1]
  obtain ⟨R, hR⟩ := (hasCompactSupport_averagingWeight n).isBounded.subset_closedBall 0
  have hG : Continuous fun y => ∫ z, averagingWeight n z * e.read w ρ g (y - t • z) := by
    refine (continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun y z => averagingWeight n z * e.read w ρ g (y - t • z))
      (((contDiff_averagingWeight n).continuous.comp continuous_snd).mul ((hr g hg).comp
        (continuous_fst.sub (continuous_snd.const_smul t))))
      (isCompact_closedBall (0 : Fin n → ℝ) R)).congr fun y => ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    simp [image_eq_zero_of_notMem_tsupport (f := averagingWeight n) fun h => hz (hR h)]
  calc ∫ x, f x * e.mollify w ρ t g x ∂μ
      = ∫ x, ρ x * f x * (fun y => ∫ z, averagingWeight n z * e.read w ρ g (y - t • z))
          (e.coord x) ∂μ :=
        integral_congr_ae (.of_forall fun x => by simp only [mollify]; ring)
    _ = ∫ b, e.read w ρ f b * ∫ z, averagingWeight n z * e.read w ρ g (b - t • z) :=
        e.integral_mul_eq hρ hρs hwμ hf.continuous hG
    _ = ∫ b, ∫ z, e.read w ρ f b * (averagingWeight n z * e.read w ρ g (b - t • z)) := by
        simp only [integral_const_mul]
    _ = ∫ z, ∫ b, e.read w ρ f b * (averagingWeight n z * e.read w ρ g (b - t • z)) :=
        integral_integral_swap (hF.integrable_of_hasCompactSupport hFc)
    _ = _ := integral_congr_ae (.of_forall fun z => by
        dsimp only
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun b => by dsimp only; ring))

/-- The kernel of averaging at a scale other than zero. -/
def mollifyKernel (e : CubeChart n M) (ρ : M → ℝ) (t : ℝ) (x y : M) : ℝ :=
  |(t ^ n)⁻¹| * (ρ x * ρ y * averagingWeight n (t⁻¹ • (e.coord x - e.coord y)))

omit [MeasurableSpace M] in
/-- The kernel is smooth. -/
theorem contMDiff_mollifyKernel (hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρs : tsupport ρ ⊆ e.source) (t : ℝ) :
    ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun p : M × M => e.mollifyKernel ρ t p.1 p.2 := by
  intro p
  by_cases hp : p.1 ∈ e.source ∧ p.2 ∈ e.source
  · have hc : ∀ y ∈ e.source, ContMDiffAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ e.coord y := fun y hy =>
      (e.contMDiffOn_coord y hy).contMDiffAt (e.isOpen_source.mem_nhds hy)
    exact contMDiffAt_const.mul ((((hρ.comp contMDiff_fst).mul
      (hρ.comp contMDiff_snd)).contMDiffAt).mul
        (((contDiff_averagingWeight n).comp (contDiff_id.const_smul t⁻¹)).contMDiff.contMDiffAt.comp
          p (((hc _ hp.1).comp p contMDiffAt_fst).sub ((hc _ hp.2).comp p contMDiffAt_snd))))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    rcases not_and_or.mp hp with h | h
    · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h' => h (hρs h'))] with q hq
      simp [mollifyKernel, image_eq_zero_of_notMem_tsupport (show q.1 ∉ tsupport ρ from hq)]
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h' => h (hρs h'))] with q hq
      simp [mollifyKernel, image_eq_zero_of_notMem_tsupport (show q.2 ∉ tsupport ρ from hq)]

/-- Off scale zero averaging is the integral operator of the kernel. -/
theorem mollify_eq_integral (hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ) (hρs : tsupport ρ ⊆ e.source)
    (hwμ : ∀ g : M → ℝ, Continuous g →
      ∫ y in e.source, g y ∂μ = ∫ z in e.target, w z * g (e.param z))
    {t : ℝ} (ht : t ≠ 0) {f : M → ℝ} (hf : Continuous f) (x : M) :
    e.mollify w ρ t f x = ∫ y, e.mollifyKernel ρ t x y * f y ∂μ := by
  have hG : Continuous fun z => averagingWeight n (t⁻¹ • (e.coord x - z)) :=
    (contDiff_averagingWeight n).continuous.comp
      ((Continuous.sub (f := fun _ => e.coord x) continuous_const continuous_id).const_smul t⁻¹)
  have h : ∫ z, averagingWeight n z * e.read w ρ f (e.coord x - t • z) =
      |(t ^ n)⁻¹| * ∫ z, e.read w ρ f z * averagingWeight n (t⁻¹ • (e.coord x - z)) := by
    have h1 := Measure.integral_comp_smul (volume : Measure (Fin n → ℝ))
      (fun z => averagingWeight n (t⁻¹ • z) * e.read w ρ f (e.coord x - z)) t
    simp only [inv_smul_smul₀ ht, Module.finrank_fin_fun, smul_eq_mul] at h1
    rw [h1, ← integral_sub_left_eq_self _ volume (e.coord x)]
    refine congrArg _ (integral_congr_ae (.of_forall fun z => ?_))
    simp [mul_comm]
  rw [mollify, h, ← e.integral_mul_eq hρ hρs hwμ hf hG, ← integral_const_mul,
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by simp only [mollifyKernel]; ring)

end CubeChart

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M}

omit [SecondCountableTopology M] in
/-- Charts with weights of the density and functions whose weighted squares sum to one. -/
theorem exists_weightedCharts [SecondCountableTopology M] (hμ : IsSmoothPositiveDensity n μ) :
    ∃ (e : M → CubeChart n M) (w : M → (Fin n → ℝ) → ℝ) (ρ : M → M → ℝ),
      (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
        tsupport (ρ i) ⊆ (e i).source ∧ ContDiffOn ℝ ∞ (w i) (e i).target ∧
        ∀ g : M → ℝ, Continuous g →
          ∫ y in (e i).source, g y ∂μ = ∫ z in (e i).target, w i z * g ((e i).param z)) ∧
      LocallyFinite (fun i => tsupport (ρ i)) ∧
      ∀ x, ∑ᶠ i, ρ i x ^ 2 * w i ((e i).coord x) = 1 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  choose C hC hCn using fun i : M => WeaklyLocallyCompactSpace.exists_compact_mem_nhds i
  choose e he1 he2 using fun i : M => exists_cubeChart (n := n) (isOpen_interior (s := C i))
    (mem_interior_iff_mem_nhds.mpr (hCn i))
  choose w hw hwpos hwμ using fun i : M => (e i).exists_density hμ
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun i => (e i).source) (fun i => (e i).isOpen_source) fun x _ => mem_iUnion.mpr ⟨x, he1 x⟩
  have hlf : LocallyFinite fun i => tsupport (p i) := p.locallyFinite.closure
  have hterm : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => p i x ^ 2 * w i ((e i).coord x) := by
    intro i x
    by_cases hx : x ∈ (e i).source
    · exact (((p i).contMDiff.pow 2).contMDiffAt).mul
        (((hw i).contDiffAt ((e i).isOpen_target.mem_nhds
          ((e i).coord_mem x hx))).contMDiffAt.comp x
          (((e i).contMDiffOn_coord x hx).contMDiffAt ((e i).isOpen_source.mem_nhds hx)))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds fun h => hx (hp i h)] with y hy
      simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (p i) from hy)]
  set S : M → ℝ := fun x => ∑ᶠ i, p i x ^ 2 * w i ((e i).coord x)
  have hS : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ S := contMDiff_finsum hterm
    (p.locallyFinite.subset fun i x hx => fun h => hx (by simp [h]))
  have hnn : ∀ i x, 0 ≤ p i x ^ 2 * w i ((e i).coord x) := fun i x => by
    by_cases hx : x ∈ (e i).source
    · exact mul_nonneg (sq_nonneg _) (hwpos i _ ((e i).coord_mem x hx)).le
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hp i h)]
  have hSpos : ∀ x, 0 < S x := fun x => by
    obtain ⟨i, hi⟩ := p.exists_pos_of_mem (mem_univ x)
    exact finsum_pos (fun j => hnn j x) ⟨i, mul_pos (pow_pos hi 2) (hwpos i _
      ((e i).coord_mem x (hp i (subset_tsupport _ hi.ne'))))⟩
      ((p.locallyFinite.point_finite x).subset fun j hj => fun h => hj (by simp [h]))
  have hr : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => (Real.sqrt (S x))⁻¹ := fun x =>
    ContMDiffAt.comp (g := fun r => (Real.sqrt r)⁻¹) x
      ((Real.contDiffAt_sqrt (hSpos x).ne').inv (Real.sqrt_pos.mpr (hSpos x)).ne').contMDiffAt
      hS.contMDiffAt
  refine ⟨e, w, fun i x => p i x * (Real.sqrt (S x))⁻¹, fun i => ⟨(p i).contMDiff.mul hr,
    ?_, tsupport_mul_subset_left.trans (hp i), hw i, hwμ i⟩,
    hlf.subset fun i => tsupport_mul_subset_left, fun x => ?_⟩
  · exact (hC i).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mul_subset_left.trans ((hp i).trans ((he2 i).trans interior_subset)))
  · calc ∑ᶠ i, (p i x * (Real.sqrt (S x))⁻¹) ^ 2 * w i ((e i).coord x)
        = ∑ᶠ i, p i x ^ 2 * w i ((e i).coord x) * (S x)⁻¹ := finsum_congr fun i => by
          rw [mul_pow, inv_pow, Real.sq_sqrt (hSpos x).le]
          ring
      _ = S x * (S x)⁻¹ := (finsum_mul _ _).symm
      _ = 1 := mul_inv_cancel₀ (hSpos x).ne'

variable (E : FieldBundle n M)

/-- **The mollifier.** -/
theorem exists_mollifier (hμ : IsSmoothPositiveDensity n μ) :
    ∃ A : ℝ → FieldOp E,
      (∀ t, IsTransposePair μ (A t) (A t) ∧ IsHomogeneousFieldMap 0 (A t)) ∧
      (∀ (m : ℕ) (s : EuclideanSpace ℝ (Fin m) → ℝ)
        (Φ : EuclideanSpace ℝ (Fin m) → M → Fin E.size → ℝ), ContDiff ℝ ∞ s →
        ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
            (fun q : EuclideanSpace ℝ (Fin m) × M => Φ q.1 q.2) →
          ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
            fun q : EuclideanSpace ℝ (Fin m) × M => A (s q.1) (Φ q.1) q.2) ∧
      (∀ u, A 0 u = E.projectField u) ∧
      (∀ t, t ≠ 0 → HasSmoothKernel μ (opForm μ (A t))) ∧
      ∀ x, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u : M → Fin E.size → ℝ,
        tsupport u ⊆ V → tsupport (A t u) ⊆ U := by
  classical
  have := hμ.isLocallyFiniteMeasure
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨e, w, ρ, hρ, hlf, hsum⟩ := exists_weightedCharts hμ
  -- the scalar averages and the maps
  let m : ℝ → (M → ℝ) → M → ℝ := fun t f x => ∑ᶠ i, (e i).mollify (w i) (ρ i) t f x
  let A : ℝ → FieldOp E := fun t u x a =>
    ∑ b, E.proj x a b * m t (fun y => E.projectField u y b) x
  have hfin : ∀ C : Set M, IsCompact C → ∃ s : Finset M,
      ∀ i, (tsupport (ρ i) ∩ C).Nonempty → i ∈ s := fun C hC =>
    ⟨(hlf.finite_nonempty_inter_compact hC).toFinset, fun i hi => by simpa using hi⟩
  have hzero : ∀ i t f x, x ∉ tsupport (ρ i) → (e i).mollify (w i) (ρ i) t f x = 0 :=
    fun i t f x hx => by simp [CubeChart.mollify, image_eq_zero_of_notMem_tsupport hx]
  have hm : ∀ (C : Set M) (s : Finset M), (∀ i, (tsupport (ρ i) ∩ C).Nonempty → i ∈ s) →
      ∀ t f, ∀ x ∈ C, m t f x = ∑ i ∈ s, (e i).mollify (w i) (ρ i) t f x := fun C s hs t f x hx =>
    finsum_eq_sum_of_support_subset _ fun i hi =>
      hs i ⟨x, by_contra fun h => hi (hzero i t f x h), hx⟩
  have hmS : ∀ (k : ℕ) (s : EuclideanSpace ℝ (Fin k) → ℝ), ContDiff ℝ ∞ s →
      ∀ Φ : EuclideanSpace ℝ (Fin k) → M → ℝ,
      ContMDiff ((𝓡 k).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun q : EuclideanSpace ℝ (Fin k) × M => Φ q.1 q.2) →
      ContMDiff ((𝓡 k).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin k) × M => m (s q.1) (Φ q.1) q.2 := fun k s hs Φ hΦ =>
    contMDiff_finsum (fun i => (e i).contMDiff_mollify (hρ i).1 (hρ i).2.1 (hρ i).2.2.1
      (hρ i).2.2.2.1 hs hΦ) ((hlf.preimage_continuous continuous_snd).subset fun i q hq =>
        by_contra fun h => hq (hzero i _ _ _ h))
  have hu' : ∀ {u : M → Fin E.size → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      ∀ b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => E.projectField u y b := fun hu b =>
    contMDiff_pi_space.mp (contMDiff_projectField hu) b
  have hAS : ∀ (k : ℕ) (s : EuclideanSpace ℝ (Fin k) → ℝ)
      (Φ : EuclideanSpace ℝ (Fin k) → M → Fin E.size → ℝ), ContDiff ℝ ∞ s →
      ContMDiff ((𝓡 k).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          (fun q : EuclideanSpace ℝ (Fin k) × M => Φ q.1 q.2) →
        ContMDiff ((𝓡 k).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          fun q : EuclideanSpace ℝ (Fin k) × M => A (s q.1) (Φ q.1) q.2 := fun k s Φ hs hΦ =>
    contMDiff_pi_space.mpr fun a => contMDiff_finsetSum fun b _ =>
      ((E.contMDiff_proj a b).comp contMDiff_snd).mul
        (hmS k s hs (fun p y => E.projectField (Φ p) y b) (by
          simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct]
          exact contMDiff_finsetSum fun c _ =>
            ((E.contMDiff_proj b c).comp contMDiff_snd).mul (contMDiff_pi_space.mp hΦ c)))
  have hmc : ∀ i t {f : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      Continuous ((e i).mollify (w i) (ρ i) t f) := fun i t f hf =>
    ((e i).contMDiff_mollify (hρ i).1 (hρ i).2.1 (hρ i).2.2.1 (hρ i).2.2.2.1
      (contDiff_const (c := t)) (Φ := fun _ => f) (hf.comp contMDiff_snd)).continuous.comp
        ((continuous_const (y := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk continuous_id)
  -- linearity
  have hml : ∀ t (c : ℝ) {f g : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
        m t (fun y => f y + c * g y) x = m t f x + c * m t g x := by
    intro t c f g hf hg x
    obtain ⟨s, hs⟩ := hfin {x} isCompact_singleton
    rw [hm _ s hs t _ x rfl, hm _ s hs t f x rfl, hm _ s hs t g x rfl, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hI : ∀ {f : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → Integrable fun z =>
        averagingWeight n z * (e i).read (w i) (ρ i) f ((e i).coord x - t • z) := fun {f} hf =>
      ((contDiff_averagingWeight n).continuous.mul ((((e i).contDiff_read (hρ i).1 (hρ i).2.1
        (hρ i).2.2.1 (hρ i).2.2.2.1 (Φ := fun _ => f) (hf.comp contMDiff_snd)).comp
          ((contDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk
            contDiff_id)).continuous.comp
            (continuous_const.sub (continuous_id.const_smul t)))).integrable_of_hasCompactSupport
        (hasCompactSupport_averagingWeight n).mul_right
    simp only [CubeChart.mollify, CubeChart.read_add_smul, mul_add, mul_left_comm _ c]
    rw [integral_add (hI hf) ((hI hg).const_mul c), integral_const_mul]
    ring
  have hloc : ∀ t f x, (∀ i, x ∈ tsupport (ρ i) → ∀ y ∈ tsupport (ρ i), f y = 0) →
      m t f x = 0 := fun t f x h =>
    finsum_eq_zero_of_forall_eq_zero fun i => by
      by_cases hx : x ∈ tsupport (ρ i)
      · simp [CubeChart.mollify, (e i).read_eq_zero_of_forall (w i) (ρ i) (h i hx)]
      · exact hzero i t f x hx
  have hm0 : ∀ t x, m t (fun _ => (0 : ℝ)) x = 0 := fun t x => hloc t _ x fun _ _ _ _ => rfl
  have hAp : ∀ t, IsProperFieldMap (A t) := fun t => {
    map_add := fun u v hu hv => funext fun x => funext fun a => by
      simp only [A, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_add, show m t (fun y => E.projectField u y b) x +
            m t (fun y => E.projectField v y b) x
          = m t (fun y => E.projectField u y b) x + 1 * m t (fun y => E.projectField v y b) x by
            rw [one_mul], ← hml t 1 (hu' hu b) (hu' hv b) x]
      refine congrArg (fun f => E.proj x a b * m t f x) (funext fun y => ?_)
      simp [FieldBundle.projectField, Matrix.mulVec_add]
    map_smul := fun c u hu => funext fun x => funext fun a => by
      simp only [A, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h := hml t c (contMDiff_const (c := (0 : ℝ))) (hu' hu b) x
      rw [hm0, zero_add] at h
      rw [mul_left_comm c, ← h]
      refine congrArg (fun f => E.proj x a b * m t f x) (funext fun y => ?_)
      simp [FieldBundle.projectField, Matrix.mulVec_smul]
    contMDiff_family := fun k Φ hΦ => hAS k (fun _ => t) Φ contDiff_const hΦ
    apply_projectField := fun u _ => by simp only [A, projectField_idem]
    projectField_apply := fun u _ => funext fun x => by
      show (E.proj x).mulVec ((E.proj x).mulVec fun b => m t (fun y => E.projectField u y b) x) =
        (E.proj x).mulVec fun b => m t (fun y => E.projectField u y b) x
      rw [Matrix.mulVec_mulVec, E.proj_mul_proj]
    exists_input := fun C hC => by
      obtain ⟨s, hs⟩ := hfin C hC
      refine ⟨⋃ i ∈ s, tsupport (ρ i), s.isCompact_biUnion fun i _ => (hρ i).2.1,
        fun u _ hu x hx => funext fun a => Finset.sum_eq_zero fun b _ => ?_⟩
      rw [hm C s hs t _ x hx, Finset.sum_eq_zero fun i hi => ?_, mul_zero]
      have hf : ∀ y ∈ tsupport (ρ i), E.projectField u y b = 0 := fun y hy => by
        simp [FieldBundle.projectField, (hu y (Set.mem_biUnion hi hy)).eq_of_nhds]
      simp [CubeChart.mollify, (e i).read_eq_zero_of_forall (w i) (ρ i) hf]
    exists_output := fun C hC => by
      obtain ⟨s, hs⟩ := hfin C hC
      refine ⟨⋃ i ∈ s, tsupport (ρ i), s.isCompact_biUnion fun i _ => (hρ i).2.1,
        fun u _ hu x hx => funext fun a => Finset.sum_eq_zero fun b _ => ?_⟩
      rw [show m t (fun y => E.projectField u y b) x = 0 from
        hloc t _ x fun i hxi y hy => ?_, mul_zero]
      simp [FieldBundle.projectField, image_eq_zero_of_notMem_tsupport fun h =>
        hx (Set.mem_biUnion (hs i ⟨y, hy, hu h⟩) hxi)] }
  have hsym : ∀ (v : M → Fin E.size → ℝ) (g : Fin E.size → ℝ) x,
      ∑ a, (∑ b, E.proj x a b * g b) * v x a = ∑ b, E.projectField v x b * g b := fun v g x => by
    simp only [Finset.sum_mul, FieldBundle.projectField, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hT : E.proj x b a = E.proj x a b := congrFun (congrFun (E.proj_transpose x) a) b
    rw [hT]
    ring
  refine ⟨A, fun t => ⟨⟨hAp t, hAp t, fun u v hu huc hv hvc => ?_⟩, fun u hu a x hz => ?_⟩, hAS,
    fun u => funext fun x => ?_, fun t ht => ?_, fun x U hU => ?_⟩
  · -- its own transpose
    obtain ⟨s, hs⟩ := hfin _ (huc.union hvc)
    have hexp : ∀ u v : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → HasCompactSupport v →
        (∀ i, (tsupport (ρ i) ∩ tsupport v).Nonempty → i ∈ s) →
        ∫ x, ∑ a, A t u x a * v x a ∂μ = ∑ b, ∑ i ∈ s, ∫ x, E.projectField v x b *
          (e i).mollify (w i) (ρ i) t (fun y => E.projectField u y b) x ∂μ := by
      intro u v hu hv hvc hs'
      have hI : ∀ b i, Integrable (fun x => E.projectField v x b *
          (e i).mollify (w i) (ρ i) t (fun y => E.projectField u y b) x) μ := fun b i =>
        ((hu' hv b).continuous.mul (hmc i t (hu' hu b))).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hvc fun y hy => by
            simp [FieldBundle.projectField, image_eq_zero_of_notMem_tsupport hy])
      rw [Finset.sum_congr rfl fun b _ => (integral_finsetSum s fun i _ => hI b i).symm,
        ← integral_finsetSum _ fun b _ => integrable_finsetSum _ fun i _ => hI b i]
      refine integral_congr_ae (.of_forall fun x => (hsym v _ x).trans
        (Finset.sum_congr rfl fun b _ => ?_))
      by_cases hx : x ∈ tsupport v
      · rw [hm _ s hs' t _ x hx, Finset.mul_sum]
      · simp [FieldBundle.projectField, image_eq_zero_of_notMem_tsupport hx]
    rw [hexp u v hu hv hvc fun i hi => hs i (hi.mono (inter_subset_inter_right _
        subset_union_right)),
      integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ =>
        mul_comm (u x a) (A t v x a)),
      hexp v u hv hu huc fun i hi => hs i (hi.mono (inter_subset_inter_right _ subset_union_left))]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      (e i).integral_mollify_comm (hρ i).1 (hρ i).2.1 (hρ i).2.2.1 (hρ i).2.2.2.1 (hρ i).2.2.2.2 t
        (hu' hv b) (hu' hu b)
  · -- degree zero
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : E.degree a = E.degree b
    · rw [show (fun y => E.projectField u y b) = fun _ => (0 : ℝ) from funext fun y => ?_, hm0,
        mul_zero]
      show ∑ c, E.proj y b c * u y c = 0
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : E.degree b = E.degree c
      · rw [hz y c (by omega), mul_zero]
      · rw [E.proj_eq_zero y b c hc, zero_mul]
    · rw [E.proj_eq_zero x a b hb, zero_mul]
  · -- scale zero
    show (E.proj x).mulVec (fun b => m 0 (fun y => E.projectField u y b) x) = E.projectField u x
    have h0 : ∀ f : M → ℝ, m 0 f x = f x := fun f => by
      obtain ⟨s, hs⟩ := hfin {x} isCompact_singleton
      rw [hm _ s hs 0 f x rfl, Finset.sum_congr rfl fun i _ =>
        (e i).mollify_zero (w i) (ρ i) f (x := x) (hρ i).2.2.1, ← Finset.sum_mul,
        ← finsum_eq_sum_of_support_subset _ fun i hi => hs i ⟨x, by_contra fun h => hi (by
          simp [image_eq_zero_of_notMem_tsupport h]), rfl⟩, hsum x, one_mul]
    simp only [h0]
    show (E.proj x).mulVec ((E.proj x).mulVec (u x)) = (E.proj x).mulVec (u x)
    rw [Matrix.mulVec_mulVec, E.proj_mul_proj]
  · -- smooth kernels
    let k : M → M → ℝ := fun x y => ∑ᶠ i, (e i).mollifyKernel (ρ i) t x y
    let K : Kernel E 2 := fun z α =>
      ∑ b, E.proj (z 0) (α 0) b * k (z 0) (z 1) * E.proj (z 1) b (α 1)
    have hk : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun p : M × M => k p.1 p.2 :=
      contMDiff_finsum (fun i => (e i).contMDiff_mollifyKernel (hρ i).1 (hρ i).2.2.1 t)
        ((hlf.preimage_continuous continuous_fst).subset fun i p hp => by_contra fun h => hp (by
          simp [CubeChart.mollifyKernel,
            image_eq_zero_of_notMem_tsupport (show p.1 ∉ tsupport (ρ i) from h)]))
    have hK : IsSmoothKernel K := contMDiff_pi_space.mpr fun α => contMDiff_finsetSum fun b _ =>
      (((E.contMDiff_proj (α 0) b).comp (contMDiff_pow_apply 0)).mul
        (hk.comp ((contMDiff_pow_apply 0).prodMk (contMDiff_pow_apply 1)))).mul
          ((E.contMDiff_proj b (α 1)).comp (contMDiff_pow_apply 1))
    refine ⟨E.projectKernel K, hK.projectKernel, fun T hT =>
      (isTestFunctional_opForm hμ (hAp t)).eq_kernelIntegral_of_forall_pairKernel hμ hK
        (fun u v hu huc hv hvc => ?_) hT⟩
    rw [opForm_pairKernel (hAp t) u hv, kernelIntegral_pairKernel hμ hK u hv hvc]
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ =>
      congrArg (u x a * ·) ?_)
    obtain ⟨s, hs⟩ := hfin {x} isCompact_singleton
    have hks : ∀ y, k x y = ∑ i ∈ s, (e i).mollifyKernel (ρ i) t x y := fun y =>
      finsum_eq_sum_of_support_subset _ fun i hi => hs i ⟨x, by_contra fun h => hi (by
        simp [CubeChart.mollifyKernel, image_eq_zero_of_notMem_tsupport h]), rfl⟩
    have hI : ∀ b i, Integrable (fun y => E.proj x a b *
        ((e i).mollifyKernel (ρ i) t x y * E.projectField v y b)) μ := fun b i =>
      (((((e i).contMDiff_mollifyKernel (hρ i).1 (hρ i).2.2.1 t).continuous.comp
        (continuous_const (y := x).prodMk continuous_id)).mul
          (hu' hv b).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hvc fun y hy => by
            simp [FieldBundle.projectField, image_eq_zero_of_notMem_tsupport hy])).const_mul _
    calc A t v x a
        = ∑ b, ∑ i ∈ s, ∫ y, E.proj x a b *
            ((e i).mollifyKernel (ρ i) t x y * E.projectField v y b) ∂μ :=
          Finset.sum_congr rfl fun b _ => by
            rw [hm _ s hs t _ x rfl, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(e i).mollify_eq_integral (hρ i).1 (hρ i).2.2.1 (hρ i).2.2.2.2 ht
              (hu' hv b).continuous, integral_const_mul]
      _ = ∫ y, ∑ b, ∑ i ∈ s, E.proj x a b *
            ((e i).mollifyKernel (ρ i) t x y * E.projectField v y b) ∂μ := by
          rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun i _ => hI b i]
          exact Finset.sum_congr rfl fun b _ => (integral_finsetSum _ fun i _ => hI b i).symm
      _ = _ := by
          refine integral_congr_ae (.of_forall fun y => ?_)
          simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, hks, Finset.sum_mul,
            FieldBundle.projectField, Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin E.size)))
            (t := (Finset.univ : Finset (Fin E.size)))]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
          ring
  · -- locality
    obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds hU
    obtain ⟨V, hV, hVC, hVc⟩ := local_compact_nhds (interior_mem_nhds.mpr hC)
    obtain ⟨s, hs⟩ := hfin V hVc
    refine ⟨V, hV, ?_⟩
    have hcont : ∀ i, ContinuousOn (e i).coord (tsupport (ρ i)) := fun i =>
      (e i).contMDiffOn_coord.continuousOn.mono (hρ i).2.2.1
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ s,
        ∀ p ∈ ((e i).coord '' (tsupport (ρ i) \ interior C)) ×ˢ tsupport (averagingWeight n),
          p.1 - t • p.2 ∉ (e i).coord '' (tsupport (ρ i) ∩ V) := by
      refine (Finset.eventually_all s).mpr fun i _ => ?_
      refine (((hρ i).2.1.diff isOpen_interior).image_of_continuousOn
        ((hcont i).mono sdiff_subset) |>.prod
          (hasCompactSupport_averagingWeight n)).eventually_forall_of_forall_eventually fun p hp =>
            ?_
      have hcl : IsCompact ((e i).coord '' (tsupport (ρ i) ∩ V)) :=
        ((hρ i).2.1.inter hVc).image_of_continuousOn ((hcont i).mono inter_subset_left)
      have hmap : Continuous fun q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
          q.2.1 - q.1 • q.2.2 := by fun_prop
      refine hmap.continuousAt.preimage_mem_nhds
        (hcl.isClosed.isOpen_compl.mem_nhds fun hmem => ?_)
      obtain ⟨a, ha, hpa⟩ := hp.1
      obtain ⟨b, hb, hpb⟩ := hmem
      simp only [zero_smul, sub_zero] at hpb
      have hab : a = b := by
        rw [← (e i).param_coord a ((hρ i).2.2.1 ha.1), ← (e i).param_coord b ((hρ i).2.2.1 hb.1),
          hpa, hpb]
      exact ha.2 (hVC (hab ▸ hb.2))
    refine hev.mono fun t ht u hu => ?_
    refine (closure_minimal (fun y hy => by_contra fun hyC => Function.mem_support.mp hy
      (funext fun a => ?_)) hCc.isClosed).trans hCU
    refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _
      (finsum_eq_zero_of_forall_eq_zero fun i => ?_)
    by_cases hyi : y ∈ tsupport (ρ i)
    · have hy' : y ∉ interior C := fun h => hyC (interior_subset h)
      simp only [CubeChart.mollify, mul_eq_zero]
      refine Or.inr (integral_eq_zero_of_ae (.of_forall fun z => ?_))
      by_cases hz : z ∈ tsupport (averagingWeight n)
      · refine mul_eq_zero_of_right _ ?_
        have hread : ∀ q, q ∉ (e i).coord '' (tsupport (ρ i) ∩ V) →
            (e i).read (w i) (ρ i) (fun y => E.projectField u y b) q = 0 := fun q => by
          refine not_imp_comm.mp fun hne => ?_
          obtain ⟨v, hv, rfl⟩ : q ∈ (e i).coord '' tsupport (ρ i) :=
            by_contra fun h => hne ((e i).read_eq_zero _ _ _ h)
          refine ⟨v, ⟨hv, by_contra fun hvV => hne ?_⟩, rfl⟩
          rw [CubeChart.read, indicator_of_mem ((e i).coord_mem v ((hρ i).2.2.1 hv)),
            (e i).param_coord v ((hρ i).2.2.1 hv)]
          simp [FieldBundle.projectField, image_eq_zero_of_notMem_tsupport fun h => hvV (hu h)]
        by_cases his : i ∈ s
        · exact hread _ (ht i his ((e i).coord y, z) ⟨⟨y, ⟨hyi, hy'⟩, rfl⟩, hz⟩)
        · exact hread _ fun ⟨v, hv, _⟩ => his (hs i ⟨v, hv⟩)
      · simp [image_eq_zero_of_notMem_tsupport hz]
    · exact hzero i t _ y hyi

end BVTheory
