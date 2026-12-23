/-
Coordinates on punctured discs of Riemann surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Index.Reparametrisation

/-!
# Punctured discs

Small discs round a point of a Riemann surface, less the point, have holomorphic coordinates with
values in the punctured unit disc.

## Main definitions

* `EmbeddedContact.IsPuncturedDisc φ U`: the function `φ` is such a coordinate on `U`.

## Main results

* `EmbeddedContact.eventually_isPuncturedDisc`: small punctured discs.
* `EmbeddedContact.eventually_isClosed_disc`: small closed discs.
-/

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- The function `φ` is a holomorphic coordinate on the punctured disc `U`, with values in the
punctured unit disc. -/
structure IsPuncturedDisc (φ : D → ℂ) (U : Set D) : Prop where
  isOpen : IsOpen U
  bijOn : BijOn φ U {ζ | ζ ≠ 0 ∧ ‖ζ‖ < 1}
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ U
  exists_hasMFDerivAt {z : D} : z ∈ U →
    ∃ a : ℂ, a ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (a • ContinuousLinearMap.id ℝ ℂ)
  isCompact {r s : ℝ} : 0 < r → s < 1 → IsCompact {z ∈ U | r ≤ ‖φ z‖ ∧ ‖φ z‖ ≤ s}

/-- The coordinate at the point `p` in which the circle of radius `R` has radius one. -/
def discCoordinate (p : D) (R : ℝ) (z : D) : ℂ :=
  (chartAt ℂ p z - chartAt ℂ p p) / R

/-- The punctured disc of radius `R` round the point `p`, in the chart there. -/
def puncturedDisc (p : D) (R : ℝ) : Set D :=
  {z | z ∈ (chartAt ℂ p).source ∧ z ≠ p ∧ ‖chartAt ℂ p z - chartAt ℂ p p‖ < R}

/-- **Small punctured discs** round a point. -/
theorem eventually_isPuncturedDisc [IsManifold 𝓘(ℂ) ω D] (p : D) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), IsPuncturedDisc (discCoordinate p R) (puncturedDisc p R) := by
  let φ := chartAt ℂ p
  have hp := mem_chart_source ℂ p
  obtain ⟨R₀, hR₀, h0⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds (φ.map_source hp))
  filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.1.ne'
  have hnorm (z : D) : ‖discCoordinate p R z‖ = ‖φ z - φ p‖ / R := by
    rw [discCoordinate, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR.1]
  have hball {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : φ p + R * ζ ∈ φ.target := by
    refine h0 (mem_ball_iff_norm.2 ?_)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR.1]
    nlinarith [hR.1, hR.2, norm_nonneg ζ]
  have hinv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : discCoordinate p R (φ.symm (φ p + R * ζ)) = ζ := by
    rw [discCoordinate, φ.right_inv (hball hζ), add_sub_cancel_left, mul_div_cancel_left₀ _ hR0]
  have hsymm {z : D} (hz : z ∈ φ.source) : φ.symm (φ p + R * discCoordinate p R z) = z := by
    rw [discCoordinate, mul_div_cancel₀ _ hR0, add_sub_cancel, φ.left_inv hz]
  have hopen : IsOpen (puncturedDisc p R) := by
    have h1 := φ.isOpen_inter_preimage
      (((isOpen_ne (x := φ p)).inter (isOpen_lt (by fun_prop : Continuous fun ζ => ‖ζ - φ p‖)
        (continuous_const (y := R)))))
    convert h1 using 1
    ext z
    exact ⟨fun hz => ⟨hz.1, fun h => hz.2.1 (φ.injOn hz.1 hp h), hz.2.2⟩,
      fun hz => ⟨hz.1, fun h => hz.2.1 (congrArg φ h), hz.2.2⟩⟩
  refine ⟨hopen, ⟨fun z hz => ⟨?_, ?_⟩, fun z hz w hw h => ?_, fun ζ hζ => ?_⟩, fun z hz => ?_,
    fun {z} hz => ?_, fun {r s} hr hs => ?_⟩
  · exact div_ne_zero (sub_ne_zero.2 fun h => hz.2.1 (φ.injOn hz.1 hp h)) hR0
  · rw [hnorm, div_lt_one hR.1]
    exact hz.2.2
  · rw [← hsymm hz.1, ← hsymm hw.1, h]
  · have h1 := φ.map_target (hball hζ.2.le)
    have h2 := hinv hζ.2.le
    refine ⟨φ.symm (φ p + R * ζ), ⟨h1, fun h => hζ.1 ?_, ?_⟩, h2⟩
    · rw [← h2, h]
      simp [discCoordinate]
    · rw [← div_lt_one hR.1, ← hnorm, h2]
      exact hζ.2
  · have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz.1
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z := contMDiffAt_iff.2 ⟨(contMDiffAt_iff.1 h1).1,
      ((contMDiffAt_iff.1 h1).2.restrict_scalars ℝ).of_le le_top⟩
    have h3 : ContDiff ℝ ∞ fun ζ : ℂ => (ζ - φ p) / R := by fun_prop
    exact (h3.contMDiff.contMDiffAt.comp z h2).contMDiffWithinAt
  · have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz.1
    let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) φ z
    have h2 : L.IsInvertible := by
      have h3 := isInvertible_mfderiv_extChartAt (I := 𝓘(ℂ)) (x := p) (y := z)
        (by rw [extChartAt_source]; exact hz.1)
      exact h3
    have h3 : L 1 ≠ 0 := fun h => one_ne_zero (h2.injective (h.trans (map_zero L).symm))
    have h4 : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) φ z (L 1 • ContinuousLinearMap.id ℂ ℂ) := by
      have h5 : L = L 1 • ContinuousLinearMap.id ℂ ℂ := ContinuousLinearMap.ext_ring (by simp)
      exact h5 ▸ (h1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 : HasFDerivAt (fun ζ : ℂ => (ζ - φ p) / R) ((R : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ)
        (φ z) := by
      have h6 := ((hasDerivAt_id (φ z)).sub_const (φ p)).div_const (R : ℂ)
      refine h6.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring (by simp))
    refine ⟨(R : ℂ)⁻¹ * L 1, mul_ne_zero (inv_ne_zero hR0) h3, hasMFDerivAt_real ?_⟩
    refine (h5.hasMFDerivAt.comp z h4).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact (mul_assoc (R : ℂ)⁻¹ (L 1) 1).symm
  · have h1 : ContinuousOn (fun ζ => φ.symm (φ p + R * ζ)) {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
      φ.continuousOn_symm.comp (by fun_prop) fun ζ hζ => hball (hζ.2.trans hs.le)
    have h2 : IsCompact {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
      (isCompact_closedBall (0 : ℂ) s).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun ζ hζ => mem_closedBall_zero_iff.2 hζ.2
    convert h2.image_of_continuousOn h1 using 1
    ext z
    constructor
    · rintro ⟨hz, h3⟩
      exact ⟨_, h3, hsymm hz.1⟩
    · rintro ⟨ζ, hζ, rfl⟩
      have h3 := hinv (hζ.2.trans hs.le)
      have h4 := φ.map_target (hball (hζ.2.trans hs.le))
      refine ⟨⟨h4, fun h => ?_, ?_⟩, by rwa [h3]⟩
      · rw [show φ.symm (φ p + R * ζ) = p from h] at h3
        have h5 : ζ = 0 := by simpa [discCoordinate] using h3.symm
        have h6 : r ≤ ‖ζ‖ := hζ.1
        rw [h5, norm_zero] at h6
        exact absurd h6 (not_le.2 hr)
      · rw [← div_lt_one hR.1, ← hnorm, h3]
        exact hζ.2.trans_lt hs

/-- Small closed discs round a point are closed sets. -/
theorem eventually_isClosed_disc [T2Space D] (p : D) : ∀ᶠ R in 𝓝[>] (0 : ℝ),
    IsClosed {z | z ∈ (chartAt ℂ p).source ∧ ‖chartAt ℂ p z - chartAt ℂ p p‖ ≤ R} := by
  let φ := chartAt ℂ p
  obtain ⟨R₀, hR₀, h0⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source (mem_chart_source ℂ p)))
  filter_upwards [Ioc_mem_nhdsGT hR₀] with R hR
  have h1 : closedBall (φ p) R ⊆ φ.target := (closedBall_subset_closedBall hR.2).trans h0
  convert ((isCompact_closedBall (φ p) R).image_of_continuousOn
    (φ.continuousOn_symm.mono h1)).isClosed using 1
  ext z
  constructor
  · rintro ⟨hz, hzR⟩
    exact ⟨φ z, mem_closedBall_iff_norm.2 hzR, φ.left_inv hz⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨φ.map_target (h1 hζ), by
      rw [φ.right_inv (h1 hζ)]
      exact mem_closedBall_iff_norm.1 hζ⟩

end EmbeddedContact
