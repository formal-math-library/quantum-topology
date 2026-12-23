/-
The winding curve: a longitude twisted in a band about the meridian.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.SURG.WindingProfile
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The winding curve

A longitude crosses a band about the meridian along the radius `s = s₀`.  Its image under the
twist with shift `-2 π` times the winding profile is the curve of a surgery with coefficient
`a + b + 1`: outside the band it is the longitude, inside it is `θ ↦ (s₀ - 2 π turns θ, θ)`.
When the other family meets the band in radii, it meets the winding curve outside the band where
it meets the longitude and, inside, once for each radius and each turn, transversally.

## Main definitions

* `FloerAnalysis.Surgery.windingShift`: the shift.
* `FloerAnalysis.Surgery.IsBandRadius`: a longitude crossing the band along one radius.
* `FloerAnalysis.Surgery.windingCurve`: the twisted longitude.

## Main results

* `FloerAnalysis.Surgery.IsRadialFamily.exists_velocity_eq`: the radii are vertical.
* `FloerAnalysis.Surgery.IsBandRadius.windingCurve_mem_iff`: its crossings with a radial family.
* `FloerAnalysis.Surgery.existsUnique_crossing_windingCurve`: one crossing for each turn.
* `FloerAnalysis.Surgery.IsBandRadius.im_conj_velocity_windingCurve_ne_zero`: transversality.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The shift of the winding curve: `-2 π` times the profile. -/
def windingShift (δ ε : ℝ) (a b : ℕ) (θ : ℝ) : ℝ :=
  -(2 * π * windingTurns δ ε a b θ)

/-- The shift is a whole number of periods from `|θ| = δ` on. -/
theorem IsMiddle.isShift {δ ε : ℝ} (h : IsMiddle δ ε) (hδ : δ < 1) (a b : ℕ) :
    IsShift δ (windingShift δ ε a b) := by
  refine ⟨hδ, ((contDiff_const.mul (contDiff_windingTurns δ ε a b)).neg), fun t ht => ?_⟩
  rcases le_abs'.1 ht with h' | h'
  · exact ⟨0, by simp [windingShift, h.windingTurns_of_le a b h']⟩
  · exact ⟨-((a : ℤ) + b + 1), by rw [windingShift, h.windingTurns_of_ge a b h']; push_cast; ring⟩

/-- Every level between `s₀ - 2 π (a + b + 1)` and `s₀` is taken once by the shift inside the
band. -/
theorem existsUnique_crossing_windingCurve {δ ε : ℝ} (h : IsMiddle δ ε) (a b : ℕ) (s₀ : ℝ) {s : ℝ}
    (hs : s ∈ Ioo (s₀ - 2 * π * (a + b + 1)) s₀) :
    ∃! θ, θ ∈ Ioo (-δ) δ ∧ s₀ + windingShift δ ε a b θ = s := by
  have hv : (s₀ - s) / (2 * π) ∈ Ioo (0 : ℝ) (a + b + 1) :=
    ⟨div_pos (by linarith [hs.2]) (by positivity),
      (div_lt_iff₀ (by positivity)).2 (by linarith [hs.1])⟩
  refine (existsUnique_congr fun θ => and_congr_right fun _ => ?_).1
    (h.existsUnique_windingTurns_eq a b hv)
  rw [windingShift, eq_div_iff (by positivity)]
  constructor <;> intro h' <;> linarith

/-- Inside the band the shift lies strictly between its two ends. -/
theorem IsMiddle.windingShift_mem {δ ε : ℝ} (h : IsMiddle δ ε) (a b : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-δ) δ) :
    windingShift δ ε a b θ ∈ Ioo (-(2 * π * (a + b + 1))) 0 := by
  have hm := h.strictMonoOn_windingTurns a b
  have hδ : (-δ) ≤ δ := by linarith [hθ.1, hθ.2]
  have h1 := hm (left_mem_Icc.2 hδ) (Ioo_subset_Icc_self hθ) hθ.1
  have h2 := hm (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 hδ) hθ.2
  rw [h.windingTurns_of_le a b le_rfl] at h1
  rw [h.windingTurns_of_ge a b le_rfl] at h2
  rw [windingShift]
  exact ⟨by nlinarith [Real.two_pi_pos], by nlinarith [Real.two_pi_pos]⟩

/-- The closed curve `c` crosses the band `G` exactly along the radius `s = s₀`. -/
structure IsBandRadius (G : ℝ × ℝ → S) (c : Circle → S) (s₀ : ℝ) : Prop where
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c
  apply_exp : ∀ θ : ℝ, |θ| < 1 → c (Circle.exp θ) = G (s₀, θ)
  eq_exp : ∀ u (p : ℝ × ℝ), |p.2| < 1 → c u = G p → ∃ θ : ℝ, |θ| < 1 ∧ u = Circle.exp θ

/-- The closed curves `c` meet the band in the radii at the levels `L i`. -/
structure IsRadialFamily {ι : Type*} (G : ℝ × ℝ → S) (c : ι → Circle → S) (L : ι → Set ℝ) :
    Prop where
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)
  mem_iff : ∀ i (p : ℝ × ℝ), |p.2| < 1 → (G p ∈ range (c i) ↔ p.1 ∈ L i)
  discrete : ∀ i, ∀ x ∈ L i, ∀ᶠ y in 𝓝 x, y ∈ L i → y = x

/-- At a point of the band a radial family has a vertical velocity. -/
theorem IsRadialFamily.exists_velocity_eq [RiemannSurface S] {ι : Type*} {G : ℝ × ℝ → S}
    {α : ι → Circle → S} {L : ι → Set ℝ} (hα : IsRadialFamily G α L) (hG : IsBand G)
    (hv : ∀ i s, velocity (α i) s ≠ 0) {i : ι} {u : Circle} {p : ℝ × ℝ} (hp1 : |p.2| < 1)
    (hp : α i u = G p) :
    ∃ v : ℝ, v ≠ 0 ∧ velocity (α i) u = bandDeriv G p (0, v) := by
  obtain ⟨ψ, rfl⟩ := Circle.exp_surjective u
  have hloc := hG.isLocalDiffeomorphAt p hp1
  set r : ℝ → ℝ × ℝ := fun φ => hloc.localInverse (α i (Circle.exp φ)) with hr
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun φ : ℝ => α i (Circle.exp φ) :=
    (hα.isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp
  have hsrc : α i (Circle.exp ψ) ∈ hloc.localInverse.source := hp ▸ hloc.localInverse_mem_source
  have hrd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ r ψ :=
    (hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp ψ (hsm ψ)
  have hrv : HasDerivAt r (deriv r ψ) ψ :=
    ((contMDiffAt_iff_contDiffAt.1 hrd).differentiableAt (by simp)).hasDerivAt
  have hr0 : r ψ = p := by
    rw [hr]
    simp only
    rw [hp]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hnear : ∀ᶠ φ in 𝓝 ψ, α i (Circle.exp φ) = G (r φ) := by
    filter_upwards [hsm.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with φ hφ
    exact (hloc.localInverse_right_inv hφ).symm
  have hα' : velocity (α i) (Circle.exp ψ) = bandDeriv G p (deriv r ψ) := by
    rw [← hr0]
    exact hG.velocity_eq (hsm.of_le (by simp)) hrv hnear
  -- its first coordinate is locally constant
  have hfst : (deriv r ψ).1 = 0 := by
    have hL : p.1 ∈ L i := (hα.mem_iff i _ hp1).1 (hp ▸ mem_range_self _)
    have hc1 : ∀ᶠ φ in 𝓝 ψ, (r φ).1 = p.1 := by
      have hcont : ContinuousAt r ψ := hrd.continuousAt
      have e1 := (continuous_fst.continuousAt.comp hcont).eventually
        (p := fun y => y ∈ L i → y = p.1) (by
          simp only [comp_apply, hr0]; exact hα.discrete i _ hL)
      have e2 : ∀ᶠ φ in 𝓝 ψ, |(r φ).2| < 1 :=
        ((continuous_abs.comp continuous_snd).continuousAt.comp hcont).preimage_mem_nhds
          (Iio_mem_nhds (by simp only [comp_apply, hr0]; exact hp1))
      filter_upwards [e1, e2, hnear] with φ h1 h2 h3
      exact h1 ((hα.mem_iff i _ h2).1 (h3 ▸ mem_range_self _))
    have h1 : HasDerivAt (fun φ => (r φ).1) (deriv r ψ).1 ψ :=
      (hasFDerivAt_fst (p := r ψ)).comp_hasDerivAt ψ hrv
    exact h1.unique ((hasDerivAt_const ψ (p.1)).congr_of_eventuallyEq hc1)
  have hsnd : (deriv r ψ).2 ≠ 0 := fun h0 => hv i _ (by
    rw [hα', show deriv r ψ = 0 from Prod.ext hfst h0, map_zero])
  exact ⟨_, hsnd, hα'.trans (by rw [show deriv r ψ = (0, (deriv r ψ).2) from Prod.ext hfst rfl])⟩

/-- The twisted longitude. -/
def windingCurve (G : ℝ × ℝ → S) (c : Circle → S) (δ ε : ℝ) (a b : ℕ) : Circle → S :=
  bandShift G (windingShift δ ε a b) ∘ c

namespace IsBandRadius

variable {G : ℝ × ℝ → S} {c : Circle → S} {s₀ : ℝ} (hc : IsBandRadius G c s₀) (hG : IsBand G)
  {δ ε : ℝ} (a b : ℕ)

include hc hG

/-- The winding curve in the band. -/
theorem windingCurve_exp {θ : ℝ} (hθ : |θ| < 1) :
    windingCurve G c δ ε a b (Circle.exp θ) = G (s₀ + windingShift δ ε a b θ, θ) := by
  rw [windingCurve, comp_apply, hc.apply_exp θ hθ, hG.bandShift_apply _ (p := (s₀, θ)) hθ]

/-- Outside the middle of the band the winding curve is the longitude. -/
theorem windingCurve_eq (h : IsMiddle δ ε) (hδ : δ < 1) {u : Circle}
    (hu : ∀ θ : ℝ, |θ| < δ → u ≠ Circle.exp θ) : windingCurve G c δ ε a b u = c u := by
  refine hG.bandShift_eq_self (h.isShift hδ a b) fun p hp hpu => ?_
  obtain ⟨θ, hθ, rfl⟩ := hc.eq_exp u p (hp.trans hδ) hpu.symm
  have := (hG.injective p (s₀, θ) (hp.trans hδ) hθ (hpu.trans (hc.apply_exp θ hθ))).1
  exact hu θ (by rw [show p.2 = θ from this] at hp; exact hp) rfl

/-- The winding curve is smoothly embedded. -/
theorem isSmoothEmbedding_windingCurve [RiemannSurface S] (h : IsMiddle δ ε)
    (hδ : δ < 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (windingCurve G c δ ε a b) := by
  obtain ⟨h1, h2, h3⟩ :=
    (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc.isSmoothEmbedding
  set e := hG.shiftDiffeomorph (h.isShift hδ a b)
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨e.contMDiff.comp h1, e.injective.comp h2, fun x => ?_⟩
  rw [show windingCurve G c δ ε a b = e ∘ c from rfl,
    mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
  refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (c x)) ?_ (h3 x)
  rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) (c x)).injective

/-- A closed curve off the band and off the longitude misses the winding curve. -/
theorem disjoint_range_windingCurve (h : IsMiddle δ ε) (hδ : δ < 1) {K : Set S}
    (hK : ∀ p : ℝ × ℝ, |p.2| < δ → G p ∉ K) (hKc : Disjoint (range c) K) :
    Disjoint (range (windingCurve G c δ ε a b)) K := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ hu
  by_cases hθ : ∀ θ : ℝ, |θ| < δ → u ≠ Circle.exp θ
  · rw [hc.windingCurve_eq hG a b h hδ hθ] at hu
    exact disjoint_left.1 hKc (mem_range_self u) hu
  push Not at hθ
  obtain ⟨θ, hθ, rfl⟩ := hθ
  rw [hc.windingCurve_exp hG a b (hθ.trans hδ)] at hu
  exact hK (_, θ) hθ hu

/-- **Crossings of the winding curve with a radial family.** -/
theorem windingCurve_mem_iff (h : IsMiddle δ ε) (hδ : δ < 1) {ι : Type*} {α : ι → Circle → S}
    {L : ι → Set ℝ} (hα : IsRadialFamily G α L) (i : ι) (u : Circle) :
    windingCurve G c δ ε a b u ∈ range (α i) ↔
      (∃ θ : ℝ, |θ| < δ ∧ u = Circle.exp θ ∧ s₀ + windingShift δ ε a b θ ∈ L i) ∨
        (∀ θ : ℝ, |θ| < δ → u ≠ Circle.exp θ) ∧ c u ∈ range (α i) := by
  by_cases hθ : ∀ θ : ℝ, |θ| < δ → u ≠ Circle.exp θ
  · rw [hc.windingCurve_eq hG a b h hδ hθ]
    exact ⟨fun hu => Or.inr ⟨hθ, hu⟩, fun hu =>
      hu.elim (fun ⟨θ, h1, h2, _⟩ => absurd h2 (hθ θ h1)) And.right⟩
  push Not at hθ
  obtain ⟨θ, hθ, rfl⟩ := hθ
  rw [hc.windingCurve_exp hG a b (hθ.trans hδ), hα.mem_iff i (_, θ) (hθ.trans hδ)]
  refine ⟨fun hu => Or.inl ⟨θ, hθ, rfl, hu⟩, ?_⟩
  rintro (⟨φ, hφ, he, hu⟩ | ⟨hne, -⟩)
  · have e := hc.apply_exp θ (hθ.trans hδ)
    rw [he, hc.apply_exp φ (hφ.trans hδ)] at e
    have := (hG.injective _ _ (hφ.trans hδ) (hθ.trans hδ) e).1
    exact (show φ = θ from this) ▸ hu
  · exact absurd rfl (hne θ hθ)

/-- Inside the band the winding curve has a velocity with second band coordinate one and first
one not zero. -/
theorem exists_velocity_windingCurve [RiemannSurface S] (h : IsMiddle δ ε) (hδ : δ < 1) {θ : ℝ}
    (hθ : |θ| < δ) :
    ∃ d : ℝ, d ≠ 0 ∧ velocity (windingCurve G c δ ε a b) (Circle.exp θ) =
      bandDeriv G (s₀ + windingShift δ ε a b θ, θ) (d, 1) := by
  have hθ1 : |θ| < 1 := hθ.trans hδ
  set q : ℝ → ℝ × ℝ := fun φ => (s₀ + windingShift δ ε a b φ, φ) with hqdef
  obtain ⟨d, hd, hd0⟩ : ∃ d, HasDerivAt (windingShift δ ε a b) d θ ∧ d ≠ 0 :=
    ⟨_, ((((contDiff_windingTurns δ ε a b).differentiable (by simp)) θ).hasDerivAt.const_mul
      (2 * π)).neg, neg_ne_zero.2 (mul_ne_zero Real.two_pi_pos.ne'
      (h.deriv_windingTurns_pos a b (abs_lt.1 hθ)).ne')⟩
  have hq : HasDerivAt q (d, 1) θ := (hd.const_add s₀).prodMk (hasDerivAt_id θ)
  have hw : velocity (windingCurve G c δ ε a b) (Circle.exp θ) =
      bandDeriv G (q θ) (d, 1) := by
    refine hG.velocity_eq ?_ hq ?_
    · exact ((hc.isSmoothEmbedding_windingCurve hG a b h hδ).contMDiff.comp
        contMDiff_circleExp).of_le (by simp)
    · filter_upwards [(continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hθ1))] with φ hφ
      exact hc.windingCurve_exp hG a b hφ
  exact ⟨d, hd0, hw⟩

/-- **Transversality inside the band.**  There the winding curve crosses the radii with a
non-zero slope. -/
theorem im_conj_velocity_windingCurve_ne_zero [RiemannSurface S] (h : IsMiddle δ ε)
    (hδ : δ < 1) {ι : Type*} {α : ι → Circle → S} {L : ι → Set ℝ} (hα : IsRadialFamily G α L)
    (hv : ∀ i s, velocity (α i) s ≠ 0) {i : ι} {u : Circle} {θ : ℝ} (hθ : |θ| < δ)
    (hu : α i u = windingCurve G c δ ε a b (Circle.exp θ)) :
    ((starRingEnd ℂ) (velocity (α i) u) *
      velocity (windingCurve G c δ ε a b) (Circle.exp θ)).im ≠ 0 := by
  have hθ1 : |θ| < 1 := hθ.trans hδ
  obtain ⟨d, hd0, hw⟩ := hc.exists_velocity_windingCurve hG a b h hδ hθ
  obtain ⟨v, hv0, hα'⟩ := hα.exists_velocity_eq hG hv hθ1 (hu.trans (hc.windingCurve_exp hG a b hθ1))
  rw [hα', hw]
  refine hG.im_conj_mul_ne_zero hθ1 ?_
  simpa using mul_ne_zero hv0 hd0

end IsBandRadius

end FloerAnalysis.Surgery
