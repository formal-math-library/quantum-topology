/-
Tame maps have small circles in wide annuli.
-/
import Canon.Lemmas.BareCurves.GraphArea
import Canon.Lemmas.BareCurves.RealCharts
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SmallEnergy
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Average

/-!
# Small circles

A wide annulus in the double of the domain of a tame map contains a circle with a small image.  For
the graphs of linear functions of the map over the logarithm of the radius have a small area, and so
a short slice.  No derivative of the map on circles is used.

## Main results

* `BareCurves.exists_circle_norm_sub_mul_log_le`: a circle from the area of the graphs.
* `BareCurves.exists_forall_exists_circle`: small circles for tame maps.
-/

open Filter Manifold MeasureTheory Module Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open StableMappingClass.Moduli (ring isOpen_ring)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- **A small circle**: a map of an annulus whose graphs over the logarithm of the radius have small
area, for sufficiently many linear functions, has a circle with a small image. -/
theorem exists_circle_norm_sub_mul_log_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {l : Fin n → V →L[ℝ] ℝ} (hl : ∀ v, ‖v‖ ≤ ∑ i, |l i v|) {r R : ℝ} (hr : 0 < r)
    (hR : r < R) {f : ℂ → V} (hf : ContinuousOn f (ring r R)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ i, volume ((fun z => (Real.log ‖z‖, l i (f z))) '' ring r R) ≤ ENNReal.ofReal B) :
    ∃ t ∈ Ioo r R, ∀ z z' : ℂ, ‖z‖ = t → ‖z'‖ = t → ‖f z - f z'‖ * Real.log (R / r) ≤ B := by
  have hR0 : 0 < R := hr.trans hR
  have hlog : Real.log r < Real.log R := Real.log_lt_log hr hR
  let W (i : Fin n) : Set (ℝ × ℝ) :=
    toMeasurable volume ((fun z => (Real.log ‖z‖, l i (f z))) '' ring r R)
  have hW (i) : MeasurableSet (W i) := measurableSet_toMeasurable _ _
  obtain ⟨x, hx, hxW⟩ := exists_le_setLAverage (μ := volume) (s := Ioo (Real.log r) (Real.log R))
    (f := fun x => ∑ i, volume (Prod.mk x ⁻¹' W i)) (by simp [hlog]) (by simp)
    (Finset.measurable_sum _ fun i _ => measurable_measure_prodMk_left (hW i)).aemeasurable
  have h1 : (∑ i, volume (Prod.mk x ⁻¹' W i)) * ENNReal.ofReal (Real.log (R / r)) ≤
      ENNReal.ofReal B := by
    rw [setLAverage_eq, Real.volume_Ioo, ← Real.log_div hR0.ne' hr.ne'] at hxW
    refine (ENNReal.mul_le_of_le_div hxW).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_finsetSum _ fun i _ => measurable_measure_prodMk_left (hW i)]
    refine (Finset.sum_le_sum fun i _ => ?_).trans h
    rw [← Measure.prod_apply (hW i), ← measure_toMeasurable (μ := volume) (_ '' _)]
    rfl
  refine ⟨Real.exp x, ⟨(Real.log_lt_iff_lt_exp hr).1 hx.1, (Real.lt_log_iff_exp_lt hR0).1 hx.2⟩,
    fun z z' hz hz' => ?_⟩
  have hxr : ∀ y : ℂ, ‖y‖ = Real.exp x → y ∈ ring r R := fun y hy =>
    ⟨hy ▸ (Real.log_lt_iff_lt_exp hr).1 hx.1, hy ▸ (Real.lt_log_iff_exp_lt hR0).1 hx.2⟩
  have h2 : ∀ i, ENNReal.ofReal |l i (f z - f z')| ≤ volume (Prod.mk x ⁻¹' W i) := fun i => by
    have h3 : IsPreconnected ((fun y => l i (f y)) '' Metric.sphere (0 : ℂ) (Real.exp x)) :=
      (isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _ _).image _
        ((l i).continuous.comp_continuousOn
          (hf.mono fun y hy => hxr y (mem_sphere_zero_iff_norm.1 hy)))
    rw [map_sub, ← Real.volume_interval]
    refine measure_mono fun v hv => ?_
    obtain ⟨y, hy, rfl⟩ := h3.ordConnected.uIcc_subset (mem_image_of_mem _
      (mem_sphere_zero_iff_norm.2 hz')) (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)) hv
    have hy' := mem_sphere_zero_iff_norm.1 hy
    exact subset_toMeasurable _ _ ⟨y, hxr y hy',
      Prod.ext ((congrArg Real.log hy').trans (Real.log_exp x)) rfl⟩
  have h3 : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr).2 hR.le)
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_mul (norm_nonneg _)]
  refine le_trans (mul_le_mul_left ?_ _) h1
  refine (ENNReal.ofReal_le_ofReal (hl _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
  exact Finset.sum_le_sum fun i _ => h2 i

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L} {w : X → V} {C : ℝ}
  {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] {τ : D → D}
  {ι : u.carrier → D} {φ : ℂ → D} {r R : ℝ} {g : D → V}

/-- The graph over the part of an annulus in a half. -/
theorem IsTameMap.volume_image_half_le (h : IsTameMap σ u w C)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hC : 0 ≤ C) (l : V →L[ℝ] ℝ) {μ : Measure u.carrier}
    (hμ : IsAreaMeasure u σ μ) (hι : IsHalf τ ι) (hg : ∀ s, g (ι s) = w (u.toFun s)) (hr : 0 < r)
    (hR : r < R) (hi : InjOn φ (ring r R))
    (hφ : ∀ z ∈ ring r R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z) {t : ℝ} (ht : 0 < t) :
    volume ((fun z => (Real.log ‖z‖, l (g (φ z)))) '' (ring r R ∩ φ ⁻¹' range ι)) ≤
      ENNReal.ofReal (t * (‖l‖ ^ 2 * C)) * μ (ι ⁻¹' (φ '' ring r R)) + ENNReal.ofReal t⁻¹ *
        ENNReal.ofReal (2 * planeBasis.addHaar.real (Metric.ball 0 1) * Real.log (R / r)) := by
  let q : u.carrier → ℂ := fun s => Function.invFunOn φ (ring r R) (ι s)
  have hq : ∀ s, ι s ∈ φ '' ring r R → q s ∈ ring r R ∧ φ (q s) = ι s := fun s hs =>
    ⟨Function.invFunOn_mem hs, Function.invFunOn_eq hs⟩
  have hO : IsOpen (ι ⁻¹' (φ '' ring r R)) :=
    (RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (isOpen_ring r R)
      (fun z hz => (hφ z hz).mdifferentiableWithinAt) hi).preimage hι.isClosedEmbedding.continuous
  refine le_trans (measure_mono ?_) (h.volume_image_le hw hC l hμ hO (q := q)
    (fun s hs s' hs' hss => hι.isClosedEmbedding.injective ?_) hr hR (fun s hs => (hq s hs).1)
      (fun s hs => hι.mdifferentiableAt_inverse (isOpen_ring r R) hi hφ hq hs) ht)
  · rintro _ ⟨z, ⟨hz, s, hs⟩, rfl⟩
    have hs' : ι s ∈ φ '' ring r R := ⟨z, hz, hs.symm⟩
    have h1 : q s = z := hi (hq s hs').1 hz ((hq s hs').2.trans hs)
    refine ⟨s, hs', ?_⟩
    simp only [h1, ← hs, hg]
  · rw [← (hq s hs).2, ← (hq s' hs').2, hss]

omit [RiemannSurface D] in
/-- The conjugate of a holomorphic map to a Riemann surface with a real structure is holomorphic. -/
theorem IsRealStructure.mdifferentiableAt_comp_conj (hτ : IsRealStructure τ) {z : ℂ}
    (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ (conj z)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => τ (φ (conj z))) z := by
  refine mdifferentiableAt_iff_target.2 ⟨(hτ.continuous.continuousAt.comp hφ.continuousAt).comp
    Complex.continuous_conj.continuousAt, ?_⟩
  have h1 := ((hτ.mdifferentiableAt_conj (φ (conj z))).comp _ hφ).differentiableAt.conj_conj
  rw [Complex.conj_conj] at h1
  refine h1.mdifferentiableAt.congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp

/-- The graph over an annulus in the double. -/
theorem IsTameMap.volume_image_annulus_le (h : IsTameMap σ u w C)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hC : 0 ≤ C) (l : V →L[ℝ] ℝ) {μ : Measure u.carrier}
    (hμ : IsAreaMeasure u σ μ) [MeasurableSpace D] [BorelSpace D] (hτ : IsRealStructure τ)
    (hι : IsHalf τ ι) (hg : ∀ s, g (ι s) = w (u.toFun s)) (hgτ : ∀ x, g (τ x) = g x) (hr : 0 < r)
    (hR : r < R) (hi : InjOn φ (ring r R))
    (hφ : ∀ z ∈ ring r R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z) {t : ℝ} (ht : 0 < t) :
    volume ((fun z => (Real.log ‖z‖, l (g (φ z)))) '' ring r R) ≤
      ENNReal.ofReal (t * (‖l‖ ^ 2 * C)) * (μ.map ι + μ.map (τ ∘ ι)) (φ '' ring r R) +
        ENNReal.ofReal t⁻¹ *
          ENNReal.ofReal (4 * planeBasis.addHaar.real (Metric.ball 0 1) * Real.log (R / r)) := by
  let φ' : ℂ → D := fun z => τ (φ (conj z))
  have hc : ∀ z : ℂ, conj z ∈ ring r R ↔ z ∈ ring r R := fun z => by
    simp only [ring, mem_ofPred_eq, Complex.norm_conj]
  have hi' : InjOn φ' (ring r R) := fun z hz z' hz' hzz =>
    (starRingEnd ℂ).injective (hi ((hc z).2 hz) ((hc z').2 hz') (hτ.involutive.injective hzz))
  have h1 := h.volume_image_half_le hw hC l hμ hι hg hr hR hi hφ ht
  have h2 := h.volume_image_half_le hw hC l hμ hι hg hr hR hi' (fun z hz =>
    hτ.mdifferentiableAt_comp_conj (hφ _ ((hc z).2 hz))) ht
  have hm : MeasurableSet (φ '' ring r R) :=
    (RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (isOpen_ring r R)
      (fun z hz => (hφ z hz).mdifferentiableWithinAt) hi).measurableSet
  have h3 : ι ⁻¹' (φ' '' ring r R) = (τ ∘ ι) ⁻¹' (φ '' ring r R) := by
    ext s
    constructor
    · rintro ⟨z, hz, hs⟩
      exact ⟨conj z, (hc z).2 hz, (hτ.involutive _).symm.trans (congrArg τ hs)⟩
    · rintro ⟨z, hz, hs⟩
      refine ⟨conj z, (hc z).2 hz, ?_⟩
      simp only [φ', Complex.conj_conj, hs, Function.comp_apply, hτ.involutive _]
  have hιm : Measurable ι := hι.isClosedEmbedding.continuous.measurable
  rw [Measure.add_apply, Measure.map_apply hιm hm,
    Measure.map_apply (hτ.continuous.measurable.comp hιm) hm, ← h3]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  · rintro _ ⟨z, hz, rfl⟩
    rcases hι.mem_or_mem (φ z) with hz' | hz'
    · exact Or.inl ⟨z, ⟨hz, hz'⟩, rfl⟩
    · refine Or.inr ⟨conj z, ⟨(hc z).2 hz, ?_⟩, ?_⟩
      · simpa only [φ', mem_preimage, Complex.conj_conj] using hz'
      · simp only [φ', Complex.conj_conj, Complex.norm_conj, hgτ]
  · have h4 : 0 ≤ 2 * planeBasis.addHaar.real (Metric.ball 0 1) * Real.log (R / r) :=
      mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hr).2 hR.le))
    rw [show 4 * planeBasis.addHaar.real (Metric.ball 0 1) * Real.log (R / r) =
      2 * planeBasis.addHaar.real (Metric.ball 0 1) * Real.log (R / r) +
        2 * planeBasis.addHaar.real (Metric.ball 0 1) * Real.log (R / r) by ring,
      ENNReal.ofReal_add h4 h4]
    ring

variable [FiniteDimensional ℝ V]

variable (V) in
/-- **Small circles**: an annulus of large modulus in the double of the domain of a tame map
contains a circle with a small image. -/
theorem exists_forall_exists_circle (hC : 0 ≤ C) : ∃ C' : ℝ, ∀ {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L} {w : X → V} {μ : Measure u.carrier}
    {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] [MeasurableSpace D]
    [BorelSpace D] {τ : D → D} {ι : u.carrier → D} {g : D → V} {φ : ℂ → D} {r R : ℝ},
    IsTameMap σ u w C → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w → IsAreaMeasure u σ μ → IsRealStructure τ →
    IsHalf τ ι → Continuous g → (∀ s, g (ι s) = w (u.toFun s)) → (∀ x, g (τ x) = g x) → 0 < r →
    r < R → InjOn φ (ring r R) → (∀ z ∈ ring r R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z) →
    ∃ t ∈ Ioo r R, ∀ z z' : ℂ, ‖z‖ = t → ‖z'‖ = t →
      ‖g (φ z) - g (φ z')‖ ^ 2 * Real.log (R / r) ≤
        C' * (μ.map ι + μ.map (τ ∘ ι)).real (φ '' ring r R) := by
  obtain ⟨n, l, hl⟩ := exists_norm_le_sum V
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = ∑ i, ‖l i‖ ^ 2 * C := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = n * (4 * planeBasis.addHaar.real (Metric.ball 0 1)) := ⟨_, rfl⟩
  refine ⟨4 * K₁ * K₂, fun {E _ _ X _ _ _ σ L u w μ D _ _ _ _ _ τ ι g φ r R} h hw hμ hτ hι hgc hg
    hgτ hr hR hi hφ => ?_⟩
  have := hμ.1
  have h1 (t : ℝ) (ht : 0 < t) := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    h.volume_image_annulus_le hw hC (l i) hμ hτ hι hg hgτ hr hR hi hφ ht
  set Λ := Real.log (R / r)
  have hΛ : 0 < Λ := Real.log_pos ((one_lt_div hr).2 hR)
  set M := (μ.map ι + μ.map (τ ∘ ι)).real (φ '' ring r R)
  set v := ∑ i, volume ((fun z => (Real.log ‖z‖, l i (g (φ z)))) '' ring r R)
  have hK₁0 : 0 ≤ K₁ := hK₁ ▸ Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) hC
  have hK₂0 : 0 ≤ K₂ := hK₂ ▸ by positivity
  have h2 : ∀ t, 0 < t → v ≤ ENNReal.ofReal (t * K₁ * M + t⁻¹ * (K₂ * Λ)) := fun t ht => by
    refine (h1 t ht).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
        mul_nonneg ht.le (mul_nonneg (sq_nonneg _) hC), ← Finset.mul_sum, ← hK₁,
      ← ofReal_measureReal, ← ENNReal.ofReal_mul (mul_nonneg ht.le hK₁0),
      ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul n.cast_nonneg, ← ENNReal.ofReal_add, hK₂]
    · congr 1
      ring
    · positivity
    · positivity
  have hv : v ≠ ⊤ := ((h2 1 one_pos).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨t, ht, hc⟩ := exists_circle_norm_sub_mul_log_le hl hr hR (f := fun z => g (φ z))
    (fun z hz => (hgc.continuousAt.comp (hφ z hz).continuousAt).continuousWithinAt)
    v.toReal_nonneg (ENNReal.ofReal_toReal hv).ge
  refine ⟨t, ht, fun z z' hz hz' => ?_⟩
  have h3 : discrim (K₁ * M) (-v.toReal) (K₂ * Λ) ≤ 0 := discrim_le_zero fun x => by
    have h4 : 0 ≤ K₁ * M * (x * x) + K₂ * Λ :=
      add_nonneg (mul_nonneg (by positivity) (mul_self_nonneg x)) (by positivity)
    rcases le_or_gt x 0 with hx | hx
    · nlinarith [mul_nonneg v.toReal_nonneg (neg_nonneg.2 hx)]
    · have h5 := mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (h2 x hx)) hx.le
      rw [add_mul, mul_right_comm x⁻¹, inv_mul_cancel₀ hx.ne'] at h5
      linarith
  have h4 := pow_le_pow_left₀ (by positivity) (hc z z' hz hz') 2
  rw [discrim] at h3
  refine le_of_mul_le_mul_right ?_ hΛ
  linarith

end BareCurves
