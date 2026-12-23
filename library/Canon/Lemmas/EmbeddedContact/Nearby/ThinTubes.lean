/-
Surfaces that meet closed orbits in few points spend little time in thin tubes about them.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Period
import Canon.Lemmas.FloerApplications.Taubes.Surface.Area
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Surfaces in thin tubes about closed orbits

If a surface meets the cylinders over finitely many closed orbits in countably many points, the
points of a compact piece that lie in thin tubes about these orbits have small area. The same holds
for all nearby surfaces at once.

## Main results

* `EmbeddedContact.Flat.IsContactTube.eventually_notMem`: points off the core lie off thin tubes.
* `EmbeddedContact.exists_isOpen_volume_le`: countable sets have neighbourhoods of small area.
* `EmbeddedContact.exists_volume_tubes_le`: the area in thin tubes.
-/

universe u

open Complex EmbeddedContact.Flat FarFloer.Taubes Filter MeasureTheory Metric
open FurtherProofs.InstantonKnot Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

section Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- Near a point off the core all points lie off thin tubes. -/
theorem Flat.IsContactTube.eventually_notMem [T2Space M] (h : IsContactTube α T ρ Ψ H) (hT : 0 < T)
    {x : M} (hx : ∀ t, x ≠ Ψ (t, 0)) :
    ∀ᶠ q : M × ℝ in 𝓝 (x, 0), q.1 ∉ Ψ '' {p | ‖p.2‖ ≤ q.2} := by
  obtain ⟨κ, hκ, hκρ, hxκ⟩ : ∃ κ > 0, κ < ρ ∧ x ∉ Ψ '' {p | ‖p.2‖ ≤ κ} := by
    by_cases hx' : ∃ p : ℝ × ℂ, ‖p.2‖ < ρ ∧ Ψ p = x
    · obtain ⟨p, hp, rfl⟩ := hx'
      have hp0 : 0 < ‖p.2‖ := norm_pos_iff.2 fun h0 => hx p.1 (congrArg Ψ (Prod.ext rfl h0))
      refine ⟨‖p.2‖ / 2, half_pos hp0, (half_lt_self hp0).trans hp, ?_⟩
      rintro ⟨q, hq : ‖q.2‖ ≤ ‖p.2‖ / 2, hqp⟩
      have h1 := ((h.eq_iff q p (hq.trans_lt ((half_lt_self hp0).trans hp)) hp).1 hqp).1
      rw [h1] at hq
      exact hq.not_gt (half_lt_self hp0)
    · refine ⟨ρ / 2, half_pos h.radius_pos, half_lt_self h.radius_pos, ?_⟩
      rintro ⟨q, hq, hqx⟩
      exact hx' ⟨q, hq.trans_lt (half_lt_self h.radius_pos), hqx⟩
  filter_upwards [prod_mem_nhds ((h.isClosed_image hT hκρ).isOpen_compl.mem_nhds hxκ)
    (Iio_mem_nhds hκ)] with q hq
  rintro ⟨p, hp, hpq⟩
  exact hq.1 ⟨p, le_trans (α := ℝ) hp hq.2.le, hpq⟩

end Tube

section Surface

variable {N : Type*} {v : Parametrisation N} [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  (hY : IsSurfaceField v σ l Y)

/-- Points of a punctured surface have no area. -/
theorem volume_surface_singleton (z : surface v) : (surfaceMetric hY).volume {z} = 0 := by
  obtain ⟨Ψ, b, Ω, h, ζ, hζ, hz⟩ := exists_isCoordinate hY z.2
  have h1 := h.setLIntegral_image hY (measurableSet_singleton ζ) (singleton_subset_iff.2 hζ)
    (injOn_singleton _ _) 1
  have h2 : {w : surface v | (w : v.Domain) ∈ Ψ '' {ζ}} = {z} := by
    ext w
    rw [image_singleton, hz]
    exact Subtype.coe_inj
  rw [h2] at h1
  simpa using h1

/-- **Countable sets have neighbourhoods of small area.** -/
theorem exists_isOpen_volume_le [CompactSpace v.Domain] {S : Set v.Domain} (hS : S.Countable)
    {ε : ℝ} (hε : 0 < ε) : ∃ U, IsOpen U ∧ S ∩ v.interior ⊆ U ∧
      (surfaceMetric hY).volume {z | (z : v.Domain) ∈ U} ≤ ENNReal.ofReal ε := by
  have h1 : {z : surface v | (z : v.Domain) ∈ S}.Countable :=
    hS.preimage Subtype.val_injective
  have : NullSingletonClass (surfaceMetric hY).volume := ⟨volume_surface_singleton hY⟩
  have : (surfaceMetric hY).volume.OuterRegular := by
    have : SecondCountableTopology v.Domain := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
    have : T3Space v.Domain := inferInstance
    have : T3Space (surface v) := inferInstance
    have := TopologicalSpace.metrizableSpace_of_t3_secondCountable (surface v)
    let := TopologicalSpace.metrizableSpaceMetric (surface v)
    infer_instance
  obtain ⟨U, hSU, hU, h2⟩ := Set.exists_isOpen_lt_of_lt (μ := (surfaceMetric hY).volume) _
    (ENNReal.ofReal ε) ((h1.measure_zero _).trans_lt (ENNReal.ofReal_pos.2 hε))
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  exact ⟨V, hV, fun z hz => hSU (a := ⟨z, hz.2⟩) hz.1, h2.le⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ι : Type*} [Finite ι] {τ ρ : ι → ℝ}
  {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **The area in thin tubes.** If a map of a punctured surface meets finitely many closed orbits in
countably many points, then nearby maps spend little time in thin tubes about them. -/
theorem exists_volume_tubes_le [CompactSpace v.Domain] (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i)) {F : v.Domain × ℂ → M} {r : ℝ}
    (hF : ContinuousOn F (v.interior ×ˢ ball 0 r)) {f : v.Domain → ℂ}
    (hf : ContinuousOn f v.interior) (hfr : ∀ z ∈ v.interior, ‖f z‖ < r)
    (hc : {z ∈ v.interior | ∃ i t, F (z, f z) = Ψ i (t, 0)}.Countable) {Q : Set v.Domain}
    (hQ : IsCompact Q) (hQv : Q ⊆ v.interior) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, (surfaceMetric hY).volume {z | (z : v.Domain) ∈ Q ∧ ∃ c, ‖c - f z‖ < κ ∧
      ∃ i, F (z, c) ∈ Ψ i '' {p | ‖p.2‖ ≤ κ}} ≤ ENNReal.ofReal ε := by
  obtain ⟨U, hU, hSU, hε⟩ := exists_isOpen_volume_le hY hc hε
  have h1 : ∀ᶠ x : ℂ × ℝ in 𝓝 (0, 0), ∀ z ∈ Q \ U, ∀ i,
      F (z, f z + x.1) ∉ Ψ i '' {p | ‖p.2‖ ≤ x.2} := by
    refine (hQ.diff hU).eventually_forall_of_forall_eventually fun z hz => eventually_all.2
      fun i => ?_
    have hzi := hQv hz.1
    have h2 (t : ℝ) : F (z, f z) ≠ Ψ i (t, 0) := fun h => hz.2 (hSU ⟨⟨hzi, i, t, h⟩, hzi⟩)
    have hz0 : v.interior ∈ 𝓝 z := isOpen_punctured.mem_nhds hzi
    have h3 : Tendsto (fun x : (ℂ × ℝ) × v.Domain => (x.2, f x.2 + x.1.1)) (𝓝 ((0, 0), z))
        (𝓝 (z, f z)) := by
      have h4 : ContinuousAt (fun x : (ℂ × ℝ) × v.Domain => (x.2, f x.2 + x.1.1)) ((0, 0), z) :=
        continuousAt_snd.prodMk (((hf.continuousAt hz0).comp continuousAt_snd).add
          (continuous_fst.comp continuous_fst).continuousAt)
      simpa [ContinuousAt] using h4
    have h5 : ContinuousAt F (z, f z) := hF.continuousAt
      (prod_mem_nhds hz0 (isOpen_ball.mem_nhds (by simpa using hfr z hzi)))
    exact ((h5.tendsto.comp h3).prodMk_nhds (continuous_snd.comp continuous_fst).continuousAt
      ).eventually ((hΨ i).eventually_notMem (hτ i) h2)
  obtain ⟨κ, hκ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨κ / 2, half_pos hκ, (measure_mono ?_).trans hε⟩
  rintro z ⟨hz, c, hc, i, hi⟩
  by_contra hzU
  refine h2 (c - f z, κ / 2) ?_ z ⟨hz, hzU⟩ i (by simpa using hi)
  rw [← ball_prod_same]
  refine ⟨mem_ball_zero_iff.2 (hc.trans (half_lt_self hκ)), mem_ball_zero_iff.2 ?_⟩
  rw [Real.norm_of_nonneg (half_pos hκ).le]
  exact half_lt_self hκ

end Surface

end EmbeddedContact
