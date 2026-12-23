/-
Charts with a parameter and complex families carried along a diffeomorphism of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.Family
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Transfer along a diffeomorphism

Composition with a diffeomorphism `e : S₁ → S₂` of the underlying smooth surfaces carries charts
with a parameter, their coordinates on the symmetric products and complex families from `S₂` to
`S₁`.

## Main results

* `FloerAnalysis.SymFamily.IsFamilyChart.comp_diffeomorph`,
  `FloerAnalysis.SymFamily.IsComplexFamily.comp_diffeomorph`,
  `FloerAnalysis.SymFamily.IsComplexFamily.IsAdapted.comp_diffeomorph`: the transfer.
* `FloerAnalysis.SymFamily.IsFamilyChart.coord_comp`,
  `FloerAnalysis.SymFamily.IsFamilyChart.point_comp`: the coordinates after transfer.
-/

open Set Function Filter SymmetricProductSpace
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SymFamily

variable {S₁ S₂ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [RiemannSurface S₁]
  [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [RiemannSurface S₂] {I I' : Set ℝ} {U U' : Set S₂}
  {φ ψ : ℝ → S₂ → ℂ} (e : S₁ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₂)

namespace IsFamilyChart

omit [RiemannSurface S₁] [RiemannSurface S₂] in
/-- A chart with a parameter after a diffeomorphism is a chart with a parameter. -/
theorem comp_diffeomorph (h : IsFamilyChart I U φ) :
    IsFamilyChart I (e ⁻¹' U) fun t p => φ t (e p) where
  isOpen_times := h.isOpen_times
  isOpen_domain := h.isOpen_domain.preimage e.continuous
  injOn t ht p hp q hq hpq := e.injective (h.injOn t ht hp hq hpq)
  contMDiffOn :=
    h.contMDiffOn.comp ((contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)).contMDiffOn
      (s := I ×ˢ (e ⁻¹' U))) fun q hq => ⟨hq.1, hq.2⟩
  injective_mfderiv t ht p hp := by
    have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ t) (e p) :=
      ((h.contMDiffOn.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun y hy => ⟨ht, hy⟩).contMDiffAt (h.isOpen_domain.mem_nhds hp)).mdifferentiableAt
          (by simp)
    intro v w hvw
    have hc := mfderiv_comp p hs ((e.contMDiff p).mdifferentiableAt (by simp))
    refine (e.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective
      (x := p) (mem_univ _) (h.injective_mfderiv t ht (e p) hp ?_)
    exact (ContinuousLinearMap.ext_iff.1 hc v).symm.trans
      (hvw.trans (ContinuousLinearMap.ext_iff.1 hc w))

variable [Nonempty S₁] [Nonempty S₂]

/-- The values of the transferred chart are those of the chart. -/
theorem toFibred_target_comp (h : IsFamilyChart I U φ) :
    (h.comp_diffeomorph e).toFibred.target = h.toFibred.target := by
  ext ⟨t, z⟩
  constructor
  · intro hy
    have h1 := (h.comp_diffeomorph e).apply_inv hy
    dsimp only at h1
    rw [← h1]
    exact h.mem_toFibred_target ((h.comp_diffeomorph e).mem_times hy)
      ((h.comp_diffeomorph e).inv_mem hy)
  · intro hy
    have h1 := h.apply_inv hy
    dsimp only at h1
    have hp : e.symm (h.inv t z) ∈ e ⁻¹' U := by
      rw [mem_preimage, e.apply_symm_apply]
      exact h.inv_mem hy
    have h2 := (h.comp_diffeomorph e).mem_toFibred_target (h.mem_times hy) hp
    dsimp only at h2
    rwa [e.apply_symm_apply, h1] at h2

/-- The inverse of the transferred chart. -/
theorem inv_comp (h : IsFamilyChart I U φ) {y : ℝ × ℂ} (hy : y ∈ h.toFibred.target) :
    (h.comp_diffeomorph e).inv y.1 y.2 = e.symm (h.inv y.1 y.2) := by
  have hp : e.symm (h.inv y.1 y.2) ∈ e ⁻¹' U := by
    rw [mem_preimage, e.apply_symm_apply]
    exact h.inv_mem hy
  have h1 := (h.comp_diffeomorph e).inv_apply (h.mem_times hy) hp
  rw [e.apply_symm_apply, h.apply_inv hy] at h1
  exact h1

/-- The change of charts is the same after the transfer. -/
theorem isHolomorphicTransition_comp (h : IsFamilyChart I U φ)
    (hhol : h.IsHolomorphicTransition I' U' ψ) :
    (h.comp_diffeomorph e).IsHolomorphicTransition I' (e ⁻¹' U') fun t p => ψ t (e p) := by
  intro t z hz
  obtain ⟨hzt, hzs⟩ : (t, z) ∈ (h.comp_diffeomorph e).transitionDomain I' (e ⁻¹' U') := hz
  rw [mem_preimage, (h.comp_diffeomorph e).symm_toFibred hzt] at hzs
  have hzt' : (t, z) ∈ h.toFibred.target := by rwa [h.toFibred_target_comp e] at hzt
  have hinv := h.inv_comp e hzt'
  dsimp only at hinv hzs
  have hsub : ∀ w, (t, w) ∈ (h.comp_diffeomorph e).transitionDomain I' (e ⁻¹' U') →
      (t, w) ∈ h.transitionDomain I' U' := by
    rintro w ⟨hw, hws⟩
    rw [mem_preimage, (h.comp_diffeomorph e).symm_toFibred hw] at hws
    rw [h.toFibred_target_comp e] at hw
    refine ⟨hw, ?_⟩
    rw [mem_preimage, h.symm_toFibred hw]
    have h1 := h.inv_comp e hw
    dsimp only at h1 hws ⊢
    rw [h1] at hws
    refine ⟨hws.1, ?_⟩
    have h2 := hws.2
    rwa [mem_preimage, e.apply_symm_apply] at h2
  refine ((hhol t).mono fun w hw => hsub w hw).congr (fun w hw => ?_) z ?_
  · have h1 := h.inv_comp e (hsub w hw).1
    dsimp only at h1 ⊢
    rw [h1, e.apply_symm_apply]
  · refine ⟨hzt, ?_⟩
    rw [mem_preimage, (h.comp_diffeomorph e).symm_toFibred hzt]
    exact hzs

variable {d : ℕ}

omit [RiemannSurface S₁] [RiemannSurface S₂] [Nonempty S₁] [Nonempty S₂] in
/-- The pairs on which the transferred coordinates are defined. -/
theorem mem_symSource_comp (h : IsFamilyChart I U φ) {t : ℝ} {x : SymmetricProductSpace S₁ d} :
    (t, x) ∈ (h.comp_diffeomorph e).symSource d ↔ (t, map e x) ∈ h.symSource d := by
  simp only [symSource, mem_ofPred_eq, points_map, Multiset.mem_map, mem_preimage]
  exact and_congr_right fun _ => ⟨fun hx => by rintro _ ⟨p, hp, rfl⟩; exact hx p hp,
    fun hx p hp => hx (e p) ⟨p, hp, rfl⟩⟩

omit [RiemannSurface S₁] [RiemannSurface S₂] [Nonempty S₁] [Nonempty S₂] in
/-- The transferred coordinates. -/
theorem coord_comp (h : IsFamilyChart I U φ) (t : ℝ) (x : SymmetricProductSpace S₁ d) :
    (h.comp_diffeomorph e).coord t x = h.coord t (map e x) := by
  rw [coord, coord, coefficients_map]
  rfl

/-- The coordinates that occur after the transfer. -/
theorem symTarget_comp (h : IsFamilyChart I U φ) :
    (h.comp_diffeomorph e).symTarget d = h.symTarget d := by
  rw [symTarget, symTarget, h.toFibred_target_comp e]

/-- The transferred tuples with given coordinates. -/
theorem point_comp (h : IsFamilyChart I U φ) {y : ℝ × (Fin d → ℂ)} (hy : y ∈ h.symTarget d) :
    (h.comp_diffeomorph e).point y.1 y.2 = map e.symm (h.point y.1 y.2) := by
  rw [point, point, ofCoefficients_eq_map, ofCoefficients_eq_map (h.inv y.1),
    SymmetricProductSpace.map_map]
  refine SymmetricProductSpace.map_congr fun z hz => ?_
  rw [points_ofCoefficients, Multiset.map_id'] at hz
  exact h.inv_comp e (hy.2 z hz)

end IsFamilyChart

namespace IsComplexFamily

variable [Nonempty S₁] [Nonempty S₂] {κ : Type*} {T : Set ℝ} {A : κ → Set S₂}
  {χ : κ → ℝ → S₂ → ℂ}

/-- A complex family after a diffeomorphism is a complex family. -/
theorem comp_diffeomorph (hA : IsComplexFamily T A χ) :
    IsComplexFamily T (fun i => e ⁻¹' A i) fun i t p => χ i t (e p) where
  chart i := (hA.chart i).comp_diffeomorph e
  cover p := hA.cover (e p)
  holomorphic i j := (hA.chart i).isHolomorphicTransition_comp e (hA.holomorphic i j)

/-- An adapted chart after a diffeomorphism is adapted to the transferred family. -/
theorem IsAdapted.comp_diffeomorph {hA : IsComplexFamily T A χ} (a : hA.IsAdapted I U φ) :
    (hA.comp_diffeomorph e).IsAdapted I (e ⁻¹' U) fun t p => φ t (e p) where
  chart := a.chart.comp_diffeomorph e
  times_subset := a.times_subset
  to_member i := a.chart.isHolomorphicTransition_comp e (a.to_member i)
  of_member i := (hA.chart i).isHolomorphicTransition_comp e (a.of_member i)

end IsComplexFamily

end FloerAnalysis.SymFamily
