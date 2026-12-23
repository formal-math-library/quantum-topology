/-
Strips in a small ball about a common point of the two boundary sets.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.CPT.TamedStrip

/-!
# Strips near a corner are constant

At a common point `x` of the two boundary sets let a chart straighten both and let a constant
alternating form vanish on the two subspaces and tame every structure of the family near `x`.
Then a solution on the whole strip with bounded derivative, values near `x` and both ends at `x`
is constant: this is why a sequence of strips cannot lose energy at a generator.

## Main definitions

* `FloerAnalysis.IsTamedCorner T₀ T₁ J x`: the hypothesis at the point `x`.

## Main results

* `FloerAnalysis.IsTamedCorner.exists_rigid_radius`: the radius below which strips are constant.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- At the common point `x` of `T₀` and `T₁` one chart straightens both sets, and near `x` a
constant alternating form, which vanishes on the two subspaces, tames all structures of the
family at all points of the open strip, with one constant. -/
def IsTamedCorner {ι : Type*} (T₀ T₁ : Set X)
    (J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x : X) :
    Prop :=
  ∃ (φ : OpenPartialHomeomorph X E) (L₀ L₁ : Submodule ℝ E) (Ω : E →L[ℝ] E →L[ℝ] ℝ) (c r : ℝ),
    x ∈ φ.source ∧ φ x = 0 ∧ IsStraightened φ L₀ T₀ ∧ IsStraightened φ L₁ T₁ ∧
      (∀ v, Ω v v = 0) ∧ (∀ v ∈ L₀, ∀ w ∈ L₀, Ω v w = 0) ∧ (∀ v ∈ L₁, ∀ w ∈ L₁, Ω v w = 0) ∧
      0 < c ∧ 0 < r ∧ ball (0 : E) r ⊆ φ.target ∧
      ∀ i, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ ball (0 : E) r, ∀ v,
        c * ‖v‖ ^ 2 ≤ Ω v (chartCoeff φ (J i) (z, y) v)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] {ι : Type*} {T₀ T₁ : Set X} {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {x : X}

/-- A solution on the whole strip with bounded derivative that stays near a tamed corner and has
both its ends there is constant. -/
theorem IsTamedCorner.exists_rigid_radius (hx : IsTamedCorner T₀ T₁ J x)
    (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hsq : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (p : X) (v : TangentSpace 𝓘(ℝ, E) p),
      J i z p (J i z p v) = -v) :
    ∃ ρ > 0, ∀ i v, IsStripSolution T₀ T₁ (J i) univ v →
      (∃ M, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M) →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist (e (v z)) (e x) ≤ ρ) →
      (∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |z.2| →
        dist (e (v z)) (e x) < ε) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z = x := by
  obtain ⟨φ, L₀, L₁, Ω, c, r, hxs, hx0, h₀, h₁, hΩ, hΩ₀, hΩ₁, hc, hr, hrT, htame⟩ := hx
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hφ := h₀.1
  -- near `x` in the ambient space means small in the chart
  have hnhds : ∀ ε > 0, φ.source ∩ φ ⁻¹' ball (0 : E) ε ∈ 𝓝 x := fun ε hε =>
    Filter.inter_mem (φ.open_source.mem_nhds hxs)
      ((φ.continuousAt hxs).preimage_mem_nhds (by rw [hx0]; exact ball_mem_nhds _ hε))
  have hnear : ∀ ε > 0, ∃ δ > 0, ∀ p, dist (e p) (e x) ≤ δ →
      p ∈ φ.source ∧ φ p ∈ ball (0 : E) ε := fun ε hε => by
    have h := hnhds ε hε
    rw [hT.isClosedEmbedding.isInducing.nhds_eq_comap x, Filter.mem_comap] at h
    obtain ⟨U, hU, hUs⟩ := h
    obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 hU
    exact ⟨δ, hδ, fun p hp => hUs (hδU hp)⟩
  obtain ⟨ρ, hρ, hρU⟩ := hnear (r / 2) (half_pos hr)
  refine ⟨ρ, hρ, fun i v hv hbd hclose hend => ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hsrc : ∀ z ∈ S, v z ∈ φ.source := fun z hz => (hρU _ (hclose z hz)).1
  set u : ℝ × ℝ → E := φ ∘ v with hu_def
  have husmall : ∀ z ∈ S, u z ∈ ball (0 : E) (r / 2) := fun z hz => (hρU _ (hclose z hz)).2
  have hur : ∀ z ∈ S, u z ∈ ball (0 : E) r := fun z hz =>
    ball_subset_ball (by linarith) (husmall z hz)
  have hu : ContDiffOn ℝ ∞ u S := by
    have hvS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v S := by
      have := hv.contMDiffOn
      rwa [univ_inter] at this
    exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hφ).comp hvS hsrc)
  have hSmem : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), S ∈ 𝓝 z := fun z hz =>
    Icc_prod_univ_mem_nhds hz
  have heq : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      fderiv ℝ u z (1, 0) + chartCoeff φ (J i) (z, u z) (fderiv ℝ u z (0, 1)) = 0 := by
    intro z hz
    have hzS : z ∈ S := mem_of_mem_nhds (hSmem z hz)
    refine fderiv_comp_equation hφ ?_ (hsrc z hzS) (hv.equation z ⟨mem_univ _, hz⟩)
    exact ((hv.contMDiffOn z ⟨mem_univ _, hzS⟩).contMDiffAt
      (by rw [univ_inter]; exact hSmem z hz)).mdifferentiableAt (by simp)
  -- a bound on the derivative in the chart
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_fderiv_embedding hφ hT.contMDiff hT.injective_mfderiv
    (isCompact_closedBall (0 : E) (r / 2)) ((closedBall_subset_ball (by linarith)).trans hrT)
  have hbound : ∀ z ∈ S, ‖fderivWithin ℝ u S z‖ ≤ C * M := fun z hz => by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 hM0) fun h => ?_
    have hu' : DifferentiableWithinAt ℝ u S z := (hu z hz).differentiableWithinAt (by simp)
    have he' : DifferentiableAt ℝ (e ∘ φ.symm) (u z) :=
      ((contDiffOn_comp_symm hφ hT.contMDiff).contDiffAt
        (φ.open_target.mem_nhds (φ.map_source (hsrc z hz)))).differentiableAt (by simp)
    have hcomp : fderivWithin ℝ (e ∘ v) S z =
        (fderiv ℝ (e ∘ φ.symm) (u z)).comp (fderivWithin ℝ u S z) := by
      rw [← fderiv_comp_fderivWithin z he' hu' (uniqueDiffOn_Icc_prod_univ z hz)]
      refine fderivWithin_congr (fun w hw => ?_) ?_
      · simp [u, φ.left_inv (hsrc w hw)]
      · simp [u, φ.left_inv (hsrc z hz)]
    calc ‖fderivWithin ℝ u S z h‖
        ≤ C * ‖fderiv ℝ (e ∘ φ.symm) (u z) (fderivWithin ℝ u S z h)‖ :=
          hC _ (ball_subset_closedBall (husmall z hz)) _
      _ = C * ‖fderivWithin ℝ (e ∘ v) S z h‖ := by rw [hcomp]; rfl
      _ ≤ C * (M * ‖h‖) := mul_le_mul_of_nonneg_left
          (((fderivWithin ℝ (e ∘ v) S z).le_opNorm h).trans
            (mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _))) hC0
      _ = C * M * ‖h‖ := by ring
  have hzero : ∀ z ∈ S, u z = 0 := by
    refine eq_zero_of_tamed_strip (A := fun z => chartCoeff φ (J i) (z, u z)) Ω hΩ hΩ₀ hΩ₁ hc
      (hu.of_le (WithTop.coe_le_coe.2 le_top)) (fun z hz w => ?_) heq
      (fun z hz => htame i z hz _ (hur z (mem_of_mem_nhds (hSmem z hz)))) (fun t => ?_)
      (fun t => ?_) ⟨C * M, hbound⟩ fun ε hε => ?_
    · exact chartCoeff_sq hφ (hrT (hur z (mem_of_mem_nhds (hSmem z hz))))
        (hsq i z (mem_of_mem_nhds (hSmem z hz)) _) w
    · exact (h₀.2 _ (hsrc _ ⟨⟨le_rfl, zero_le_one⟩, mem_univ t⟩)).1 (hv.edge_zero t (mem_univ _))
    · exact (h₁.2 _ (hsrc _ ⟨⟨zero_le_one, le_rfl⟩, mem_univ t⟩)).1 (hv.edge_one t (mem_univ _))
    · obtain ⟨δ, hδ, hδU⟩ := hnear ε hε
      obtain ⟨R, hR⟩ := hend δ hδ
      exact ⟨R, fun z hz hzR =>
        (mem_ball_zero_iff.1 (hδU _ (hR z hz hzR).le).2).le⟩
  intro z hz
  exact φ.injOn (hsrc z hz) hxs (by rw [hx0]; exact hzero z hz)

end FloerAnalysis
