/-
Deformed projections for small parameters, uniformly and near a point.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Structure
import Canon.Lemmas.BorderedFloer.Strips.Source.Lifts

/-!
# Deformed projections for small parameters

The deformed projections tend uniformly to the projection, and near a point other than the centre
of a disc with exponent at least two they are all injective, for small parameters at once.

## Main results

* `BorderedFloer.Strips.DeformationData.eventually_dist_deform_le`: uniform convergence.
* `BorderedFloer.Strips.DeformationData.exists_injOn_deform`: injectivity off the branch points.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover StripCover

/-- The unfoldings are injective near a point where the power is regular, for all small parameters
at once. -/
theorem exists_injOn_unfolding {m : ℕ} (χ : ContDiffBump (0 : ℂ)) {ζ₀ : ℂ}
    (hreg : (m : ℂ) * ζ₀ ^ (m - 1) ≠ 0) :
    ∃ δ > 0, ∀ᶠ b in 𝓝 (0 : Fin (m - 1) → ℂ), InjOn (unfolding χ m b) (ball ζ₀ δ) := by
  set c : ℂ := (m : ℂ) * ζ₀ ^ (m - 1) with hc
  set G : (Fin (m - 1) → ℂ) × ℂ → ℂ := fun p => unfolding χ m p.1 p.2
  have hG : HasStrictFDerivAt G (fderiv ℝ G (0, ζ₀)) (0, ζ₀) :=
    (contDiff_unfolding χ).contDiffAt.hasStrictFDerivAt (by simp)
  have hslice : ∀ z : ℂ, fderiv ℝ G (0, ζ₀) (0, z) = c * z := fun z => by
    have h1 : HasFDerivAt (fun w : ℂ => w ^ m)
        ((fderiv ℝ G (0, ζ₀)).comp (ContinuousLinearMap.inr ℝ (Fin (m - 1) → ℂ) ℂ)) ζ₀ := by
      have h := hG.hasFDerivAt.comp ζ₀
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Fin (m - 1) → ℂ) ζ₀)
      simpa [G, Function.comp_def] using h
    have h2 := (hasDerivAt_pow m ζ₀).hasFDerivAt.restrictScalars ℝ
    have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => L z) (h1.unique h2)
    simpa [c, mul_comm] using h3
  have hpos : 0 < ‖c‖ / 2 := by positivity
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hG.isLittleO.def hpos)
  refine ⟨ε / 2, half_pos hε, Metric.eventually_nhds_iff.2 ⟨ε / 2, half_pos hε, fun b hb => ?_⟩⟩
  intro z hz z' hz' h
  by_contra hne
  have hmem : dist ((b, z), (b, z')) (((0 : Fin (m - 1) → ℂ), ζ₀), ((0 : Fin (m - 1) → ℂ), ζ₀))
      < ε := by
    simp only [Prod.dist_eq, max_lt_iff]
    rw [mem_ball] at hz hz'
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have h4 := hball hmem
  simp only [G, h, sub_self, Prod.mk_sub_mk, hslice, zero_sub, norm_neg, norm_mul, Prod.norm_def,
    norm_zero, max_eq_right (norm_nonneg _)] at h4
  nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne), norm_pos_iff.2 hreg]

namespace DeformationData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {v : X → ℂ} {ι κ : Type*} [Fintype κ] (D : DeformationData v ι κ)

/-- For small parameters the deformed projection is uniformly near the projection. -/
theorem eventually_dist_deform_le [Finite ι] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ p, dist (D.deform b p) (v p) ≤ ε := by
  have h1 : ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ i, ∀ z,
      dist (unfolding (D.cut i) (D.order i) (b.1 i) z) (z ^ D.order i) ≤ ε := by
    refine eventually_all.2 fun i => ?_
    exact (((continuous_apply i).comp continuous_fst).tendsto' (0 : D.Parameter) 0 (by simp)
      ).eventually (eventually_dist_unfolding_le (D.cut i) (m := D.order i) hε)
  have h2 : ∀ᶠ b in 𝓝 (0 : D.Parameter), ∑ l, |b.2 l| ≤ ε :=
    ((continuous_finsetSum _ fun l _ => ((continuous_apply l).comp continuous_snd).abs).tendsto'
      (0 : D.Parameter) 0 (by simp)).eventually (eventually_le_nhds hε)
  filter_upwards [h1, h2] with b hb hb' p
  by_cases hp : ∃ i, p ∈ (D.disc i).source
  · obtain ⟨i, hi⟩ := hp
    rw [D.deform_of_mem b hi, D.eq_pow i p hi, dist_add_left]
    exact hb i _
  · rw [D.deform_of_notMem_core b fun i h => hp ⟨i, D.core_subset i h⟩, dist_eq_norm, heightShift,
      add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) hb')
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [Real.norm_of_nonneg (D.bump l).nonneg]
    exact (D.bump l).le_one

/-- Along parameters tending to zero the deformed projections tend to the projection jointly. -/
theorem tendsto_deform [Finite ι] {P Q : Set X} [T2Space X] (hv : IsStripMap v P Q)
    {b : ℕ → D.Parameter} (hb : Tendsto b atTop (𝓝 0)) {q : X} (hq : q ∉ P ∪ Q) :
    Tendsto (fun a : ℕ × X => D.deform (b a.1) a.2) (atTop ×ˢ 𝓝 q) (𝓝 (v q)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(tendsto_fst.eventually (hb.eventually
      (D.eventually_dist_deform_le (half_pos hε)))),
    tendsto_snd.eventually ((hv.continuousOn.continuousAt
      (hv.finite.isClosed.isOpen_compl.mem_nhds hq)).eventually
        (ball_mem_nhds _ (half_pos hε)))] with a ha ha'
  exact (dist_triangle _ _ _).trans_lt (by linarith [ha a.2, mem_ball.1 ha'])

variable [BorderedRiemannSurface X]

/-- **Injectivity off the branch points.** Near a point that is not the centre of a disc with
exponent at least two the deformed projections are injective off the punctures, for all small
parameters at once. -/
theorem exists_injOn_deform [Finite ι] {P Q : Set X} (hv : IsStripMap v P Q) {q : X}
    (hq : ∀ i, q ∈ (D.disc i).source → D.disc i q = 0 → D.order i = 1) :
    ∃ N ∈ 𝓝 q, ∀ᶠ b in 𝓝 (0 : D.Parameter), InjOn (D.deform b) (N \ (P ∪ Q)) := by
  by_cases hd : ∃ i, q ∈ (D.disc i).source
  · obtain ⟨i, hi⟩ := hd
    have hreg : (D.order i : ℂ) * D.disc i q ^ (D.order i - 1) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.2 (D.order_pos i).ne') ?_
      by_cases h0 : D.disc i q = 0
      · simp [hq i hi h0]
      · exact pow_ne_zero _ h0
    obtain ⟨δ, hδ, hev⟩ := exists_injOn_unfolding (D.cut i) hreg
    refine ⟨(D.disc i).source ∩ D.disc i ⁻¹' ball (D.disc i q) δ, inter_mem
      ((D.disc i).open_source.mem_nhds hi)
      (((D.disc i).continuousAt hi).preimage_mem_nhds (ball_mem_nhds _ hδ)), ?_⟩
    filter_upwards [(((continuous_apply i).comp continuous_fst).tendsto'
      (0 : D.Parameter) 0 (by simp)).eventually hev] with b hb p hp p' hp' h
    rw [D.deform_of_mem b hp.1.1, D.deform_of_mem b hp'.1.1] at h
    exact (D.disc i).injOn hp.1.1 hp'.1.1 (hb hp.1.2 hp'.1.2 (add_left_cancel h))
  · have hsimple : IsSimplePoint (completion v P Q) q := by
      by_cases hb : q ∈ (𝓡∂ 2).boundary X
      · exact hv.isDiscMap.isSimplePoint_of_mem_boundary hv.isNowhereConstant hb
      · exact D.isSimplePoint_of_ne_centre hv hb fun i hi => absurd ⟨i, hi⟩ hd
    obtain ⟨N, hN, hinj⟩ := hsimple
    refine ⟨N ∩ (⋃ i, D.core i)ᶜ, inter_mem hN (D.isClosed_iUnion_core.isOpen_compl.mem_nhds
      fun h => hd (let ⟨i, hi⟩ := mem_iUnion.1 h; ⟨i, D.core_subset i hi⟩)), ?_⟩
    filter_upwards [((continuous_snd).tendsto' (0 : D.Parameter) 0 rfl).eventually
      (eventually_isHomeomorph_heightShift D.bump)] with b hb p hp p' hp' h
    rw [D.deform_of_notMem_core b fun i hc => hp.1.2 (mem_iUnion.2 ⟨i, hc⟩),
      D.deform_of_notMem_core b fun i hc => hp'.1.2 (mem_iUnion.2 ⟨i, hc⟩)] at h
    refine hinj hp.1.1 hp'.1.1 ?_
    rw [IsStripMap.completion_of_notMem hp.2, IsStripMap.completion_of_notMem hp'.2,
      hb.injective h]

end DeformationData

end BorderedFloer.Strips
