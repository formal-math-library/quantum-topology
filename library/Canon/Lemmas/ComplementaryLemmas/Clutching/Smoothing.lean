import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Geometry.Manifold.ChernSimons.Connection
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Smoothing of equivariant maps

A continuous map without zeros from the total space of a smooth circle bundle to the complex plane
that commutes with the circle can be replaced by a smooth map to the unit sphere with the same
property.
-/

open Set MulOpposite Manifold Bundle
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.Clutching

variable {N : Type} [TopologicalSpace N] {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [ChartedSpace HN N] [IsManifold IN ∞ N]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} Circle N} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]

/-- **Smoothing.** A continuous equivariant map without zeros from the total space of a smooth
circle bundle to the complex plane gives a smooth one with values in the unit sphere. -/
theorem exists_contMDiff_equivariant [FiniteDimensional ℝ EN] [T2Space N] [SigmaCompactSpace N]
    (hP : P.IsSmooth IN (𝓡 1) IP) {ψ : P.E → EuclideanSpace ℂ (Fin 2)} (hψ : Continuous ψ)
    (hmul : ∀ (g : Circle) p, ψ (op g • p) = (g : ℂ) • ψ p) (h0 : ∀ p, ψ p ≠ 0) :
    ∃ φ : P.E → EuclideanSpace ℂ (Fin 2), ContMDiff IP 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ φ ∧
      (∀ (g : Circle) p, φ (op g • p) = (g : ℂ) • φ p) ∧ ∀ p, ‖φ p‖ = 1 := by
  choose e hb he hs ht using hP.exists_trivialization
  let σ (b x : N) : P.E := (e b).toOpenPartialHomeomorph.symm (x, 1)
  have hσ (b : N) : ContinuousOn (fun x => ψ (σ b x)) (e b).baseSet :=
    hψ.comp_continuousOn ((e b).toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => (e b).mem_target.2 hx)
  have hσp (b : N) (p : P.E) (hp : P.proj p ∈ (e b).baseSet) :
      ψ p = ((e b p).2 : ℂ) • ψ (σ b (P.proj p)) := by
    rw [← hmul, ← P.symm_mk_eq_smul (he b) hp, ← (e b).coe_fst ((e b).mem_source.2 hp)]
    exact congrArg ψ ((e b).left_inv ((e b).mem_source.2 hp)).symm
  let U (b : N) : Set N :=
    (e b).baseSet ∩ (fun x => ‖ψ (σ b x)‖ - ‖ψ (σ b b) - ψ (σ b x)‖) ⁻¹' Ioi 0
  have hU (b : N) : IsOpen (U b) :=
    ((hσ b).norm.sub (continuousOn_const.sub (hσ b)).norm).isOpen_inter_preimage
      (e b).open_baseSet isOpen_Ioi
  have hbU (b : N) : b ∈ U b := ⟨hb b, by simpa using h0 _⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IN isClosed_univ U hU
    fun b _ => mem_iUnion.2 ⟨b, hbU b⟩
  have hmem (b x : N) (h : ρ b x ≠ 0) : x ∈ U b := hρ b (subset_tsupport _ h)
  let φ (p : P.E) : EuclideanSpace ℂ (Fin 2) :=
    ∑ᶠ b, ρ b (P.proj p) • (((e b p).2 : ℂ) • ψ (σ b b))
  have hφ : ContMDiff IP 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ φ := by
    refine contMDiff_finsum (fun b => contMDiff_of_tsupport fun p hp => ?_)
      ((ρ.locallyFinite.preimage_continuous P.continuous_proj).subset
        fun b p hp => left_ne_zero_of_smul hp)
    have hpb : p ∈ (e b).source := (e b).mem_source.2 (hρ b (tsupport_comp_subset_preimage (ρ b)
      P.continuous_proj (tsupport_smul_subset_left _ _ hp))).1
    have h1 : ContMDiffAt IP 𝓘(ℝ, ℂ) ∞ (fun p => ((e b p).2 : ℂ)) p :=
      contMDiff_circle_coe.contMDiffAt.comp p (contMDiff_snd.contMDiffAt.comp p
        ((hs b).contMDiffAt ((e b).open_source.mem_nhds hpb)))
    exact ((ρ b).contMDiff.comp hP.contMDiff_proj).contMDiffAt.smul
      (((ContinuousLinearMap.id ℝ ℂ).smulRight (ψ (σ b b))).contMDiff.contMDiffAt.comp p h1)
  have hφ0 (p : P.E) : φ p ≠ 0 := by
    have h := ρ.finsum_smul_mem_convex (mem_univ (P.proj p))
      (g := fun b _ => ((e b p).2 : ℂ) • ψ (σ b b)) (t := Metric.ball (ψ p) ‖ψ p‖)
      (fun b hb => ?_) (convex_ball _ _)
    · intro h1
      have h2 : φ p ∈ Metric.ball (ψ p) ‖ψ p‖ := h
      rw [h1, mem_ball_iff_norm, zero_sub, norm_neg] at h2
      exact lt_irrefl _ h2
    · have h1 := hmem b _ hb
      rw [mem_ball_iff_norm, hσp b p h1.1, ← smul_sub, norm_smul, norm_smul, Circle.norm_coe,
        one_mul, one_mul]
      exact sub_pos.1 h1.2
  have hφm (g : Circle) (p : P.E) : φ (op g • p) = (g : ℂ) • φ p := by
    refine (finsum_congr fun b => ?_).trans (smul_finsum _ _).symm
    by_cases h : ρ b (P.proj p) = 0
    · rw [P.proj_smul, h, zero_smul, zero_smul, smul_zero]
    · rw [P.proj_smul, he b p ((e b).mem_source.2 (hmem b _ h).1), Circle.coe_mul, mul_comm,
        mul_smul, smul_comm]
  refine ⟨fun p => ‖φ p‖⁻¹ • φ p, fun p => ?_, fun g p => ?_, fun p => ?_⟩
  · exact ((contDiffAt_norm ℝ (hφ0 p)).inv (norm_ne_zero_iff.2 (hφ0 p))).contMDiffAt.comp p
      hφ.contMDiffAt |>.smul hφ.contMDiffAt
  · show ‖φ (op g • p)‖⁻¹ • φ (op g • p) = (g : ℂ) • ‖φ p‖⁻¹ • φ p
    rw [hφm, norm_smul, Circle.norm_coe, one_mul, smul_comm]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hφ0 p))]

end ComplementaryLemmas.Clutching
