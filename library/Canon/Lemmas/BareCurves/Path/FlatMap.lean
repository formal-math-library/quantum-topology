/-
The cotangent bundle of three-space as an open part of the resolved conifold.
-/
import Canon.Lemmas.BareCurves.Path.FlatPoint
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldManifold

/-!
# The cotangent bundle of three-space as an open part

A manifold that is embedded onto the resolved conifold has an open part that is the cotangent
bundle of three-space, without its zero section.

## Main results

* `BareCurves.exists_flatMap`: the open part.
-/

open ConifoldTransition KnotContact Manifold Set SkeinCount Topology
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The cotangent bundle of three-space, without its zero section, is an open part of `X`. -/
theorem exists_flatMap {e : X → Coord} (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) : ∃ φ : Phase → X, (∀ q, q.2 ≠ 0 → e (φ q) = flatPoint q) ∧
      ContMDiffOn 𝓘(ℝ, Phase) 𝓘(ℝ, E) ∞ φ {q | q.2 ≠ 0} ∧ InjOn φ {q | q.2 ≠ 0} ∧
      (∀ O, IsOpen O → O ⊆ {q | q.2 ≠ 0} → IsOpen (φ '' O)) ∧
      ∀ q, q.2 ≠ 0 → Function.Bijective (mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) φ q) := by
  have hm : ∀ q : Phase, q.2 ≠ 0 → flatPoint q ∈ range e := fun q hq =>
    hr.ge (image_flatPoint.le (mem_image_of_mem _ hq)).1
  have : Nonempty X := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Space)
    exact ⟨(hm (0, v) hv).choose⟩
  have hinj := he.isImmersion.injective_mfderiv (by simp)
  obtain ⟨U, r, hU, hrU, heU, hre⟩ := StatementNotions.CurveArea.exists_conifoldRetraction
    he.isEmbedding he.contMDiff hinj hr
  have hφ : ∀ q : Phase, q.2 ≠ 0 → e (r (flatPoint q)) = flatPoint q := fun q hq => by
    obtain ⟨x, hx⟩ := hm q hq
    rw [← hx, hre]
  have hO : IsOpen {q : Phase | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hs : ContMDiffOn 𝓘(ℝ, Phase) 𝓘(ℝ, E) ∞ (fun q => r (flatPoint q)) {q | q.2 ≠ 0} :=
    hrU.comp contDiffOn_flatPoint.contMDiffOn fun q hq => by
      rw [mem_preimage, ← hφ q hq]
      exact heU _
  have hb : ∀ q : Phase, q.2 ≠ 0 →
      Function.Bijective (mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) (fun q => r (flatPoint q)) q) := by
    intro q hq
    have h1 := mfderiv_comp q ((he.contMDiff (r (flatPoint q))).mdifferentiableAt (by simp))
      (((hs q hq).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp))
    have h2 : e ∘ (fun q => r (flatPoint q)) =ᶠ[𝓝 q] flatPoint :=
      Filter.eventually_of_mem (hO.mem_nhds hq) hφ
    have h3 : ∀ v : Phase, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (r (flatPoint q))
        (mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) (fun q => r (flatPoint q)) q v) =
          fderiv ℝ flatPoint q v := fun v => by
      rw [← h2.fderiv_eq, ← mfderiv_eq_fderiv, h1]
      rfl
    refine ⟨fun u v h => injective_fderiv_flatPoint hq
      ((h3 u).symm.trans ((congrArg _ h).trans (h3 v))), fun w => ?_⟩
    have h4 := (range_mfderiv_eq he hr (r (flatPoint q))).le (mem_range_self w)
    rw [hφ q hq, ← range_fderiv_flatPoint hq] at h4
    obtain ⟨v, hv⟩ := h4
    exact ⟨v, hinj _ ((h3 v).trans hv)⟩
  refine ⟨fun q => r (flatPoint q), hφ, hs, fun p hp q hq h => injOn_flatPoint hp hq ?_,
    fun O hO' hOs => isOpen_iff_mem_nhds.2 ?_, hb⟩
  · rw [← hφ p hp, ← hφ q hq]
    exact congrArg e h
  · rintro _ ⟨q, hq, rfl⟩
    rw [← map_nhds_eq_of_bijective_mfderiv (((hs q (hOs hq)).contMDiffAt
      (hO.mem_nhds (hOs hq))).of_le (by simp)) (hb q (hOs hq))]
    exact Filter.image_mem_map (hO'.mem_nhds hq)

end BareCurves
