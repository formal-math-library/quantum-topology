/-
Lifts of homeomorphisms of a triangulated surface and translates of cusps.
-/
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Lifts of homeomorphisms and translates of cusps

A lift of a homeomorphism of a surface with an ideal triangulation carries translates of a cusp
to translates of the image of the cusp.

## Main results

* `FareySet.IdealTriangulation.exists_smul_cusp_eq`
* `FareySet.IdealTriangulation.exists_tendsto_cusp`: a lift carries every cusp into a cusp.
-/

open Filter Topology Set Surface

namespace FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- A lift of a homeomorphism of the surface moves translates of a cusp to translates. -/
theorem exists_smul_cusp_eq (T : IdealTriangulation G p cusp ι) (m : S ≃ₜ S) (Ψ : E ≃ₜ E)
    (hm : ∀ e, m (p e) = p (Ψ e)) {φ : C ≃ C} (hφ : ∀ c, map Ψ (cusp c) = cusp (φ c)) (g : G) :
    ∃ g' : G, ∀ c, φ (g • c) = g' • φ c := by
  have hp := T.isQuotientCoveringMap
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  have hpg : ∀ (a : G) e, p (a • e) = p e := fun a e => hp.apply_eq_iff_mem_orbit.2 ⟨a, rfl⟩
  obtain ⟨g', hg'⟩ := hp.apply_eq_iff_mem_orbit.1
    (show p (Ψ (g • e₀)) = p (Ψ e₀) by rw [← hm, ← hm, hpg])
  have := hp.toContinuousConstSMul
  have hall : ∀ e, Ψ (g • e) = g' • Ψ e := congrFun <| hp.isCoveringMap.eq_of_comp_eq
    (Ψ.continuous.comp (continuous_const_smul g))
    ((continuous_const_smul g').comp Ψ.continuous)
    (funext fun e => by simp [← hm, hpg]) e₀ hg'.symm
  refine ⟨g', fun c => ?_⟩
  have h : cusp (φ (g • c)) = cusp (g' • φ c) := by
    rw [← hφ, ← T.map_smul_cusp, map_map, ← T.map_smul_cusp, ← hφ, map_map]
    exact congrArg (map · (cusp c)) (funext hall)
  by_contra hne
  exact (T.cusp_neBot _).ne (disjoint_self.1 (h ▸ T.disjoint_cusp _ _ hne))

/-- A lift of a homeomorphism of the surface carries every cusp into a cusp. -/
theorem exists_tendsto_cusp (T : IdealTriangulation G p cusp ι) (h : S ≃ₜ S) (Φ : E ≃ₜ E)
    (hh : ∀ e, h (p e) = p (Φ e)) (c : C) : ∃ d : C, Tendsto Φ (cusp c) (cusp d) := by
  have := T.cusp_neBot c
  refine T.exists_le_cusp (map Φ (cusp c)) map_neBot ?_ fun A hA => ?_
  · rw [tendsto_map'_iff]
    exact (h.isClosedEmbedding.tendsto_cocompact.comp (T.tendsto_cusp c)).congr hh
  · obtain ⟨B, hB, hBA, hBc⟩ := T.exists_isPreconnected_cusp c _ hA
    exact ⟨Φ '' B, image_mem_map hB, image_subset_iff.2 hBA,
      hBc.image _ Φ.continuous.continuousOn⟩

end FareySet.IdealTriangulation
