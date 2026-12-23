/-
The totally real part of a threefold in an almost complex manifold.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The totally real part of a threefold

A threefold is totally real on an open set.  If it is totally real along the boundary of a
holomorphic curve, this open part serves as the threefold on which the curve has its boundary.

## Main results

* `BareCurves.isOpen_setOf_isTotallyReal`: total reality is an open condition.
* `BareCurves.exists_isBorderedCurve_opens`: the curve has its boundary on the open part.
-/

open Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- The points where a threefold is totally real form an open set. -/
theorem isOpen_setOf_isTotallyReal (hJ : IsAlmostComplexStructure J)
    (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i) : IsOpen {m | ∀ v w,
      threefoldDeriv (E := E) i m v = structureAt J (i m) (threefoldDeriv i m w) → v = 0} := by
  refine isOpen_iff_mem_nhds.2 fun m₀ hm₀ => ?_
  let F := EuclideanSpace ℝ (Fin 3)
  let T (m : M) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (i m) (i m₀) (i m)
  let T' (m : M) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (i m₀) (i m) (i m)
  let B (m : M) : F →L[ℝ] F := tangentCoordChange (𝓡 3) m₀ m m
  let D (m : M) : F →L[ℝ] E := (T m).comp ((threefoldDeriv i m).comp (B m))
  let C (m : M) : E →L[ℝ] E := (T m).comp ((structureAt J (i m)).comp (T' m))
  have hs : ∀ᶠ m in 𝓝 m₀, m ∈ (chartAt F m₀).source ∧ i m ∈ (chartAt E (i m₀)).source :=
    Filter.Eventually.and (chart_source_mem_nhds F m₀)
      (hi.continuous.continuousAt (chart_source_mem_nhds E (i m₀)))
  have hD : ContinuousAt D m₀ := by
    refine ((ContMDiffAt.mfderiv_const (hi m₀) (m := ∞) (by simp)).continuousAt).congr ?_
    filter_upwards [hs] with m hm
    exact inTangentCoordinates_eq (I := 𝓡 3) (I' := 𝓘(ℝ, E)) id i
      (fun m => threefoldDeriv (E := E) i m) hm.1 hm.2
  have hC : ContinuousAt C m₀ := by
    refine ((((contMDiffAt_hom_bundle _).1 (hJ.contMDiff (i m₀))).2.comp m₀ (hi m₀)).continuousAt
      ).congr ?_
    filter_upwards [hs] with m hm
    exact inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) id id J hm.2 hm.2
  let Φ (m : M) : F × F →L[ℝ] E := (D m).comp (.fst ℝ F F) - ((C m).comp (D m)).comp (.snd ℝ F F)
  have hΦ : ContinuousAt Φ m₀ :=
    (hD.clm_comp continuousAt_const).sub ((hC.clm_comp hD).clm_comp continuousAt_const)
  have h1 {m} (hm : m ∈ (chartAt F m₀).source ∧ i m ∈ (chartAt E (i m₀)).source) :
      Injective (Φ m) ↔ ∀ v w,
        threefoldDeriv (E := E) i m v = structureAt J (i m) (threefoldDeriv i m w) → v = 0 := by
    have h2 := mem_extChartAt_source (I := 𝓡 3) m
    have h3 := mem_extChartAt_source (I := 𝓘(ℝ, E)) (i m)
    rw [← extChartAt_source (𝓡 3), ← extChartAt_source 𝓘(ℝ, E)] at hm
    let B' : F →L[ℝ] F := tangentCoordChange (𝓡 3) m m₀ m
    have h4 (v : F) : B m (B' v) = v :=
      (tangentCoordChange_comp ⟨⟨h2, hm.1⟩, h2⟩).trans (tangentCoordChange_self h2)
    have h4' (v : F) : B' (B m v) = v :=
      (tangentCoordChange_comp ⟨⟨hm.1, h2⟩, hm.1⟩).trans (tangentCoordChange_self hm.1)
    have h5 (e : E) : T' m (T m e) = e :=
      (tangentCoordChange_comp ⟨⟨h3, hm.2⟩, h3⟩).trans (tangentCoordChange_self h3)
    have h6 (v w) : Φ m (v, w) = T m (threefoldDeriv i m (B m v) -
        structureAt J (i m) (threefoldDeriv i m (B m w))) := by
      simp [Φ, D, C, h5]
    have h7 (e : E) : structureAt J (i m) (structureAt J (i m) e) = -e :=
      congrArg (fun L : E →L[ℝ] E => L e) (hJ.comp_self (i m))
    rw [injective_iff_map_eq_zero]
    refine ⟨fun h v w hvw => ?_, fun h => ?_⟩
    · have h8 := congrArg Prod.fst (h (B' v, B' w) (by rw [h6, h4, h4, hvw, sub_self, map_zero]))
      rw [← h4 v, show B' v = 0 from h8, map_zero]
    · rintro ⟨v, w⟩ hvw
      have h8 := congrArg (T' m) ((h6 v w).symm.trans hvw)
      rw [h5, map_zero, sub_eq_zero] at h8
      have h9 := h _ _ h8
      have h10 := h (B m w) (-B m v) (by rw [map_neg, map_neg, h8, h7, neg_neg])
      rw [← h4' v, ← h4' w, h9, h10, map_zero]
      rfl
  filter_upwards [hs, hΦ.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
    ((h1 hs.self_of_nhds).2 hm₀))] with m hm h3 using (h1 hm).1 h3

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡 3) ∞ M] in
/-- The differential of an open part of the threefold. -/
theorem threefoldDeriv_opens (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i) (M₀ : Opens M) (m : M₀) :
    threefoldDeriv (E := E) (fun m : M₀ => i m) m = threefoldDeriv i m.1 := by
  have h1 := mfderiv_comp m ((hi m).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓡 3) (n := 1)).mdifferentiableAt one_ne_zero)
  rw [mfderiv_opens_subtype_val] at h1
  exact h1

/-- A holomorphic curve has its boundary on the part of the threefold that is totally real, if the
threefold is totally real at the boundary. -/
theorem exists_isBorderedCurve_opens [FiniteDimensional ℝ E]
    (hJ : IsAlmostComplexStructure J) (hE : Module.finrank ℝ E = 6)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hh : ∀ p v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hui : ∀ p, Injective (curveDeriv (E := E) u p)) (hb : MapsTo u ((𝓡∂ 2).boundary S) (range i))
    (hr : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v w,
      threefoldDeriv (E := E) i m v = structureAt J (i m) (threefoldDeriv i m w) → v = 0) :
    ∃ M₀ : Opens M, IsBorderedCurve J (fun m : M₀ => i m) u ∧
      (∀ Ω, IsRealVolume J i u Ω → IsRealVolume J (fun m : M₀ => i m) u Ω) ∧
      ∀ I : S → E →L[ℝ] E, normalSections u (fun m : M₀ => i m) I = normalSections u i I := by
  let M₀ : Opens M := ⟨_, isOpen_setOf_isTotallyReal hJ hi.contMDiff⟩
  have h1 (m : M₀) := threefoldDeriv_opens (E := E) hi.contMDiff M₀ m
  have h2 (m : M₀) : Injective (threefoldDeriv (E := E) (fun m : M₀ => i m) m) :=
    (injective_iff_map_eq_zero _).2 fun v hv => m.2 v 0 (by rw [← h1, hv, map_zero, map_zero])
  refine ⟨M₀, ⟨hJ, hE, ⟨isImmersion_of_injective_mfderiv (by simp)
    (hi.contMDiff.comp contMDiff_subtype_val) h2, hi.isEmbedding.comp .subtypeVal⟩,
    fun m v w h => m.2 v w (by rwa [h1] at h), hu, hh, hui, fun p hp => ?_⟩,
    fun Ω hΩ => ⟨hΩ.1, hΩ.2, hΩ.3, fun p hp m hm v => ?_⟩, fun I => ?_⟩
  · obtain ⟨m, hm⟩ := hb hp
    exact ⟨⟨m, hr p hp m hm⟩, hm⟩
  · simpa only [h1] using hΩ.4 p hp m.1 hm v
  · ext w
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun p hp => ⟨?_, ?_⟩
    · rintro ⟨m, hm, v, hv⟩
      exact ⟨m, hm, v, by rwa [h1] at hv⟩
    · rintro ⟨m, hm, v, hv⟩
      exact ⟨⟨m, hr p hp m hm⟩, hm, v, by rwa [h1]⟩

end BareCurves

end
