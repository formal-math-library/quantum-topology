/-
Regular values of smooth maps to three-space that miss an embedded one-manifold.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regular values off a one-manifold

A smooth map from a four-manifold to three-space sends its critical points and every smooth curve to
null sets.  So it has a regular value that it does not take on a given embedded one-manifold.

## Main results

* `Manifold.addHaar_image_not_surjective_mfderiv_eq_zero`: Sard's theorem at the interior points of
  a manifold.
* `FloerAnalysis.exists_regular_value`: a regular value off a one-manifold.
-/

open Set Function Module MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Sard's theorem** at the interior points of an open set of a manifold. -/
theorem addHaar_image_not_surjective_mfderiv_eq_zero [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {U : Set M} (hU : IsOpen U) {u : M → V}
    (hu : ContMDiffOn I 𝓘(ℝ, V) ∞ u U) :
    μ (u '' {x | x ∈ U ∧ I.IsInteriorPoint x ∧ ¬ Surjective (mfderiv I 𝓘(ℝ, V) u x)}) = 0 := by
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : M => (chartAt H x).source) fun x => chart_source_mem_nhds H x
  let D : M → Set E := fun x₀ =>
    interior (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U
  refine measure_mono_null (t := ⋃ x₀ ∈ s, (u ∘ (extChartAt I x₀).symm) ''
    {z | z ∈ D x₀ ∧ ¬ Surjective (fderiv ℝ (u ∘ (extChartAt I x₀).symm) z)}) ?_
    ((measure_biUnion_null_iff hs).2 fun x₀ _ =>
      FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero _
        (r := finrank ℝ E + 1) (by omega) (by omega)
        (((continuousOn_extChartAt_symm x₀).mono interior_subset).isOpen_inter_preimage
          isOpen_interior hU)
        ((contMDiffOn_iff_contDiffOn.1 (hu.comp ((contMDiffOn_extChartAt_symm x₀).mono
          fun z hz => interior_subset hz.1) fun z hz => hz.2)).of_le (by exact_mod_cast le_top)))
  rintro _ ⟨x, ⟨hxU, hi, hx⟩, rfl⟩
  obtain ⟨x₀, hx₀, hxs⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x : x ∈ ⋃ x ∈ s, (chartAt H x).source)
  have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hz : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hxs).1 hi
  have hleft : (extChartAt I x₀).symm (extChartAt I x₀ x) = x := (extChartAt I x₀).left_inv hx'
  refine mem_iUnion₂.2 ⟨x₀, hx₀, _, ⟨⟨hz, by rwa [mem_preimage, hleft]⟩, fun h => hx fun w => ?_⟩,
    congrArg u hleft⟩
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hz)).mdifferentiableAt (by simp)
  obtain ⟨a, ha⟩ := h w
  have hux : MDifferentiableAt I 𝓘(ℝ, V) u ((extChartAt I x₀).symm (extChartAt I x₀ x)) := by
    rw [hleft]
    exact (hu.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ hux hsymm, hleft] at ha
  exact ⟨_, ha⟩

end Manifold

namespace FloerAnalysis

/-- A curve in three-space with a velocity at every time is a null set. -/
theorem volume_image_curve_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set ℝ}
    (hγ : DifferentiableOn ℝ γ S) : volume (γ '' S) = 0 := by
  let p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have himage : γ '' S = (γ ∘ p) '' (p ⁻¹' S) := by
    rw [image_comp, image_preimage_eq]
    exact fun t => ⟨EuclideanSpace.single 0 t, by simp [p]⟩
  rw [himage]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => (fderivWithin ℝ γ S (p x)).comp p)
    (fun x hx => ((hγ _ hx).hasFDerivWithinAt.comp x p.hasFDerivWithinAt (mapsTo_preimage _ _)))
    fun x _ => ?_
  by_contra h
  have h1 := (LinearMap.equivOfDetNeZero _ h).injective
    (a₁ := EuclideanSpace.single 1 1) (a₂ := 0) (by simp [p])
  simpa using congrArg (· 1) h1

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- A smooth map to three-space on an open set has a regular value that it does not take on a given
embedded one-manifold. -/
theorem exists_regular_value [T2Space X] [CompactSpace X] {A U : Set X}
    (hA : IsEmbeddedOneManifold A) (hU : IsOpen U) {G : X → EuclideanSpace ℝ (Fin 3)}
    (hG : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ G U) :
    ∃ b, (∀ x ∈ U, (𝓡∂ 4).IsInteriorPoint x → G x = b →
      Function.Surjective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G x)) ∧
      ∀ x ∈ A ∩ U, G x ≠ b := by
  obtain ⟨m, n, a, c, ha, hc, -, -, -, rfl⟩ := hA
  have hcurve (γ : ℝ → X) (S : Set ℝ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ S) :
      volume ((G ∘ γ) '' (S ∩ γ ⁻¹' U)) = 0 :=
    volume_image_curve_eq_zero ((contMDiffOn_iff_contDiffOn.1 (hG.comp (hγ.mono inter_subset_left)
      fun s hs => hs.2)).differentiableOn (by simp))
  have hnull : volume (G '' {x | x ∈ U ∧ (𝓡∂ 4).IsInteriorPoint x ∧
      ¬ Surjective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G x)} ∪
      ((⋃ i, (G ∘ a i) '' (Icc 0 1 ∩ a i ⁻¹' U)) ∪
        ⋃ i, (G ∘ (c i ∘ Circle.exp)) '' (univ ∩ (c i ∘ Circle.exp) ⁻¹' U))) = 0 :=
    measure_union_null (Manifold.addHaar_image_not_surjective_mfderiv_eq_zero _ hU hG)
      (measure_union_null (measure_iUnion_null fun i => hcurve _ _ (ha i).1)
        (measure_iUnion_null fun i => hcurve _ _
          ((hc i).1.comp contMDiff_circleExp).contMDiffOn))
  obtain ⟨b, hb⟩ :=
    (interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null hnull)).nonempty
  rw [mem_compl_iff, mem_union, mem_union, not_or, not_or] at hb
  refine ⟨b, fun x hx hi h => by_contra fun hs => hb.1 ⟨x, ⟨hx, hi, hs⟩, h⟩, ?_⟩
  rintro _ ⟨⟨⟨i, s⟩ | ⟨i, z⟩, rfl⟩, hU'⟩ h
  · exact hb.2.1 (mem_iUnion.2 ⟨i, s, ⟨s.2, hU'⟩, h⟩)
  · refine hb.2.2 (mem_iUnion.2 ⟨i, Complex.arg z, ⟨mem_univ _, ?_⟩, ?_⟩)
    · rwa [mem_preimage, comp_apply, Circle.exp_arg]
    · rwa [comp_apply, comp_apply, Circle.exp_arg]

end FloerAnalysis
