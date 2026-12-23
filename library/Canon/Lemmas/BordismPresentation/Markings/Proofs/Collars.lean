/-
Disjoint open annuli round disjoint curves of a closed oriented surface.
-/
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Collars of disjoint curves

Disjoint simple closed curves of an oriented surface without boundary are the middle circles of
disjoint open annuli.

## Main results

* `BordismPresentation.Markings.exists_collars`
-/

noncomputable section

open Set Topology Surface
open scoped Manifold ContDiff

namespace BordismPresentation.Markings

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H Y] [IsManifold I 1 Y]

/-- Disjoint simple closed curves of an oriented surface without boundary have disjoint
collars. -/
theorem exists_collars (o : Manifold.Orientation I Y) (hE : Module.finrank ℝ E = 2)
    (hY : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y ℂ, y ∈ e.source) {ι : Type*} [Finite ι]
    {γ : ι → Circle → Y} (hγ : ∀ i, Continuous (γ i)) (hγi : ∀ i, Function.Injective (γ i))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    ∃ κ : ι → Circle × ℝ → Y, (∀ i, IsOpenEmbedding (κ i)) ∧
      (Pairwise fun i j => Disjoint (range (κ i)) (range (κ j))) ∧
      ∀ i z, κ i (z, 0) = γ i z := by
  obtain ⟨O, hO, hOd⟩ :=
    Canon.exists_pairwise_disjoint_open (fun i => isCompact_range (hγ i)) hγd
  have hemb : ∀ i, IsEmbedding (γ i) := fun i => ((hγ i).isClosedEmbedding (hγi i)).isEmbedding
  choose c hc hci hco hcO hc0 using fun i =>
    MarkedSurface.exists_collar_circle o hE (hemb i)
      (fun z => IsSimpleClosedCurve.planarAt hY ⟨γ i, hemb i, rfl⟩ (mem_range_self z))
      (hO i).1 (hO i).2
  let σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.addRight
    ((orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num⟩)).trans (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hσ0 : (σ 0 : ℝ) = 0 := by simp [σ]
  let f : Circle × ℝ → Circle × ℝ := fun q => (q.1, (σ q.2 : ℝ))
  have hfm : ∀ q, f q ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := fun q =>
    ⟨mem_univ _, Ioo_subset_Icc_self (σ q.2).2⟩
  have hfr : range f = univ ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨q, h⟩
      exact h ▸ ⟨mem_univ _, (σ q.2).2⟩
    · rintro ⟨-, ht⟩
      exact ⟨(z, σ.symm ⟨t, ht⟩), by simp [f]⟩
  refine ⟨fun i => c i ∘ f, fun i => ?_, fun i j hij => ?_, fun i z => by simp [f, hσ0, hc0]⟩
  · have hK : CompactSpace ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
    have h1 : IsEmbedding ((univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ)).domRestrict (c i)) :=
      ((continuousOn_iff_continuous_domRestrict.1 (hc i)).isClosedEmbedding
        (injOn_iff_injective.1 (hci i))).isEmbedding
    have h2 : IsEmbedding fun q => (⟨f q, hfm q⟩ : ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1)) :=
      .of_comp (by fun_prop) continuous_subtype_val
        (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.comp σ.isEmbedding))
    refine ⟨h1.comp h2, ?_⟩
    rw [range_comp, hfr]
    exact hco i
  · refine (hOd hij).mono ?_ ?_ <;>
      exact range_subset_iff.2 fun q => hcO _ (mem_image_of_mem _ (hfm q))

end BordismPresentation.Markings
