/-
Compact regular superlevel sets of oriented surfaces as bordered surfaces.
-/
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Manifold.Orientation.Pullback

/-!
# Superlevel surfaces

A regular superlevel set of an oriented surface without boundary is an oriented surface with
boundary the zero set, into which a map is smooth within a set as soon as it is so into the
surface.

## Main results

* `FarFloer.Contact.exists_superlevelSurface`: the surface with boundary.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact

/-- **A regular superlevel set of an oriented surface is an oriented bordered surface.** -/
theorem exists_superlevelSurface {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    (o : Manifold.Orientation (𝓡 2) Y) {H : Y → ℝ} (hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ y, H y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H y)) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) {y | 0 ≤ H y})
      (_ : IsManifold (𝓡∂ 2) ∞ {y | 0 ≤ H y}),
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : {y | 0 ≤ H y} → Y) ∧
      (∀ x : {y | 0 ≤ H y},
        Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (Subtype.val : {y | 0 ≤ H y} → Y) x)) ∧
      (𝓡∂ 2).boundary {y | 0 ≤ H y} = {x : {y | 0 ≤ H y} | H x = 0} ∧
      Nonempty (Manifold.Orientation (𝓡∂ 2) {y | 0 ≤ H y}) ∧
      ∀ {E H' P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
        {J : ModelWithCorners ℝ E H'} [TopologicalSpace P] [ChartedSpace H' P]
        {f : P → {y | 0 ≤ H y}} {s : Set P},
        ContMDiffOn J (𝓡 2) ∞ ((Subtype.val : {y | 0 ≤ H y} → Y) ∘ f) s →
          ContMDiffOn J (𝓡∂ 2) ∞ f s := by
  have hi : ∀ y, 0 < H y → y ∈ interior {y | 0 ≤ H y} := fun y hy =>
    mem_interior.2 ⟨{z | 0 < H z}, fun z hz => le_of_lt (show 0 < H z from hz),
      isOpen_lt continuous_const hH.continuous, hy⟩
  have hc : ∀ x : {y | 0 ≤ H y}, ∃ c : Manifold.SubdomainChart 2 {y | 0 ≤ H y},
      (x : Y) ∈ c.toFlat.source := fun x => by
    rcases (show 0 ≤ H x from x.2).lt_or_eq with h | h
    · exact Manifold.SubdomainChart.exists_of_mem_interior (hi x h)
    · exact (Manifold.exists_subdomainChart_superlevel (m := 1) hH (fun _ => Iff.rfl) hreg
        h.symm).imp fun c hc => hc.1
  let _ := Manifold.SubdomainChart.chartedSpace hc
  have hm := Manifold.SubdomainChart.isManifold hc
  have hv := Manifold.SubdomainChart.contMDiff_val hc
  have hb := Manifold.SubdomainChart.bijective_mfderiv_val hc
  refine ⟨Manifold.SubdomainChart.chartedSpace hc, hm, hv, hb, ?_,
    ⟨o.comap Subtype.val (hv.of_le (by simp)) hb⟩,
    fun hf x hx => Manifold.SubdomainChart.contMDiffWithinAt_of_comp_val hc (hf x hx)⟩
  ext x
  show (𝓡∂ 2).IsBoundaryPoint x ↔ H x = 0
  rcases (show 0 ≤ H x from x.2).lt_or_eq with h | h
  · refine iff_of_false (fun hbd => ?_) h.ne'
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior hc (hi x h)) hbd
  · obtain ⟨c, hcx, hc0⟩ :=
      Manifold.exists_subdomainChart_superlevel (m := 1) hH (fun _ => Iff.rfl) hreg h.symm
    rw [Manifold.SubdomainChart.isBoundaryPoint_iff hc c x hcx, hc0 _ hcx]

end FarFloer.Contact
