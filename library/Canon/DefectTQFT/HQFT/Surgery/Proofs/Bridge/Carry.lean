/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DGGPR.LawsHold.Support

/-!
# Carrying a ribbon graph without ends along a local embedding

A ribbon graph between surfaces without marked points is known through its figure.  A map which
is smooth, injective and orientation preserving on an open set around the graph carries it to a
graph in the target with the image figure.

## Main results

* `ShortProofs.SurgeryHQFT.exists_carried`: the carried graph, its figure and its points.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' R R' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {W' : BordismB R.surface R'.surface}

/-- The points of a graph without marked points are those of its drawing. -/
theorem support_eq_of_marks_empty (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : CobordismGraph (S := S) (S' := S') W) :
    T.support = ⋃ h, T.chart h '' (T.diagram.support ∩ openCube) := by
  simp [CobordismGraph.support, hS, hS']

/-- A map which is smooth, injective and orientation preserving on an open set around a graph
without ends carries it to a graph without ends, with the image figure and the image points. -/
theorem exists_carried (hS : S.marks = ∅) (hS' : S'.marks = ∅) (hR : R.marks = ∅)
    (hR' : R'.marks = ∅) (T : CobordismGraph (S := S) (S' := S') W)
    {j : W.carrier → W'.carrier} {U : Set W.carrier} (hU : IsOpen U) (hTU : T.support ⊆ U)
    (hj : ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j U) (hinj : InjOn j U)
    (hpres : ∀ x ∈ U, (𝓡∂ (2 + 1)).IsInteriorPoint x →
      W.orientation.PreservesAt W'.orientation j x) :
    ∃ T' : CobordismGraph (S := R) (S' := R') W',
      T'.figure = T.figure.map j ∧ T'.support = j '' T.support := by
  have hcube : ∀ h, T.chart h '' (T.diagram.support ∩ openCube) ⊆ U := fun h =>
    (subset_iUnion (fun h => T.chart h '' (T.diagram.support ∩ openCube)) h).trans
      ((subset_union_left.trans subset_union_left).trans hTU)
  -- the part of the neighbourhood sent into `U`
  obtain ⟨N, hNopen, hNsub, hNU, hNsupp⟩ : ∃ N, IsOpen N ∧ N ⊆ T.nhd ∧
      (∀ h, ∀ p ∈ N, T.chart h p ∈ U) ∧ T.diagram.support ∩ openCube ⊆ N := by
    by_cases h : T.nhd.Nonempty
    · exact ⟨T.nhd ∩ T.chart h ⁻¹' U,
        (T.contMDiffOn_chart h).continuousOn.isOpen_inter_preimage T.isOpen_nhd hU,
        inter_subset_left, fun _ p hp => hp.2,
        fun p hp => ⟨T.support_subset_nhd hp, hcube h ⟨p, hp, rfl⟩⟩⟩
    · exact ⟨T.nhd, T.isOpen_nhd, Subset.rfl, fun h' => absurd h' h, T.support_subset_nhd⟩
  have hne : N.Nonempty → T.nhd.Nonempty := fun h => h.mono hNsub
  have hdiff : ∀ h, ∀ p ∈ N,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (T.chart h p) := fun h p hp =>
    (hj.contMDiffAt (hU.mem_nhds (hNU h p hp))).mdifferentiableAt (by simp)
  have hbot : ∀ a ∈ T.bottom.pts, False := fun a ha => by
    obtain ⟨p, hp, -⟩ := T.bottom_end a ha
    simp [hS] at hp
  have htop : ∀ a ∈ T.top.pts, False := fun a ha => by
    obtain ⟨p, hp, -⟩ := T.top_end a ha
    simp [hS'] at hp
  obtain ⟨T', hdiag, hchart⟩ : ∃ T' : CobordismGraph (S := R) (S' := R') W',
      (∀ z : Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C,
        z ∈ T'.figure.1 ↔ ∃ h, ∃ w ∈ T.diagram.figure.1, w.1 ∈ openCube ∧
          pushPoint (j ∘ T.chart h) w = z) ∧
      (∀ z : (unitSquare → W'.carrier) × Arrow C, z ∈ T'.figure.2 ↔ ∃ h, ∃ w ∈ T.diagram.figure.2,
          z.2 = w.2 ∧ IsSameCoupon (j ∘ T.chart h ∘ w.1) z.1) ∧
      T'.support = j '' T.support := by
    let T' : CobordismGraph (S := R) (S' := R') W' :=
      { bottom := T.bottom
        top := T.top
        diagram := T.diagram
        nhd := N
        chart := fun h => j ∘ T.chart (hne h)
        isOpen_nhd := hNopen
        support_subset_nhd := hNsupp
        contMDiffOn_chart := fun h =>
          hj.comp ((T.contMDiffOn_chart (hne h)).mono hNsub) fun p hp => hNU (hne h) p hp
        injOn_chart := fun h =>
          hinj.comp ((T.injOn_chart (hne h)).mono hNsub) fun p hp => hNU (hne h) p hp
        preservesAt_chart := fun h p hp =>
          (hpres _ (hNU (hne h) p hp)
            (MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
              (T.mdifferentiableAt_chart (hne h) (hNsub hp))
              (T.bijective_mfderiv_chart (hne h) (hNsub hp)).surjective
              BoundarylessManifold.isInteriorPoint)).comp
            (T.preservesAt_chart (hne h) p (hNsub hp)) (hdiff (hne h) p hp)
            (T.mdifferentiableAt_chart (hne h) (hNsub hp))
        bottom_end := fun a ha => (hbot a ha).elim
        marks_bottom := fun p hp => by simp [hR] at hp
        top_end := fun a ha => (htop a ha).elim
        marks_top := fun p hp => by simp [hR'] at hp }
    have hN : ∀ {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C},
        w ∈ T.diagram.figure.1 → w.1 ∈ openCube → w.1 ∈ N := by
      rintro w ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ hc
      exact hNsupp ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hc⟩
    have hNplaque : ∀ {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C},
        w ∈ T.diagram.figure.2 → T.nhd.Nonempty → N.Nonempty := by
      rintro w ⟨c, rfl⟩ -
      let q : unitSquare := ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩
      exact ⟨_, hNsupp ⟨Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, rfl⟩),
        T.diagram.plaque_mem_openCube c q.1 q.2⟩⟩
    refine ⟨T', fun z => (T'.mem_figure_fst_iff z).trans ⟨?_, ?_⟩,
      fun z => (T'.mem_figure_snd_iff z).trans ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨h, w, hw, hc, rfl⟩
      exact ⟨hne h, w, hw, hc, rfl⟩
    · rintro ⟨h, w, hw, hc, rfl⟩
      exact ⟨⟨w.1, hN hw hc⟩, w, hw, hc, rfl⟩
    · rintro ⟨h, w, hw, e, hs⟩
      exact ⟨hne h, w, hw, e, hs⟩
    · rintro ⟨h, w, hw, e, hs⟩
      exact ⟨hNplaque hw h, w, hw, e, hs⟩
    · rw [support_eq_of_marks_empty hR hR' T', support_eq_of_marks_empty hS hS' T, image_iUnion]
      ext y
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨h, q, hq, rfl⟩
        exact ⟨hne h, _, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨h, _, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨⟨q, hNsupp hq⟩, q, hq, rfl⟩
  refine ⟨T', Prod.ext (Set.ext fun z => (hdiag z).trans ?_) (Set.ext fun z => ?_), hchart.2⟩
  · have hkey : ∀ h, ∀ w ∈ T.diagram.figure.1, w.1 ∈ openCube →
        pushPoint (j ∘ T.chart h) w = ⟨j (T.chart h w.1),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (T.chart h w.1) (pushPoint (T.chart h) w).2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (T.chart h w.1) (pushPoint (T.chart h) w).2.2.1,
          w.2.2.2⟩ := by
      intro h w hw hc
      have hwN : w.1 ∈ N := by
        obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := hw
        exact hNsupp ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hc⟩
      exact (map_pushPoint w (hdiff h w.1 hwN)
        (T.mdifferentiableAt_chart h (hNsub hwN))).symm
    constructor
    · rintro ⟨h, w, hw, hc, rfl⟩
      exact ⟨pushPoint (T.chart h) w, (T.mem_figure_fst_iff _).2 ⟨h, w, hw, hc, rfl⟩,
        (hkey h w hw hc).symm⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨h, w, hw, hc, rfl⟩ := (T.mem_figure_fst_iff z₀).1 hz₀
      exact ⟨h, w, hw, hc, hkey h w hw hc⟩
  · exact (hchart.1 z).trans (T.mem_figure_map_snd_iff j z).symm

end ShortProofs.SurgeryHQFT
