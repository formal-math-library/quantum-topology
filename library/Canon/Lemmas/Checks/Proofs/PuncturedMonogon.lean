/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# Arcs that cut out a once-punctured monogon

Fomin, Shapiro and Thurston (Definitions 7.1 and 7.2) say of an arc that bounds a monogon with a
single puncture inside: there is only one such monogon, and only one arc joins the base of the loop
to the puncture without crossing the loop.  Both hold for
`MarkedSurface.Arc.CutsOutOncePuncturedMonogon` on every bordered surface, and the second property
characterises these arcs.

## Main results

* `Checks.PuncturedMonogon.cutsOutOncePuncturedMonogon_iff`: the characterisation.
* `Checks.PuncturedMonogon.exists_base_and_puncture`: the monogon and the arc in it.
-/

open Set MarkedSurface
open scoped Manifold ContDiff

namespace Checks.PuncturedMonogon

section ArcSystem

variable {A V : Type*} {S : ArcSystem A V}

/-- Pairwise compatible arcs lie in a triangulation. -/
theorem exists_isTriangulation {s : Set A} (hs : s.Pairwise S.Compatible) :
    ∃ X, S.IsTriangulation X ∧ s ⊆ X := by
  obtain ⟨X, hsX, hX⟩ := zorn_subset_nonempty {X | X.Pairwise S.Compatible}
    (fun c hc hchain hne => ⟨⋃₀ c, (pairwise_sUnion hchain.directedOn).2 fun a ha => hc ha,
      fun a ha => subset_sUnion_of_mem ha⟩) s hs
  refine ⟨X, ⟨hX.prop, fun a ha => ?_⟩, hsX⟩
  have h : (insert a X).Pairwise S.Compatible :=
    hX.prop.insert fun b hb _ => ⟨ha b hb, S.compatible_symm (ha b hb)⟩
  exact hX.le_of_ge h (subset_insert a X) (mem_insert a X)

/-- An arc is an enclosing loop exactly if it does not end at some puncture, and only one arc that
ends there is compatible with it. -/
theorem isEnclosing_iff (hS : S.HasFlips) {l : A} :
    S.IsEnclosing l ↔
      ∃ b, S.puncture b ∧ b ∉ S.ends l ∧ ∃! a, b ∈ S.ends a ∧ S.Compatible a l := by
  constructor
  · rintro ⟨a, b, hl⟩
    refine ⟨b, (S.ends_of_isLoop hl).1, ArcSystem.not_mem_ends_of_isLoop hl, a,
      ⟨ArcSystem.mem_ends_of_isLoop hl, S.compatible_symm (S.compatible_of_isLoop hl)⟩,
      fun c hc => ?_⟩
    by_contra hca
    exact ((S.compatible_loop_iff hl hca).1 hc.2).2 hc.1
  · rintro ⟨b, hb, hbl, a, ⟨hba, hal⟩, huniq⟩
    have hla : l ≠ a := fun h => hbl (h ▸ hba)
    obtain ⟨X, hX, hsub⟩ := exists_isTriangulation (S := S) (s := {a, l})
      (pairwise_pair.2 fun _ => ⟨hal, S.compatible_symm hal⟩)
    have haX : a ∈ X := hsub (mem_insert a _)
    have hlX : l ∈ X := hsub (mem_insert_of_mem a rfl)
    have honly : ∀ Y, S.IsTriangulation Y → l ∈ Y → ∀ c ∈ Y, b ∈ S.ends c → c = a :=
      fun Y hY hlY c hc hbc => huniq c ⟨hbc, hY.1 hc hlY fun h => hbl (h ▸ hbc)⟩
    obtain ⟨p, hp, hpb⟩ : ∃ p ∈ S.ends a, p ≠ b := by
      by_contra! h
      obtain ⟨c, hc, hca, hbc⟩ := hS.exists_ne_mem_ends hX a haX hb
        (Subset.antisymm h (singleton_subset_iff.2 hba))
      exact hca (honly X hX hlX c hc hbc)
    obtain ⟨l₀, hl₀⟩ := S.exists_isLoop hb hba hp hpb
    have hl₀X := hX.loop_mem hl₀ haX (honly X hX hlX)
    by_contra hl
    have hne : l ≠ l₀ := fun h => hl ⟨a, b, h ▸ hl₀⟩
    obtain ⟨x, ⟨hx, hX'⟩, -⟩ := hS.existsUnique_flip hX l₀ hl₀X fun l' _ b' h =>
      S.not_isLoop_of_isLoop h a b hl₀
    have hlX' : l ∈ insert x (X \ {l₀}) := Or.inr ⟨hlX, hne⟩
    have haX' : a ∈ insert x (X \ {l₀}) := Or.inr ⟨haX, (ArcSystem.ne_of_isLoop hl₀).symm⟩
    exact (hX'.loop_mem hl₀ haX' (honly _ hX' hlX')).elim (fun h => hx h.symm) fun h => h.2 rfl

end ArcSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}

/-- **Arcs that cut out a once-punctured monogon.**  On a bordered surface they are the arcs that
miss some puncture at which exactly one arc compatible with them ends. -/
theorem cutsOutOncePuncturedMonogon_iff (hS : IsBordered o M) {γ : Arc (𝓡∂ 2) M} :
    γ.CutsOutOncePuncturedMonogon ↔ ∃ b, IsPuncture (𝓡∂ 2) M b ∧ b ∉ γ.ends ∧
      ∃! β : Arc (𝓡∂ 2) M, b ∈ β.ends ∧ β.Compatible γ := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  rw [MarkedSurface.cutsOutOncePuncturedMonogon_iff L]
  refine (isEnclosing_iff (L.hasFlips_arcSystem hι) (l := arcOrbit L γ)).trans ?_
  have key : ∀ q, (∃! a : FareySet.ArcOrbit C G, q ∈ a.ends ∧ a.Compatible (arcOrbit L γ)) ↔
      ∃! β : Arc (𝓡∂ 2) M, markedPoint L q ∈ β.ends ∧ β.Compatible γ := fun q => by
    refine (Function.Bijective.existsUnique_iff (arcOrbit_bijective L)).trans ?_
    simp only [markedPoint_mem_ends_iff, compatible_arcOrbit_iff]
  constructor
  · rintro ⟨q, hq, hql, h⟩
    exact ⟨markedPoint L q, (isPuncture_markedPoint_iff L q).2 hq,
      fun h => hql ((markedPoint_mem_ends_iff L γ q).1 h), (key q).1 h⟩
  · rintro ⟨b, hb, hbl, h⟩
    obtain ⟨q, rfl⟩ := exists_markedPoint_eq L hb.1
    exact ⟨q, (isPuncture_markedPoint_iff L q).1 hb,
      fun h => hbl ((markedPoint_mem_ends_iff L γ q).2 h), (key q).2 h⟩

/-- **The monogon of a loop around a puncture.**  An arc of a bordered surface that cuts out a
once-punctured monogon is a loop, all its once-punctured monogons have the same puncture `b`, and
exactly one arc leads from the base `a` of the loop to `b` without crossing the loop.  The loop
encloses this arc. -/
theorem exists_base_and_puncture (hS : IsBordered o M) {γ : Arc (𝓡∂ 2) M}
    (h : γ.CutsOutOncePuncturedMonogon) :
    ∃ a b, γ.ends = {a} ∧ a ≠ b ∧ IsPuncture (𝓡∂ 2) M b ∧
      (∀ (C : Set S) (e : Metric.closedBall (0 : ℂ) 1 → S), γ.IsRepresentative C →
        Topology.IsEmbedding e → e '' {z | (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1} = C →
        ((range e ∩ ↑M) \ C).ncard = 1 → (range e ∩ ↑M) \ C = {b}) ∧
      ∃ β : Arc (𝓡∂ 2) M, γ.IsEnclosingLoop β b ∧
        ∀ β' : Arc (𝓡∂ 2) M, β'.ends = {a, b} ∧ β'.Compatible γ ↔ β' = β := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  obtain ⟨X, hX, e, he, hcirc, hcard⟩ := h
  obtain ⟨b, hb⟩ := ncard_eq_one.1 hcard
  obtain ⟨u, q, rfl, hl, -⟩ := exists_isLoopAround_of_monogon L hX he hcirc hb
  obtain ⟨β, rfl⟩ := arcOrbit_surjective L u
  obtain ⟨hq, r, hr, hβ, hγ⟩ := (L.arcSystem hι).ends_of_isLoop hl
  refine ⟨markedPoint L r, markedPoint L q, ?_, (markedPoint_injective L).ne hr,
    (isPuncture_markedPoint_iff L q).2 hq, fun C' e' hC' he' hcirc' hcard' => ?_, β,
    (isEnclosingLoop_iff L).2 ⟨q, rfl, hl⟩, fun β' => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · rw [ends_eq_image_markedPoint L]
    exact (congrArg _ hγ).trans image_singleton
  · obtain ⟨b', hb'⟩ := ncard_eq_one.1 hcard'
    obtain ⟨u', q', rfl, hl', -⟩ := exists_isLoopAround_of_monogon L hC' he' hcirc' hb'
    rw [hb', ((L.arcSystem hι).eq_of_isLoop hl hl').2]
  · by_contra hne
    refine (((L.arcSystem hι).compatible_loop_iff hl ((arcOrbit_injective L).ne hne)).1
      ((compatible_arcOrbit_iff L β' γ).2 h2)).2 ((markedPoint_mem_ends_iff L β' q).1 ?_)
    rw [h1]
    exact mem_insert_of_mem _ rfl
  · rintro rfl
    refine ⟨?_, (compatible_arcOrbit_iff L _ γ).1
      ((L.arcSystem hι).compatible_symm ((L.arcSystem hι).compatible_of_isLoop hl))⟩
    rw [ends_eq_image_markedPoint L]
    exact (congrArg _ hβ).trans (image_pair _ _ _)

end Checks.PuncturedMonogon
