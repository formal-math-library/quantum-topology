/-
The shadow over a larger disc of a cobordism given by the levels of a moved piece.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Shadows

/-!
# Shadows of moved pieces over larger discs

A cobordism whose levels over a disc are those of a moved piece, and which rests outside it, has
over a larger disc the moved piece with upright lines beside it for shadow: the lines over the
limits of what rests come by closedness.

## Main results

* `FloerLinks.EventValues.flatShadow_eq_image_union`: **the shadow over the larger disc.**
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {X Y : DrawnLink} {U K : Set (ℝ × ℝ)} {z₀ : ℝ}

/-- The shadow over a larger disc of a cobordism whose levels in the disc are those of a piece
moved, resting outside, is the moved piece with the lines beside it. -/
theorem flatShadow_eq_image_union {E : Knot.LinkCobordism X.link Y.link} {T : LocalTerm N}
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hsub : T.support ⊆ U ×ˢ Icc (0 : ℝ) 1)
    (hK : Convex ℝ K) (hKc : IsClosed K) (hUK : U ⊆ interior K)
    (htouch : diagramSupport X.diagram ∩ K ⊆ discSupport X.diagram K)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U)ᶜ)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support)) :
    flatShadow E (X.chart '' K) = movedPoint H ''
      (T.support ∪ (discSupport X.diagram K ∩ rimPoints X.diagram U) ×ˢ Icc (0 : ℝ) 1) := by
  have hUK' : U ⊆ K := hUK.trans interior_subset
  have small := flatShadow_eq_image (X := X) (Y := Y) hsub hout hin
  -- what rests outside the small disc is in the shadow
  have rests : ∀ {q : ℝ × ℝ} {t : ℝ}, q ∈ diagramSupport X.diagram → q ∉ U → q ∈ K →
      t ∈ Icc (0 : ℝ) 1 → (X.chart q, t) ∈ flatShadow E (X.chart '' K) := by
    intro q t hq hqU hqK ht
    obtain ⟨p, hp, hpq⟩ : ∃ p ∈ X.link.carrier, planeProj p = X.chart q :=
      (Placement.image_support X.draws ▸ mem_image_of_mem _ hq :)
    exact ⟨ht, mem_image_of_mem _ hqK, p, hpq,
      (hrest t ht p fun h => hqU (X.chart.injective.mem_set_image.1 (hpq ▸ h))).2 hp⟩
  ext ⟨y, t⟩
  constructor
  · rintro ⟨ht, hy, p, hp, hE⟩
    simp only at ht hy hp hE
    by_cases hy₀ : y ∈ X.chart '' U
    · obtain ⟨x, hx, e⟩ := small ▸ (show ((y, t) : Trace.Space) ∈ flatShadow E (X.chart '' U)
        from ⟨ht, hy₀, p, hp, hE⟩)
      exact ⟨x, .inl hx, e⟩
    obtain ⟨q, hqK, rfl⟩ := hy
    have hqU : q ∉ U := fun h => hy₀ (mem_image_of_mem _ h)
    have hlink : p ∈ X.link.carrier := (hrest t ht p (hp ▸ hy₀)).1 hE
    have hdiag : q ∈ diagramSupport X.diagram :=
      mem_diagramSupport_of_mem (g := X.chart) (fun _ _ => rfl) hlink hp.symm
    refine ⟨(q, t), .inr ⟨⟨htouch ⟨hdiag, hqK⟩, subset_closure ⟨hdiag, hqU⟩⟩, ht⟩, ?_⟩
    exact Prod.ext (hout t ht fun h => hqU (interior_subset h)) rfl
  · rintro ⟨⟨q, s⟩, hx, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rcases hx with hx | ⟨⟨hqK, hqR⟩, hs⟩
    · obtain ⟨ht, hV, hp⟩ := small ▸ mem_image_of_mem (movedPoint H) hx
      exact ⟨ht, image_mono hUK' hV, hp⟩
    simp only at hqK hqR hs
    have hout' : H s q = X.chart q := hout s hs (rimPoints_subset hqR)
    rw [hout']
    by_cases hq : q ∈ interior K
    · -- a limit of resting points over the interior of the larger disc
      have hcl : q ∈ closure (interior K ∩ (diagramSupport X.diagram \ U)) :=
        isOpen_interior.inter_closure ⟨hq, hqR⟩
      refine (isClosed_flatShadow E (X.chart.isClosedMap _ hKc)).closure_subset
        (map_mem_closure (f := fun z => (X.chart z, s)) (by fun_prop) hcl fun z hz => ?_)
      exact rests hz.2.1 hz.2.2 (interior_subset hz.1) hs
    · -- a resting point of the rim of the larger disc
      obtain ⟨x, ⟨e', he', rfl⟩, hqx⟩ := mem_iUnion₂.1 hqK
      have hdiag : q ∈ diagramSupport X.diagram := mem_iUnion.2 ⟨e', hqx⟩
      exact rests hdiag (fun h => hq (hUK h)) (hK.segment_subset he'.1 he'.2 hqx) hs

end FloerLinks.EventValues

end
