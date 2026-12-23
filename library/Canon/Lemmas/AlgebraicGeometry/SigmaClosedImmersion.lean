/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed immersions of disjoint unions

Closed immersions into distinct members of a disjoint union give a closed immersion of the
disjoint union of their sources.

## Main results

* `AlgebraicGeometry.isClosedImmersion_sigmaDesc_ι`
-/

universe u

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- **Closed immersions into distinct members of a disjoint union.** -/
theorem isClosedImmersion_sigmaDesc_ι {α β : Type} [Finite α] [Finite β] (X : α → Scheme.{u})
    (Y : β → Scheme.{u}) (e : α → β) (he : Function.Injective e) (c : ∀ a, X a ⟶ Y (e a))
    (hc : ∀ a, IsClosedImmersion (c a)) :
    IsClosedImmersion (Sigma.desc fun a => c a ≫ Sigma.ι Y (e a)) := by
  let g : ∐ X ⟶ ∐ Y := Sigma.desc fun a => c a ≫ Sigma.ι Y (e a)
  have hg : ∀ a, Sigma.ι X a ≫ g = c a ≫ Sigma.ι Y (e a) := fun a =>
    Sigma.ι_desc (fun a => c a ≫ Sigma.ι Y (e a)) a
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) (sigmaOpenCover Y)
    fun b => ?_
  change IsClosedImmersion (pullback.snd g (Sigma.ι Y b))
  have hmem : ∀ {a} {x : X a}, g (Sigma.ι X a x) ∈ (Sigma.ι Y b).opensRange → e a = b := by
    intro a x hx
    by_contra hne
    rw [← Scheme.Hom.comp_apply, hg] at hx
    exact (disjoint_opensRange_sigmaι Y (e a) b hne).le_bot
      (x := Sigma.ι Y (e a) (c a x)) ⟨⟨_, rfl⟩, hx⟩
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    have hr : g ⁻¹ᵁ (Sigma.ι Y (e a)).opensRange = (Sigma.ι X a).opensRange := by
      ext y
      obtain ⟨a', y, rfl⟩ : ∃ (a' : α) (z : X a'), Sigma.ι X a' z = y :=
        (sigmaOpenCover.{u} X).exists_eq y
      refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨z, hz⟩ => ⟨c a z, ?_⟩⟩
      · exact (he (hmem h)) ▸ y
      · obtain rfl := he (hmem h)
        rfl
      · rw [← hz]
        exact congr($(hg a) z).symm
    have hpb := IsOpenImmersion.isPullback (c a) (Sigma.ι X a) (Sigma.ι Y (e a)) g (hg a) hr
    rw [← hpb.flip.isoPullback_inv_snd]
    have := hc a
    infer_instance
  · have : IsEmpty (pullback g (Sigma.ι Y b) : Scheme.{u}) := ⟨fun z => by
      obtain ⟨a, x, hx⟩ : ∃ (a : α) (x : X a), Sigma.ι X a x = pullback.fst g (Sigma.ι Y b) z :=
        (sigmaOpenCover.{u} X).exists_eq _
      refine hb ⟨a, hmem (x := x) ⟨pullback.snd g (Sigma.ι Y b) z, ?_⟩⟩
      rw [hx]
      exact congr($(pullback.condition (f := g) (g := Sigma.ι Y b)) z).symm⟩
    infer_instance

end AlgebraicGeometry

end
