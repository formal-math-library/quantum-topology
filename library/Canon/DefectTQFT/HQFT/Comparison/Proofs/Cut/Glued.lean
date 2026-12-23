/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.RimColourings
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.System
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Glued

/-!
# The cut book is glued off the cut

When the system of a layering is glued, two points of tetrahedra that are one point of the cut book
are joined by glued faces, or each of them is joined to a point of a free face.  Points where the
cut book is pinched are of the second kind only.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.isGluedOffRim_cutSystem`: the identifications of the
  cut book.
-/

open Set Function FieldTheoryResults.RimSystem

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Layering

variable {Y M N : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] {U : Set Y} {μ : Y → Y} {L : Layering Y U μ} {S : Set (Fin L.size)}
  {f : C(Y × Icc (0 : ℝ) 1, M)} {g : C(Y × Icc (0 : ℝ) 1, N)}

/-- **The cut book of a glued book is glued off the cut**: two points of tetrahedra that are one
point of it are joined by glued faces or both reach free faces. -/
theorem isGluedOffRim_cutSystem (hf : IsBookMap U μ f) (hg : L.IsCutMap S f g)
    (hgl : (L.system hf).IsGlued) : IsGluedOffRim (L.cutSystem hf hg) := by
  set T := L.cutSystem hf hg
  intro x y h
  have pass : ∀ {a b : Fin L.flips × stdSimplex ℝ (Fin 4)}, Relation.EqvGen T.Glue a b →
      ReachesRim T b → ReachesRim T a := fun {a b} e ⟨z, hz, h⟩ => ⟨z, e.trans _ _ _ hz, h⟩
  -- a step of the book is a step of the cut book or one between free faces
  have step : ∀ {a b : Fin L.flips × stdSimplex ℝ (Fin 4)}, (L.system hf).Glue a b →
      Relation.EqvGen T.Glue a b ∨ (ReachesRim T a ∧ ReachesRim T b) := by
    rintro ⟨t, _⟩ ⟨t', _⟩ ⟨j, j', q, hm, rfl, rfl⟩
    have hp : L.partner (t, j) = (t', j') := Option.some.inj hm
    by_cases hc : L.IsCut S (t, j)
    · exact Or.inr
        ⟨⟨_, .refl _, j, stdSimplex.map_succAbove_apply_self _ q, cutMate_eq_none.2 hc⟩,
          ⟨_, .refl _, j', stdSimplex.map_succAbove_apply_self _ q,
            cutMate_eq_none.2 (hp ▸ (hg.isCut_partner hf _).1 hc)⟩⟩
    · exact Or.inl (.rel _ _ ⟨j, j', q, (if_neg hc).trans (congrArg some hp), rfl, rfl⟩)
  have key : ∀ {a b : Fin L.flips × stdSimplex ℝ (Fin 4)},
      Relation.EqvGen (L.system hf).Glue a b →
        Relation.EqvGen T.Glue a b ∨ (ReachesRim T a ∧ ReachesRim T b) := by
    intro a b e
    induction e with
    | rel a b hab => exact step hab
    | refl a => exact Or.inl (.refl a)
    | symm a b _ ih => exact ih.imp (fun e => e.symm _ _) And.symm
    | trans a b c _ _ ih ih' =>
      rcases ih with e | ⟨ha, hb⟩ <;> rcases ih' with e' | ⟨hb', hc⟩
      · exact Or.inl (e.trans _ _ _ e')
      · exact Or.inr ⟨pass e hb', hc⟩
      · exact Or.inr ⟨ha, pass (e'.symm _ _) hb⟩
      · exact Or.inr ⟨ha, hc⟩
  exact key (hgl x y (hg.bookCell_eq hf h))

end DefectTQFT.SurgeryHQFT.OpenBook.Layering

end
