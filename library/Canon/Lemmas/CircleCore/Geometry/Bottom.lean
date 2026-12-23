/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Line
import Canon.Lemmas.CircleCore.Geometry.Walls

/-!
# The lower part of a sheet with pits

As long as the sheet has not reached the pits, a sheet with pits is the union of a plain sheet and
of the surfaces in the pits. At the lowest level these are circles.

## Main results

* `AdditionalLemmas.CircleCore.Pits.toTuple_reindex_eq_fold`: the lower part is a plain sheet beside
  other planar bordisms.
-/

open HigherBord HigherFusion Set
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.CircleCore.Pits

variable {k k' : Fin 3 → ℕ} {l m : ℕ} {G : Pits k} (a : Fin (l + 1) → G.space.carrier)
  (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))

/-- Between its lines and levels the planar bordisms `N` are the surfaces in a part of the plane. -/
def IsIn (P : Set (ℝ × ℝ)) (h : (Fin (l + 1) → ℝ) × ℝ × ℝ → ℝ) (N : PlanarFamily m k' l) : Prop :=
  ∀ (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily N.I →
    ((∃ β, N.h β (s.1, x, t 0) = t 1) ↔ (x, t 0) ∈ P ∧ h (s.1, x, t 0) = t 1)

/-- A pit that the sheet has not reached at the highest selected level is on one side of it. -/
theorem lt_sheet {s : ExtSimplex l} {x : ℝ} {t : Fin 3 → ℝ} (ht : (t, s) ∈ boxFamily (outer a g).I)
    (hg : (x, t 0) ∈ G.left (g 0 0) ∨ (x, t 0) ∈ G.right (g 0 (Fin.last _)) ∨
      (x, t 0) ∈ G.high (g 1 (Fin.last _))) : t 1 < (outer a g).m s - (outer a g).r s * x := by
  have H : G.IsSurface (G.space.mix a s).1 := (G.space.mix a s).2
  have ht0 : t 0 ∈ Ioo ((G.space.mix a s).1.1 0 (g 0 0)).1
    ((G.space.mix a s).1.1 0 (g 0 (Fin.last _))).2 := ht 0
  have ht1 : t 1 ∈ Ioo ((G.space.mix a s).1.1 1 (g 1 0)).1
    ((G.space.mix a s).1.1 1 (g 1 (Fin.last _))).2 := ht 1
  rcases hg with h1 | h1 | h1
  · exact absurd (H.left _ _ h1) ht0.1.not_gt
  · exact absurd (H.right _ _ h1) ht0.2.not_gt
  · exact ht1.2.trans ((H.sheet_eq.2.2.2.2 _).2 _ h1)

variable (hg : ∀ q ∈ G.pit, q ∈ G.left (g 0 0) ∨ q ∈ G.right (g 0 (Fin.last _)) ∨
  q ∈ G.high (g 1 (Fin.last _))) {N : PlanarFamily m k' l} (hI : N.I = (outer a g).I)
  (hN : IsIn G.pit ((G.space.simplex a).h 0) N)

include hg hI hN

/-- The plain sheet does not meet the surfaces in the pits that it has not reached. -/
theorem isBeside_outer : IsBeside (outer a g).toFamily N := fun β s x t ht hx e =>
  (lt_sheet a g ht (hg _ ((hN s x t (hI.symm ▸ ht)).1 ⟨β, hx⟩).1)).ne'
    (((outer a g).height_apply s (x, t 0)).symm.trans e)

/-- **The lower part of a sheet with pits** is the plain sheet beside the surfaces in the pits. -/
theorem toTuple_reindex_eq_fold {f : Fin (m + 2) → Fin 2} (hf : ∀ β : Fin (m + 1), f β.succ = 1) :
    (G.space.simplex a).toTuple.reindex g =
      (beside (outer a g).toFamily N hI (isBeside_outer a g hg hI hN)).toTuple.gamma f := by
  rw [PlanarFamily.toTuple_reindex]
  refine (toTuple_beside_fold _ N hI (isBeside_outer a g hg hI hN) hf
    (U := (G.space.simplex a).reindex g) rfl fun s x t ht => ?_).symm
  rw [hN s x t (hI.symm ▸ ht)]
  refine Iff.trans ?_ (or_congr_left (Eq.congr_left ((outer a g).height_apply s (x, t 0)).symm))
  by_cases hq : (x, t 0) ∈ G.pit
  · exact ⟨fun e => Or.inr ⟨hq, e⟩, fun e =>
      e.elim (fun e => absurd e (lt_sheet a g ht (hg _ hq)).ne') fun e => e.2⟩
  · refine (Eq.congr_left (((G.space.mix_apply a s (x, t 0)).symm).trans
      ((IsSurface.sheet_eq (G.space.mix a s).2).2.2.2.1 _ hq))).trans
        ⟨Or.inl, fun e => e.elim id fun e => absurd e.1 hq⟩

end AdditionalLemmas.CircleCore.Pits

end
