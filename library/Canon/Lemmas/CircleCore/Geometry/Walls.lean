/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Pits
import Canon.Lemmas.CircleCore.Geometry.Sheet

/-!
# The walls of a sheet with pits

Where lines and levels are chosen so that no pit lies between them, a sheet with pits is a plain
sheet. This holds for the walls over the lines `t₀ = const`, and for the levels above all pits.

## Main definitions

* `AdditionalLemmas.CircleCore.Pits.outer`: the plain sheet outside the pits.

## Main results

* `AdditionalLemmas.CircleCore.Pits.toTuple_reindex_eq_outer`: a plain part of a sheet with pits.
-/

open HigherBord HigherFusion Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

namespace Pits

variable {k k' : Fin 3 → ℕ} {l : ℕ} {G : Pits k} (a : Fin (l + 1) → G.space.carrier)
  (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))

theorem slope_mix (s : ExtSimplex l) : G.slope (G.space.mix a s).1.2 =
    ∑ i, ExtSimplex.mixWeight i s.1 * G.slope (a i).1.2 := by
  simp only [slope, PlanarSpace.mix_apply, mul_sub, Finset.sum_sub_distrib]

theorem position_mix (s : ExtSimplex l) : G.position (G.space.mix a s).1.2 =
    ∑ i, ExtSimplex.mixWeight i s.1 * G.position (a i).1.2 := by
  simp only [position, slope_mix, PlanarSpace.mix_apply, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc]

/-- The plain sheet outside the pits, with selected cuts. -/
def outer : Sheet k' l where
  I i := (G.space.cuts a i).reindex (g i)
  m s := G.position (G.space.mix a s).1.2
  r s := G.slope (G.space.mix a s).1.2
  isSmooth := ⟨fun v => ∑ i, ExtSimplex.mixWeight i v * G.position (a i).1.2,
    ContDiff.sum fun i _ => (ExtSimplex.contDiff_mixWeight i).mul contDiff_const,
    fun s => (position_mix a s).symm⟩
  isSmooth_r := ⟨fun v => ∑ i, ExtSimplex.mixWeight i v * G.slope (a i).1.2,
    ContDiff.sum fun i _ => (ExtSimplex.contDiff_mixWeight i).mul contDiff_const,
    fun s => (slope_mix a s).symm⟩
  pos s := (IsSurface.sheet_eq (G.space.mix a s).2).1
  bounded := ⟨G.R, fun s =>
    ⟨(sub_le_sub_left ((G.space.cuts a 1).a_mono 0 (g 1 0) (Fin.zero_le _) s) _).trans
        (IsSurface.sheet_eq (G.space.mix a s).2).2.1,
      (sub_le_sub_right ((G.space.cuts a 1).b_mono (g 1 (Fin.last _)) (Fin.last _)
        (Fin.le_last _) s) _).trans (IsSurface.sheet_eq (G.space.mix a s).2).2.2.1⟩⟩

/-- **A part of a sheet with pits that meets no pit** is a plain sheet: each pit is beside the part,
or below it, or above it. -/
theorem toTuple_reindex_eq_outer
    (hg : ∀ q ∈ G.pit, q ∈ G.left (g 0 0) ∨ q ∈ G.right (g 0 (Fin.last _)) ∨
      q ∈ G.low (g 1 0) ∩ (G.level (g 1 0)).below ∨
        q ∈ G.high (g 1 (Fin.last _)) ∩ (G.level (g 1 (Fin.last _))).above) :
    (G.space.simplex a).toTuple.reindex g = (outer a g).toFamily.toTuple := by
  rw [PlanarFamily.toTuple_reindex]
  refine toTuple_eq_sheet rfl fun s x t ht => ?_
  have H : G.IsSurface (G.space.mix a s).1 := (G.space.mix a s).2
  have ht0 : t 0 ∈ Ioo ((G.space.mix a s).1.1 0 (g 0 0)).1
    ((G.space.mix a s).1.1 0 (g 0 (Fin.last _))).2 := ht 0
  have ht1 : t 1 ∈ Ioo ((G.space.mix a s).1.1 1 (g 1 0)).1
    ((G.space.mix a s).1.1 1 (g 1 (Fin.last _))).2 := ht 1
  have hs := H.sheet_eq.2.2.2
  refine (Eq.congr_left (G.space.mix_apply a s (x, t 0)).symm).trans ?_
  by_cases hq : (x, t 0) ∈ G.pit
  · rcases hg _ hq with h1 | h1 | h1 | h1
    · exact absurd (H.left _ _ h1) ht0.1.not_gt
    · exact absurd (H.right _ _ h1) ht0.2.not_gt
    · exact iff_of_false (fun e => (h1.2 _ (H.level _)).not_gt (ht1.1.trans_eq e.symm))
        fun e => ((hs.2 _).1 _ h1.1).not_gt (ht1.1.trans_eq e.symm)
    · rw [H.one] at ht1
      exact iff_of_false (fun e => (h1.2 _ (H.level _)).not_gt (e.trans_lt ht1.2))
        fun e => ((hs.2 _).2 _ h1.1).not_gt (e.trans_lt (H.one _ ▸ ht1.2))
  · exact Eq.congr_left (hs.1 _ hq)

end Pits

end AdditionalLemmas.CircleCore

end
