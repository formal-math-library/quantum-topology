/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Bottom

/-!
# Parts of a sheet with pits

Between selected lines and levels the sheet passes only some of the pits. There it is a sheet with
these pits alone; beside it are the surfaces in the pits that it has not reached. All other pits
are beside the part, or below it, or above it.

## Main definitions

* `AdditionalLemmas.CircleCore.Pits.IsPart`: the pits of a part.
* `AdditionalLemmas.CircleCore.Pits.IsPart.map`: the surface with these pits alone.

## Main results

* `AdditionalLemmas.CircleCore.Pits.IsPart.toTuple_reindex`: the part as a sheet with its own pits.
-/

open HigherBord HigherFusion Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Pits

variable {k k' : Fin 3 → ℕ} {l m : ℕ}

/-- The pits `G'` of the part of a sheet with pits `G` between selected lines and levels. They may
also be larger than the pits of `G` where the sheet is plain. -/
structure IsPart (G : Pits k) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (G' : Pits k') : Prop where
  isClosed : IsClosed (G.pit \ G'.pit)
  le : G.R ≤ G'.R
  left_subset : ∀ j, G'.left j ⊆ G.left (g 0 j)
  right_subset : ∀ j, G'.right j ⊆ G.right (g 0 j)
  low_subset : ∀ j, G'.low j ⊆ G.low (g 1 j)
  high_subset : ∀ j, G'.high j ⊆ G.high (g 1 j)
  level : ∀ c, G.IsSurface c → ∀ w : ℝ × ℝ → ℝ, (∀ q ∈ G'.pit, w q = c.2 q) →
    ∀ j, ((c.1 1 (g 1 j)).1, w) ∈ (G'.level j).carrier

open Classical in
/-- The height `u` with the plain sheet over a part of the plane. -/
def flatten (G : Pits k) (P : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q ∈ P then G.position u - G.slope u * q.1 else u q

theorem flatten_of_mem {G : Pits k} {P : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∈ P) :
    flatten G P u q = G.position u - G.slope u * q.1 :=
  if_pos hq

theorem flatten_of_notMem {G : Pits k} {P : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∉ P) :
    flatten G P u q = u q :=
  if_neg hq

variable {G : Pits k} {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)} {G' : Pits k'} (hG : G.IsPart g G')

include hG in
/-- The surface with the pits of a part alone. -/
theorem IsPart.isSurface {c : (∀ i : Fin 3, Fin (k i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
    (hc : G.IsSurface c) :
    G'.IsSurface (fun i j => c.1 i (g i j), flatten G (G.pit \ G'.pit) c.2) := by
  have h0 := hc.reindex g
  have hs := hc.sheet_eq
  have hs' := h0.sheet_eq
  have hin {q : ℝ × ℝ} (hq : q ∈ G'.pit) : flatten G (G.pit \ G'.pit) c.2 q = c.2 q :=
    flatten_of_notMem fun e => e.2 hq
  have hout {q : ℝ × ℝ} (hq : q ∉ G'.pit) :
      flatten G (G.pit \ G'.pit) c.2 q = G.position c.2 - G.slope c.2 * q.1 := by
    by_cases hq' : q ∈ G.pit
    · exact flatten_of_mem ⟨hq', hq⟩
    · exact (flatten_of_notMem fun e => hq' e.1).trans (hs.2.2.2.1 q hq')
  exact
    { contDiff := contDiff_iff_contDiffAt.2 fun q => by
        by_cases hq : q ∈ G.pit \ G'.pit
        · refine (show ContDiff ℝ ∞ fun q : ℝ × ℝ => G.position c.2 - G.slope c.2 * q.1 by
            fun_prop).contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [G'.isClosed.isOpen_compl.mem_nhds hq.2] with p hp
          exact hout hp
        · refine hc.contDiff.contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [hG.isClosed.isOpen_compl.mem_nhds hq] with p hp
          exact flatten_of_notMem hp
      lt := h0.lt
      mono := h0.mono
      two := h0.two
      one := h0.one
      mono_one := h0.mono_one
      sheet := ⟨G.position c.2, G.slope c.2, hs.1,
        hs'.2.1.trans (mul_le_mul_of_nonneg_right hG.le hs.1.le),
        hs'.2.2.1.trans (mul_le_mul_of_nonneg_right hG.le hs.1.le), fun q => hout,
        fun j => ⟨fun q hq => (hs.2.2.2.2 _).1 q (hG.low_subset j hq),
          fun q hq => (hs.2.2.2.2 _).2 q (hG.high_subset j hq)⟩⟩
      left := fun j q hq => h0.left j q (hG.left_subset j hq)
      right := fun j q hq => h0.right j q (hG.right_subset j hq)
      level := hG.level _ hc _ fun q => hin }

/-- **The surface with the pits of a part alone**, as a map of the spaces of surfaces. -/
def IsPart.map (c : G.space.carrier) : G'.space.carrier :=
  ⟨_, hG.isSurface c.2⟩

theorem IsPart.slope_map (c : G.space.carrier) : G'.slope (hG.map c).1.2 = G.slope c.1.2 ∧
    G'.position (hG.map c).1.2 = G.position c.1.2 := by
  have h {x : ℝ} (hx : G'.R < x) :
      (hG.map c).1.2 (x, 0) = G.position c.1.2 - G.slope c.1.2 * x := by
    have hq : (x, (0 : ℝ)) ∉ G'.pit := fun h =>
      ((le_abs_self x).trans (G'.bounded _ h)).not_gt hx
    by_cases hq' : (x, (0 : ℝ)) ∈ G.pit
    · exact flatten_of_mem ⟨hq', hq⟩
    · exact (flatten_of_notMem fun e => hq' e.1).trans
        ((IsSurface.sheet_eq c.2).2.2.2.1 _ hq')
  have h1 : G'.slope (hG.map c).1.2 = G.slope c.1.2 := by
    rw [slope, h (by linarith), h (by linarith)]
    ring
  refine ⟨h1, ?_⟩
  rw [position, h1, h (by linarith)]
  ring

variable (a : Fin (l + 1) → G.space.carrier)

theorem IsPart.mix_map (s : ExtSimplex l) (q : ℝ × ℝ) :
    (G'.space.mix (fun r => hG.map (a r)) s).1.2 q =
      flatten G (G.pit \ G'.pit) (G.space.mix a s).1.2 q := by
  rw [PlanarSpace.mix_apply]
  by_cases hq : q ∈ G.pit \ G'.pit
  · rw [flatten_of_mem hq, position_mix, slope_mix, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← mul_sub]
    exact congrArg _ (flatten_of_mem hq)
  · rw [flatten_of_notMem hq, PlanarSpace.mix_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (flatten_of_notMem hq)

theorem IsPart.cuts_map : ((G'.space.simplex fun r => hG.map (a r)).I) =
    fun i => (G.space.cuts a i).reindex (g i) :=
  funext fun i => IntSimplex.ext
    (funext fun j => funext fun s => by
      simp [PlanarSpace.simplex, PlanarSpace.cuts, PlanarSpace.mix, IntSimplex.reindex, IsPart.map,
        Prod.fst_sum])
    (funext fun j => funext fun s => by
      simp [PlanarSpace.simplex, PlanarSpace.cuts, PlanarSpace.mix, IntSimplex.reindex, IsPart.map,
        Prod.fst_sum, Prod.snd_sum])

/-- The plain sheet outside the pits of a part. -/
theorem IsPart.outer_map {k'' : Fin 3 → ℕ} (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) :
    outer (fun r => hG.map (a r)) g' = outer a fun i => (g i).comp (g' i) := by
  refine Sheet.ext (funext fun i => ?_) (funext fun s => ?_) (funext fun s => ?_)
  · exact congrArg (IntSimplex.reindex (g' i)) (congrFun (hG.cuts_map a) i)
  · refine (position_mix (G := G') (fun r => hG.map (a r)) s).trans
      (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (position_mix a s).symm)
    rw [(hG.slope_map (a i)).2]
  · refine (slope_mix (G := G') (fun r => hG.map (a r)) s).trans
      (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (slope_mix a s).symm)
    rw [(hG.slope_map (a i)).1]

/-- In the other pits the sheet does not meet the part. -/
theorem IsPart.flatten_ne {s : ExtSimplex l} {x : ℝ} {t : Fin 3 → ℝ}
    (ht : (t, s) ∈ boxFamily fun i => (G.space.cuts a i).reindex (g i))
    (hq : (x, t 0) ∈ G.pit \ G'.pit) (hg : (x, t 0) ∈ G.left (g 0 0) ∨
      (x, t 0) ∈ G.right (g 0 (Fin.last _)) ∨ (x, t 0) ∈ G.low (g 1 0) ∨
        (x, t 0) ∈ G.high (g 1 (Fin.last _))) :
    (G'.space.simplex fun r => hG.map (a r)).h 0 (s.1, x, t 0) ≠ t 1 := by
  have H : G.IsSurface (G.space.mix a s).1 := (G.space.mix a s).2
  have ht0 : t 0 ∈ Ioo ((G.space.mix a s).1.1 0 (g 0 0)).1
    ((G.space.mix a s).1.1 0 (g 0 (Fin.last _))).2 := ht 0
  have ht1 : t 1 ∈ Ioo ((G.space.mix a s).1.1 1 (g 1 0)).1
    ((G.space.mix a s).1.1 1 (g 1 (Fin.last _))).2 := ht 1
  have hs := H.sheet_eq.2.2.2.2
  have he : (G'.space.simplex fun r => hG.map (a r)).h 0 (s.1, x, t 0) =
      G.position (G.space.mix a s).1.2 - G.slope (G.space.mix a s).1.2 * x :=
    ((G'.space.mix_apply _ s (x, t 0)).symm.trans (hG.mix_map a s _)).trans (flatten_of_mem hq)
  rw [he]
  rcases hg with h1 | h1 | h1 | h1
  · exact absurd (H.left _ _ h1) ht0.1.not_gt
  · exact absurd (H.right _ _ h1) ht0.2.not_gt
  · exact fun e => ((hs _).1 _ h1).not_gt (ht1.1.trans_eq e.symm)
  · exact fun e => ((hs _).2 _ h1).not_gt (e.trans_lt ht1.2)

/-- Outside the other pits the part is the sheet with its own pits. -/
theorem IsPart.simplex_map {s : ExtSimplex l} {q : ℝ × ℝ} (hq : q ∉ G.pit \ G'.pit) :
    (G'.space.simplex fun r => hG.map (a r)).h 0 (s.1, q) = (G.space.simplex a).h 0 (s.1, q) :=
  ((G'.space.mix_apply _ s q).symm.trans (hG.mix_map a s q)).trans
    ((flatten_of_notMem hq).trans (G.space.mix_apply a s q))

/-- **A part of a sheet with pits** that meets none of the other pits is a sheet with its own pits.
-/
theorem IsPart.toTuple_reindex (hg : ∀ q ∈ G.pit, q ∉ G'.pit → q ∈ G.left (g 0 0) ∨
      q ∈ G.right (g 0 (Fin.last _)) ∨ q ∈ G.low (g 1 0) ∩ (G.level (g 1 0)).below ∨
        q ∈ G.high (g 1 (Fin.last _)) ∩ (G.level (g 1 (Fin.last _))).above) :
    (G.space.simplex a).toTuple.reindex g =
      (G'.space.simplex fun r => hG.map (a r)).toTuple := by
  rw [PlanarFamily.toTuple_reindex]
  refine toTuple_eq_of_iff (hG.cuts_map a).symm fun s x t ht => ?_
  by_cases hq : (x, t 0) ∈ G.pit \ G'.pit
  swap
  · exact Eq.congr_left (hG.simplex_map a hq).symm
  refine iff_of_false (fun e => ?_) (hG.flatten_ne a ht hq ((hg _ hq.1 hq.2).imp_right
    (Or.imp_right (Or.imp And.left And.left))))
  have H : G.IsSurface (G.space.mix a s).1 := (G.space.mix a s).2
  have ht0 : t 0 ∈ Ioo ((G.space.mix a s).1.1 0 (g 0 0)).1
    ((G.space.mix a s).1.1 0 (g 0 (Fin.last _))).2 := ht 0
  have ht1 : t 1 ∈ Ioo ((G.space.mix a s).1.1 1 (g 1 0)).1
    ((G.space.mix a s).1.1 1 (g 1 (Fin.last _))).2 := ht 1
  have e' : (G.space.mix a s).1.2 (x, t 0) = t 1 := (G.space.mix_apply a s (x, t 0)).trans e
  rcases hg _ hq.1 hq.2 with h1 | h1 | h1 | h1
  · exact (H.left _ _ h1).not_gt ht0.1
  · exact (H.right _ _ h1).not_gt ht0.2
  · exact (h1.2 _ (H.level _)).not_gt (ht1.1.trans_eq e'.symm)
  · exact (h1.2 _ (H.level _)).not_gt (e'.trans_lt (H.one _ ▸ ht1.2))

end AdditionalLemmas.CircleCore.Pits

end
