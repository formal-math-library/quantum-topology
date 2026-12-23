/-
The pure braid of a frame.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ClaspBraid

/-!
# The braid of a frame

The crossings of a frame are a list of clasps of pairs of strands, so their braid is a product of
inverse generators of the pure braid group, the last clasp leftmost.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.claspBraid`, `framePairs`, `frameBraid`.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_word_frameBraid`: the crossings of a frame are a word
  of its braid.
-/

open Braid Braid.PureBraidGroup

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m : ℕ}

/-- The braid of the clasp of the strands `pq` among `N`, and `1` when one is out of range. -/
def claspBraid (N : ℕ) (pq : ℕ × ℕ) : ↥(PureBraidGroup N) :=
  if h : pq.1 < N ∧ pq.2 < N then
    ⟨(A (⟨pq.1, h.1⟩ : Fin N) ⟨pq.2, h.2⟩)⁻¹, inv_mem (A_mem _ _)⟩
  else 1

/-- The strands clasped for the leaf `a` and a later one. -/
def pairStrands (a : Fin m) : LeafSite g m → List (ℕ × ℕ)
  | .pair b σ => if a < b then [(leafLeg g a σ, 2 * (g + b))] else []
  | _ => []

/-- The strands clasped for the leaf `a` and the bottom arc `i` of the product. -/
def bottomStrands (i : Fin g) (a : Fin m) : LeafSite g m → List (ℕ × ℕ)
  | .bottom j σ => if j = i then [(2 * i.val + 1, leafLeg g a !σ)] else []
  | _ => []

/-- The strands clasped for the leaf `a` and the top arc `i` of the product. -/
def topStrands (i : Fin g) (a : Fin m) : LeafSite g m → List (ℕ × ℕ)
  | .top j σ => if j = i then [(leafLeg g a σ, 2 * (g + m + i.val))] else []
  | _ => []

/-- The pairs of strands clasped in a frame, from the bottom up. -/
def framePairs (col : Fin m → LeafSite g m) : List (ℕ × ℕ) :=
  ((List.finRange m).flatMap fun a => pairStrands a (col a)) ++
    (List.finRange g).reverse.flatMap fun i : Fin g =>
      ((List.finRange m).flatMap fun a => bottomStrands i a (col a)) ++
        ([(2 * i.val + 1, 2 * (g + m + i.val))] ++
          (List.finRange m).flatMap fun a => topStrands i a (col a))

/-- The braid of a frame. -/
def frameBraid (col : Fin m → LeafSite g m) : ↥(PureBraidGroup (2 * (g + m + g))) :=
  ((framePairs col).reverse.map (claspBraid _)).prod

/-- The clasps of a pair of leaves. -/
theorem pairClasps_eq (a : Fin m) (x : LeafSite g m) :
    pairClasps a x = (pairStrands a x).flatMap fun pq => claspAt pq.1 pq.2 := by
  cases x <;> simp [pairClasps, pairStrands]
  split_ifs <;> simp

/-- The clasps round a bottom arc. -/
theorem bottomClasps_eq (i : Fin g) (a : Fin m) (x : LeafSite g m) :
    bottomClasps i a x = (bottomStrands i a x).flatMap fun pq => claspAt pq.1 pq.2 := by
  cases x <;> simp [bottomClasps, bottomStrands]
  split_ifs <;> simp

/-- The clasps round a top arc. -/
theorem topClasps_eq (i : Fin g) (a : Fin m) (x : LeafSite g m) :
    topClasps i a x = (topStrands i a x).flatMap fun pq => claspAt pq.1 pq.2 := by
  cases x <;> simp [topClasps, topStrands]
  split_ifs <;> simp

/-- The crossings of a frame are the clasps of its pairs. -/
theorem frameCrossings_eq (col : Fin m → LeafSite g m) :
    frameCrossings col = (framePairs col).flatMap fun pq => claspAt pq.1 pq.2 := by
  simp only [frameCrossings, framePairs, List.flatMap_append, List.flatMap_assoc,
    pairClasps_eq, bottomClasps_eq, topClasps_eq, List.flatMap_singleton]

/-- The clasped strands of a frame are in increasing order and in range. -/
theorem lt_of_mem_framePairs {col : Fin m → LeafSite g m} {pq : ℕ × ℕ}
    (h : pq ∈ framePairs col) : pq.1 < pq.2 ∧ pq.2 < 2 * (g + m + g) := by
  simp only [framePairs, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_singleton, List.mem_reverse] at h
  rcases h with ⟨a, h⟩ | ⟨i, ⟨a, h⟩ | rfl | ⟨a, h⟩⟩
  · cases hx : col a <;> simp only [hx, pairStrands, List.not_mem_nil] at h
    rename_i b σ
    split_ifs at h with hab
    · obtain rfl := List.mem_singleton.1 h
      have := σ.toNat_le
      simp only [leafLeg, Fin.lt_def] at hab ⊢
      omega
    · simp at h
  · cases hx : col a <;> simp only [hx, bottomStrands, List.not_mem_nil] at h
    rename_i j σ
    split_ifs at h
    · obtain rfl := List.mem_singleton.1 h
      have := (!σ).toNat_le
      simp only [leafLeg]
      omega
    · simp at h
  · omega
  · cases hx : col a <;> simp only [hx, topStrands, List.not_mem_nil] at h
    rename_i j σ
    split_ifs at h
    · obtain rfl := List.mem_singleton.1 h
      have := σ.toNat_le
      simp only [leafLeg]
      omega
    · simp at h

/-- A list of clasps is a word of the product of their braids. -/
theorem exists_word_claspBraids {N : ℕ} (l : List (ℕ × ℕ))
    (h : ∀ pq ∈ l, pq.1 < pq.2 ∧ pq.2 < N) :
    ∃ v : List (Fin (N - 1) × Bool), positions v = (l.flatMap fun pq => claspAt pq.1 pq.2) ∧
      BraidGroup.mk N (FreeGroup.mk v) = ((l.reverse.map (claspBraid N)).prod :) := by
  induction l with
  | nil => exact ⟨[], rfl, map_one _⟩
  | cons pq l ih =>
    obtain ⟨v, hv, hmk⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨hlt, hq⟩ := h pq List.mem_cons_self
    obtain ⟨w, hw, hwk⟩ := mk_claspAt (⟨pq.1, hlt.trans hq⟩ : Fin N) ⟨pq.2, hq⟩ hlt
    refine ⟨v ++ w, ?_, ?_⟩
    · rw [List.flatMap_cons, ← hv, ← hw]
      simp [positions, List.map_append]
    · simp only [← FreeGroup.mul_mk, map_mul, hmk, hwk, List.reverse_cons, List.map_append,
        List.prod_append, List.map_cons, List.map_nil, List.prod_singleton, Subgroup.coe_mul,
        claspBraid, dif_pos (show pq.1 < N ∧ pq.2 < N from ⟨hlt.trans hq, hq⟩)]

/-- **The crossings of a frame are a word of its braid.** -/
theorem exists_word_frameBraid (col : Fin m → LeafSite g m) :
    ∃ v : List (Fin (2 * (g + m + g) - 1) × Bool), positions v = frameCrossings col ∧
      BraidGroup.mk _ (FreeGroup.mk v) = (frameBraid col : BraidGroup (2 * (g + m + g))) := by
  rw [frameCrossings_eq]
  exact exists_word_claspBraids _ fun _ => lt_of_mem_framePairs

end FiniteTypeFoundations.CylinderLie

end
