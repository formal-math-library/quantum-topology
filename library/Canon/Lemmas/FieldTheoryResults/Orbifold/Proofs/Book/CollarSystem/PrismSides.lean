/-
The sides of the prism over a triangle, and prisms side by side.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Prism

/-!
# Prisms side by side

A prism has three of its last faces on the side over each edge.  A permutation of the corners
moves labels, places and pieces, so that the transfer across an edge carries the pieces on one
side to those on the side of the neighbour.

## Main definitions

* `FieldTheoryResults.Orbifold.relabelPrism`: labels moved by a permutation of the corners.
* `FieldTheoryResults.Orbifold.sidePiece`: the piece across a side.

## Main results

* `FieldTheoryResults.Orbifold.exists_sidePiece`: a point over an edge is on a piece on that side.
* `FieldTheoryResults.Orbifold.prismBase_relabelPrism`: places move with the labels.
-/

open Set Function

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The labels moved by a permutation of the corners. -/
def relabelPrism (σ : Equiv.Perm (Fin 3)) : Fin 10 → Fin 10 :=
  fun l => ![(σ 0).castLE (by decide), (σ 1).castLE (by decide), (σ 2).castLE (by decide),
    3 + (σ 0).castLE (by decide), 3 + (σ 1).castLE (by decide), 3 + (σ 2).castLE (by decide),
    8 - (σ 2).castLE (by decide), 8 - (σ 1).castLE (by decide), 8 - (σ 0).castLE (by decide), 9] l

/-- The piece whose first three labels are those of a piece moved by a permutation. -/
def sidePiece (σ : Equiv.Perm (Fin 3)) (j : Fin 10) : Fin 10 :=
  ((List.finRange 10).find? fun j' => decide (∀ l : Fin 3,
    pieceLabel j' l.castSucc = relabelPrism σ (pieceLabel j l.castSucc))).getD 0

/-- Across a side lies the piece on that side with the moved labels. -/
theorem sidePiece_spec : ∀ (j : Fin 10) (k : Fin 3), j ≠ 0 →
    sidePiece (edgeTransfer (sideOpposite j) k) j ≠ 0 ∧
      sideOpposite (sidePiece (edgeTransfer (sideOpposite j) k) j) = k ∧
      (∀ l : Fin 3, pieceLabel (sidePiece (edgeTransfer (sideOpposite j) k) j) l.castSucc =
        relabelPrism (edgeTransfer (sideOpposite j) k) (pieceLabel j l.castSucc)) ∧
      sidePiece (edgeTransfer k (sideOpposite j))
        (sidePiece (edgeTransfer (sideOpposite j) k) j) = j ∧
      (pieceAgrees j == decide (sideOpposite j = 1)) =
        (pieceAgrees (sidePiece (edgeTransfer (sideOpposite j) k) j) == decide (k = 1)) := by
  decide +kernel

/-- Whether a corner of the triangle is in the cell of a label. -/
def labelHas : Fin 10 → Fin 3 → Bool :=
  ![![true, false, false], ![false, true, false], ![false, false, true],
    ![true, false, false], ![false, true, false], ![false, false, true],
    ![true, true, false], ![true, false, true], ![false, true, true], ![true, true, true]]

/-- The number of corners in the cell of a label. -/
def labelSize : Fin 10 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 2, 2, 2, 3]

/-- The coordinates of a label from its cell. -/
theorem labelCoord_eq (l : Fin 10) (r : Fin 3) :
    labelCoord l r = if labelHas l r then (labelSize l : ℝ)⁻¹ else 0 := by
  fin_cases l <;> fin_cases r <;> simp [labelCoord, labelHas, labelSize]

/-- Moved labels have the moved cells. -/
theorem labelHas_relabelPrism : ∀ (σ : Equiv.Perm (Fin 3)) (l : Fin 10) (r : Fin 3),
    labelHas (relabelPrism σ l) r = labelHas l (σ.symm r) ∧
      labelSize (relabelPrism σ l) = labelSize l ∧
      (((relabelPrism σ l : Fin 10) : ℕ) < 3 ↔ (l : ℕ) < 3) := by
  decide +kernel

/-- Coordinates after a permutation of the corners. -/
theorem map_perm_apply (σ : Equiv.Perm (Fin 3)) (x : stdSimplex ℝ (Fin 3)) (r : Fin 3) :
    stdSimplex.map σ x r = x (σ.symm r) := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_single (σ.symm r) (fun b hb hne => absurd
    (σ.eq_symm_apply.2 (Finset.mem_filter.1 hb).2) hne) fun h =>
      (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.apply_symm_apply r⟩)).elim

/-- **Places move with the labels.** -/
theorem prismBase_relabelPrism (σ : Equiv.Perm (Fin 3)) (w : stdSimplex ℝ (Fin 10)) :
    prismBase (stdSimplex.map (relabelPrism σ) w) = stdSimplex.map σ (prismBase w) := by
  refine Subtype.ext (funext fun r => ?_)
  show prismBase _ r = stdSimplex.map σ _ r
  rw [map_perm_apply, prismBase, spanMap_map, spanMap_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨h₁, h₂, -⟩ := labelHas_relabelPrism σ l r
  show w l * labelCoord (relabelPrism σ l) r = w l * labelCoord l (σ.symm r)
  rw [labelCoord_eq, labelCoord_eq, h₁, h₂]

/-- The height is the weight of the corners above. -/
theorem prismHeight_eq_sum (w : stdSimplex ℝ (Fin 10)) :
    prismHeight w = ∑ l : Fin 10, if (l : ℕ) < 3 then w l else 0 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  simp [prismHeight]

/-- **Heights stay when labels move.** -/
theorem prismHeight_relabelPrism (σ : Equiv.Perm (Fin 3)) (w : stdSimplex ℝ (Fin 10)) :
    prismHeight (stdSimplex.map (relabelPrism σ) w) = prismHeight w := by
  rw [prismHeight_eq_sum, prismHeight_eq_sum,
    ← Finset.sum_fiberwise Finset.univ (relabelPrism σ) fun l => if (l : ℕ) < 3 then w l else 0]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun a ha => (if_pos ?_).symm
    exact (labelHas_relabelPrism σ a 0).2.2.1 ((Finset.mem_filter.1 ha).2.symm ▸ h)
  · refine (Finset.sum_eq_zero fun a ha => if_neg fun e => h ?_).symm
    exact (Finset.mem_filter.1 ha).2 ▸ (labelHas_relabelPrism σ a 0).2.2.2 e

/-- Weights on the values of an injective map come from weights on its domain. -/
theorem exists_map_eq_of_support {n m : ℕ} {f : Fin n → Fin m} (hf : Injective f)
    {w : stdSimplex ℝ (Fin m)} (hw : ∀ l, (∀ a, f a ≠ l) → w l = 0) :
    ∃ q : stdSimplex ℝ (Fin n), stdSimplex.map f q = w := by
  classical
  have hsum : ∑ a, w (f a) = 1 := by
    rw [← Finset.sum_image (f := fun l => w l) fun a _ b _ e => hf e,
      ← stdSimplex.sum_eq_one w]
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => hw l fun a e => ?_
    exact hl (e ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
  refine ⟨⟨fun a => w (f a), fun a => stdSimplex.zero_le w _, hsum⟩, Subtype.ext (funext fun l =>
    ?_)⟩
  show stdSimplex.map f _ l = w l
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases h : ∃ a, f a = l
  · obtain ⟨a, rfl⟩ := h
    exact Finset.sum_eq_single a (fun b hb hne => absurd (hf (Finset.mem_filter.1 hb).2) hne)
      fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩)).elim
  · rw [Finset.sum_eq_zero fun a ha => absurd ⟨a, (Finset.mem_filter.1 ha).2⟩ h,
      hw l fun a e => h ⟨a, e⟩]

/-- The labels of a piece that avoid a corner are on a piece on the side opposite it. -/
theorem exists_side_of_avoid : ∀ (j : Fin 10) (k : Fin 3), ∃ j' : Fin 10, j' ≠ 0 ∧
    sideOpposite j' = k ∧ ∀ a, labelHas (pieceLabel j a) k = true ∨
      ∃ l : Fin 3, pieceLabel j' l.castSucc = pieceLabel j a := by
  decide +kernel

/-- **A point over an edge is on a piece on that side.** -/
theorem exists_sidePiece {j : Fin 10} {w : stdSimplex ℝ (Fin 10)}
    (hw : ∀ l, (∀ a, pieceLabel j a ≠ l) → w l = 0) {k : Fin 3} (hk : prismBase w k = 0) :
    ∃ j' : Fin 10, j' ≠ 0 ∧ sideOpposite j' = k ∧
      ∃ q, stdSimplex.map (pieceLabel j') (stdSimplex.map (Fin.succAbove 3) q) = w := by
  have hz : ∀ l, labelHas l k = true → w l = 0 := fun l hl => by
    have hk' : ∑ l, w l * labelPoint l k = 0 := hk
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      mul_nonneg (stdSimplex.zero_le w l) ((labelPoint l).2.1 k)).1 hk' l (Finset.mem_univ l)
    refine (mul_eq_zero.1 h).resolve_right ?_
    show labelCoord l k ≠ 0
    rw [labelCoord_eq, if_pos hl]
    have : ∀ l, labelSize l ≠ 0 := by decide
    exact inv_ne_zero (Nat.cast_ne_zero.2 (this l))
  obtain ⟨j', h0, hopp, hj'⟩ := exists_side_of_avoid j k
  have hinj : Injective fun l : Fin 3 => pieceLabel j' (Fin.succAbove 3 l) :=
    (pieceLabel_injective j').comp Fin.succAbove_right_injective
  obtain ⟨q, hq⟩ := exists_map_eq_of_support hinj (w := w) fun l hl => by
    by_cases h : ∃ a, pieceLabel j a = l
    · obtain ⟨a, rfl⟩ := h
      rcases hj' a with ha | ⟨b, hb⟩
      · exact hz _ ha
      · exact absurd ((congrArg (pieceLabel j') ((by decide : ∀ b : Fin 3,
          Fin.succAbove 3 b = b.castSucc) b)).trans hb) (hl b)
    · exact hw l fun a e => h ⟨a, e⟩
  exact ⟨j', h0, hopp, q, (stdSimplex.map_comp_apply _ _ _).trans hq⟩

end FieldTheoryResults.Orbifold
