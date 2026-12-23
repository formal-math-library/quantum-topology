/-
The cone at a block is equivalent to the grid with the block deleted, extended by a pair.
-/
import Canon.Lemmas.Dowlin.BlockGridDelete
import Canon.Lemmas.Dowlin.Family.Pieces
import Canon.Lemmas.Dowlin.Family.Signs
import Canon.Lemmas.Dowlin.GridCone
import Canon.Lemmas.Dowlin.SmoothingMatrix
import Canon.Lemmas.Grid.Gauge
import Canon.Lemmas.Grid.SignRestrictionThree

/-!
# The cone at a block and the deleted grid

Deleting a block keeps the products along the lines of the other blocks, so their middles and
slopes (`Dowlin.BlockGrid.mid_delete`).  The reduced cone of the family of a grid at a block is
the family of the grid with that block deleted, extended by the pair `blockDefect`, `blockTotal`
of the block (`Dowlin.BlockGrid.exists_reducedCone_eq`).

## Main declarations

* `Dowlin.BlockGrid.blockDefect`, `Dowlin.BlockGrid.blockTotal`, `Dowlin.BlockGrid.mid_delete`.
* `Dowlin.BlockGrid.exists_reducedCone_eq`.
-/

open Finset Function Grid Matrix

namespace Dowlin

variable {A : Type} [CommRing A] {n k m : ℕ}

/-- Merging keeps the product along a row away from the merged one. -/
theorem prod_mergeWeight_row {a b : Fin n} (w : Fin (n + 1) × Fin (n + 1) → A) {i : Fin (n + 1)}
    (hi : (i : ℕ) < b ∨ (b : ℕ) + 2 ≤ i) :
    ∏ x, mergeWeight a b w (x, b.predAbove i) = ∏ x, w (x, i) := by
  rw [← prod_fiberwise univ a.predAbove fun x => w (x, i)]
  refine prod_congr rfl fun x' _ => ?_
  rw [mergeWeight]
  refine prod_nbij' (fun p => p.1) (fun x => (x, i)) (fun p hp => ?_) (fun x hx => ?_)
    (fun p hp => ?_) (fun x _ => rfl) fun p hp => ?_
  all_goals simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at *
  · exact hp.1
  · exact ⟨hx, trivial⟩
  · rw [← eq_of_predAbove_eq_away hi hp.2]
  · obtain rfl := eq_of_predAbove_eq_away hi hp.2
    rw [offBlock, if_neg]
    simp only [predCircle_succ, mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega

/-- Merging keeps the product along a column away from the merged one. -/
theorem prod_mergeWeight_col {a b : Fin n} (w : Fin (n + 1) × Fin (n + 1) → A) {i : Fin (n + 1)}
    (hi : (i : ℕ) < a ∨ (a : ℕ) + 2 ≤ i) :
    ∏ y, mergeWeight a b w (a.predAbove i, y) = ∏ y, w (i, y) := by
  rw [← prod_fiberwise univ b.predAbove fun y => w (i, y)]
  refine prod_congr rfl fun y' _ => ?_
  rw [mergeWeight]
  refine prod_nbij' (fun p => p.2) (fun y => (i, y)) (fun p hp => ?_) (fun y hy => ?_)
    (fun p hp => ?_) (fun y _ => rfl) fun p hp => ?_
  all_goals simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at *
  · exact hp.2
  · exact hy
  · rw [← eq_of_predAbove_eq_away hi hp.1]
  · obtain rfl := eq_of_predAbove_eq_away hi hp.1
    rw [offBlock, if_neg]
    simp only [predCircle_succ, mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega

namespace BlockGrid

/-- The first scalar of the pair split off by the cone at a block. -/
def blockDefect (G : BlockGrid A n k) (t : Fin k) : A :=
  G.upperRow t + G.lowerRow t - G.leftCol t - G.rightCol t

/-- The second scalar of the pair split off by the cone at a block. -/
def blockTotal (G : BlockGrid A n k) (t : Fin k) : A :=
  G.upperRow t + G.lowerRow t + G.leftCol t + G.rightCol t

variable {G : BlockGrid A (n + 1) (k + 1)} {a b : Fin n} {j : Fin (k + 1)}
  (hj : G.point j = (a.succ, b.succ)) (hG : G.IsInterior) (hn : 2 ≤ n) (i : Fin k)

include hj hG in
/-- Deleting a block keeps the products along the lines of the other blocks. -/
theorem lines_delete :
    (G.delete hj hG hn).upperRow i = G.upperRow (j.succAbove i) ∧
    (G.delete hj hG hn).lowerRow i = G.lowerRow (j.succAbove i) ∧
    (G.delete hj hG hn).leftCol i = G.leftCol (j.succAbove i) ∧
    (G.delete hj hG hn).rightCol i = G.rightCol (j.succAbove i) := by
  have hA := apart hj hG i
  have hr := hA.row
  have hc := hA.col
  have p1 := val_predCircle (i := (G.point (j.succAbove i)).1) (by omega)
  have p2 := val_predCircle (i := (G.point (j.succAbove i)).2) (by omega)
  have row : ∀ y : Fin (n + 1), ((y : ℕ) < b ∨ (b : ℕ) + 2 ≤ y) →
      ∏ x, (G.delete hj hG hn).weight (x, b.predAbove y) = ∏ x, G.weight (x, y) := fun y hy => by
    rw [← prod_mergeWeight_row (a := a) G.weight hy]
    refine prod_congr rfl fun x _ => update_of_ne (fun e => ?_) _ _
    have e' := congrArg (fun q : Fin n × Fin n => (q.2 : ℕ)) e
    simp only [val_predAbove] at e'
    split_ifs at e' <;> omega
  have col : ∀ x : Fin (n + 1), ((x : ℕ) < a ∨ (a : ℕ) + 2 ≤ x) →
      ∏ y, (G.delete hj hG hn).weight (a.predAbove x, y) = ∏ y, G.weight (x, y) := fun x hx => by
    rw [← prod_mergeWeight_col (b := b) G.weight hx]
    refine prod_congr rfl fun y _ => update_of_ne (fun e => ?_) _ _
    have e' := congrArg (fun q : Fin n × Fin n => (q.1 : ℕ)) e
    simp only [val_predAbove] at e'
    split_ifs at e' <;> omega
  refine ⟨row _ (by omega), ?_, ?_, col _ (by omega)⟩
  · rw [lowerRow, lowerRow, ← row _ (by omega), ← predCircle_predAbove hA.row]
    rfl
  · rw [leftCol, leftCol, ← col _ (by omega), ← predCircle_predAbove hA.col]
    rfl

variable [Invertible (2 : A)]

include hj hG in
/-- **Deleting a block keeps the middles** of the other blocks. -/
theorem mid_delete : (G.delete hj hG hn).mid i = G.mid (j.succAbove i) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := lines_delete hj hG hn i
  rw [mid, mid, h₁, h₂, h₃, h₄]

open MvPolynomial in
include hj hG in
/-- The reduced cone is the deleted grid extended by a pair, for a sign assignment that a change
of signs of the states carries to the given one. -/
theorem exists_reducedCone_eq (S' : SignAssignment (n + 1)) {e : Fin (k + 1) → Fin m}
    (he : Injective e) :
    ∃ (S : SignAssignment n) (T : SignAssignment (n + 1))
      (F : Equiv.Perm (Fin (n + 1)) → ℤˣ) (hu : ∀ x, ((F x : ℤ) : A) * ((F x : ℤ) : A) = 1),
      (G.reducedCone he T j).reindex (smoothingEquiv hj).symm =
        (((G.delete hj hG hn).family S).push (e ∘ j.succAbove)
          (he.comp Fin.succAbove_right_injective)).pair (G.blockDefect j) (G.blockTotal j) ∧
      ((G.family T).push e he).twist (fun x => ((F x : ℤ) : A)) hu =
        (G.family S').push e he := by
  obtain ⟨S, T, hS, hS₁, -⟩ := exists_signAssignment_isSignRestriction_three n a.succ b.succ
  obtain ⟨F, hF⟩ := S'.exists_gauge T
  have hu : ∀ x, ((F x : ℤ) : A) * ((F x : ℤ) : A) = 1 := fun x => by
    simp [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  refine ⟨S, T, F, hu, ?_⟩
  set D := ((G.delete hj hG hn).family S).push (e ∘ j.succAbove)
    (he.comp Fin.succAbove_right_injective) with hD
  set e₀ := smoothingEquiv hj
  have hmat : ∀ c, ((G.reducedCone he T j).reindex e₀.symm).mat c =
      (D.pair (G.blockDefect j) (G.blockTotal j)).mat c := by
    intro c
    have hw : update (mergeWeight a b (G.pushWeight e c)) (a, b) (-2) =
        (G.delete hj hG hn).pushWeight (e ∘ j.succAbove) c := by
      rw [pushWeight, mergeWeight_weightAt hj hG hn, pushWeight]
      congr 1
      funext i
      exact (mid_delete hj hG hn i).symm
    have hd : (G.pushBlock T j c e).defect = C (G.blockDefect j) ∧
        (G.pushBlock T j c e).total = C (G.blockTotal j) := by
      constructor <;>
        simp [BlockAlgebra.defect, BlockAlgebra.total, pushBlock, pushWeight, blockAlgebra,
          blockDefect, blockTotal, upperRow, lowerRow, leftCol, rightCol,
          G.rowProd_weightAt C G.mid j (i := (G.point j).2) (by simp [pointRows]),
          G.rowProd_weightAt C G.mid j (i := predCircle (G.point j).2) (by simp [pointRows]),
          G.colProd_weightAt C G.mid j (i := (G.point j).1) (by simp [pointCols]),
          G.colProd_weightAt C G.mid j (i := predCircle (G.point j).1) (by simp [pointCols])]
    show ((G.reducedCone he T j).mat c).submatrix e₀.symm.symm e₀.symm.symm =
      fromBlocks (D.mat c) _ _ (-D.mat c)
    rw [reducedCone_mat, hD, push_family_mat, ← hw, ← hd.1, ← hd.2, Equiv.symm_symm]
    exact coordMatrix_smoothing hj hS hS₁ G.two_le _
  have hgauge : ∀ i x, ((G.reducedCone he T j).reindex e₀.symm).gauge i x =
      (D.pair (G.blockDefect j) (G.blockTotal j)).gauge i x := by
    intro i x
    have key : ∀ y : Equiv.Perm (Fin n),
        G.otherGauge he T j i (insertPoint a.succ b.succ y) = D.gauge i y := by
      intro y
      by_cases hi : ∃ t, e (j.succAbove t) = i
      · obtain ⟨t, rfl⟩ := hi
        have hA := apart hj hG t
        simp only [otherGauge, if_neg (he.ne (Fin.succAbove_ne j t)), hD, Family.push,
          he.extend_apply]
        rw [show e (j.succAbove t) = (e ∘ j.succAbove) t from rfl,
          (he.comp Fin.succAbove_right_injective).extend_apply]
        simp only [BlockGrid.family, mid_delete hj hG hn]
        refine if_congr ?_ rfl rfl
        have hc := hA.col
        have hr := hA.row
        have e1 : (G.point (j.succAbove t)).1 =
            a.succ.succAbove (a.predAbove (G.point (j.succAbove t)).1) :=
          (eq_succAbove_predAbove a _).resolve_right fun h => by
            simp [Fin.ext_iff] at h; omega
        have e2 : (G.point (j.succAbove t)).2 =
            b.succ.succAbove (b.predAbove (G.point (j.succAbove t)).2) :=
          (eq_succAbove_predAbove b _).resolve_right fun h => by
            simp [Fin.ext_iff] at h; omega
        show _ ↔ y (a.predAbove _) = b.predAbove _
        rw [e1, e2, insertPoint_apply_succAbove, ← e1, ← e2]
        conv_lhs => rw [e2]
        exact Fin.succAbove_right_injective.eq_iff
      · push Not at hi
        simp only [otherGauge, hD, Family.push]
        rw [extend_apply' (f := e ∘ j.succAbove) _ _ _ fun ⟨t, ht⟩ => hi t ht]
        split_ifs with h
        · rfl
        · rw [extend_apply' (f := e) _ _ _ ?_]
          rintro ⟨t, ht⟩
          obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq (x := t) (y := j)
            fun ht' => h (by rw [← ht, ht'])
          exact hi t' ht
    rcases x with x | x <;> exact key x
  have hne : Nonempty (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) := ⟨Sum.inl 1⟩
  obtain ⟨hω, hs⟩ := Family.omega_slope_of_mat_eq hmat
  have heq : (G.reducedCone he T j).reindex e₀.symm = D.pair (G.blockDefect j) (G.blockTotal j) :=
    Family.eq_of_data (fun c x y => by rw [hmat]) hω hs hgauge
  have htwist : ((G.family T).push e he).twist (fun x => ((F x : ℤ) : A)) hu = (G.family S').push e he := by
    refine Family.eq_of_data (fun c x y => ?_) rfl rfl fun i x => ?_
    · simp only [Family.twist]
      rw [push_family_mat, push_family_mat, mul_diagonal, diagonal_mul, weightedMatrix,
        weightedMatrix, rectMatrix_apply, rectMatrix_apply, mul_sum, sum_mul]
      refine sum_congr rfl fun r hr => ?_
      by_cases hy : r.tgt = y
      · rw [if_pos hy, if_pos hy, hF r, (mem_filter.1 hr).2, hy]
        simp [zsmul_eq_mul]
        ring
      · rw [if_neg hy, if_neg hy, mul_zero, zero_mul]
    · by_cases hi : ∃ t, e t = i
      · obtain ⟨t, rfl⟩ := hi
        simp only [Family.twist, Family.push, he.extend_apply]
        rfl
      · simp [Family.twist, Family.push, extend_apply' _ _ _ hi]
  exact ⟨heq, htwist⟩

end BlockGrid

end Dowlin
