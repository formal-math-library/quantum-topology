/-
Pieces pass a maximum away from them.
-/
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.CrossingPastMaximum
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.MaximumPastMaximum

/-!
# Far maxima

The moves that change the heights of a maximum and of a crossing or another maximum away from it
keep products up to equivalence.

## Main results

* `BorderedKnot.isInvariantMove_crossing_cap`, `BorderedKnot.isInvariantMove_cap_crossing`: a
  crossing and a maximum.
* `BorderedKnot.isInvariantMove_cap_cap`: two maxima.
-/

namespace BorderedKnot

open Diagram DAOperations

variable {l : List Bool} {A : PartialProduct} {f : ℕ → ℕ}

/-- A crossing and a maximum away from it give equivalent products in either order. -/
theorem equivalentAlong_crossing_maximum (hA : WordAssembled l A f) (p : Bool) {i d : ℕ}
    (hdi : d ≠ i + 1) (hi : 1 ≤ i) (him : i + 1 ≤ l.length) (hd : 1 ≤ d)
    (hdm : d ≤ l.length + 1) (u : Bool) (g : ℕ → ℕ) :
    PartialProduct.EquivalentAlong g
      ((A.addPiece (.max, d, u)).addPiece (Piece.crossing p (shiftUp d i)))
      ((A.addPiece (Piece.crossing p i)).addPiece (.max, d, u)) := by
  obtain ⟨m, k, S, M, cM, e, hl, ht⟩ := A
  obtain ⟨-, hm, hS, -, hM, -⟩ := hA
  dsimp only at hm hS hM
  subst hm hS
  have hj : 1 ≤ shiftUp d i := by unfold shiftUp; split_ifs <;> omega
  have hS := upwardPoints_subset l
  have hS' : (upwardPoints l).image (Equiv.swap i (i + 1)) ⊆ Finset.Icc 1 l.length := fun t ht =>
    by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have := Finset.mem_Icc.1 (hS hs)
    rw [Finset.mem_Icc, Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [PartialProduct.addPiece_max hd, PartialProduct.addPiece_crossing hj,
    PartialProduct.addPiece_crossing hi]
  have hmax : ∀ {m k c : ℕ} {S : Finset ℕ} {up : Bool} (y : MaxGen m k c)
      (as : List (PureElement m k S)) (z : MaxGen m k c),
      2 < as.length → (maximum m k S c up).op y as z = 0 :=
    fun y as z h => maximum_op_long y z as (by omega)
  cases p
  · simp only [cond_false]
    rw [PartialProduct.addPiece_max hd]
    exact equivalentAlong_of_relabelled (maximumPoints_image_swap hdi _ _)
      (negativeCrossing_past_maximum hi him hdi) (crossingOf_length false) hmax hmax
      (crossingOf_length false) negativeCrossing_isDABimodule (maximum_isDABimodule hS hd hdm)
      (maximum_isDABimodule hS' hd hdm) negativeCrossing_isDABimodule hM _ _ _ _ _
  · simp only [cond_true]
    rw [PartialProduct.addPiece_max hd]
    exact equivalentAlong_of_relabelled (maximumPoints_image_swap hdi _ _)
      (positiveCrossing_past_maximum hi him hdi) (crossingOf_length true) hmax hmax
      (crossingOf_length true) positiveCrossing_isDABimodule
      (maximum_isDABimodule hS hd hdm) (maximum_isDABimodule hS' hd hdm)
      positiveCrossing_isDABimodule hM _ _ _ _ _

/-- Two maxima give equivalent products in either order. -/
theorem equivalentAlong_maximum_maximum (hA : WordAssembled l A f) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hbm : b ≤ l.length + 1) (u u' : Bool) (g : ℕ → ℕ) :
    PartialProduct.EquivalentAlong g ((A.addPiece (.max, a, u)).addPiece (.max, b + 2, u'))
      ((A.addPiece (.max, b, u')).addPiece (.max, a, u)) := by
  obtain ⟨m, k, S, M, cM, e, hl, ht⟩ := A
  obtain ⟨-, hm, hS, -, hM, -⟩ := hA
  dsimp only at hm hS hM
  subst hm hS
  have hS := upwardPoints_subset l
  have hsub : ∀ (c : ℕ) (up : Bool), 1 ≤ c → c ≤ l.length + 1 →
      maximumPoints c up (upwardPoints l) ⊆ Finset.Icc 1 (l.length + 2) := fun c up hc hcm t ht =>
    by
    simp only [maximumPoints, Finset.mem_insert, Finset.mem_image] at ht
    rw [Finset.mem_Icc]
    rcases ht with rfl | ⟨s, hs, rfl⟩
    · split_ifs <;> omega
    · have := Finset.mem_Icc.1 (hS hs)
      unfold shiftUp
      split_ifs <;> omega
  rw [PartialProduct.addPiece_max ha, PartialProduct.addPiece_max (by omega : 1 ≤ b + 2),
    PartialProduct.addPiece_max (by omega : 1 ≤ b), PartialProduct.addPiece_max ha]
  have hmax : ∀ {m k c : ℕ} {S : Finset ℕ} {up : Bool} (y : MaxGen m k c)
      (as : List (PureElement m k S)) (z : MaxGen m k c),
      2 < as.length → (maximum m k S c up).op y as z = 0 :=
    fun y as z h => maximum_op_long y z as (by omega)
  refine PartialProduct.EquivalentAlong.symm ?_
  exact equivalentAlong_of_relabelled (maximumPoints_comm hab _ _ _) (maximum_past_maximum hab)
    hmax hmax hmax hmax
    (maximum_isDABimodule (hsub b u' (by omega) hbm) ha (by omega))
    (maximum_isDABimodule hS (by omega) hbm)
    (maximum_isDABimodule (hsub a u ha (by omega)) (by omega) (by omega))
    (maximum_isDABimodule hS ha (by omega)) hM _ _ _ _ _

/-- A crossing passes a maximum to its right. -/
theorem isInvariantMove_crossing_cap (p : Bool) (c d : ℕ) (u : Bool) (hd : c + 2 ≤ d) :
    IsInvariantMove [Piece.crossing p c, Piece.cap d u] [Piece.cap d u, Piece.crossing p c] := by
  intro l n A f hA hx _ _ _
  simp only [lineAfter_cons, Option.bind_eq_some_iff] at hx
  obtain ⟨l₁, h₁, l₂, h₂, -⟩ := hx
  obtain ⟨-, hc, hcm, hlen, -, -⟩ := Piece.nextLine_spec h₁
  obtain ⟨-, -, hdm, -, -, -⟩ := Piece.nextLine_spec h₂
  cases p <;> simp [Piece.crossing, Elementary.ends] at hc hcm hlen hdm
  all_goals
    have := equivalentAlong_crossing_maximum hA (i := c) (d := d)
    simp only [List.foldl_cons, List.foldl_nil, show shiftUp d c = c by
      simp [shiftUp, show c < d by omega]] at this ⊢
    exact (this _ (by omega) hc (by omega) (by omega) (by omega) u _).symm

/-- A maximum passes a crossing to its right. -/
theorem isInvariantMove_cap_crossing (p : Bool) (c d : ℕ) (u : Bool) (hd : c ≤ d) :
    IsInvariantMove [Piece.cap c u, Piece.crossing p (d + 2)]
      [Piece.crossing p d, Piece.cap c u] := by
  intro l n A f hA hx hy _ _
  simp only [lineAfter_cons, Option.bind_eq_some_iff] at hx hy
  obtain ⟨l₁, h₁, -⟩ := hx
  obtain ⟨l₂, h₂, -⟩ := hy
  obtain ⟨-, hc, hcm, -, -, -⟩ := Piece.nextLine_spec h₁
  obtain ⟨-, hd', hdm, -, -, -⟩ := Piece.nextLine_spec h₂
  cases p <;> simp [Piece.crossing, Elementary.ends] at hc hcm hd' hdm
  all_goals
    have := equivalentAlong_crossing_maximum hA (i := d) (d := c)
    simp only [List.foldl_cons, List.foldl_nil, show shiftUp c d = d + 2 by
      simp [shiftUp, show ¬ d < c by omega]] at this ⊢
    exact this _ (by omega) hd' (by omega) hc (by omega) u _

/-- A maximum passes a maximum to its right. -/
theorem isInvariantMove_cap_cap (c d : ℕ) (u v : Bool) (hd : c ≤ d) :
    IsInvariantMove [Piece.cap c u, Piece.cap (d + 2) v] [Piece.cap d v, Piece.cap c u] := by
  intro l n A f hA hx hy _ _
  simp only [lineAfter_cons, Option.bind_eq_some_iff] at hx hy
  obtain ⟨l₁, h₁, -⟩ := hx
  obtain ⟨l₂, h₂, -⟩ := hy
  obtain ⟨-, hc, -, -, -, -⟩ := Piece.nextLine_spec h₁
  obtain ⟨-, -, hdm, -, -, -⟩ := Piece.nextLine_spec h₂
  simp [Elementary.ends] at hc hdm
  exact equivalentAlong_maximum_maximum hA hc hd (by omega) u v _

end BorderedKnot
