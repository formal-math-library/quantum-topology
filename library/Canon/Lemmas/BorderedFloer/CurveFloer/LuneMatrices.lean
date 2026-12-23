/-
The matrix of the lunes of a finite walk and the chains of its upper arcs.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneCount
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneUnique
import Canon.Lemmas.BorderedFloer.CurveFloer.MatchingExists
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# The matrix of lunes

A walk with the places `w 0, …, w m` and with `s` as the side of its first step gives a matrix on
its points with an entry one for each pair joined by a lune, which may follow the walk in either
direction.  The chains along the reversed upper arcs and its part below the diagonal count words
without a peak, the side matrix counts words with one, so, as lunes
have only one root face, the part above the diagonal is that of the side matrix.

## Main definitions

* `BorderedFloer.CurveFloer.luneRel`, `BorderedFloer.CurveFloer.luneMatrix`: lunes of a walk.
* `BorderedFloer.CurveFloer.upperPartner`: the other foot of the arc above.

## Main results

* `BorderedFloer.CurveFloer.upperPart_luneMatrix`
-/

noncomputable section

open Matrix

namespace BorderedFloer.CurveFloer

/-- The walk backwards from its last place. -/
def reverseWalk (w : ℕ → ℝ) (m : ℕ) : ℕ → ℝ :=
  fun k => w (m - k)

/-- The reversed walk of a meander walk is a meander walk. -/
theorem IsMeanderWalk.reverseWalk {w : ℕ → ℝ} {m : ℕ} (h : IsMeanderWalk w 0 m) :
    IsMeanderWalk (CurveFloer.reverseWalk w m) 0 m := by
  have h' := h.reverse
  simp only [Nat.zero_add] at h'
  exact h'

/-- A lune joins the places `i` and `j`, along the walk or against it. -/
def luneRel (w : ℕ → ℝ) (s : Bool) (m i j : ℕ) : Prop :=
  (i < j ∧ IsLune w (sideAt s i) i j) ∨
    (j < i ∧ IsLune (reverseWalk w m) (sideAt (sideAt s (m - 1)) (m - i)) (m - i) (m - j))

/-- The step `a` backwards from the end is on the side of the step it reverses. -/
theorem sideAt_reverse (s : Bool) {m a : ℕ} (ha : a < m) :
    sideAt (sideAt s (m - 1)) a = sideAt s (m - 1 - a) := by
  have hparity : Even (m - 1 - a) ↔ (Even (m - 1) ↔ Even a) := Nat.even_sub (by omega)
  simp only [sideAt, hparity]
  by_cases h1 : Even (m - 1) <;> by_cases h2 : Even a <;>
    simp only [h1, h2, if_true, if_false, Bool.not_not, iff_self, true_iff, false_iff,
      not_true_eq_false]

/-- The step before a place, read backwards. -/
theorem sideAt_reverse_sub (s : Bool) {m i : ℕ} (hi : 0 < i) (him : i ≤ m) :
    sideAt (sideAt s (m - 1)) (m - i) = sideAt s (i - 1) := by
  rw [sideAt_reverse s (by omega)]
  congr 1
  omega

/-- Walks with the same places have the same lunes. -/
theorem isLune_congr {w w' : ℕ → ℝ} {up : Bool} {i j : ℕ}
    (h : ∀ k, i ≤ k → k ≤ j → w k = w' k) : IsLune w up i j ↔ IsLune w' up i j :=
  ⟨fun hl => hl.comp (g := id) (fun k hk hk' => (h k hk hk').symm) fun _ _ _ => rfl,
    fun hl => hl.comp (g := id) h fun _ _ _ => rfl⟩

/-- Twice reversed. -/
theorem reverseWalk_reverseWalk (w : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    reverseWalk (reverseWalk w m) m k = w k := by
  simp only [reverseWalk]
  congr 1
  omega

/-- The lunes of the reversed walk. -/
theorem luneRel_reverse {w : ℕ → ℝ} {s : Bool} {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    luneRel (reverseWalk w m) (sideAt s (m - 1)) m (m - i) (m - j) ↔ luneRel w s m i j := by
  rw [luneRel, luneRel, or_comm, show m - (m - i) = i by omega, show m - (m - j) = j by omega]
  refine or_congr ⟨fun h => ⟨by omega, ?_⟩, fun h => ⟨by omega, ?_⟩⟩
    ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  · have hij : i < j := by omega
    rw [← isLune_congr fun k _ hk' => reverseWalk_reverseWalk w (hk'.trans hj)]
    have := h.2
    rwa [sideAt_reverse _ (by omega), sideAt_reverse s (by omega),
      show m - 1 - (m - 1 - i) = i by omega] at this
  · have hij : i < j := h.1
    rw [isLune_congr fun k _ hk' => reverseWalk_reverseWalk w (hk'.trans hj),
      sideAt_reverse _ (by omega), sideAt_reverse s (by omega),
      show m - 1 - (m - 1 - i) = i by omega]
    exact h.2

variable {ι : Type*} {m : ℕ}

/-- The index of a point. -/
def pointIndex (pt : Fin (m + 1) ≃ ι) (x : ι) : ℕ :=
  (pt.symm x : ℕ)

/-- An index of a point is at most the last one. -/
theorem pointIndex_le (pt : Fin (m + 1) ≃ ι) (x : ι) : pointIndex pt x ≤ m :=
  Nat.lt_succ_iff.1 (pt.symm x).2

/-- Points with the same index are equal. -/
theorem pointIndex_injective (pt : Fin (m + 1) ≃ ι) : Function.Injective (pointIndex pt) :=
  fun _ _ h => pt.symm.injective (Fin.ext h)

/-- Each index is that of a point. -/
theorem exists_pointIndex (pt : Fin (m + 1) ≃ ι) {k : ℕ} (hk : k ≤ m) :
    ∃ x, pointIndex pt x = k :=
  ⟨pt ⟨k, by omega⟩, by simp [pointIndex]⟩

/-- The points numbered from the end. -/
def reversePoints (pt : Fin (m + 1) ≃ ι) : Fin (m + 1) ≃ ι :=
  Fin.revPerm.trans pt

/-- The index from the end. -/
theorem pointIndex_reversePoints (pt : Fin (m + 1) ≃ ι) (x : ι) :
    pointIndex (reversePoints pt) x = m - pointIndex pt x := by
  simp [pointIndex, reversePoints, Fin.val_rev]

open Classical in
/-- The matrix of the lunes of a walk. -/
def luneMatrix (w : ℕ → ℝ) (s : Bool) (pt : Fin (m + 1) ≃ ι) : Matrix ι ι (ZMod 2) :=
  Matrix.of fun x y => if luneRel w s m (pointIndex pt x) (pointIndex pt y) then 1 else 0

/-- The matrix of the lunes does not depend on the direction of the walk. -/
theorem luneMatrix_reverse (w : ℕ → ℝ) (s : Bool) (pt : Fin (m + 1) ≃ ι) :
    luneMatrix (reverseWalk w m) (sideAt s (m - 1)) (reversePoints pt) = luneMatrix w s pt := by
  ext x y
  simp only [luneMatrix, Matrix.of_apply]
  classical
  refine if_congr ?_ rfl rfl
  rw [pointIndex_reversePoints, pointIndex_reversePoints]
  exact luneRel_reverse (pointIndex_le pt x) (pointIndex_le pt y)

/-- The point at the other foot of the step above at a point, or the point itself. -/
def upperPartner (s : Bool) (pt : Fin (m + 1) ≃ ι) (x : ι) : ι :=
  if h : pointIndex pt x < m ∧ sideAt s (pointIndex pt x) = true then
    pt ⟨pointIndex pt x + 1, by omega⟩
  else if 0 < pointIndex pt x ∧ sideAt s (pointIndex pt x - 1) = true then
    pt ⟨pointIndex pt x - 1, by have := pointIndex_le pt x; omega⟩
  else x

/-- The index of the other foot. -/
theorem pointIndex_upperPartner (s : Bool) (pt : Fin (m + 1) ≃ ι) (x : ι) :
    pointIndex pt (upperPartner s pt x) =
      if pointIndex pt x < m ∧ sideAt s (pointIndex pt x) = true then pointIndex pt x + 1
      else if 0 < pointIndex pt x ∧ sideAt s (pointIndex pt x - 1) = true then pointIndex pt x - 1
      else pointIndex pt x := by
  unfold upperPartner
  split_ifs <;> simp [pointIndex]

/-- Of the two steps at a place only one is above. -/
theorem sideAt_pred {s : Bool} {i : ℕ} (hi : 0 < i) : sideAt s (i - 1) = !sideAt s i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  simp [sideAt_succ]

/-- The other foot of the other foot is the point. -/
theorem upperPartner_upperPartner (s : Bool) (pt : Fin (m + 1) ≃ ι) (x : ι) :
    upperPartner s pt (upperPartner s pt x) = x := by
  apply pointIndex_injective pt
  rw [pointIndex_upperPartner, pointIndex_upperPartner]
  have hx := pointIndex_le pt x
  set i := pointIndex pt x
  by_cases h1 : i < m ∧ sideAt s i = true
  · have h : ¬ (i + 1 < m ∧ sideAt s (i + 1) = true) := fun h => by
      simp [sideAt_succ, h1.2] at h
    rw [if_pos h1, if_neg h, if_pos ⟨Nat.succ_pos _, by simpa using h1.2⟩, Nat.add_sub_cancel]
  by_cases h2 : 0 < i ∧ sideAt s (i - 1) = true
  · have h : i - 1 < m ∧ sideAt s (i - 1) = true := ⟨by omega, h2.2⟩
    rw [if_neg h1, if_pos h2, if_pos h]
    omega
  rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

/-- The other foot does not depend on the direction of the walk. -/
theorem upperPartner_reverse (s : Bool) (pt : Fin (m + 1) ≃ ι) :
    upperPartner (sideAt s (m - 1)) (reversePoints pt) = upperPartner s pt := by
  funext x
  apply pointIndex_injective (reversePoints pt)
  rw [pointIndex_upperPartner, pointIndex_reversePoints, pointIndex_reversePoints,
    pointIndex_upperPartner]
  have hx := pointIndex_le pt x
  set i := pointIndex pt x
  have e1 : (m - i < m ∧ sideAt (sideAt s (m - 1)) (m - i) = true) ↔
      (0 < i ∧ sideAt s (i - 1) = true) :=
    ⟨fun h => ⟨by omega, by rw [← sideAt_reverse_sub s (by omega) hx]; exact h.2⟩,
      fun h => ⟨by omega, by rw [sideAt_reverse_sub s h.1 hx]; exact h.2⟩⟩
  have e2 : (0 < m - i ∧ sideAt (sideAt s (m - 1)) (m - i - 1) = true) ↔
      (i < m ∧ sideAt s i = true) := by
    refine ⟨fun h => ⟨by omega, ?_⟩, fun h => ⟨by omega, ?_⟩⟩
    · have := h.2
      rwa [sideAt_reverse s (by omega), show m - 1 - (m - i - 1) = i by omega] at this
    · rw [sideAt_reverse s (by omega), show m - 1 - (m - i - 1) = i by omega]
      exact h.2
  simp only [e1, e2]
  split_ifs with h1 h2 <;> try omega
  rw [sideAt_pred h1.1] at h1
  simp [h2.2] at h1

variable [LinearOrder ι]

/-- The count of the words between two points that start with an upper step. -/
def countMatrix (w : ℕ → ℝ) (s b : Bool) (pt : Fin (m + 1) ≃ ι) : Matrix ι ι (ZMod 2) :=
  Matrix.of fun x y =>
    if pointIndex pt x < pointIndex pt y ∧ sideAt s (pointIndex pt x) = true then
      wordCount w true b (pointIndex pt x) (pointIndex pt y)
    else if pointIndex pt y < pointIndex pt x ∧ sideAt s (pointIndex pt x - 1) = true then
      wordCount (reverseWalk w m) true b (m - pointIndex pt x) (m - pointIndex pt y)
    else 0

omit [LinearOrder ι] in
/-- The count does not depend on the direction of the walk. -/
theorem countMatrix_reverse (w : ℕ → ℝ) (s b : Bool) (pt : Fin (m + 1) ≃ ι) :
    countMatrix (reverseWalk w m) (sideAt s (m - 1)) b (reversePoints pt) =
      countMatrix w s b pt := by
  ext x y
  simp only [countMatrix, Matrix.of_apply, pointIndex_reversePoints]
  have hx := pointIndex_le pt x
  have hy := pointIndex_le pt y
  set i := pointIndex pt x
  set j := pointIndex pt y
  rcases lt_trichotomy i j with h | h | h
  · have hs : sideAt (sideAt s (m - 1)) (m - i - 1) = sideAt s i := by
      rw [sideAt_reverse s (by omega), show m - 1 - (m - i - 1) = i by omega]
    simp only [hs, h, true_and, show ¬ (m - i < m - j) by omega, false_and, if_false,
      show m - j < m - i by omega, show ¬ j < i by omega, show m - (m - i) = i by omega,
      show m - (m - j) = j by omega]
    split_ifs
    · exact wordCount_congr fun k _ hk' => reverseWalk_reverseWalk w (hk'.trans hy)
    · rfl
  · simp [h]
  · have hs : sideAt (sideAt s (m - 1)) (m - i) = sideAt s (i - 1) :=
      sideAt_reverse_sub s (by omega) hx
    simp only [hs, h, true_and, show ¬ (i < j) by omega, false_and, if_false,
      show m - i < m - j by omega, show ¬ m - j < m - i by omega]

variable [Fintype ι] {w : ℕ → ℝ} {s : Bool} {pt : Fin (m + 1) ≃ ι}
  (hpt : ∀ x y, x < y ↔ w (pointIndex pt x) < w (pointIndex pt y))

omit [Fintype ι] in
include hpt in
/-- The order of the points in the places of the reversed walk. -/
theorem lt_iff_reverseWalk (x y : ι) :
    x < y ↔ reverseWalk w m (pointIndex (reversePoints pt) x) <
      reverseWalk w m (pointIndex (reversePoints pt) y) := by
  have hx := pointIndex_le pt x
  have hy := pointIndex_le pt y
  simp only [reverseWalk, pointIndex_reversePoints, show m - (m - pointIndex pt x) = pointIndex pt x
    by omega, show m - (m - pointIndex pt y) = pointIndex pt y by omega, hpt]

include hpt in
/-- The recursion of the counts at a point that the walk leaves above. -/
theorem countMatrix_row {x z : ι} (b : Bool) (hx : pointIndex pt x < m)
    (hs : sideAt s (pointIndex pt x) = true) :
    countMatrix w s b pt x z =
      (if b then arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ x z
        else (arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ)ᵀ x z) +
      (((arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ)ᵀ * lowerPart (luneMatrix w s pt) *
          countMatrix w s b pt : Matrix ι ι (ZMod 2)) x z +
        if b then ((arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ * lowerPart (luneMatrix w s pt) *
          countMatrix w s false pt : Matrix ι ι (ZMod 2)) x z) else 0) := by
  classical
  set i := pointIndex pt x with hi
  obtain ⟨x', hx'⟩ := exists_pointIndex pt (k := i + 1) hx
  have hσ : upperPartner s pt x = x' := pointIndex_injective pt (by
    rw [pointIndex_upperPartner, if_pos ⟨hx, hs⟩, hx'])
  have hσy : ∀ y, upperPartner s pt y = x ↔ y = x' := fun y =>
    ⟨fun h => by rw [← upperPartner_upperPartner s pt y, h, hσ],
      fun h => by rw [h, ← hσ, upperPartner_upperPartner]⟩
  have hfwd : x < x' ↔ Forward w true i (i + 1) := by rw [hpt, hx', ← hi]; simp [Forward]
  have hbwd : x' < x ↔ Forward w true (i + 1) i := by rw [hpt, hx', ← hi]; simp [Forward]
  set R : Matrix ι ι (ZMod 2) := arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ with hR
  have hRrow : ∀ y, R x y = if y = x' ∧ Forward w true i (i + 1) then 1 else 0 := fun y => by
    simp only [hR, arcMatrix, Matrix.of_apply, Finset.mem_univ, true_and, hσ, hfwd, and_comm]
  have hTrow : ∀ y, Rᵀ x y = if y = x' ∧ Forward w true (i + 1) i then 1 else 0 := fun y => by
    simp only [hR, arcMatrix, Matrix.transpose_apply, Matrix.of_apply, Finset.mem_univ, true_and]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · obtain rfl := (hσy y).1 h.2.symm
      exact ⟨rfl, hbwd.1 (h.2 ▸ h.1)⟩
    · obtain ⟨rfl, h'⟩ := h
      exact ⟨((hσy y).2 rfl).symm ▸ hbwd.2 h', ((hσy y).2 rfl).symm⟩
  -- the sum over the lunes below at the next place
  have hsum : ∀ c : Bool, ∀ A : Matrix ι ι (ZMod 2), ∀ P : Prop, [Decidable P] →
      (∀ y, A x y = if y = x' ∧ P then 1 else 0) →
      (A * lowerPart (luneMatrix w s pt) * countMatrix w s c pt : Matrix ι ι (ZMod 2)) x z =
        if P then ∑ l ∈ (Finset.Ioo (i + 1) (pointIndex pt z)).filter
          (fun l => IsLune w false (i + 1) l), wordCount w true c l (pointIndex pt z) else 0 := by
    intro c A P _ hA
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hA, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    refine if_congr Iff.rfl ?_ rfl
    rw [Matrix.mul_apply, ← Finset.sum_filter_of_ne (s := Finset.univ)
      (p := fun y => pointIndex pt y ∈ (Finset.Ioo (i + 1) (pointIndex pt z)).filter
        (fun l => IsLune w false (i + 1) l))]
    · refine Finset.sum_bij (fun y _ => pointIndex pt y) (fun y hy => (Finset.mem_filter.1 hy).2)
        (fun y _ y' _ h => pointIndex_injective pt h) (fun l hl => ?_) fun y hy => ?_
      · have hl' := hl
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hl'
        obtain ⟨y, hy⟩ := exists_pointIndex pt (k := l)
          (by have := pointIndex_le pt z; omega)
        exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy ▸ hl⟩, hy⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo] at hy
        obtain ⟨⟨h1, h2⟩, h3⟩ := hy
        have hsy : sideAt s (pointIndex pt y) = true := by
          obtain ⟨d, hd⟩ := h3.1.exists_eq
          rw [hd, ← hs]
          exact sideAt_eq_of_even_add (Nat.even_iff.2 (by omega))
        have hyx : y < x' := by
          rw [hpt, hx']
          simpa [Forward] using h3.2
        have hL : luneMatrix w s pt x' y = 1 := by
          simp only [luneMatrix, Matrix.of_apply, hx']
          exact if_pos (Or.inl ⟨h1, by rw [sideAt_succ, hs]; exact h3⟩)
        simp [lowerPart, countMatrix, hyx, hL, h2, hsy]
    · intro y _ hne
      have hL : y < x' ∧ luneRel w s m (i + 1) (pointIndex pt y) := by
        by_contra hc
        refine hne ?_
        simp only [lowerPart, luneMatrix, Matrix.of_apply, hx', ← ite_and, if_neg hc, zero_mul]
      have hC : countMatrix w s c pt y z ≠ 0 := right_ne_zero_of_mul hne
      obtain ⟨hyx, hlune | ⟨hlt, hlune⟩⟩ := hL
      · obtain ⟨h1, h3⟩ := hlune
        rw [sideAt_succ, hs, Bool.not_true] at h3
        have hsy : sideAt s (pointIndex pt y) = true := by
          obtain ⟨d, hd⟩ := h3.1.exists_eq
          rw [hd, ← hs]
          exact sideAt_eq_of_even_add (Nat.even_iff.2 (by omega))
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        refine ⟨⟨h1, ?_⟩, h3⟩
        by_contra h2
        refine hC ?_
        have : sideAt s (pointIndex pt y - 1) = false := by
          rw [sideAt_pred (by omega), hsy, Bool.not_true]
        simp [countMatrix, h2, this]
      · exfalso
        rw [sideAt_reverse_sub s (Nat.succ_pos i) (by omega), show i + 1 - 1 = i from rfl, hs] at hlune
        have h := hlune.2
        simp only [Forward, if_true, reverseWalk, show m - (m - (i + 1)) = i + 1 by omega,
          show m - (m - pointIndex pt y) = pointIndex pt y by
            have := pointIndex_le pt y; omega] at h
        rw [hpt, hx'] at hyx
        exact lt_asymm h hyx
  have hz : z = x' ↔ pointIndex pt z = i + 1 := by
    rw [← hx']; exact (pointIndex_injective pt).eq_iff.symm
  have hback := hsum b Rᵀ _ hTrow
  have hfor := hsum false R _ hRrow
  rw [hback, hfor, hRrow, hTrow]
  by_cases hlt : i < pointIndex pt z
  · have hcount : countMatrix w s b pt x z = wordCount w true b i (pointIndex pt z) := by
      simp [countMatrix, ← hi, hlt, hs]
    rw [hcount, wordCount_eq, Bool.not_true, Finset.sum_add_distrib]
    simp only [hz]
    cases b
    · simp only [Bool.false_eq_true, false_and, if_false, Finset.sum_const_zero, add_zero,
        Finset.sum_ite_irrel]
    · simp only [if_true, true_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  · have hcount : countMatrix w s b pt x z = 0 := by
      have hne : ¬ (pointIndex pt z < i ∧ sideAt s (i - 1) = true) := fun h => by
        rw [sideAt_pred (by omega), hs] at h; simp at h
      simp [countMatrix, ← hi, hlt, hne]
    have he : (Finset.Ioo (i + 1) (pointIndex pt z)) = ∅ := Finset.Ioo_eq_empty_of_le (by omega)
    simp [hcount, he, hz, show pointIndex pt z ≠ i + 1 by omega]

include hpt in
/-- The counts satisfy the equations of the chains. -/
theorem countMatrix_eq (b : Bool) :
    countMatrix w s b pt =
      (if b then arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ
        else (arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ)ᵀ) +
      ((arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ)ᵀ * lowerPart (luneMatrix w s pt) *
          countMatrix w s b pt +
        if b then arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ * lowerPart (luneMatrix w s pt) *
          countMatrix w s false pt else 0) := by
  ext x z
  have hite : ∀ (A B : Matrix ι ι (ZMod 2)), (if b then A else B) x z =
      if b then A x z else B x z := fun A B => by cases b <;> rfl
  simp only [Matrix.add_apply, hite, Matrix.zero_apply]
  by_cases h1 : pointIndex pt x < m ∧ sideAt s (pointIndex pt x) = true
  · exact countMatrix_row hpt b h1.1 h1.2
  by_cases h2 : 0 < pointIndex pt x ∧ sideAt s (pointIndex pt x - 1) = true
  · have hx := pointIndex_le pt x
    have h := countMatrix_row (lt_iff_reverseWalk hpt) (s := sideAt s (m - 1)) (x := x) (z := z) b
      (by rw [pointIndex_reversePoints]; omega)
      (by rw [pointIndex_reversePoints, sideAt_reverse_sub s h2.1 hx]; exact h2.2)
    simp only [countMatrix_reverse, upperPartner_reverse, luneMatrix_reverse] at h
    exact h
  · have hσ : upperPartner s pt x = x := pointIndex_injective pt (by
      rw [pointIndex_upperPartner, if_neg h1, if_neg h2])
    have hR : ∀ y, arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ x y = 0 := fun y => by
      simp only [arcMatrix, Matrix.of_apply, hσ]
      exact if_neg fun h => h.2.1.false
    have hT : ∀ y, (arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ)ᵀ x y = 0 := fun y => by
      simp only [arcMatrix, Matrix.transpose_apply, Matrix.of_apply]
      refine if_neg fun h => h.2.1.ne ?_
      conv_lhs => rw [← upperPartner_upperPartner s pt y, ← h.2.2, hσ]
      exact h.2.2
    have hcount : countMatrix w s b pt x z = 0 := by
      simp only [countMatrix, Matrix.of_apply]
      rw [if_neg (fun h => h1 ⟨by have := pointIndex_le pt z; omega, h.2⟩),
        if_neg (fun h => h2 ⟨by omega, h.2⟩)]
    simp only [Matrix.transpose_apply] at hT
    cases b <;> simp [hcount, hR, hT, Matrix.mul_apply (i := x)]

include hpt in
/-- Above the diagonal the lunes are counted by the side matrix of the upper arcs. -/
theorem upperPart_luneMatrix (hR : IsLower (arcMatrix (ZMod 2) (upperPartner s pt)
      Finset.univ)ᵀ) (hw : IsMeanderWalk w 0 m) :
    upperPart (luneMatrix w s pt) =
      upperPart (sideMatrix (arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ)
        (lowerPart (luneMatrix w s pt))) := by
  classical
  set R : Matrix ι ι (ZMod 2) := arcMatrix (ZMod 2) (upperPartner s pt) Finset.univ
  set X := lowerPart (luneMatrix w s pt)
  have hX : IsLower X := isLower_lowerPart _
  have hK : countMatrix w s false pt = chainSum Rᵀ X := eq_chainSum hR hX (by
    have := countMatrix_eq (s := s) hpt false
    simpa using this)
  have hG : countMatrix w s true pt = sideMatrix R X := by
    have h0 := countMatrix_eq (s := s) hpt true
    simp only [if_true] at h0
    rw [hK] at h0
    set G := countMatrix w s true pt
    have hkey : ∀ n, G + sideMatrix R X = (Rᵀ * X) ^ n * (G + sideMatrix R X) := by
      have hchar : ∀ M : Matrix ι ι (ZMod 2), M + M = 0 := fun M => by
        ext i j; exact CharTwo.add_self_eq_zero (M i j)
      set K := chainSum Rᵀ X
      have hside : sideMatrix R X = R + R * X * K + Rᵀ * X * sideMatrix R X := by
        have h1 : (1 + Rᵀ * X) * (1 + K * X) = 1 := by
          have hKe : K = Rᵀ + Rᵀ * X * K := chainSum_eq hR hX
          calc (1 + Rᵀ * X) * (1 + K * X) = 1 + ((Rᵀ + Rᵀ * X * K) * X + K * X) := by noncomm_ring
            _ = 1 := by rw [← hKe, hchar, add_zero]
        have h2 : sideMatrix R X + Rᵀ * X * sideMatrix R X = R + R * X * K := by
          calc sideMatrix R X + Rᵀ * X * sideMatrix R X
              = (1 + Rᵀ * X) * (1 + K * X) * (R * (1 + X * K)) := by
                simp only [sideMatrix, K]; noncomm_ring
            _ = R + R * X * K := by rw [h1, one_mul]; noncomm_ring
        rw [← h2, add_assoc, hchar, add_zero]
      have hdiff : G + sideMatrix R X = Rᵀ * X * (G + sideMatrix R X) := by
        conv_lhs => rw [h0, hside]
        calc R + (Rᵀ * X * G + R * X * K) + (R + R * X * K + Rᵀ * X * sideMatrix R X)
            = (R + R) + (R * X * K + R * X * K) + (Rᵀ * X * G + Rᵀ * X * sideMatrix R X) := by abel
          _ = _ := by rw [hchar, hchar, zero_add, zero_add, ← mul_add]
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        conv_lhs => rw [hdiff, ih]
        rw [pow_succ', Matrix.mul_assoc (Rᵀ * X)]
    have hzero := hkey (Fintype.card ι)
    rw [(hR.mul hX).pow_card_eq_zero, Matrix.zero_mul] at hzero
    ext i j
    exact CharTwo.add_eq_zero.1 (by simpa using congrFun (congrFun hzero i) j)
  rw [← hG]
  ext x y
  simp only [upperPart, Matrix.of_apply]
  by_cases hxy : x < y
  · simp only [hxy, if_true, luneMatrix, countMatrix, Matrix.of_apply]
    have hx := pointIndex_le pt x
    have hy := pointIndex_le pt y
    rw [hpt] at hxy
    set i := pointIndex pt x
    set j := pointIndex pt y
    rcases lt_trichotomy i j with h | h | h
    · simp only [luneRel, h, true_and, show ¬ j < i by omega, false_and, or_false, if_false]
      cases hs : sideAt s i
      · rw [if_neg (show ¬ (false = true) by simp), if_neg]
        intro hl
        have := hl.2
        simp only [Forward, Bool.false_eq_true, if_false] at this
        exact lt_asymm this hxy
      · rw [if_pos rfl, wordCount_true_of_forward (fun S T hS hT => hS.eq hT (hw.mono (Nat.zero_le i) hy))
          (by simpa [Forward] using hxy)]
    · exact absurd (h ▸ hxy) (lt_irrefl _)
    · simp only [luneRel, h, true_and, show ¬ i < j by omega, false_and, false_or, if_false]
      rw [sideAt_reverse_sub s (by omega) hx]
      have hrev : reverseWalk w m (m - i) = w i ∧ reverseWalk w m (m - j) = w j := by
        simp only [reverseWalk, show m - (m - i) = i by omega, show m - (m - j) = j by omega,
          and_self]
      cases hs : sideAt s (i - 1)
      · rw [if_neg (show ¬ (false = true) by simp), if_neg]
        intro hl
        have := hl.2
        simp only [Forward, Bool.false_eq_true, if_false, hrev] at this
        exact lt_asymm this hxy
      · rw [if_pos rfl, wordCount_true_of_forward
          (fun S T hS hT => hS.eq hT (hw.reverseWalk.mono (Nat.zero_le _) (Nat.sub_le m j)))
          (by simpa [Forward, hrev] using hxy)]
  · simp [hxy]

end BorderedFloer.CurveFloer

end
