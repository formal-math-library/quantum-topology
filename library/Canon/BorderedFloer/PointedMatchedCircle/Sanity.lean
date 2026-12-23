import Canon.BorderedFloer.PointedMatchedCircle
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for pointed matched circles
-/

namespace BorderedFloer.PointedMatchedCircleTest

open BorderedFloer PointedMatchedCircle Finset

/-- Connectedness is checked by following a cycle for as many steps as there are points. -/
theorem connected_of_orbit {n m : ℕ} {M : Fin n → Fin m}
    (h : ∀ p q, ∃ j : Fin n, (surgeryNext M)^[(j : ℕ)] p = q) :
    ∀ p q, ∃ j, (surgeryNext M)^[j] p = q := fun p q =>
  let ⟨j, hj⟩ := h p q
  ⟨j, hj⟩

/-- The torus: the pairs alternate. -/
def torus : PointedMatchedCircle 1 where
  matching := ![0, 1, 0, 1]
  card_fiber := by decide
  connected := connected_of_orbit (by decide)

/-- Genus two, split as two tori. -/
def split : PointedMatchedCircle 2 where
  matching := ![0, 1, 0, 1, 2, 3, 2, 3]
  card_fiber := by decide
  connected := connected_of_orbit (by decide +kernel)

/-- Genus two, antipodal. -/
def antipodal : PointedMatchedCircle 2 where
  matching := ![0, 1, 2, 3, 0, 1, 2, 3]
  card_fiber := by decide
  connected := connected_of_orbit (by decide +kernel)

/-- Genus zero: a circle with no points but the basepoint. -/
def sphere : PointedMatchedCircle 0 where
  matching p := p.elim0
  card_fiber i := i.elim0
  connected p := p.elim0

/-- In genus one each point is matched with the point two steps away. -/
theorem torus_partner : ∀ p, torus.partner p = p + 2 := by decide

/-- In the antipodal circle each point is matched with the opposite one. -/
theorem antipodal_partner : ∀ p, antipodal.partner p = p + 4 := by decide

/-- The steps of surgery on the torus go once around all four gaps. -/
theorem torus_cycle :
    surgeryNext torus.matching 0 = 3 ∧ surgeryNext torus.matching 3 = 2 ∧
      surgeryNext torus.matching 2 = 1 ∧ surgeryNext torus.matching 1 = 0 := by decide

/-- A matching of neighbours surgers to several circles, so is not allowed. -/
theorem not_neighbours : ¬ ∃ Z : PointedMatchedCircle 1, Z.matching = ![0, 0, 1, 1] := by
  rintro ⟨Z, hZ⟩
  obtain ⟨j, hj⟩ := Z.connected 0 1
  rw [hZ] at hj
  have h : ∀ n, (surgeryNext ![(0 : Fin 2), 0, 1, 1])^[n] (0 : Fin 4) = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, show surgeryNext ![(0 : Fin 2), 0, 1, 1]
        (0 : Fin 4) = 0 by decide, ih]
  rw [h] at hj
  exact absurd hj (by decide)

/-- A nested matching of four points is not allowed either. -/
theorem not_nested : ¬ ∃ Z : PointedMatchedCircle 1, Z.matching = ![0, 1, 1, 0] := by
  rintro ⟨Z, hZ⟩
  obtain ⟨j, hj⟩ := Z.connected 1 0
  rw [hZ] at hj
  have h : ∀ n, (surgeryNext ![(0 : Fin 2), 1, 1, 0])^[n] (1 : Fin 4) = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, show surgeryNext ![(0 : Fin 2), 1, 1, 0]
        (1 : Fin 4) = 1 by decide, ih]
  rw [h] at hj
  exact absurd hj (by decide)

/-- In genus two more than neighbours can go wrong: here none are matched, but surgery leaves three
circles, with the gaps after `0, 5, 4, 1`, after `2, 7` and after `3, 6`. -/
theorem not_three_circles :
    ¬ ∃ Z : PointedMatchedCircle 2, Z.matching = ![0, 1, 0, 2, 3, 1, 3, 2] := by
  rintro ⟨Z, hZ⟩
  obtain ⟨j, hj⟩ := Z.connected 0 2
  rw [hZ] at hj
  have hs : ∀ p ∈ ({0, 1, 4, 5} : Finset (Fin 8)),
      surgeryNext ![(0 : Fin 4), 1, 0, 2, 3, 1, 3, 2] p ∈ ({0, 1, 4, 5} : Finset (Fin 8)) := by
    decide
  have h : ∀ n, (surgeryNext ![(0 : Fin 4), 1, 0, 2, 3, 1, 3, 2])^[n] (0 : Fin 8) ∈
      ({0, 1, 4, 5} : Finset (Fin 8)) := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [Function.iterate_succ_apply']; exact hs _ ih
  exact absurd (hj ▸ h j) (by decide)

/-- A pair cannot have more than two points. -/
theorem not_four : ¬ ∃ Z : PointedMatchedCircle 1, Z.matching = ![0, 0, 0, 0] := by
  rintro ⟨Z, hZ⟩
  have := Z.card_fiber 0
  rw [hZ] at this
  exact absurd this (by decide)

/-- Every pointed matched circle of genus one has the pairs `{0, 2}` and `{1, 3}`. -/
theorem genus_one (Z : PointedMatchedCircle 1) :
    Z.matching 2 = Z.matching 0 ∧ Z.matching 3 = Z.matching 1 ∧
      Z.matching 1 ≠ Z.matching 0 := by
  have h : ∀ M : Fin 4 → Fin 2, (∀ i, (univ.filter fun q => M q = i).card = 2) →
      (∀ p q, ∃ j : Fin 4, (surgeryNext M)^[(j : ℕ)] p = q) →
      M 2 = M 0 ∧ M 3 = M 1 ∧ M 1 ≠ M 0 := by decide +kernel
  refine h Z.matching Z.card_fiber fun p q => ?_
  obtain ⟨j, hj⟩ := Z.connected p q
  have hper : ∀ M : Fin 4 → Fin 2, ∀ p : Fin 4, (∀ i, (univ.filter fun q => M q = i).card = 2) →
      (surgeryNext M)^[4] p = p := by decide +kernel
  refine ⟨⟨j % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  have hn : ∀ n, (surgeryNext Z.matching)^[4 * n] p = p := fun n =>
    (congrFun (Function.iterate_mul _ 4 n) p).trans
      (Function.iterate_fixed (hper Z.matching p Z.card_fiber) n)
  rw [← hj, ← congrArg (fun n => (surgeryNext Z.matching)^[n] p) (Nat.mod_add_div j 4),
    Function.iterate_add_apply, hn]

/-- Reversing the split circle: the points are met in the opposite order. -/
theorem split_reverse : split.reverse.matching = ![3, 2, 3, 2, 1, 0, 1, 0] := by decide

/-- Reversing the torus keeps the shape and exchanges which pair comes first. -/
theorem torus_reverse :
    torus.reverse.matching = ![1, 0, 1, 0] ∧ torus.reverse ≠ torus := by
  have h : torus.reverse.matching = ![1, 0, 1, 0] := by decide
  exact ⟨h, fun e => absurd ((congrArg PointedMatchedCircle.matching e).symm.trans h) (by decide)⟩

/-- Reversal is an involution. -/
theorem reverse_reverse_split : split.reverse.reverse = split :=
  split.reverse_reverse

/-- The first point of the reversed circle is the last point. -/
theorem reverse_first {k : ℕ} (Z : PointedMatchedCircle k) (p : Fin (4 * k)) :
    Z.reverse.matching p.rev = Z.matching p := by
  simp [reverse]

end BorderedFloer.PointedMatchedCircleTest
