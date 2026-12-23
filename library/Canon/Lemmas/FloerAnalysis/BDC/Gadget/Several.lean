/-
The change of basis at several strips on different circles of a code.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Triangular
import Mathlib.Data.Finset.NoncommProd

/-!
# Several strips

Strips on different lower circles of one code do not meet: the corners of their squares lie at
crossings of different circles.  Moving the point of a generator across one of them keeps its
points on the other circles, so the changes of basis of the strips commute, and their product
makes the differential triangular at every strip at once.

## Main definitions

* `FloerAnalysis.Gadget.changeBasisAll`: the product of the changes of basis.

## Main results

* `FloerAnalysis.Gadget.changeBasisAll_mul_self`: it is an involution.
* `FloerAnalysis.Gadget.conjAll_apply_eq_zero`: in the changed basis no generator of the first arc
  of a strip goes to one outside it.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ}

section pair

variable {o o' : Fin m × ZMod 4} {L k N L' k' N' : ℕ} (h : IsStrip hc o P L k N)
  (h' : IsStrip hc o' P L' k' N') (hne : circ (o.1, false) ≠ circ (o'.1, false))

include h h' hne

/-- The crossings of strips on different circles differ. -/
theorem IsStrip.pt_ne (i i' : ℕ) : pt hc o i ≠ pt hc o' i' := fun e =>
  hne (by rw [← h.circ_pt i, e, h'.circ_pt])

/-- Crossing one strip keeps the point on the circle of another. -/
theorem point_crossed_of_ne (x : Gen circ) (hx : IsSource k N (point h x)) :
    point h' (crossed h x hx) = point h' x := by
  refine (isAt_point h' _).unique ⟨(isAt_point h' x).1, fun i hi => ?_⟩
  rw [← (isAt_point h' x).2 i hi]
  simp [crossed, move, (h.pt_ne h' hne _ i).symm]

/-- An entry of the change of basis at one strip joins generators with one point on the circle of
another. -/
theorem point_eq_of_changeBasis_ne_zero {x y : Gen circ} (hxy : changeBasis h x y ≠ 0) :
    point h' y = point h' x := by
  rcases eq_or_ne x y with rfl | hne'
  · rfl
  · simp only [changeBasis, Matrix.add_apply, Matrix.one_apply_ne hne', zero_add,
      crossMatrix] at hxy
    split_ifs at hxy with e
    · rw [show y = crossed h x e.1 from Subtype.ext e.2, point_crossed_of_ne h h' hne]
    · exact absurd rfl hxy

/-- The matrices of two strips on different circles commute. -/
theorem crossMatrix_mul_comm :
    crossMatrix h * crossMatrix h' = crossMatrix h' * crossMatrix h := by
  classical
  have key : ∀ (a b a' b' : ℕ) (x : Finset (Fin m)),
      move hc o' (move hc o x a b) a' b' = move hc o (move hc o' x a' b') a b := by
    intro a b a' b' x
    ext p
    have := h.pt_ne h' hne a b'
    have := h.pt_ne h' hne b a'
    simp only [move, mem_insert, mem_erase]
    grind
  ext x y
  rw [crossMatrix_mul_apply, crossMatrix_mul_apply]
  by_cases h1 : IsSource k N (point h x) <;> by_cases h2 : IsSource k' N' (point h' x)
  · rw [dif_pos h1, dif_pos h2]
    simp only [crossMatrix]
    rw [point_crossed_of_ne h h' hne x h1, point_crossed_of_ne h' h hne.symm x h2]
    simp only [h1, h2, true_and, crossed, key]
  · rw [dif_pos h1, dif_neg h2, crossMatrix, point_crossed_of_ne h h' hne x h1,
      if_neg fun e => h2 e.1]
  · rw [dif_neg h1, dif_pos h2, crossMatrix, point_crossed_of_ne h' h hne.symm x h2,
      if_neg fun e => h1 e.1]
  · rw [dif_neg h1, dif_neg h2]

/-- The changes of basis of two strips on different circles commute. -/
theorem commute_changeBasis : Commute (changeBasis h) (changeBasis h') := by
  have hcomm : Commute (crossMatrix h) (crossMatrix h') := crossMatrix_mul_comm h h' hne
  exact ((Commute.one_left _).add_left ((Commute.one_right _).add_right hcomm))

end pair

variable {ι : Type*} {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ i, IsStrip hc (o i) P (L i) (k i) (N i))
  (hdist : Injective fun i => circ ((o i).1, false))

include hdist in
/-- The changes of basis of strips on different circles commute pairwise. -/
theorem pairwise_commute_changeBasis (s : Finset ι) :
    (s : Set ι).Pairwise (Commute on fun i => changeBasis (h i)) :=
  fun i _ j _ hij => commute_changeBasis (h i) (h j) (hdist.ne hij)

/-- The product of the changes of basis of a set of strips on different circles. -/
noncomputable def changeBasisAll (s : Finset ι) : Matrix (Gen circ) (Gen circ) (ZMod 2) :=
  s.noncommProd (fun i => changeBasis (h i)) (pairwise_commute_changeBasis h hdist s)

/-- One strip more multiplies the product by its change of basis. -/
theorem changeBasisAll_insert [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∉ s) :
    changeBasisAll h hdist (insert j s) = changeBasis (h j) * changeBasisAll h hdist s :=
  noncommProd_insert_of_notMem _ _ _ _ hj

/-- The change of basis of one strip commutes with the product of others. -/
theorem commute_changeBasisAll {s : Finset ι} {j : ι} (hj : j ∉ s) :
    Commute (changeBasis (h j)) (changeBasisAll h hdist s) :=
  noncommProd_commute _ _ _ _ fun i hi =>
    commute_changeBasis (h j) (h i) (hdist.ne fun e => hj (e ▸ hi))

/-- **The product of the changes of basis is an involution.** -/
theorem changeBasisAll_mul_self (s : Finset ι) :
    changeBasisAll h hdist s * changeBasisAll h hdist s = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [changeBasisAll]
  | insert j s hj ih =>
    rw [changeBasisAll_insert h hdist hj]
    calc _ = changeBasis (h j) * (changeBasisAll h hdist s * changeBasis (h j)) *
          changeBasisAll h hdist s := by simp only [Matrix.mul_assoc]
      _ = changeBasis (h j) * changeBasis (h j) *
          (changeBasisAll h hdist s * changeBasisAll h hdist s) := by
        rw [← (commute_changeBasisAll h hdist hj).eq]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [changeBasis_mul_self, ih, Matrix.one_mul]

/-- An entry of the product joins generators with one point on the circle of any other strip. -/
theorem point_eq_of_changeBasisAll_ne_zero {s : Finset ι} {j : ι} (hj : j ∉ s) :
    ∀ {x y : Gen circ}, changeBasisAll h hdist s x y ≠ 0 → point (h j) y = point (h j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x y hxy
    rcases eq_or_ne x y with rfl | hne
    · rfl
    · simp [changeBasisAll, Matrix.one_apply_ne hne] at hxy
  | insert i s hi ih =>
    intro x y hxy
    rw [mem_insert, not_or] at hj
    rw [changeBasisAll_insert h hdist hi, Matrix.mul_apply] at hxy
    obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero hxy
    rw [mul_ne_zero_iff] at hz
    rw [ih hj.2 hz.2, point_eq_of_changeBasis_ne_zero (h i) (h j) (hdist.ne fun e => hj.1 e.symm)
      hz.1]

/-- **The differential is triangular at every strip**: in the basis changed at all strips of the
set, no generator of the first arc of one of them goes to one outside it. -/
theorem conjAll_apply_eq_zero (hB : IsBinary hc P) {s : Finset ι} {j : ι} (hj : j ∈ s)
    {x y : Gen circ} (hx : InFirstArc (h j) x) (hy : ¬ InFirstArc (h j) y) :
    (changeBasisAll h hdist s * countMatrix hc P * changeBasisAll h hdist s) x y = 0 := by
  classical
  obtain ⟨t, hjt, rfl⟩ : ∃ t, j ∉ t ∧ s = insert j t :=
    ⟨s.erase j, notMem_erase _ _, (insert_erase hj).symm⟩
  have e := changeBasisAll_insert h hdist hjt
  nth_rw 1 [e, (commute_changeBasisAll h hdist hjt).eq]
  rw [e, show changeBasisAll h hdist t * changeBasis (h j) * countMatrix hc P *
      (changeBasis (h j) * changeBasisAll h hdist t) =
    changeBasisAll h hdist t * (changeBasis (h j) * countMatrix hc P * changeBasis (h j)) *
      changeBasisAll h hdist t by simp only [Matrix.mul_assoc], Matrix.mul_apply]
  refine sum_eq_zero fun w _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_eq_zero fun z _ => ?_
  by_contra hne
  simp only [mul_ne_zero_iff] at hne
  have hz := point_eq_of_changeBasisAll_ne_zero h hdist hjt hne.1.1
  have hw := point_eq_of_changeBasisAll_ne_zero h hdist hjt hne.2
  refine hne.1.2 (conj_apply_eq_zero (h j) hB ?_ ?_)
  · simpa only [InFirstArc, hz] using hx
  · simpa only [InFirstArc, hw] using hy

end FloerAnalysis.Gadget
