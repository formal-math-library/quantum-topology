import Canon.GaussDiagram.Based
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for based Gauss diagrams

Counts of heads and of pairs, the signs, the diagrams with at most one arrow, the based diagram
of the trefoil, and the effect of moving the basepoint.
-/

namespace BasedGaussDiagram.Tests

/-- No point is its own partner: the pairs have two points. -/
theorem partner_ne (D : BasedGaussDiagram) (i : Fin (2 * D.arrows)) : D.partner i ≠ i := by
  intro h
  have h2 := D.isHead_partner i
  rw [h] at h2
  cases hb : D.isHead i <;> simp [hb] at h2

/-- Half of the points are heads: there are as many heads as arrows. -/
theorem card_isHead (D : BasedGaussDiagram) :
    (Finset.univ.filter fun i => D.isHead i = true).card = D.arrows := by
  have hbij : (Finset.univ.filter fun i => D.isHead i = true).card =
      (Finset.univ.filter fun i => ¬ D.isHead i = true).card := by
    refine Finset.card_bij (fun i _ => D.partner i) (fun i hi => ?_) (fun i _ j _ h => ?_)
      (fun j hj => ⟨D.partner j, ?_, D.partner_partner j⟩)
    · simpa [D.isHead_partner] using hi
    · rw [← D.partner_partner i, h, D.partner_partner]
    · simpa [D.isHead_partner] using hj
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * D.arrows))))
    (fun i => D.isHead i = true)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- The points fall into as many pairs `{i, partner i}` as there are arrows. -/
theorem card_pairs (D : BasedGaussDiagram) :
    (Finset.univ.image fun i => ({i, D.partner i} : Finset (Fin (2 * D.arrows)))).card =
      D.arrows := by
  classical
  refine Eq.trans ?_ (card_isHead D)
  have himage : (Finset.univ.image fun i => ({i, D.partner i} : Finset (Fin (2 * D.arrows)))) =
      (Finset.univ.filter fun i => D.isHead i = true).image
        fun i => ({i, D.partner i} : Finset (Fin (2 * D.arrows))) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      cases hb : D.isHead i
      · exact ⟨D.partner i, by simp [D.isHead_partner, hb],
          by rw [D.partner_partner, Finset.pair_comm]⟩
      · exact ⟨i, hb, rfl⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
  rw [himage]
  refine Finset.card_image_of_injOn fun i hi j hj h => ?_
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  have hmem : i ∈ ({j, D.partner j} : Finset (Fin (2 * D.arrows))) := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hmem with rfl | h2
  · rfl
  · rw [Finset.mem_singleton] at h2
    rw [h2, D.isHead_partner, hj] at hi
    exact absurd hi (by simp)

/-- Each sign is counted at both points of its pair: the sum of the signs over all points is twice
the sum over the heads, the writhe. -/
theorem sum_sign (D : BasedGaussDiagram) :
    ∑ i, (D.sign i : ℤ) = 2 * ∑ i ∈ Finset.univ.filter (fun i => D.isHead i = true), (D.sign i : ℤ) := by
  have hbij : ∑ i ∈ Finset.univ.filter (fun i => ¬ D.isHead i = true), (D.sign i : ℤ) =
      ∑ i ∈ Finset.univ.filter (fun i => D.isHead i = true), (D.sign i : ℤ) := by
    refine Finset.sum_bij (fun i _ => D.partner i) (fun i hi => ?_) (fun i _ j _ h => ?_)
      (fun j hj => ⟨D.partner j, ?_, D.partner_partner j⟩) (fun i _ => by rw [D.sign_partner])
    · simpa [D.isHead_partner] using hi
    · rw [← D.partner_partner i, h, D.partner_partner]
    · simpa [D.isHead_partner] using hj
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => D.isHead i = true), hbij]
  ring

/-- The diagram with no arrow: the circle with its basepoint. -/
def empty : BasedGaussDiagram where
  arrows := 0
  partner := id
  isHead := fun i => i.elim0
  sign := fun _ => 1
  partner_partner _ := rfl
  isHead_partner i := i.elim0
  sign_partner _ := rfl

/-- There is only one based Gauss diagram without arrows. -/
theorem eq_empty_of_arrows_eq_zero (D : BasedGaussDiagram) (h : D.arrows = 0) : D = empty := by
  obtain ⟨n, p, b, s, hp, hb, hs⟩ := D
  subst h
  simp only [empty, mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun i => i.elim0, funext fun i => i.elim0, funext fun i => i.elim0⟩

/-- The diagram with one arrow of sign `s`: its head comes first after the basepoint if `h` is
true, its tail if `h` is false. -/
def oneArrow (h : Bool) (s : ℤˣ) : BasedGaussDiagram where
  arrows := 1
  partner := ![1, 0]
  isHead := ![h, !h]
  sign := fun _ => s
  partner_partner i := by fin_cases i <;> rfl
  isHead_partner i := by fin_cases i <;> simp
  sign_partner _ := rfl

/-- The four diagrams with one arrow are distinct. -/
theorem oneArrow_injective : Function.Injective fun p : Bool × ℤˣ => oneArrow p.1 p.2 := by
  rintro ⟨h, s⟩ ⟨h', s'⟩ heq
  simp only [oneArrow, mk.injEq, heq_eq_eq, true_and] at heq
  exact Prod.ext (by simpa using congrFun heq.1 0) (congrFun heq.2 0)

/-- Every based Gauss diagram with one arrow is one of these four. -/
theorem exists_eq_oneArrow (D : BasedGaussDiagram) (h : D.arrows = 1) :
    ∃ b s, D = oneArrow b s := by
  obtain ⟨n, p, b, s, hp, hb, hs⟩ := D
  subst h
  have h0 : p 0 = 1 := by
    have h1 := partner_ne ⟨1, p, b, s, hp, hb, hs⟩ 0
    have h2 : ∀ x : Fin (2 * 1), x ≠ 0 → x = 1 := by decide
    exact h2 _ h1
  have h1 : p 1 = 0 := by rw [← h0, hp]
  refine ⟨b 0, s 0, ?_⟩
  simp only [oneArrow, mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · fin_cases i
    · exact h0
    · exact h1
  · fin_cases i
    · rfl
    · have := hb 0
      rw [h0] at this
      exact this
  · fin_cases i
    · rfl
    · have := hs 0
      rw [h0] at this
      exact this

/-- The based Gauss diagram of the trefoil with the Gauss code `O1 U2 O3 U1 O2 U3`: three arrows
of sign `+1`, the point `i` paired with `i + 3`, heads at the under-passes `1, 3, 5`. -/
def trefoil : BasedGaussDiagram where
  arrows := 3
  partner := fun i => i + 3
  isHead := fun i => decide (i.val % 2 = 1)
  sign := fun _ => 1
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner _ := rfl

/-- In the trefoil diagram the point `i` is paired with the point `i + 3`: between the two ends
of an arrow lie two points, one of each other arrow, so every two arrows cross. -/
theorem trefoil_partner (i : Fin 6) : trefoil.partner i = (i + 3 : Fin 6) :=
  rfl

/-- The writhe of the trefoil diagram is `3`. -/
theorem trefoil_writhe :
    ∑ i ∈ Finset.univ.filter (fun i => trefoil.isHead i = true), (trefoil.sign i : ℤ) = 3 := by
  decide

/-- The diagram seen from a basepoint moved forward past the first point: the point `j` of the new
diagram is the point `j + 1` of the old one, and the old first point becomes the last. -/
def rotate (D : BasedGaussDiagram) : BasedGaussDiagram where
  arrows := D.arrows
  partner := fun j => (finRotate _).symm (D.partner (finRotate _ j))
  isHead := fun j => D.isHead (finRotate _ j)
  sign := fun j => D.sign (finRotate _ j)
  partner_partner j := by
    rw [Equiv.apply_symm_apply, D.partner_partner, Equiv.symm_apply_apply]
  isHead_partner j := by rw [Equiv.apply_symm_apply, D.isHead_partner]
  sign_partner j := by rw [Equiv.apply_symm_apply, D.sign_partner]

/-- Moving the basepoint past one end of the only arrow exchanges the two based diagrams of the
Gauss diagram with one arrow: the basepoint is part of the structure. -/
theorem rotate_oneArrow (h : Bool) (s : ℤˣ) : rotate (oneArrow h s) = oneArrow (!h) s := by
  simp only [rotate, oneArrow, mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun i => ?_, funext fun i => ?_, trivial⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> cases h <;> rfl

/-- Whether the first point met from the basepoint is a head. -/
def headFirst (D : BasedGaussDiagram) : Bool :=
  if h : 0 < 2 * D.arrows then D.isHead ⟨0, h⟩ else false

/-- The based diagram of the trefoil changes when the basepoint moves past one point, and comes
back after two: the diagram has a rotation of order three. -/
theorem rotate_trefoil : rotate trefoil ≠ trefoil ∧ rotate (rotate trefoil) = trefoil := by
  constructor
  · intro h
    have h0 := congrArg headFirst h
    revert h0
    decide
  · simp only [rotate, trefoil, mk.injEq, heq_eq_eq, true_and]
    refine ⟨?_, ?_⟩ <;> decide

end BasedGaussDiagram.Tests
