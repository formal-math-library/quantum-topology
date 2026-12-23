import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Lemmas.Khovanov.ArcAlgebra.VerticalStack
import Canon.Lemmas.Khovanov.ArcAlgebra.VerticalUnit
import Canon.Lemmas.Tangle.ExampleCodes
import Canon.TemperleyLieb.Diagram.Sanity

/-!
# Tests for closures by crossingless matchings

The number of matchings is the Catalan number, the vertical flat tangle is the
identity of composition, its bimodule is the arc algebra, and the closures of small flat tangles have the circles of the pictures.
-/

namespace KhovanovArc.ClosureSanity

open TangleB

/-- `Bⁿ` has the Catalan number of elements. -/
theorem card_matching (n : ℕ) : Fintype.card (Matching n) = catalan n := by
  have h := TemperleyLiebB.Sanity.card_diagram 0 (2 * n)
  simp only [zero_add, even_two_mul, if_true, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at h
  exact h

/-- `Bⁿ` has `1`, `1`, `2`, `5` elements for `n = 0, 1, 2, 3`. -/
theorem card_matching_values :
    Fintype.card (Matching 0) = 1 ∧ Fintype.card (Matching 1) = 1 ∧
      Fintype.card (Matching 2) = 2 ∧ Fintype.card (Matching 3) = 5 := by
  simp [card_matching, catalan_zero, catalan_one, catalan_two, catalan_three]

/-- The matching of two points. -/
abbrev cupMatching : Matching 1 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 1, Sum.inr 0], by decide⟩

/-- The matching of four points by two arcs side by side. -/
abbrev sideMatching : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 1, Sum.inr 0, Sum.inr 3, Sum.inr 2], by decide⟩

/-- The matching of four points by two nested arcs. -/
abbrev nestMatching : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0], by decide⟩

/-- No matching joins the first point to the third, for then the arcs would cross. -/
theorem partner_zero_ne_two (a : Matching 2) : a.partner 0 ≠ 2 := by
  revert a; decide +kernel

/-- The arcs of the examples. -/
theorem partner_values :
    sideMatching.partner 0 = 1 ∧ sideMatching.partner 2 = 3 ∧
      nestMatching.partner 0 = 3 ∧ nestMatching.partner 1 = 2 := by
  decide

/-- The vertical flat tangle is the identity of composition: stacked above a code it gives that
code back, the arcs, the closed components and the strands in front, after renumbering the
crossings. -/
theorem vertical_stack_eq {a m : ℕ} (D : PD a (2 * m)) :
    (∀ x, dartOfVerticalStack D (((vertical m).stack D).edge x) =
        D.edge (dartOfVerticalStack D x)) ∧
      ((vertical m).stack D).loops = D.loops ∧
      ∀ k, ((vertical m).stack D).oddOver k = D.oddOver (Fin.cast (Nat.zero_add _) k) :=
  KhovanovArc.vertical_stack D

/-- The vertical flat tangle stacked below a code gives that code back. -/
theorem stack_vertical_eq {a n : ℕ} (D : PD (2 * n) a) :
    (∀ x, dartOfStackVertical D ((D.stack (vertical n)).edge x) =
        D.edge (dartOfStackVertical D x)) ∧
      (D.stack (vertical n)).loops = D.loops ∧
      ∀ k, (D.stack (vertical n)).oddOver k = D.oddOver (Fin.cast (Nat.add_zero _) k) :=
  KhovanovArc.stack_vertical D

/-- The bimodule of the vertical flat tangle is the arc algebra: the two actions are
multiplication and the degree pieces are those of the grading. -/
theorem exists_addEquiv_vertical (n : ℕ) :
    ∃ e : (resolutionBimodule (vertical n) (verticalState n)).carrier ≃+ ArcAlgebra n,
      (∀ (x : ArcAlgebra n) (v : (resolutionBimodule (vertical n) (verticalState n)).carrier),
        e (x • v) = x * e v) ∧
      (∀ (y : ArcAlgebra n) (v : (resolutionBimodule (vertical n) (verticalState n)).carrier),
        e (MulOpposite.op y • v) = e v * y) ∧
      ∀ (d : ℤ) (v : (resolutionBimodule (vertical n) (verticalState n)).carrier),
        v ∈ (resolutionBimodule (vertical n) (verticalState n)).deg d ↔
          e v ∈ ArcAlgebra.grading n d :=
  ⟨{ toFun := fun v => v
     invFun := fun v => v
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl },
    fun _ _ => rfl, fun y v => rightMul_vertical (m := n) v y, fun _ _ => Iff.rfl⟩

/-- Closing vertical segments by a matching and its own mirror image gives one circle for each
arc, two different matchings of four points give one circle. -/
theorem card_circle_vertical :
    Fintype.card (Circle (vertical 1) (fun k => k.elim0) cupMatching cupMatching) = 1 ∧
      Fintype.card (Circle (vertical 2) (fun k => k.elim0) sideMatching sideMatching) = 2 ∧
      Fintype.card (Circle (vertical 2) (fun k => k.elim0) nestMatching nestMatching) = 2 ∧
      Fintype.card (Circle (vertical 2) (fun k => k.elim0) sideMatching nestMatching) = 1 ∧
      Fintype.card (Circle (vertical 2) (fun k => k.elim0) nestMatching sideMatching) = 1 := by
  decide +kernel

/-- `W(a) a` consists of one circle for each of the `n` arcs of `a`. -/
theorem card_circle_self (n : ℕ) (a : Matching n) :
    Fintype.card (Circle (vertical n) (fun k => k.elim0) a a) = n := by
  let key : Point (vertical n) → Fin (2 * n) := Sum.elim
    (Sum.elim (fun x => x.1.elim0) fun p => min (Sum.elim id id p) (a.partner (Sum.elim id id p)))
    fun l => l.elim0
  have hinv : ∀ p q, Relation.EqvGen (Linked (vertical n) (closing (vertical n) (fun k => k.elim0) a a)) p q →
      key p = key q := by
    intro p q h
    induction h with
    | rel p q hpq =>
      rcases p with (x | i | i) | l <;> rcases q with (y | j | j) | l' <;>
        first
          | exact x.1.elim0 | exact y.1.elim0 | exact l.elim0 | exact l'.elim0 | skip
      all_goals rcases hpq with hpq | hpq
      all_goals simp [vertical, closing, TemperleyLiebB.idPartner] at hpq
      all_goals subst hpq
      all_goals simp [key, a.partner_partner, min_comm]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let S := {i : Fin (2 * n) // i < a.partner i}
  have hkey : ∀ i : Fin (2 * n), min i (a.partner i) < a.partner (min i (a.partner i)) := by
    intro i
    rcases lt_or_gt_of_ne (a.partner_ne i) with h | h
    · rw [min_eq_right h.le, a.partner_partner]; exact h
    · rw [min_eq_left h.le]; exact h
  have hmem : ∀ i : Fin (2 * n),
      Relation.EqvGen (Linked (vertical n) (closing (vertical n) (fun k => k.elim0) a a))
        (Sum.inl (Sum.inr (Sum.inl (min i (a.partner i))))) (Sum.inl (Sum.inr (Sum.inl i))) := by
    intro i
    rcases lt_or_gt_of_ne (a.partner_ne i) with h | h
    · rw [min_eq_right h.le]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
    · rw [min_eq_left h.le]
      exact Relation.EqvGen.refl _
  let e : Circle (vertical n) (fun k => k.elim0) a a ≃ S :=
    { toFun := Quotient.lift
        (fun p => (⟨key p, by
          rcases p with (x | i | i) | l
          · exact x.1.elim0
          · exact hkey i
          · exact hkey i
          · exact l.elim0⟩ : S))
        fun p q h => Subtype.ext (hinv p q h)
      invFun := fun i => Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl i.1)))
      left_inv := by
        refine Quotient.ind fun p => Quotient.sound ?_
        rcases p with (x | i | i) | l
        · exact x.1.elim0
        · exact hmem i
        · exact Relation.EqvGen.trans _ _ _ (hmem i) (Relation.EqvGen.rel _ _ (Or.inl rfl))
        · exact l.elim0
      right_inv := fun i => Subtype.ext (min_eq_left i.2.le) }
  have hS : Fintype.card S + Fintype.card S = 2 * n := by
    conv_rhs => rw [← Fintype.card_fin (2 * n)]
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := Sum.elim (fun i => i.1) fun i => a.partner i.1
        invFun := fun i => if h : i < a.partner i then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨a.partner i, by
            rw [a.partner_partner]
            exact lt_of_le_of_ne (not_lt.1 h) (a.partner_ne i)⟩
        left_inv := ?_
        right_inv := fun i => by by_cases h : i < a.partner i <;> simp [h, a.partner_partner] }
    rintro (i | i)
    · simp [i.2]
    · simp [a.partner_partner, i.2.le]
  rw [Fintype.card_congr e]
  omega

/-- The matching of no points. -/
abbrev emptyMatching : Matching 0 :=
  ⟨Sum.elim (fun i => i.elim0) (fun i => i.elim0), by decide⟩

/-- A flat `(1, 0)`-tangle, one arc with both ends on the top line, closes to one circle. -/
theorem card_circle_cup :
    Fintype.card (Circle (n := 0) (m := 1) PD.Example.cup (fun k => k.elim0) emptyMatching
      cupMatching) = 1 := by
  decide +kernel

/-- The two resolutions of a crossing, closed by the matching of two points at both ends: the
vertical one gives one circle, the horizontal one two. -/
theorem card_circle_crossing :
    Fintype.card (Circle (n := 1) (m := 1) (PD.Example.crossing true) (fun _ => false)
        cupMatching cupMatching) = 1 ∧
      Fintype.card (Circle (n := 1) (m := 1) (PD.Example.crossing true) (fun _ => true)
        cupMatching cupMatching) = 2 ∧
      Fintype.card (Circle (n := 1) (m := 1) (PD.Example.crossing false) (fun _ => false)
        cupMatching cupMatching) = 2 := by
  decide +kernel

/-- Closed components without crossings are circles, and a resolution of a link diagram has as
circles its closed curves. -/
theorem card_circle_closed :
    (∀ a c, Fintype.card (Circle (n := 0) (m := 0) (PD.Example.circles 3) (fun k => k.elim0)
        a c) = 3) ∧
      ∀ (s : PD.Example.hopf.State) (a c : Matching 0),
        Fintype.card (Circle (n := 0) (m := 0) PD.Example.hopf s a c) =
          PD.Example.hopf.numCircles s := by
  decide +kernel

end KhovanovArc.ClosureSanity
