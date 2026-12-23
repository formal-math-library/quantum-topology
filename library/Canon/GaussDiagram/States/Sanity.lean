import Canon.GaussDiagram.States
import Canon.GaussDiagram.Reidemeister.Sanity
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.GaussDiagram.Symmetry
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Logic.Equiv.Bool

/-!
# Tests for the states of a Gauss diagram

The number of states, the values of the weight on the two extreme states, the table of the source
for the left trefoil and the value of its state sum, values on other small diagrams, the
comparison of the count of closed curves with the abstract count of closed curves of two pairings,
and the behaviour of the weight and of the count under reversing the circles, under the mirror
image and under a renumbering of the circles and of the arrows.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- A Gauss diagram with `n` arrows has `2 ^ n` states. -/
theorem card_state (D : GaussDiagramB n) : Fintype.card D.State = 2 ^ D.arrows := by
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin]

/-- The signs of the arrows form a state, and its weight is the number of arrows. -/
theorem stateWeight_sign (D : GaussDiagramB n) : D.stateWeight D.sign = D.arrows := by
  have h : ∀ u : ℤˣ, (u : ℤ) * (u : ℤ) = 1 := by decide
  simp [stateWeight, h]

/-- The state that is `1` on every arrow has the writhe as its weight. -/
theorem stateWeight_one (D : GaussDiagramB n) : D.stateWeight (fun _ => 1) = D.writhe := by
  simp [stateWeight, writhe]

/-- Changing the value of a state on every arrow changes the sign of the weight. -/
theorem stateWeight_neg (D : GaussDiagramB n) (s : D.State) :
    D.stateWeight (fun c => -s c) = -D.stateWeight s := by
  simp [stateWeight, Finset.sum_neg_distrib]

/-- The weight of a state lies between minus the number of arrows and the number of arrows. -/
theorem abs_stateWeight_le (D : GaussDiagramB n) (s : D.State) :
    |D.stateWeight s| ≤ D.arrows := by
  have h : ∀ u v : ℤˣ, |(u : ℤ) * (v : ℤ)| = 1 := by decide
  calc |D.stateWeight s| ≤ ∑ c, |(s c : ℤ) * (D.sign c : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = D.arrows := by simp [h]

/-- The weight of a state has the parity of the number of arrows. -/
theorem stateWeight_emod_two (D : GaussDiagramB n) (s : D.State) :
    D.stateWeight s % 2 = (D.arrows : ℤ) % 2 := by
  have h : ∀ u v : ℤˣ, ((u : ℤ) * (v : ℤ)) % 2 = 1 % 2 := by decide
  have key : (D.stateWeight s - D.arrows) % 2 = 0 := by
    have e : D.stateWeight s - D.arrows = ∑ c, ((s c : ℤ) * (D.sign c : ℤ) - 1) := by
      simp [stateWeight, Finset.sum_sub_distrib]
    rw [e]
    apply Int.emod_eq_zero_of_dvd
    apply Finset.dvd_sum
    intro c _
    have h2 : ∀ u v : ℤˣ, (2 : ℤ) ∣ (u : ℤ) * (v : ℤ) - 1 := by decide
    exact h2 _ _
  omega

/-- The arcs join sides in pairs. -/
theorem arcPerm_arcPerm (D : GaussDiagramB n) (x : (Fin D.arrows × Bool) × Bool) :
    D.arcPerm (D.arcPerm x) = x := by
  obtain ⟨e, b⟩ := x
  cases b <;> simp [arcPerm]

/-- An arc joins a side after an end to a side before an end, so no side to itself. -/
theorem arcPerm_ne (D : GaussDiagramB n) (x : (Fin D.arrows × Bool) × Bool) :
    D.arcPerm x ≠ x := by
  obtain ⟨e, b⟩ := x
  cases b <;> simp [arcPerm]

/-- The strands of the doubled chords join sides in pairs. -/
theorem doublePerm_doublePerm (D : GaussDiagramB n) (s : D.State)
    (x : (Fin D.arrows × Bool) × Bool) : D.doublePerm s (D.doublePerm s x) = x := by
  obtain ⟨⟨c, b⟩, b'⟩ := x
  by_cases h : s c = 1 <;> simp [doublePerm, h]

/-- A strand of a doubled chord joins sides of the two different ends of its arrow. -/
theorem doublePerm_ne (D : GaussDiagramB n) (s : D.State) (x : (Fin D.arrows × Bool) × Bool) :
    D.doublePerm s x ≠ x := by
  obtain ⟨⟨c, b⟩, b'⟩ := x
  intro h
  have := congrArg (fun y : (Fin D.arrows × Bool) × Bool => y.1.2) h
  simp [doublePerm] at this

/-- The strands of a doubled chord stay at the ends of that chord. -/
theorem doublePerm_arrow (D : GaussDiagramB n) (s : D.State) (x : (Fin D.arrows × Bool) × Bool) :
    (D.doublePerm s x).1 = (x.1.1, !x.1.2) := rfl

/-- Where the state is `1`, a strand joins a side before an end to a side after the other end. -/
theorem doublePerm_of_eq_one (D : GaussDiagramB n) (s : D.State)
    (x : (Fin D.arrows × Bool) × Bool) (h : s x.1.1 = 1) : (D.doublePerm s x).2 = !x.2 := by
  simp [doublePerm, h]

/-- Where the state is `-1`, a strand joins two sides before ends or two sides after ends. -/
theorem doublePerm_of_eq_neg_one (D : GaussDiagramB n) (s : D.State)
    (x : (Fin D.arrows × Bool) × Bool) (h : s x.1.1 = -1) : (D.doublePerm s x).2 = x.2 := by
  have h' : s x.1.1 ≠ 1 := by rw [h]; decide
  simp [doublePerm, h']

/-- The count of closed curves through cycles of a permutation agrees with the number of closed
curves that the arcs and the strands of the doubled chords form, in the sense of
`StateCircles.numCircles`, together with the circles without arrow ends. -/
theorem stateCircles_eq_numCircles (D : GaussDiagramB n) (s : D.State) :
    D.stateCircles s = StateCircles.numCircles D.arcPerm (D.doublePerm s) +
      (Finset.univ.filter fun i => (D.circle i).length = 0).card := by
  have h := Diagram.numCycles_mul_eq (α := D.arcPerm) (τ := D.doublePerm s) D.arcPerm_arcPerm
    D.arcPerm_ne (D.doublePerm_doublePerm s) (D.doublePerm_ne s)
  unfold stateCircles
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- The doubling of the chords does not look at the signs of the arrows. -/
theorem stateCircles_sign_irrelevant (D : GaussDiagramB n) (f : Fin D.arrows → ℤˣ)
    (s : Fin D.arrows → ℤˣ) :
    stateCircles { D with sign := f } s = D.stateCircles s := rfl

/-- The circle without arrows stays one closed curve. -/
theorem stateCircles_unknotDiagram :
    ∀ s : unknotDiagram.State, unknotDiagram.stateCircles s = 1 := by
  decide

/-- The diagram without circles gives no curve. -/
theorem stateCircles_emptyDiagram :
    ∀ s : emptyDiagram.State, emptyDiagram.stateCircles s = 0 := by
  decide

/-- Doubling the single chord of a curl by the value `1` cuts the circle into two closed curves,
and doubling it by the value `-1` leaves one closed curve. -/
theorem stateCircles_kinkDiagram : ∀ (σ : ℤˣ) (s : (kinkDiagram σ).State),
    (kinkDiagram σ).stateCircles s = if s 0 = 1 then 2 else 1 := by
  decide

/-- The table of the source for the left trefoil, whose three arrows are negative: the state
with value `1` everywhere gives two closed curves, the states with one value `-1` give one, the
states with two values `-1` give two, and the state with value `-1` everywhere gives three. -/
theorem stateCircles_trefoilDiagram : ∀ s : (trefoilDiagram (-1)).State,
    (trefoilDiagram (-1)).stateCircles s =
      if (Finset.univ.filter fun c => s c = -1).card = 0 then 2
      else if (Finset.univ.filter fun c => s c = -1).card = 1 then 1
      else if (Finset.univ.filter fun c => s c = -1).card = 2 then 2 else 3 := by
  decide

/-- The weights in the table of the source for the left trefoil: `-3`, `-1`, `1`, `3` according
to the number of arrows on which the state is `-1`. -/
theorem stateWeight_trefoilDiagram : ∀ s : (trefoilDiagram (-1)).State,
    (trefoilDiagram (-1)).stateWeight s =
      2 * ((Finset.univ.filter fun c => s c = -1).card : ℤ) - 3 := by
  decide

/-- The writhe of the left trefoil diagram of the source. -/
theorem writhe_trefoilDiagram : (trefoilDiagram (-1)).writhe = -3 := by decide

/-- The value that the source computes from its table for the left trefoil: the sum over the
eight states of `T ^ (-p s) * (-T ^ (-2) - T ^ 2) ^ (|s| - 1)`, multiplied by
`(-1) ^ w * T ^ (3 * w)` with the writhe `w = -3`, is `T ^ (-4) + T ^ (-12) - T ^ (-16)`; with
`T = t ^ (1 / 4)` this is `t⁻¹ + t⁻³ - t⁻⁴`. -/
theorem stateSum_trefoilDiagram :
    (((-1 : ℤˣ) ^ (trefoilDiagram (-1)).writhe : ℤˣ) : ℤ) •
        (LaurentPolynomial.T (3 * (trefoilDiagram (-1)).writhe) *
          ∑ s : (trefoilDiagram (-1)).State,
            LaurentPolynomial.T (-(trefoilDiagram (-1)).stateWeight s) *
              (-LaurentPolynomial.T (-2) - LaurentPolynomial.T 2) ^
                ((trefoilDiagram (-1)).stateCircles s - 1)) =
      (LaurentPolynomial.T (-4) + LaurentPolynomial.T (-12) - LaurentPolynomial.T (-16) :
        LaurentPolynomial ℤ) := by
  have hsum : ∀ F : ℕ → LaurentPolynomial ℤ,
      ∑ s : (trefoilDiagram (-1)).State, F (Finset.univ.filter fun c => s c = -1).card =
        F 0 + 3 • F 1 + 3 • F 2 + F 3 := by
    intro F
    rw [Finset.sum_comp F
      (fun s : (trefoilDiagram (-1)).State => (Finset.univ.filter fun c => s c = -1).card)]
    have himg : Finset.univ.image (fun s : (trefoilDiagram (-1)).State =>
        (Finset.univ.filter fun c => s c = -1).card) = {0, 1, 2, 3} := by decide
    have h0 : (Finset.univ.filter fun s : (trefoilDiagram (-1)).State =>
        (Finset.univ.filter fun c => s c = -1).card = 0).card = 1 := by decide
    have h1 : (Finset.univ.filter fun s : (trefoilDiagram (-1)).State =>
        (Finset.univ.filter fun c => s c = -1).card = 1).card = 3 := by decide
    have h2 : (Finset.univ.filter fun s : (trefoilDiagram (-1)).State =>
        (Finset.univ.filter fun c => s c = -1).card = 2).card = 3 := by decide
    have h3 : (Finset.univ.filter fun s : (trefoilDiagram (-1)).State =>
        (Finset.univ.filter fun c => s c = -1).card = 3).card = 1 := by decide
    rw [himg, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2, h3, one_smul, one_smul]
    abel
  have key := hsum fun k => LaurentPolynomial.T (-(2 * (k : ℤ) - 3)) *
    (-LaurentPolynomial.T (-2) - LaurentPolynomial.T 2) ^
      ((if k = 0 then 2 else if k = 1 then 1 else if k = 2 then 2 else 3) - 1)
  simp only [stateCircles_trefoilDiagram, stateWeight_trefoilDiagram, writhe_trefoilDiagram]
  rw [key]
  have hu : (((-1 : ℤˣ) ^ (-3 : ℤ) : ℤˣ) : ℤ) = -1 := by decide
  rw [hu]
  norm_num
  simp only [sq, neg_mul, mul_neg, sub_mul, mul_sub, add_mul, mul_assoc,
    ← LaurentPolynomial.T_add]
  norm_num
  ring

/-- The state with value `1` everywhere gives the Seifert circles: three for the standard diagram
of the figure-eight knot. -/
theorem stateCircles_figureEightDiagram_one :
    figureEightDiagram.stateCircles (fun _ => 1) = 3 := by
  decide

/-- For the figure-eight knot the state equal to the signs and the opposite state both give three
closed curves. -/
theorem stateCircles_figureEightDiagram_sign :
    figureEightDiagram.stateCircles figureEightDiagram.sign = 3 ∧
      figureEightDiagram.stateCircles (fun c => -figureEightDiagram.sign c) = 3 := by
  decide

/-- On the Hopf link, a diagram with two circles: two closed curves when the state takes the same
value on the two arrows, one otherwise. -/
theorem stateCircles_hopfDiagram : ∀ s : (hopfDiagram 1).State,
    (hopfDiagram 1).stateCircles s = if s 0 = s 1 then 2 else 1 := by
  decide

/-- Not every state gives the same number of closed curves. -/
theorem stateCircles_not_constant :
    ¬ ∀ s s' : (trefoilDiagram (-1)).State,
      (trefoilDiagram (-1)).stateCircles s = (trefoilDiagram (-1)).stateCircles s' := by
  decide

/-- A diagram with at least one circle gives at least one closed curve, for every state, so the
exponent `|s| - 1` of the state sum is never cut off. -/
theorem stateCircles_pos (G : GaussDiagramB n) (hn : 0 < n) (s : G.State) :
    0 < G.stateCircles s := by
  rw [stateCircles_eq_numCircles]
  by_cases h : (G.circle ⟨0, hn⟩).length = 0
  · refine Nat.add_pos_right _ (Finset.card_pos.mpr ⟨⟨0, hn⟩, ?_⟩)
    simp [h]
  · refine Nat.add_pos_left ?_ _
    have hne : Nonempty ((Fin G.arrows × Bool) × Bool) := by
      revert h
      generalize G.circle ⟨0, hn⟩ = c
      induction c using Quotient.inductionOn' with
      | h l =>
        intro h
        cases l with
        | nil => exact absurd rfl h
        | cons a _ => exact ⟨(a, false)⟩
    have : Nonempty (Quotient (StateCircles.circleSetoid G.arcPerm (G.doublePerm s))) :=
      hne.map (Quotient.mk _)
    exact Nat.card_pos

/-! ### Reversing the circles and the mirror image -/

/-- On the reversed diagram the successor of an end is its predecessor on the diagram. -/
theorem next_reverse (G : GaussDiagramB n) (e : Fin G.arrows × Bool) :
    G.reverse.next e = G.next.symm e := by
  obtain ⟨i, hi⟩ := G.exists_mem_circle e
  have hi' : e ∈ G.reverse.circle i := Cycle.mem_reverse_iff.mpr hi
  have h0 : G.reverse.next e = (G.reverse.circle i).next (G.reverse.nodup i) e hi' :=
    G.reverse.next_apply_of_mem hi'
  have h1 : (G.reverse.circle i).next (G.reverse.nodup i) e hi' =
      (G.circle i).prev (G.nodup i) e hi :=
    Cycle.next_reverse_eq_prev (G.circle i) (G.nodup i) e hi
  have h2 : G.next ((G.circle i).prev (G.nodup i) e hi) = e := by
    rw [G.next_apply_of_mem (Cycle.prev_mem _ _ _ _), Cycle.next_prev]
  exact (h0.trans h1).trans ((Equiv.eq_symm_apply _).mpr h2)

/-- The number of closed curves of a doubling does not depend on the direction in which the
circles are run through: the reversed diagram gives the same number for every state. -/
theorem stateCircles_reverse (G : GaussDiagramB n) (s : G.State) :
    G.reverse.stateCircles s = G.stateCircles s := by
  have h1 : ∀ x : Fin G.arrows × Bool, G.reverse.next x = G.next.symm x := G.next_reverse
  have h2 : ∀ x : Fin G.arrows × Bool, G.reverse.next.symm x = G.next x := fun x =>
    (Equiv.symm_apply_eq _).mpr ((h1 (G.next x)).trans (Equiv.symm_apply_apply _ _)).symm
  have hc : Diagram.numCycles (G.doublePerm s * G.arcPerm) =
      Diagram.numCycles (G.reverse.doublePerm s * G.reverse.arcPerm) := by
    refine Diagram.numCycles_eq_of_conj (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot)
      (G.doublePerm s * G.arcPerm) (G.reverse.doublePerm s * G.reverse.arcPerm) ?_
    rintro ⟨e, b⟩
    cases b
    · show G.reverse.doublePerm s (G.reverse.arcPerm (e, true)) =
        Equiv.prodCongr (Equiv.refl _) Equiv.boolNot (G.doublePerm s (G.arcPerm (e, false)))
      have : G.reverse.arcPerm (e, true) = (G.next.symm e, false) :=
        congrArg (fun x => (x, false)) (h1 e)
      rw [this]
      show _ = Equiv.prodCongr (Equiv.refl _) Equiv.boolNot (G.doublePerm s (G.next.symm e, true))
      simp only [doublePerm, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
        Equiv.boolNot, Function.Involutive.coe_toPerm]
      split_ifs <;> rfl
    · show G.reverse.doublePerm s (G.reverse.arcPerm (e, false)) =
        Equiv.prodCongr (Equiv.refl _) Equiv.boolNot (G.doublePerm s (G.arcPerm (e, true)))
      have : G.reverse.arcPerm (e, false) = (G.next e, true) :=
        congrArg (fun x => (x, true)) (h2 e)
      rw [this]
      show _ = Equiv.prodCongr (Equiv.refl _) Equiv.boolNot (G.doublePerm s (G.next e, false))
      simp only [doublePerm, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
        Equiv.boolNot, Function.Involutive.coe_toPerm]
      split_ifs <;> rfl
  have hl : (Finset.univ.filter fun i => (G.reverse.circle i).length = 0) =
      Finset.univ.filter fun i => (G.circle i).length = 0 := by
    ext i
    simp [reverse]
  unfold stateCircles
  rw [← hc, hl]

/-- The cyclic successor in the image of a list without repetition under an injective map is the
image of the cyclic successor. -/
theorem list_next_map {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) (hl : l.Nodup) (x : α) (hx : x ∈ l) :
    (l.map f).next (f x) (List.mem_map_of_mem hx) = f (l.next x hx) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < (l.map f).length := by simpa using hk
  have h1 : f l[k] = (l.map f)[k] := by simp
  have h2 := List.next_getElem (l.map f) (hl.map hf) k hk'
  have h3 := List.next_getElem l hl k hk
  simp only [h1] at h2 ⊢
  rw [h2, h3]
  simp

/-- On the mirror image the successor of the other end of an arrow is the other end of the
successor. -/
theorem next_mirror (G : GaussDiagramB n) (e : Fin G.arrows × Bool) :
    G.mirror.next (otherEnd e) = otherEnd (G.next e) := by
  obtain ⟨i, hi⟩ := G.exists_mem_circle e
  have hi' : otherEnd e ∈ G.mirror.circle i :=
    (mem_map_otherEnd (G.circle i) (otherEnd e)).mpr (by rwa [otherEnd_otherEnd])
  have h0 : G.mirror.next (otherEnd e) =
      (G.mirror.circle i).next (G.mirror.nodup i) (otherEnd e) hi' :=
    G.mirror.next_apply_of_mem hi'
  have h1 : G.next e = (G.circle i).next (G.nodup i) e hi := G.next_apply_of_mem hi
  refine h0.trans ?_
  rw [h1]
  have key : ∀ (c : Cycle (Fin G.arrows × Bool)) (hc : c.Nodup) (hc' : (c.map otherEnd).Nodup)
      (he : e ∈ c) (he' : otherEnd e ∈ c.map otherEnd),
      (c.map otherEnd).next hc' (otherEnd e) he' = otherEnd (c.next hc e he) := by
    intro c
    induction c using Quotient.inductionOn' with
    | h l =>
      intro hc hc' he he'
      exact list_next_map otherEnd_injective l hc e he
  exact key (G.circle i) (G.nodup i) (G.mirror.nodup i) hi hi'

/-- The doubling does not look at which end of a chord is the head of its arrow: the mirror image,
in which every arrow is reversed, gives the same number of closed curves for every state. -/
theorem stateCircles_mirror (G : GaussDiagramB n) (s : G.State) :
    G.mirror.stateCircles s = G.stateCircles s := by
  have h1 : ∀ x : Fin G.arrows × Bool, G.mirror.next (otherEnd x) = otherEnd (G.next x) :=
    G.next_mirror
  have h2 : ∀ x : Fin G.arrows × Bool,
      G.mirror.next.symm (otherEnd x) = otherEnd (G.next.symm x) := fun x =>
    (Equiv.symm_apply_eq _).mpr
      ((h1 (G.next.symm x)).trans (congrArg otherEnd (Equiv.apply_symm_apply _ _))).symm
  have hc : Diagram.numCycles (G.doublePerm s * G.arcPerm) =
      Diagram.numCycles (G.mirror.doublePerm s * G.mirror.arcPerm) := by
    refine Diagram.numCycles_eq_of_conj
      (Equiv.prodCongr (Function.Involutive.toPerm otherEnd otherEnd_otherEnd) (Equiv.refl _))
      (G.doublePerm s * G.arcPerm) (G.mirror.doublePerm s * G.mirror.arcPerm) ?_
    rintro ⟨e, b⟩
    cases b
    · show G.mirror.doublePerm s (G.mirror.arcPerm (otherEnd e, false)) =
        Equiv.prodCongr (Function.Involutive.toPerm otherEnd otherEnd_otherEnd) (Equiv.refl _)
          (G.doublePerm s (G.arcPerm (e, false)))
      have : G.mirror.arcPerm (otherEnd e, false) = (otherEnd (G.next.symm e), true) :=
        congrArg (fun x => (x, true)) (h2 e)
      rw [this]
      show _ = Equiv.prodCongr (Function.Involutive.toPerm otherEnd otherEnd_otherEnd)
        (Equiv.refl _) (G.doublePerm s (G.next.symm e, true))
      rfl
    · show G.mirror.doublePerm s (G.mirror.arcPerm (otherEnd e, true)) =
        Equiv.prodCongr (Function.Involutive.toPerm otherEnd otherEnd_otherEnd) (Equiv.refl _)
          (G.doublePerm s (G.arcPerm (e, true)))
      have : G.mirror.arcPerm (otherEnd e, true) = (otherEnd (G.next e), false) :=
        congrArg (fun x => (x, false)) (h1 e)
      rw [this]
      show _ = Equiv.prodCongr (Function.Involutive.toPerm otherEnd otherEnd_otherEnd)
        (Equiv.refl _) (G.doublePerm s (G.next e, false))
      rfl
  have hl : (Finset.univ.filter fun i => (G.mirror.circle i).length = 0) =
      Finset.univ.filter fun i => (G.circle i).length = 0 := by
    ext i
    have : (G.mirror.circle i).length = (G.circle i).length := by
      show ((G.circle i).map otherEnd).length = (G.circle i).length
      obtain ⟨l, hl⟩ := exists_list_eq_cycle (G.circle i)
      rw [hl, Cycle.map_coe, Cycle.length_coe, Cycle.length_coe, List.length_map]
    simp [this]
  unfold stateCircles
  rw [← hc, hl]

/-- The mirror image changes the sign of the weight of every state. -/
theorem stateWeight_mirror (G : GaussDiagramB n) (s : G.State) :
    G.mirror.stateWeight s = -G.stateWeight s := by
  show ∑ c : Fin G.arrows, (s c : ℤ) * ((-G.sign c : ℤˣ) : ℤ) =
    -∑ c : Fin G.arrows, (s c : ℤ) * (G.sign c : ℤ)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by rw [Units.val_neg, mul_neg]

/-! ### Renumbering the circles and the arrows -/

/-- A renumbering of the circles and of the arrows carries the successor of an end to the
successor of its image. -/
theorem next_map_of_circle_map {D D' : GaussDiagramB n} (ρ : Equiv.Perm (Fin n))
    (σ : Fin D.arrows ≃ Fin D'.arrows)
    (hc : ∀ i, (D.circle i).map (Prod.map σ id) = D'.circle (ρ i))
    (e : Fin D.arrows × Bool) :
    D'.next (Prod.map σ id e) = Prod.map σ id (D.next e) := by
  obtain ⟨i, hi⟩ := D.exists_mem_circle e
  have hinj : Function.Injective (Prod.map σ (id : Bool → Bool)) :=
    Function.Injective.prodMap σ.injective Function.injective_id
  have hi' : Prod.map σ id e ∈ D'.circle (ρ i) := by
    rw [← hc i]
    exact Cycle.mem_map.mpr ⟨e, hi, rfl⟩
  rw [D'.next_apply_of_mem hi', D.next_apply_of_mem hi]
  have key : ∀ (c : Cycle (Fin D.arrows × Bool)) (c' : Cycle (Fin D'.arrows × Bool)),
      c.map (Prod.map σ id) = c' → ∀ (hn : c.Nodup) (hn' : c'.Nodup) (he : e ∈ c)
      (he' : Prod.map σ id e ∈ c'), c'.next hn' (Prod.map σ id e) he' =
        Prod.map σ id (c.next hn e he) := by
    intro c c' hcc
    subst hcc
    induction c using Quotient.inductionOn' with
    | h l =>
      intro hn hn' he he'
      exact list_next_map hinj l hn e he
  exact key (D.circle i) (D'.circle (ρ i)) (hc i) (D.nodup i) (D'.nodup (ρ i)) hi hi'

/-- The weight of a state does not depend on the numbering of the arrows: a bijection between
the arrows of two diagrams that keeps the signs carries each state of the second diagram to a
state of the first with the same weight. -/
theorem stateWeight_comp_of_sign_eq {D D' : GaussDiagramB n} (σ : Fin D.arrows ≃ Fin D'.arrows)
    (hs : ∀ a, D.sign a = D'.sign (σ a)) (s : D'.State) :
    D.stateWeight (fun a => s (σ a)) = D'.stateWeight s := by
  unfold stateWeight
  exact Fintype.sum_equiv σ _ _ fun a => by rw [hs a]

/-- The number of closed curves of a doubling does not depend on the numbering of the circles
and of the arrows: if a permutation `ρ` of the circles and a bijection `σ` between the arrows
carry the cyclic words of `D` to those of `D'`, then a state of `D'` and the state of `D` that it
induces through `σ` give the same number of closed curves. -/
theorem stateCircles_comp_of_circle_map {D D' : GaussDiagramB n} (ρ : Equiv.Perm (Fin n))
    (σ : Fin D.arrows ≃ Fin D'.arrows)
    (hc : ∀ i, (D.circle i).map (Prod.map σ id) = D'.circle (ρ i)) (s : D'.State) :
    D.stateCircles (fun a => s (σ a)) = D'.stateCircles s := by
  have h1 : ∀ x : Fin D.arrows × Bool, D'.next (Prod.map σ id x) = Prod.map σ id (D.next x) :=
    next_map_of_circle_map ρ σ hc
  have h2 : ∀ x : Fin D.arrows × Bool,
      D'.next.symm (Prod.map σ id x) = Prod.map σ id (D.next.symm x) := fun x =>
    (Equiv.symm_apply_eq _).mpr
      ((h1 (D.next.symm x)).trans (congrArg (Prod.map σ id) (Equiv.apply_symm_apply _ _))).symm
  have hcyc : Diagram.numCycles (D.doublePerm (fun a => s (σ a)) * D.arcPerm) =
      Diagram.numCycles (D'.doublePerm s * D'.arcPerm) := by
    refine Diagram.numCycles_eq_of_conj
      (Equiv.prodCongr (Equiv.prodCongr σ (Equiv.refl Bool)) (Equiv.refl Bool))
      (D.doublePerm (fun a => s (σ a)) * D.arcPerm) (D'.doublePerm s * D'.arcPerm) ?_
    rintro ⟨e, b⟩
    cases b
    · show D'.doublePerm s (D'.arcPerm (Prod.map σ id e, false)) =
        Equiv.prodCongr (Equiv.prodCongr σ (Equiv.refl Bool)) (Equiv.refl Bool)
          (D.doublePerm (fun a => s (σ a)) (D.arcPerm (e, false)))
      have : D'.arcPerm (Prod.map σ id e, false) = (Prod.map σ id (D.next.symm e), true) :=
        congrArg (fun x => (x, true)) (h2 e)
      rw [this]
      show _ = Equiv.prodCongr (Equiv.prodCongr σ (Equiv.refl Bool)) (Equiv.refl Bool)
        (D.doublePerm (fun a => s (σ a)) (D.next.symm e, true))
      rfl
    · show D'.doublePerm s (D'.arcPerm (Prod.map σ id e, true)) =
        Equiv.prodCongr (Equiv.prodCongr σ (Equiv.refl Bool)) (Equiv.refl Bool)
          (D.doublePerm (fun a => s (σ a)) (D.arcPerm (e, true)))
      have : D'.arcPerm (Prod.map σ id e, true) = (Prod.map σ id (D.next e), false) :=
        congrArg (fun x => (x, false)) (h1 e)
      rw [this]
      show _ = Equiv.prodCongr (Equiv.prodCongr σ (Equiv.refl Bool)) (Equiv.refl Bool)
        (D.doublePerm (fun a => s (σ a)) (D.next e, false))
      rfl
  have hlen : ∀ i, (D'.circle (ρ i)).length = (D.circle i).length := by
    intro i
    rw [← hc i]
    obtain ⟨l, hl⟩ := exists_list_eq_cycle (D.circle i)
    rw [hl, Cycle.map_coe, Cycle.length_coe, Cycle.length_coe, List.length_map]
  have hl : (Finset.univ.filter fun i => (D.circle i).length = 0).card =
      (Finset.univ.filter fun i => (D'.circle i).length = 0).card := by
    refine Finset.card_bij (fun i _ => ρ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hlen i, hi]
    · intro i _ j _ hij
      exact ρ.injective hij
    · intro j hj
      refine ⟨ρ.symm j, ?_, ρ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [← hlen (ρ.symm j), ρ.apply_symm_apply, hj]
  unfold stateCircles
  rw [hcyc, hl]

/-- The state sum does not depend on the numbering of the circles and of the arrows: for two
diagrams that differ only in this numbering, any quantity computed from the weight and from the
number of closed curves of a state has the same sum over all states. -/
theorem Iso.sum_state_eq {M : Type*} [AddCommMonoid M] {D D' : GaussDiagramB n} (h : D.Iso D')
    (F : ℤ → ℕ → M) :
    ∑ s : D.State, F (D.stateWeight s) (D.stateCircles s) =
      ∑ s : D'.State, F (D'.stateWeight s) (D'.stateCircles s) := by
  obtain ⟨ρ, σ, hc, hs⟩ := h
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ℤˣ)) _ _ fun s => ?_
  have e : (Equiv.arrowCongr σ.symm (Equiv.refl ℤˣ)) s = fun a => s (σ a) := by
    funext a
    simp [Equiv.arrowCongr]
  rw [e, stateWeight_comp_of_sign_eq σ hs s, stateCircles_comp_of_circle_map ρ σ hc s]

/-- The right-hand side of the state-sum formula for the Jones polynomial, the sum over the
states of `T ^ (-p s) * (-T ^ (-2) - T ^ 2) ^ (|s| - 1)` multiplied by `(-1) ^ w * T ^ (3 * w)`,
is the same for two Gauss diagrams that differ only in the numbering of their circles and of
their arrows. -/
theorem Iso.stateSum_eq {D D' : GaussDiagramB n} (h : D.Iso D') :
    ((((-1 : ℤˣ) ^ D.writhe : ℤˣ) : ℤ) • (LaurentPolynomial.T (3 * D.writhe) *
        ∑ s : D.State, LaurentPolynomial.T (-D.stateWeight s) *
          (-LaurentPolynomial.T (-2) - LaurentPolynomial.T 2) ^ (D.stateCircles s - 1)) :
        LaurentPolynomial ℤ) =
      (((-1 : ℤˣ) ^ D'.writhe : ℤˣ) : ℤ) • (LaurentPolynomial.T (3 * D'.writhe) *
        ∑ s : D'.State, LaurentPolynomial.T (-D'.stateWeight s) *
          (-LaurentPolynomial.T (-2) - LaurentPolynomial.T 2) ^ (D'.stateCircles s - 1)) := by
  rw [h.writhe_eq, h.sum_state_eq fun p c => LaurentPolynomial.T (-p) *
    (-LaurentPolynomial.T (-2) - LaurentPolynomial.T 2 : LaurentPolynomial ℤ) ^ (c - 1)]

end GaussDiagramB
