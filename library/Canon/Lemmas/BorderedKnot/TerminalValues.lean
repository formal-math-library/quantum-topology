/-
Values of the terminal module, and the two orientations of the marked minimum.
-/
import Canon.BorderedKnot.Crossing
import Canon.Lemmas.BorderedKnot.TerminalLaws

/-!
# Values of the terminal module

The products of the terminal module with monomials, and the passage between its two orientations
by a positive crossing over the middle interval.

## Main results

* `BorderedKnot.terminalModule_act_monomial`: a monomial at the downward point multiplies by a
  power of `v`.
* `BorderedKnot.terminalModule_act_upward`: elements at the upward point act by zero.
* `BorderedKnot.terminalModule_actOn_varU_upward`, `BorderedKnot.terminalModule_actOn_genC`: so
  do the variable and the exterior generator there.
* `BorderedKnot.terminal_crossing_middle`: over the middle interval the terminal module for an
  upward right point is the one for an upward left point after a positive crossing.
-/

namespace BorderedKnot

open SliceState SliceAlgebra Polynomial

attribute [local instance] Classical.propDecidable

variable {S : Finset ℕ} (hS : S = {1} ∨ S = {2})

/-- An element without exterior generators and without weight at the upward point multiplies by
`v` to its doubled weight at the downward point and moves to the state at its end. -/
theorem terminalModule_act_monomial (x y : (terminalModule S hS).Gen) (a : PureElement 2 1 S)
    (hl : a.left = x.1) (hr : a.right = y.1) (hg : a.gens = ∅)
    (hw : a.weight (terminalUp S) = 0) :
    (terminalModule S hS).act x a = Finsupp.single y (X ^ a.weight (terminalDown S)) := by
  show terminalAct S x a = _
  rw [terminalAct, dif_pos ⟨hl, hr ▸ y.2, hg, hw⟩,
    show (⟨a.right, _⟩ : {x : IdemState 2 1 // IsTerminalState S x}) = y from Subtype.ext hr]

/-- An element with an exterior generator, with weight at the upward point or ending outside the
two states of the module acts by zero. -/
theorem terminalModule_act_upward (x : (terminalModule S hS).Gen) (a : PureElement 2 1 S)
    (h : a.gens ≠ ∅ ∨ a.weight (terminalUp S) ≠ 0 ∨ ¬ IsTerminalState S a.right) :
    (terminalModule S hS).act x a = 0 := by
  show terminalAct S x a = _
  rw [terminalAct, dif_neg]
  rintro ⟨-, h2, h3, h4⟩
  rcases h with h | h | h
  exacts [h h3, h h4, h h2]

/-- A step from the middle interval across the upward point acts by zero: `X R_2 = 0` for an
upward right point and `X L_1 = 0` for an upward left one. -/
theorem terminalModule_act_across (x : (terminalModule S hS).Gen) (a : PureElement 2 1 S)
    (h : ¬ IsTerminalState S a.right) : (terminalModule S hS).act x a = 0 :=
  terminalModule_act_upward hS x a (Or.inr (Or.inr h))

/-- The monomial `U^t` at the downward point multiplies by `v ^ (2 t)`. -/
theorem terminalModule_act_power (x : (terminalModule S hS).Gen) (a : PureElement 2 1 S) (t : ℕ)
    (hl : a.left = x.1) (hr : a.right = x.1) (hg : a.gens = ∅)
    (hw : a.weight = Pi.single (terminalDown S) (2 * t)) :
    (terminalModule S hS).act x a = Finsupp.single x (X ^ (2 * t)) := by
  have hne : terminalUp S ≠ terminalDown S := by
    unfold terminalUp terminalDown
    split <;> omega
  rw [terminalModule_act_monomial hS x x a hl hr hg (by rw [hw, Pi.single_eq_of_ne hne]),
    hw, Pi.single_eq_same]

/-- An element all of whose terms have an exterior generator or weight at the upward point acts
by zero. -/
theorem terminalModule_actOn_pureOf_upward (x : (terminalModule S hS).Gen) (u v : IdemState 2 1)
    (T : ℕ → ℤ) (J : Finset ℕ) (h : 2 ≤ T (terminalUp S)) :
    (terminalModule S hS).actOn x (pureOf u v T J) = 0 := by
  unfold pureOf
  split
  · cases hu : PureElement.ofData (S := S) u v
      (fun t => (T t - if t ∈ J then 2 else 0).toNat) J with
    | none => simp [ofOption]
    | some p =>
      rw [ofOption, DifferentialModule.actOn_basisElem]
      refine terminalModule_act_upward hS x p ?_
      unfold PureElement.ofData at hu
      split at hu
      · cases hu
        by_cases hJ : J = ∅
        · right; left
          subst hJ
          show (T (terminalUp S) - if terminalUp S ∈ (∅ : Finset ℕ) then 2 else 0).toNat ≠ 0
          rw [if_neg (Finset.notMem_empty _)]
          omega
        · exact Or.inl hJ
      · cases hu
  · exact map_zero _

/-- The variable of the upward point acts by zero. -/
theorem terminalModule_actOn_varU_upward (x : (terminalModule S hS).Gen) :
    (terminalModule S hS).actOn x (varU (terminalUp S)) = 0 := by
  rw [varU, map_sum]
  exact Finset.sum_eq_zero fun u _ => terminalModule_actOn_pureOf_upward hS x u u _ _ (by simp)

/-- The exterior generator of the upward point acts by zero. -/
theorem terminalModule_actOn_genC (x : (terminalModule S hS).Gen) :
    (terminalModule S hS).actOn x (genC (terminalUp S)) = 0 := by
  rw [genC, map_sum]
  exact Finset.sum_eq_zero fun u _ => terminalModule_actOn_pureOf_upward hS x u u _ _ (by simp)

/-- **Over the middle interval the terminal module for an upward right point is the terminal
module for an upward left point after a positive crossing.**  The generator is north at the
middle interval; it has bidegree zero and no operation without input to itself, and feeding an
element to it and its output to the one module is the product in the other. -/
theorem terminal_crossing_middle (G : CrossingState 2 1 1) (hG : G.corner = .north)
    (xL : (terminalModule (({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1)))
      (Or.inl (by decide))).Gen) (xR : (terminalModule {2} (Or.inr rfl)).Gen)
    (hL : xL.1.1 = {1}) (hR : xR.1.1 = {1}) :
    ((positiveCrossing 2 1 {2} 1).maslov G = 0 ∧ (positiveCrossing 2 1 {2} 1).alexander G = 0 ∧
      (positiveCrossing 2 1 {2} 1).op G [] G = 0) ∧
    ∀ a : PureElement 2 1 {2}, a.left.1 = {1} → a.right.1 = {1} →
      (terminalModule (({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1))) (Or.inl (by decide))).actOn xL
          ((positiveCrossing 2 1 {2} 1).op G [a] G) xL =
        (terminalModule {2} (Or.inr rfl)).act xR a xR := by
  have himg : ({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1)) = {1} := by decide
  have hup : G.upper.1 = {1} := by
    have h := G.2.2
    rw [show G.1.1 = Corner.north from hG] at h
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 G.upper.card
    change 1 ∈ G.upper.1 at h
    rw [he] at h ⊢
    rw [Finset.mem_singleton.1 h]
  have hlow : G.lower.1 = {1} := by
    show Corner.lowerState 1 G.1.2.1 G.1.1 = _
    rw [show G.1.1 = Corner.north from hG]
    exact hup
  refine ⟨⟨?_, ?_, ?_⟩, fun a hl hr => ?_⟩
  · show G.corner.maslov _ 1 = 0
    rw [hG, himg]
    decide
  · show G.corner.alexander _ 1 = 0
    rw [hG, himg]
    simp +decide [Corner.alexander, Corner.grading]
  · simp [positiveCrossing, hG]
  have hxL : G.lower = xL.1 := Subtype.ext (hlow.trans hL.symm)
  have hc : DAOperations.Composable G.upper [a] G.upper :=
    ⟨Subtype.ext (hl.trans hup.symm), Subtype.ext (hr.trans hup.symm)⟩
  simp only [positiveCrossing]
  rw [if_pos hc]
  simp only [crossingOne]
  rw [if_neg (by simp [hG]), if_pos (by simp [hG, crossingMoves]), crossingOutput,
    SliceAlgebra.pureOf_eq _ _ _ (fun t => a.weight (Equiv.swap 1 (1 + 1) t))]
  swap
  · intro t
    simp only [PureElement.totalWeight, Finset.sdiff_empty, hG, sub_self, Int.zero_ediv, ite_self,
      add_zero, Nat.cast_add, Finset.mem_image]
    congr 1
    by_cases h : Equiv.swap 1 (1 + 1) t ∈ a.gens
    · rw [if_pos h, if_pos ⟨_, h, Equiv.swap_apply_self _ _ _⟩]; rfl
    · rw [if_neg h, if_neg]
      · rfl
      · rintro ⟨u, hu, rfl⟩
        exact h (by rwa [Equiv.swap_apply_self])
  by_cases hz : a.gens = ∅ ∧ a.weight 2 = 0
  · obtain ⟨hg, hw⟩ := hz
    refine Eq.trans ?_ (DFunLike.congr_fun (terminalModule_act_monomial _ xR xR a (Subtype.ext (hl.trans hR.symm))
        (Subtype.ext (hr.trans hR.symm)) hg hw) xR).symm
    simp only [Finsupp.single_eq_same]
    cases hu : PureElement.ofData (S := ({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1)))
        G.lower G.lower (fun t => a.weight (Equiv.swap 1 (1 + 1) t))
        ((a.gens \ ∅).image (Equiv.swap 1 (1 + 1))) with
    | none =>
      exfalso
      unfold PureElement.ofData at hu
      split at hu
      · cases hu
      · rename_i hn
        refine hn ⟨fun t => by simp, fun t => ?_, fun t ht => ?_, by simp [hg], ?_⟩
        · have := a.parity (Equiv.swap 1 (1 + 1) t)
          rw [hl, hr, sub_self] at this
          simpa using this
        · show a.weight (Equiv.swap 1 (1 + 1) t) = 0
          rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
          exact a.support t ht
        · exact not_vanishes_terminal (S := (({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1)))) (Or.inl himg)
            (x := G.lower) (z := G.lower) (Or.inl hlow) (Or.inl hlow)
            (by simpa [terminalUp, himg, Equiv.swap_apply_left] using hw)
    | some u =>
      unfold PureElement.ofData at hu
      split at hu
      · cases hu
        refine (DFunLike.congr_fun (DifferentialModule.actOn_basisElem _ xL _) xL).trans ?_
        refine (DFunLike.congr_fun (terminalModule_act_monomial (S := (({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1)))) (Or.inl himg)
          xL xL _ hxL hxL ?_ ?_) xL).trans ?_
        · simp [hg]
        · simpa [terminalUp, himg, Equiv.swap_apply_left] using hw
        · simp [terminalDown, himg, Equiv.swap_apply_right]
      · cases hu
  · refine Eq.trans ?_ (DFunLike.congr_fun (terminalModule_act_upward _ xR a (by
      rcases not_and_or.1 hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simpa [terminalUp] using h)))) xR).symm
    cases hu : PureElement.ofData (S := ({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1)))
        G.lower G.lower (fun t => a.weight (Equiv.swap 1 (1 + 1) t))
        ((a.gens \ ∅).image (Equiv.swap 1 (1 + 1))) with
    | none => exact (DFunLike.congr_fun (map_zero _) xL).trans rfl
    | some u =>
      unfold PureElement.ofData at hu
      split at hu
      · cases hu
        refine (DFunLike.congr_fun (DifferentialModule.actOn_basisElem _ xL _) xL).trans ?_
        refine (DFunLike.congr_fun (terminalModule_act_upward (S := (({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1)))) (Or.inl himg)
          xL _ ?_) xL).trans rfl
        rcases not_and_or.1 hz with h | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (Or.inl (by simpa [terminalUp, himg, Equiv.swap_apply_left] using h))
      · cases hu

end BorderedKnot
