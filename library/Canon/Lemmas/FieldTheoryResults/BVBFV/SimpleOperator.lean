/-
Values of simple operators.
-/
import Canon.FieldTheoryResults.BVBFV.SimpleOperator
import Canon.Lemmas.FieldTheoryResults.BVBFV.SideForm

/-!
# Values of simple operators

The simple operators with one coefficient: those that derive, those that multiply by a number and
those that count the fields of a word.

## Main results

* `FieldTheoryResults.BVBFV.simpleOperator_derivative`: an operator that only derives puts in a field.
* `FieldTheoryResults.BVBFV.simpleOperator_constant`: one without derivative and field is a number.
* `FieldTheoryResults.BVBFV.simpleOperator_count`: the operator that counts fields.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

variable [T2Space N] [CompactSpace N]

/-- The letters taken out of a word are not none. -/
theorem lettersOut_ne_nil {R : Type} [Ring R] (inA : Bool) (Is : List (List ι)) :
    ∀ d ∈ lettersOut R n inA Is, d.1 ≠ [] ∧ d.2.1 ≠ [] := by
  induction Is with
  | nil => simp [lettersOut]
  | cons I Is ih =>
    intro d hd
    simp only [lettersOut, List.mem_append, List.mem_map, List.mem_filter] at hd
    rcases hd with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact ⟨List.cons_ne_nil _ _, (of_decide_eq_true hs.2).2⟩
    · exact ⟨List.cons_ne_nil _ _, (ih s hs).2⟩

variable (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- A term with a coefficient for other words is zero where the functional vanishes at the zero
form. -/
theorem multipliedValue_oneTerm_eq_zero (f : SideForm n N (bif inA then aPart else aPartᶜ))
    (J : List ι) {S : List (compositeSpace n N ι ρ aPart deg).Point} (hS : S ≠ [])
    (rest : List (compositeSpace n N ι ρ aPart deg).Point)
    (hF : ∀ I : {I : List ι // I ≠ []}, J = [] ∨ J = I.1 → ∀ k,
      F (fieldVariable inA I ⟨k, 0⟩ :: rest) = 0) :
    multipliedValue oN inA J (oneTerm [] f) F S rest = 0 := by
  rw [multipliedValue, valueAtField_oneTerm_eq_zero oN inA (by simpa using hS) f J _ S rest
    fun hJ => hF ⟨J, hJ⟩ (Or.inr rfl), zero_add]
  split_ifs with hJ
  · refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    exact valueAtField_oneTerm_eq_zero oN inA (lettersOut_ne_nil inA _ d hd).1 f _ _ S rest
      fun h => hF ⟨_, h⟩ (Or.inl hJ)
  · rfl

/-- **A simple operator that only derives** puts its coefficient in as a field. -/
theorem simpleOperator_derivative (J : {J : List ι // J ≠ []})
    (hF : ∀ k rest, F (fieldVariable inA J ⟨k, 0⟩ :: rest) = 0)
    (f : SideForm n N (bif inA then aPart else aPartᶜ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    simpleOperator oN inA J.1 (oneTerm [] f) F l = F (fieldVariable inA J f :: l) := by
  rw [← sum_splits_nil (fun r => F (fieldVariable inA J f :: r)) l, simpleOperator]
  refine congrArg List.sum (List.map_congr_left fun ⟨S, r, ε⟩ _ => congrArg (ε * ·) ?_)
  by_cases hs : S = []
  · subst hs
    simp [multipliedValue, oneTerm, valueAtField, J.2, fieldVariable]
  · rw [multipliedValue_oneTerm_eq_zero oN inA f _ hs r fun I hI k => ?_, if_neg hs, ite_self]
    rw [show I = J from Subtype.ext (hI.resolve_left J.2).symm, hF]

/-- **A simple operator without derivative and field** multiplies by the integral of its
coefficient. -/
theorem simpleOperator_constant (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (f : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator oN inA [] (oneTerm [] f) F =
      ((Manifold.integral (𝓡 n) oN f.2.1 : ℝ) : ℂ) • F := by
  funext l
  rw [← sum_splits_nil (((Manifold.integral (𝓡 n) oN f.2.1 : ℝ) : ℂ) • F) l, simpleOperator]
  refine congrArg List.sum (List.map_congr_left fun ⟨S, r, ε⟩ _ => congrArg (ε * ·) ?_)
  by_cases hs : S = []
  · subst hs
    simp [multipliedValue, oneTerm, valueAtField_nil hn, lettersOut]
  · rw [multipliedValue_oneTerm_eq_zero oN inA f _ hs r fun I _ k => field_zero hF .., if_neg hs,
      ite_self]

/-- **The operator `∫ [𝔸^I] δ/δ𝔸^I` counts the fields `[𝔸^I]`**: the derivative is paired with them
in all possible ways. -/
theorem simpleOperator_count
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hs : IsClopen (bif inA then aPart else aPartᶜ)) (I : {I : List ι // I ≠ []})
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    simpleOperator oN inA I.1 (oneTerm [I.1] (unitForm hs)) F l = l.countP (IsFieldOf inA I ·) * F l
        := by
  refine Eq.trans ?_ (sum_splits_singleton (IsFieldOf inA I) hF l)
  rw [simpleOperator]
  refine congrArg List.sum (List.map_congr_left fun ⟨S, r, ε⟩ _ => congrArg (ε * ·) ?_)
  have hm : multipliedValue oN inA I.1 (oneTerm [I.1] (unitForm hs)) F S r =
      valueAtField oN inA I.1 (S.foldl timesField
        (1, oneTerm [I.1] (unitForm hs) (S.map fieldWord))) F r := by
    rw [multipliedValue, if_neg I.2, add_zero]
  dsimp only
  by_cases h : ∃ x, S = [x] ∧ IsFieldOf inA I x
  · rw [if_pos h]
    obtain ⟨⟨_, α⟩, rfl, q, rfl⟩ := h
    have h1 : oneTerm [I.1] (unitForm (n := n) hs) (List.map fieldWord
        [(⟨Sum.inr (inA, I, q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point)]) =
          unitForm (n := n) hs :=
      if_pos rfl
    have h2 := timesField_fieldVariable (ρ := ρ) (deg := deg)
      ((1 : LaurentSeries ℂ), unitForm hs) inA I ⟨q, α⟩
    rw [wedgeSide_unitForm] at h2
    rw [if_pos fun y hy => ⟨_, by rw [List.mem_singleton.1 hy], rfl⟩, hm, h1]
    refine (congrArg (fun σ => valueAtField oN inA I.1 σ F r) h2).trans ?_
    refine (valueAtField_field oN inA I _ F r).trans ?_
    simp [koszulSign, unitForm]
    rfl
  · rw [if_neg h]
    split_ifs with hp
    · have hS : S.map fieldWord ≠ [I.1] := fun hS => h (by
        obtain ⟨⟨_, α⟩, rfl, hx⟩ := List.map_eq_singleton_iff.1 hS
        obtain ⟨⟨b, J, q⟩, rfl, rfl⟩ := hp _ (List.mem_singleton_self _)
        exact ⟨_, rfl, q, by rw [show J = I from Subtype.ext hx]⟩)
      rw [hm]
      exact valueAtField_oneTerm_eq_zero oN inA hS _ _ _ _ _ fun hJ k => field_zero hF ..
    · rfl

end FieldTheoryResults.BVBFV
