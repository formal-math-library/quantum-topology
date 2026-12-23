/-
Second derivatives of the `•`-product.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.OperatorProduct

/-!
# Second derivatives of a product with a local functional

A simple operator without derivative multiplies a functional by a local one.  Besides the product of
the two functionals there are terms on the diagonals, in which a field of the local functional is
put together with one of the other.  They make a second derivative act in the expected way: it hits
each of the two functionals once.

## Main results

* `FieldTheoryResults.BVBFV.secondDerivative_simpleOperator`: the second derivative of a product.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- Taking letters out leaves the number of words. -/
theorem length_of_mem_lettersOut {R : Type} [Ring R] {inA : Bool} {Is : List (List ι)} :
    ∀ {d}, d ∈ lettersOut R n inA Is → d.1.length = Is.length := by
  induction Is with
  | nil => simp [lettersOut]
  | cons I Is ih =>
    intro d hd
    simp only [lettersOut, List.mem_append, List.mem_map, List.mem_filter] at hd
    rcases hd with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rfl
    · exact congrArg (· + 1) (ih hs)

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- The terms of a product with `∫ u [𝔸^i]` in which the field `[𝔸^i 𝔸^j]` is divided. -/
theorem multipliedValue_twoLetters
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) {i j : ι}
    (hij : i ≠ j) (u f : SideForm n N (bif inA then aPart else aPartᶜ))
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) :
    multipliedValue oN inA [] (oneTerm [[i]] u) F
        (fieldVariable inA ⟨[i, j], List.cons_ne_nil _ _⟩ f :: S) T =
      if S = [] then koszulSign _ u.1 (compositeDegree n inA 2 - f.1) *
        F (fieldVariable inA ⟨[j], List.cons_ne_nil _ _⟩ (wedgeSide u f) :: T) else 0 := by
  have h0 : ∀ (Is : List (List ι)) (_ : Is ≠ [[i]]) (J : List ι) (c : LaurentSeries ℂ)
      (S' : List (compositeSpace n N ι ρ aPart deg).Point),
      valueAtField oN inA J (S'.foldl timesField (c, oneTerm [[i]] u Is)) F T = 0 :=
    fun Is h J c S' => valueAtField_oneTerm_eq_zero oN inA h u J c S' T fun hJ k => field_zero hF ..
  have hw : (fieldVariable (ρ := ρ) (deg := deg) inA ⟨[i, j], List.cons_ne_nil _ _⟩ f ::
      S).map fieldWord = [i, j] :: S.map fieldWord := rfl
  rw [multipliedValue, hw, h0 _ (by simp), zero_add, if_pos rfl]
  by_cases hS : S = []
  · subst hS
    have hl : lettersOut (LaurentSeries ℂ) n inA [[i, j]] = [([[j]], [i],
        koszulSign _ (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1)),
        ([[i]], [j], 1)] := by
      simp [lettersOut, wordSplits, koszulSign]
    rw [if_pos rfl, List.map_nil, hl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h0 _ (by simpa using hij.symm), zero_add, show oneTerm [[i]] u [[i]] = u from if_pos rfl,
      List.foldl_cons, List.foldl_nil, timesField_fieldVariable, one_mul]
    exact valueAtField_field oN inA ⟨[j], List.cons_ne_nil _ _⟩ _ F T
  · rw [if_neg hS]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    refine h0 _ (fun h => hS ?_) _ _ _
    have h1 := length_of_mem_lettersOut hd
    rw [h] at h1
    simpa using h1

/-- **A second derivative of the product of `∫ u [𝔸^i]` and `F`**, for `i ≠ j`: the operator
`∫ f δ²/δ𝔸^iδ𝔸^j` hits each of the two factors once, which leaves `∫ u f δF/δ𝔸^j`, or acts on `F`
alone.  The first term comes from the diagonal, on which `[𝔸^i]` is put together with a field of
`F`. -/
theorem secondDerivative_simpleOperator (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) {i j : ι}
    (hij : i ≠ j) (u f : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator oN inA [i, j] (oneTerm [] f) (simpleOperator oN inA [] (oneTerm [[i]] u) F) =
      (koszulSign _ u.1 (compositeDegree n inA 2 - f.1) : LaurentSeries ℂ) •
        simpleOperator oN inA [j] (oneTerm [] (wedgeSide u f)) F +
      (koszulSign _ (compositeDegree n inA 2 - f.1) (compositeDegree n inA 1 + n - u.1) :
          LaurentSeries ℂ) •
        simpleOperator oN inA [] (oneTerm [[i]] u)
          (simpleOperator oN inA [i, j] (oneTerm [] f) F) := by
  set x := fieldVariable (ρ := ρ) (deg := deg) inA ⟨[i, j], List.cons_ne_nil _ _⟩ f with hx
  funext l
  rw [simpleOperator_derivative oN inA ⟨[i, j], List.cons_ne_nil _ _⟩
      (simpleOperator_zero_form oN inA hn hF [] _ _) f l,
    show simpleOperator oN inA [i, j] (oneTerm [] f) F = insertion x F from
      funext fun k => simpleOperator_derivative oN inA ⟨[i, j], List.cons_ne_nil _ _⟩
        (field_zero hF inA _) f k,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    simpleOperator_derivative oN inA ⟨[j], List.cons_ne_nil _ _⟩ (field_zero hF inA _) _ l,
    simpleOperator_eq_splitSum, simpleOperator_eq_splitSum, splitSum_cons, ← splitSum_const_mul]
  refine congrArg₂ (· + ·) ?_ (splitSum_congr fun S T _ => ?_)
  · rw [← sum_splits_nil (fun T => koszulSign _ u.1 (compositeDegree n inA 2 - f.1) *
      F (fieldVariable inA ⟨[j], List.cons_ne_nil _ _⟩ (wedgeSide u f) :: T)) l]
    refine congrArg List.sum (List.map_congr_left fun ⟨S, T, ε⟩ _ => congrArg (ε * ·) ?_)
    dsimp only
    rw [← multipliedValue_twoLetters oN inA hF hij, divisionTerm]
    by_cases hS : OnPart inA S
    · exact if_pos (List.forall_mem_cons.2 ⟨⟨_, rfl⟩, hS⟩)
    · rw [if_neg fun h => hS fun z hz => h z (List.mem_cons_of_mem _ hz),
        multipliedValue_twoLetters oN inA hF hij, if_neg]
      rintro rfl
      exact hS (List.forall_mem_nil _)
  · by_cases hS : OnPart inA S
    · rw [divisionTerm, divisionTerm, if_pos hS, if_pos hS]
      have h : wordsDegree n inA [[i]] + compositeDegree n inA ([] : List ι).length - u.1 =
          compositeDegree n inA 1 + n - u.1 := by
        cases inA <;> simp [wordsDegree, compositeDegree]
      exact h ▸ koszulSign_mul_multipliedValue oN inA hn hF hS [] u [[i]] x T
    · rw [divisionTerm, divisionTerm, if_neg hS, if_neg hS, mul_zero, mul_zero]

end FieldTheoryResults.BVBFV
