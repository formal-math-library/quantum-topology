import Canon.FieldTheoryResults.BVBFV.SimpleOperator
import Canon.Lemmas.FieldTheoryResults.BVBFV.OperatorDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Closure

noncomputable section

namespace FieldTheoryResults.BVBFV.SimpleOperatorSanity

open scoped Manifold ContDiff Classical
open _root_.BVBFV

set_option maxSynthPendingDepth 3

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- **An operator that only derives** puts its coefficient in the place of a field. -/
theorem derivative_apply
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (J : {J : List ι // J ≠ []}) (f : SideForm n N (bif inA then aPart else aPartᶜ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    simpleOperator oN inA J.1 (oneTerm [] f) F l = F (fieldVariable inA J f :: l) :=
  simpleOperator_derivative oN inA J (field_zero hF inA J) f l

/-- **The operator `∫ [𝔸^I] δ/δ𝔸^I` counts the fields `[𝔸^I]`.** -/
theorem count_apply
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hs : IsClopen (bif inA then aPart else aPartᶜ)) (I : {I : List ι // I ≠ []})
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    simpleOperator oN inA I.1 (oneTerm [I.1] (unitForm hs)) F l =
      l.countP (IsFieldOf inA I ·) * F l :=
  simpleOperator_count oN inA hF hs I l

/-- The integral of a form, as a series in `ħ`. -/
def integralSeries {s : Set N} (α : SideForm n N s) : LaurentSeries ℂ :=
  ((Manifold.integral (𝓡 n) oN α.2.1 : ℝ) : ℂ) • 1

omit [T2Space N] [CompactSpace N] in
/-- The value of the constant one without variables. -/
theorem one_nil : one ([] : List (compositeSpace n N ι ρ aPart deg).Point) =
    (1 : LaurentSeries ℂ) :=
  if_pos rfl

/-- **The functional `∫ L [𝔸^{I¹}] ⋯ [𝔸^{Iʳ}]`**: an operator without derivative on the constant
one. -/
theorem simpleOperator_one
    (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    simpleOperator oN inA [] L one l =
      if ∀ x ∈ l, ∃ c, x.1 = Sum.inr c ∧ c.1 = inA then
        (l.foldl timesField ((1 : LaurentSeries ℂ), L (l.map fieldWord))).1 *
          integralSeries oN (l.foldl timesField ((1 : LaurentSeries ℂ), L (l.map fieldWord))).2
      else 0 := by
  rw [← sum_splits_all (R := LaurentSeries ℂ) (fun l =>
    if ∀ x ∈ l, ∃ c, x.1 = Sum.inr c ∧ c.1 = inA then
      (l.foldl timesField ((1 : LaurentSeries ℂ), L (l.map fieldWord))).1 *
        integralSeries oN (l.foldl timesField ((1 : LaurentSeries ℂ), L (l.map fieldWord))).2
    else 0) l, simpleOperator]
  refine congrArg List.sum (List.map_congr_left fun ⟨S, r, ε⟩ _ => congrArg (ε * ·) ?_)
  have h : ((lettersOut (LaurentSeries ℂ) n inA (S.map fieldWord)).map fun d =>
      valueAtField oN inA d.2.1 (S.foldl timesField (d.2.2, L d.1)) one r).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    simp [valueAtField, (lettersOut_ne_nil inA _ d hd).2, one]
  rw [multipliedValue, if_pos rfl, h, add_zero, valueAtField_integral oN inA _ fun _ _ => by simp
      [one]]
  by_cases hr : r = []
  · simp only [hr, if_true, integralSeries, one_nil]
    congr!
  · simp [hr, one]

/-- The functional `∫ u [𝔸^i]`, or `∫ u [𝔹_i]`. -/
def letterIntegral (i : ι) (u : SideForm n N (bif inA then aPart else aPartᶜ)) :
    List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ :=
  simpleOperator oN inA [] (oneTerm [[i]] u) one

/-- The value of an operator on one field. -/
theorem simpleOperator_singleton (J : List ι)
    (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (I : {I : List ι // I ≠ []}) (α : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator oN inA J L F [fieldVariable inA I α] =
      multipliedValue oN inA J L F [fieldVariable inA I α] [] +
        multipliedValue oN inA J L F [] [fieldVariable inA I α] := by
  have h : splits (LaurentSeries ℂ) [fieldVariable (ρ := ρ) (deg := deg) inA I α] =
      [([fieldVariable inA I α], [], 1), ([], [fieldVariable inA I α], 1)] := by
    simp [splits, koszulSign, GradedSpace.listDegree]
  rw [simpleOperator, h, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
    List.sum_nil, add_zero, one_mul, one_mul, if_pos (List.forall_mem_singleton.2 ⟨_, rfl, rfl⟩),
    if_pos (List.forall_mem_nil _)]

/-- The value of an operator on two fields. -/
theorem simpleOperator_two (J : List ι)
    (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    {x y : (compositeSpace n N ι ρ aPart deg).Point} (hx : ∃ c, x.1 = Sum.inr c ∧ c.1 = inA)
    (hy : ∃ c, y.1 = Sum.inr c ∧ c.1 = inA) :
    simpleOperator oN inA J L F [x, y] =
      multipliedValue oN inA J L F [x, y] [] +
        koszulSign _ ((compositeSpace n N ι ρ aPart deg).degree x.1)
          ((compositeSpace n N ι ρ aPart deg).degree y.1) *
          multipliedValue oN inA J L F [y] [x] +
        multipliedValue oN inA J L F [x] [y] + multipliedValue oN inA J L F [] [x, y] := by
  have h : splits (LaurentSeries ℂ) [x, y] = [([x, y], [], 1), ([y], [x],
      koszulSign _ ((compositeSpace n N ι ρ aPart deg).degree x.1)
          ((compositeSpace n N ι ρ aPart deg).degree y.1)), ([x], [y], 1), ([], [x, y], 1)] := by
    simp [splits, GradedSpace.listDegree, koszulSign]
  rw [simpleOperator, h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero,
    ← add_assoc]
  rw [if_pos fun z hz => ?_, if_pos fun z hz => ?_, if_pos fun z hz => ?_,
    if_pos (List.forall_mem_nil _)]
  · exact List.mem_singleton.1 hz ▸ hx
  · exact List.mem_singleton.1 hz ▸ hy
  · rcases List.mem_pair.1 hz with rfl | rfl
    exacts [hx, hy]

/-- The letters taken out of a word of two letters. -/
theorem lettersOut_two {R : Type} [Ring R] (i j : ι) :
    lettersOut R n inA [[i, j]] = [([[j]], [i], koszulSign R (if inA then (n : ℤ) - 1 else 1)
      (if inA then (n : ℤ) - 1 else 1)), ([[i]], [j], 1)] := by
  simp [lettersOut, wordSplits, koszulSign]

theorem letterIntegral_apply (i : ι) (u α : SideForm n N (bif inA then aPart else aPartᶜ)) :
    letterIntegral (ρ := ρ) (deg := deg) oN inA i u
        [fieldVariable inA ⟨[i], List.cons_ne_nil _ _⟩ α] =
      koszulSign _ u.1 (compositeDegree n inA 1 - α.1) * integralSeries oN (wedgeSide u α) := by
  rw [letterIntegral, simpleOperator_one oN inA,
    if_pos (List.forall_mem_singleton.2 ⟨_, rfl, rfl⟩),
    show oneTerm [[i]] u (List.map fieldWord [fieldVariable (ρ := ρ) (deg := deg) inA
      ⟨[i], List.cons_ne_nil _ _⟩ α]) = u from if_pos rfl, List.foldl_cons,
    timesField_fieldVariable, one_mul]
  rfl

theorem letterIntegral_eq_zero (i : ι) (u : SideForm n N (bif inA then aPart else aPartᶜ))
    {l : List (compositeSpace n N ι ρ aPart deg).Point} (hl : l.map fieldWord ≠ [[i]]) :
    letterIntegral oN inA i u l = 0 := by
  rw [letterIntegral, simpleOperator_one oN inA]
  split_ifs
  · obtain ⟨c, k, h⟩ := foldl_timesField_zero (R := LaurentSeries ℂ) (n := n) (N := N)
      (s := bif inA then aPart else aPartᶜ) 1 u.1 l
    rw [oneTerm, if_neg hl, h, integralSeries]
    refine (congrArg (fun r : ℝ => c * ((r : ℂ) • (1 : LaurentSeries ℂ)))
      (integral_zero_form oN k)).trans ?_
    rw [Complex.ofReal_zero, zero_smul, mul_zero]
  · rfl

/-- The integral against the zero form is zero. -/
theorem letterIntegral_zero (j : ι) (v : SideForm n N (bif inA then aPart else aPartᶜ))
    (K : {I : List ι // I ≠ []}) (q : ℕ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    letterIntegral oN inA j v (fieldVariable inA K ⟨q, 0⟩ :: rest) = 0 := by
  by_cases h : K.1 = [j] ∧ rest = []
  · obtain ⟨K, hK⟩ := K
    obtain ⟨rfl, rfl⟩ := h
    rw [letterIntegral_apply oN inA]
    have h0 : wedgeSide v (⟨q, 0⟩ : SideForm n N (bif inA then aPart else aPartᶜ)) =
        ⟨v.1 + q, 0⟩ := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun y => ?_)))
      have h := Manifold.WedgeAlgebra.wedgeAt_smul_right (E := EuclideanSpace ℝ (Fin n)) (0 : ℝ)
        (show EuclideanSpace ℝ (Fin n) [⋀^Fin v.1]→L[ℝ] ℝ from v.2.1 y)
        (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ)
      rw [zero_smul, zero_smul] at h
      exact h
    rw [h0, integralSeries]
    refine (congrArg (fun r : ℝ => _ * ((r : ℂ) • (1 : LaurentSeries ℂ)))
      (integral_zero_form oN (v.1 + q))).trans ?_
    rw [Complex.ofReal_zero, zero_smul, mul_zero]
  · refine letterIntegral_eq_zero oN inA j v fun h' => h ?_
    simpa [fieldVariable, fieldWord] using h'

/-- A term of an operator is zero on `∫ v [𝔸^j]` when its coefficient is that of other words or its
words do not leave the letter `j`. -/
theorem valueAtField_letterIntegral_eq_zero {j : ι}
    (v u : SideForm n N (bif inA then aPart else aPartᶜ)) (J : List ι) (c : LaurentSeries ℂ)
    {Is₀ Is : List (List ι)} (S : List (compositeSpace n N ι ρ aPart deg).Point)
    {rest : List (compositeSpace n N ι ρ aPart deg).Point}
    (h : Is ≠ Is₀ ∨ (if J = [] then [] else [J]) ++ rest.map fieldWord ≠ [[j]]) :
    valueAtField oN inA J (S.foldl timesField (c, oneTerm Is₀ u Is)) (letterIntegral oN inA j v)
      rest = 0 := by
  rcases h with h | h
  · exact valueAtField_oneTerm_eq_zero oN inA h u J c S rest fun hJ k =>
      letterIntegral_zero oN inA ..
  · by_cases hJ : J = []
    · subst hJ
      have h0 := letterIntegral_eq_zero (ρ := ρ) (deg := deg) oN inA j v (l := rest) (by simpa using
          h)
      rw [valueAtField_integral oN inA _ fun hn y => ?_, h0, smul_zero, mul_zero]
      rw [h0]
      refine letterIntegral_eq_zero oN inA j v ?_
      simpa [Function.comp_def, fieldWord_awayFrom] using h
    · refine (valueAtField_field oN inA ⟨J, hJ⟩ _ _ rest).trans ?_
      rw [letterIntegral_eq_zero oN inA j v, mul_zero]
      simpa [hJ, fieldWord, fieldVariable] using h

/-- The value of a product of a functional with `∫ v [𝔸^j]` is zero when no term has the right
words. -/
theorem multipliedValue_letterIntegral_eq_zero {j : ι}
    (v u : SideForm n N (bif inA then aPart else aPartᶜ)) {Is₀ : List (List ι)}
    {S rest : List (compositeSpace n N ι ρ aPart deg).Point}
    (h : S.map fieldWord ≠ Is₀ ∨ rest.map fieldWord ≠ [[j]])
    (h' : ∀ d ∈ lettersOut (LaurentSeries ℂ) n inA (S.map fieldWord),
      d.1 ≠ Is₀ ∨ d.2.1 ≠ [j] ∨ rest ≠ []) :
    multipliedValue oN inA [] (oneTerm Is₀ u) (letterIntegral oN inA j v) S rest = 0 := by
  rw [multipliedValue, if_pos rfl,
    valueAtField_letterIntegral_eq_zero oN inA v u [] _ S (by simpa using h), zero_add]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  refine valueAtField_letterIntegral_eq_zero oN inA v u _ _ S
    ((h' d hd).imp_right fun h => ?_)
  rw [if_neg (lettersOut_ne_nil inA _ d hd).2]
  intro h'
  rcases h with h | h
  · exact h (List.cons.inj h').1
  · exact h (by simpa using (List.cons.inj h').2)

/-- **The product of `∫ u [𝔸^i]` and `∫ v [𝔸^j]` on the composite field `[𝔸^i 𝔸^j]`** is the
integral of the product of the two forms with it: the term on the diagonal. -/
theorem product_composite {i j : ι} (hij : i ≠ j)
    (u v α : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator (ρ := ρ) (deg := deg) oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v)
        [fieldVariable inA ⟨[i, j], List.cons_ne_nil _ _⟩ α] =
      koszulSign _ u.1 (compositeDegree n inA 2 - α.1) *
        (koszulSign _ v.1 (compositeDegree n inA 1 - (u.1 + α.1 : ℕ)) *
          integralSeries oN (wedgeSide v (wedgeSide u α))) := by
  have hw : List.map fieldWord [fieldVariable (ρ := ρ) (deg := deg) inA
      ⟨[i, j], List.cons_ne_nil _ _⟩ α] = [[i, j]] := rfl
  rw [simpleOperator_singleton, multipliedValue_letterIntegral_eq_zero oN inA v u (S := [])
    (by simp) (by simp [lettersOut]), add_zero, multipliedValue, hw, lettersOut_two, if_pos rfl,
    valueAtField_letterIntegral_eq_zero oN inA v u [] _ _ (by simp), zero_add]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [valueAtField_letterIntegral_eq_zero oN inA v u [i] _ _ (by simpa using Or.inl hij.symm),
    zero_add]
  refine (valueAtField_field oN inA ⟨[j], List.cons_ne_nil _ _⟩ _ _ []).trans ?_
  rw [show oneTerm [[i]] u [[i]] = u from if_pos rfl, List.foldl_cons, List.foldl_nil,
    timesField_fieldVariable, one_mul]
  exact congrArg (_ * ·) (letterIntegral_apply oN inA j v (wedgeSide u α))

/-- **The product of `∫ f [𝔸^i] [𝔸^j]` and `∫ v [𝔸^k]`** has a term on the diagonal where `[𝔸^i]`
and `[𝔸^k]` are put together, with the sign of exchanging `𝔸^k` and `[𝔸^j]`. -/
theorem product_twoFields {i j k : ι} (hik : i ≠ k)
    (f v α β : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator (ρ := ρ) (deg := deg) oN inA [] (oneTerm [[i], [j]] f) (letterIntegral oN inA k
        v)
        [fieldVariable inA ⟨[i, k], List.cons_ne_nil _ _⟩ α,
          fieldVariable inA ⟨[j], List.cons_ne_nil _ _⟩ β] =
      koszulSign _ (if inA then (n : ℤ) - 1 else 1) (compositeDegree n inA 1) *
        koszulSign _ f.1 (compositeDegree n inA 2 - α.1) *
        koszulSign _ (f.1 + α.1 : ℕ) (compositeDegree n inA 1 - β.1) *
        (koszulSign _ v.1 (compositeDegree n inA 1 - (f.1 + α.1 + β.1 : ℕ)) *
          integralSeries oN (wedgeSide v (wedgeSide (wedgeSide f α) β))) := by
  have h1 : lettersOut (LaurentSeries ℂ) n inA [[i, k], [j]] = [([[k], [j]], [i],
      koszulSign _ (if inA then (n : ℤ) - 1 else 1) (compositeDegree n inA 1) *
        koszulSign _ (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1)),
      ([[i], [j]], [k],
        koszulSign _ (if inA then (n : ℤ) - 1 else 1) (compositeDegree n inA 1))] := by
    simp [lettersOut, wordSplits, koszulSign]
  have h2 : List.map fieldWord [fieldVariable (ρ := ρ) (deg := deg) inA
      ⟨[i, k], List.cons_ne_nil _ _⟩ α, fieldVariable inA ⟨[j], List.cons_ne_nil _ _⟩ β] =
        [[i, k], [j]] := rfl
  rw [simpleOperator_two oN inA _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩,
    multipliedValue_letterIntegral_eq_zero oN inA v f (S := [_]) (by simp) (by simp),
    multipliedValue_letterIntegral_eq_zero oN inA v f (S := [_]) (by simp) (by simp),
    multipliedValue_letterIntegral_eq_zero oN inA v f (S := []) (by simp) (by simp), mul_zero,
    add_zero, add_zero, add_zero, multipliedValue, if_pos rfl, h2, h1,
    valueAtField_letterIntegral_eq_zero oN inA v f [] _ _ (by simp), zero_add]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [valueAtField_letterIntegral_eq_zero oN inA v f [i] _ _ (by simpa using Or.inl hik.symm),
    zero_add]
  refine (valueAtField_field oN inA ⟨[k], List.cons_ne_nil _ _⟩ _ _ []).trans ?_
  rw [show oneTerm [[i], [j]] f [[i], [j]] = f from if_pos rfl, List.foldl_cons, List.foldl_cons,
    List.foldl_nil, timesField_fieldVariable, timesField_fieldVariable]
  exact congrArg (_ * ·) (letterIntegral_apply oN inA k v (wedgeSide (wedgeSide f α) β))

/-- The product of `∫ u [𝔸^i]` and `∫ v [𝔸^j]` on two fields with these letters. -/
theorem product_two {i j : ι} (hij : i ≠ j) (u v α β : SideForm n N (bif inA then aPart else
    aPartᶜ)) :
    simpleOperator (ρ := ρ) (deg := deg) oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v)
        [fieldVariable inA ⟨[i], List.cons_ne_nil _ _⟩ α,
          fieldVariable inA ⟨[j], List.cons_ne_nil _ _⟩ β] =
      valueAtField (ρ := ρ) (deg := deg) oN inA [] (koszulSign _ u.1 (compositeDegree n inA 1 -
          α.1), wedgeSide u α)
        (letterIntegral oN inA j v) [fieldVariable inA ⟨[j], List.cons_ne_nil _ _⟩ β] := by
  have h1 : lettersOut (LaurentSeries ℂ) n inA [[i]] = [] := by simp [lettersOut, wordSplits]
  have h2 : List.map fieldWord [fieldVariable (ρ := ρ) (deg := deg) inA
      ⟨[i], List.cons_ne_nil _ _⟩ α] = [[i]] := rfl
  rw [simpleOperator_two oN inA _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩,
    multipliedValue_letterIntegral_eq_zero oN inA v u (S := [_, _]) (by simp)
      (by simp [lettersOut, wordSplits, fieldWord, fieldVariable]),
    multipliedValue_letterIntegral_eq_zero oN inA v u (S := []) (by simp) (by simp),
    multipliedValue_letterIntegral_eq_zero oN inA v u (S := [fieldVariable inA
      ⟨[j], List.cons_ne_nil _ _⟩ β]) (Or.inl (by simpa [fieldWord, fieldVariable] using hij.symm))
      (by simp [lettersOut, wordSplits, fieldWord, fieldVariable]), mul_zero, zero_add, add_zero,
    zero_add, multipliedValue, if_pos rfl, h2, h1, List.map_nil, List.sum_nil, add_zero,
    show oneTerm [[i]] u [[i]] = u from if_pos rfl, List.foldl_cons, List.foldl_nil,
    timesField_fieldVariable, one_mul]
  rfl

/-- **In positive dimension the product of `∫ u [𝔸^i]` and `∫ v [𝔸^j]`** is the product of the two
integrals. -/
theorem product_fields (hn : n ≠ 0) {i j : ι} (hij : i ≠ j)
    (u v α β : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator (ρ := ρ) (deg := deg) oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v)
        [fieldVariable inA ⟨[i], List.cons_ne_nil _ _⟩ α,
          fieldVariable inA ⟨[j], List.cons_ne_nil _ _⟩ β] =
      koszulSign _ u.1 (compositeDegree n inA 1 - α.1) * integralSeries oN (wedgeSide u α) *
        (koszulSign _ v.1 (compositeDegree n inA 1 - β.1) * integralSeries oN (wedgeSide v β)) := by
  rw [product_two oN inA hij, valueAtField_nil hn, letterIntegral_apply, mul_assoc]
  have h : ∀ (c : ℂ) (x : LaurentSeries ℂ), c • x = c • (1 : LaurentSeries ℂ) * x := fun c x => by
    rw [← HahnSeries.single_zero_mul_eq_smul, ← HahnSeries.single_zero_mul_eq_smul, mul_one]
  exact congrArg (_ * ·) (h _ _)

/-- **On points the two fields stand at different ones**: the product vanishes on two fields at the
same point. -/
theorem product_samePoint (hn : n = 0) {i j : ι} (hij : i ≠ j)
    (u v : SideForm n N (bif inA then aPart else aPartᶜ)) {y : N}
    {α β : SideForm n N (bif inA then aPart else aPartᶜ)} (hα : ∀ z ≠ y, α.2.1 z = 0)
    (hβ : ∀ z ≠ y, β.2.1 z = 0) :
    simpleOperator (ρ := ρ) (deg := deg) oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v)
        [fieldVariable inA ⟨[i], List.cons_ne_nil _ _⟩ α,
          fieldVariable inA ⟨[j], List.cons_ne_nil _ _⟩ β] = 0 := by
  have h0 : ∀ f : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (wedgeSide u α).1]→L[ℝ] ℝ, f = 0 →
      Manifold.integral (𝓡 n) oN f = 0 := fun f hf => hf ▸ integral_zero_form oN _
  rw [product_two oN inA hij, valueAtField, dif_pos rfl, dif_pos hn,
    finsum_eq_zero_of_forall_eq_zero, mul_zero]
  intro p
  by_cases hp : p = y
  · subst hp
    have h1 : awayFrom hn p (fieldVariable (ρ := ρ) (deg := deg) inA ⟨[j], List.cons_ne_nil _ _⟩ β)
        =
        fieldVariable inA ⟨[j], List.cons_ne_nil _ _⟩ ⟨β.1, 0⟩ := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun z => ?_)))
      by_cases hz : z = p
      · exact if_pos hz
      · exact (if_neg hz).trans (hβ z hz)
    rw [List.map_cons, h1, letterIntegral_zero, smul_zero]
  · rw [h0, Complex.ofReal_zero, zero_smul]
    funext z
    by_cases hz : z = p
    · subst hz
      refine (if_pos rfl).trans ?_
      have h := Manifold.WedgeAlgebra.wedgeAt_smul_right (E := EuclideanSpace ℝ (Fin n)) (0 : ℝ)
        (show EuclideanSpace ℝ (Fin n) [⋀^Fin u.1]→L[ℝ] ℝ from u.2.1 z)
        (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin α.1]→L[ℝ] ℝ)
      rw [zero_smul, zero_smul] at h
      exact (congrArg (Manifold.wedgeAt _) (hα z hp)).trans h
    · exact if_neg hz

/-- The product of `∫ u [𝔸^i]` and `∫ v [𝔸^j]` vanishes on the zero form followed by another field.
-/
theorem product_zero {i j k : ι}
    (u v α : SideForm n N (bif inA then aPart else aPartᶜ)) (q : ℕ) :
    simpleOperator (ρ := ρ) (deg := deg) oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v)
        [fieldVariable inA ⟨[i, j], List.cons_ne_nil _ _⟩ ⟨q, 0⟩,
          fieldVariable inA ⟨[k], List.cons_ne_nil _ _⟩ α] = 0 := by
  rw [simpleOperator_two oN inA _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩,
    multipliedValue_letterIntegral_eq_zero oN inA, multipliedValue_letterIntegral_eq_zero oN inA,
    multipliedValue_letterIntegral_eq_zero oN inA, multipliedValue_letterIntegral_eq_zero oN inA]
  · simp
  all_goals simp [lettersOut, wordSplits, fieldVariable, fieldWord]

/-- **The example of p.56**: the operator `∫ f [𝔸^k] δ²/δ𝔸^iδ𝔸^j` takes the product of `∫ u [𝔸^i]`
and `∫ v [𝔸^j]` to the integral of the product of the three forms and `[𝔸^k]`. -/
theorem secondDerivative_product {i j k : ι} (hij : i ≠ j)
    (u v f α : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator (ρ := ρ) (deg := deg) oN inA [i, j] (oneTerm [[k]] f)
        (simpleOperator oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v))
        [fieldVariable inA ⟨[k], List.cons_ne_nil _ _⟩ α] =
      koszulSign _ f.1 (compositeDegree n inA 1 - α.1) *
        (koszulSign _ u.1 (compositeDegree n inA 2 - (f.1 + α.1 : ℕ)) *
        (koszulSign _ v.1 (compositeDegree n inA 1 - (u.1 + (f.1 + α.1) : ℕ)) *
          integralSeries oN (wedgeSide v (wedgeSide u (wedgeSide f α))))) := by
  have h := product_composite (ρ := ρ) (deg := deg) oN inA hij u v (wedgeSide f α)
  have h0 := product_zero (ρ := ρ) (deg := deg) (i := i) (j := j) (k := k) oN inA u v α f.1
  have h1 : oneTerm [[k]] f (List.map fieldWord [fieldVariable (ρ := ρ) (deg := deg) inA
      ⟨[k], List.cons_ne_nil _ _⟩ α]) = f := if_pos rfl
  have h2 : oneTerm [[k]] f [] = ⟨f.1, 0⟩ := if_neg (by simp)
  generalize simpleOperator oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v) = G at h h0 ⊢
  have hv := fun σ => valueAtField_field (R := LaurentSeries ℂ) oN inA
    ⟨[i, j], List.cons_ne_nil _ _⟩ σ G
  rw [simpleOperator_singleton, multipliedValue, multipliedValue, if_neg (List.cons_ne_nil _ _),
    if_neg (List.cons_ne_nil _ _), add_zero, add_zero, h1, List.map_nil, h2, List.foldl_cons,
    List.foldl_nil, List.foldl_nil, timesField_fieldVariable, one_mul, hv, hv, h, h0, mul_zero,
    add_zero]
  rfl

/-- Taking letters out leaves the number of words. -/
theorem length_of_mem_lettersOut {R : Type} [Ring R] {inA : Bool} {Is : List (List ι)} :
    ∀ {d}, d ∈ lettersOut R n inA Is → d.1.length = Is.length := by
  induction Is with
  | nil => simp [lettersOut]
  | cons I Is ih =>
    intro d hd
    simp only [lettersOut, List.mem_append, List.mem_map, List.mem_filter] at hd
    rcases hd with ⟨s, -, rfl⟩ | ⟨s, hs, rfl⟩
    · rfl
    · exact congrArg (· + 1) (ih hs)

/-- The product of `∫ u [𝔸^i]` and `∫ v [𝔸^j]` vanishes on `[𝔸^i 𝔸^j]` followed by other fields. -/
theorem product_composite_cons {i j : ι}
    (u v α : SideForm n N (bif inA then aPart else aPartᶜ))
    {l : List (compositeSpace n N ι ρ aPart deg).Point} (hl : l ≠ []) :
    simpleOperator oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v)
        (fieldVariable inA ⟨[i, j], List.cons_ne_nil _ _⟩ α :: l) = 0 := by
  have hl' := List.length_pos_iff.2 hl
  have h : ∀ S T : List (compositeSpace n N ι ρ aPart deg).Point, 1 < S.length + T.length →
      (S.map fieldWord ≠ [[i]] ∨ T.map fieldWord ≠ [[j]]) →
      multipliedValue oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v) S T = 0 :=
    fun S T h1 h2 => multipliedValue_letterIntegral_eq_zero oN inA v u h2 fun d hd => by
      by_cases hT : T = []
      · refine Or.inl fun h3 => ?_
        have h4 := length_of_mem_lettersOut hd
        rw [h3, List.length_map] at h4
        simp [hT, ← h4] at h1
      · exact Or.inr (Or.inr hT)
  rw [QuantisationTheory.BVBFV.simpleOperator_eq_splitSum, splitSum_cons]
  refine (congrArg₂ (· + ·) (List.sum_eq_zero fun x hx => ?_)
    (List.sum_eq_zero fun x hx => ?_)).trans (add_zero 0)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have h1 := (length_and_degree_of_mem_splits hs).1
    simp only [QuantisationTheory.BVBFV.divisionTerm]
    rw [h _ _ (by simp; omega) (Or.inl (by simp [fieldWord, fieldVariable])), ite_self, mul_zero]
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have h1 := (length_and_degree_of_mem_splits hs).1
    simp only [QuantisationTheory.BVBFV.divisionTerm]
    rw [h _ _ (by simp; omega) (Or.inr (by simp [fieldWord, fieldVariable])), ite_self, mul_zero,
      mul_zero]

/-- **The value of p.52**: `∫ f δ²/δ𝔸^iδ𝔸^j` takes the product of `∫ u [𝔸^i]` and `∫ v [𝔸^j]` to the
integral of the product of the three forms. -/
theorem secondDerivative_value {i j : ι} (hij : i ≠ j)
    (u v f : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator (ρ := ρ) (deg := deg) oN inA [i, j] (oneTerm [] f)
        (simpleOperator oN inA [] (oneTerm [[i]] u) (letterIntegral oN inA j v)) =
      (koszulSign _ u.1 (compositeDegree n inA 2 - f.1) *
        (koszulSign _ v.1 (compositeDegree n inA 1 - (u.1 + f.1 : ℕ)) *
          integralSeries oN (wedgeSide v (wedgeSide u f)))) • one := by
  funext l
  refine (simpleOperator_derivative oN inA ⟨[i, j], List.cons_ne_nil _ _⟩ (fun k T => ?_) f l).trans
    ?_
  · by_cases hT : T = []
    · rw [hT, product_composite oN inA hij, wedgeSide_zero, wedgeSide_zero, integralSeries]
      simp [integral_zero_form]
    · exact product_composite_cons oN inA u v _ hT
  · by_cases hl : l = []
    · rw [hl, product_composite oN inA hij, Pi.smul_apply, one_nil, smul_eq_mul, mul_one]
    · rw [product_composite_cons oN inA u v _ hl, Pi.smul_apply, one, if_neg (by simpa using hl),
        smul_zero]

/-- **A derivative after a simple operator** (p.57) hits one of the composite fields that the
operator multiplies, or the two act independently. -/
theorem derivative_after_operator (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (J K : {J : List ι // J ≠ []}) (Is : List (List ι))
    (m f : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator oN inA J.1 (oneTerm [] f) (simpleOperator oN inA K.1 (oneTerm (J.1 :: Is) m) F) =
      (koszulSign _ m.1 (compositeDegree n inA J.1.length - f.1) : LaurentSeries ℂ) •
        simpleOperator oN inA K.1 (oneTerm Is (wedgeSide m f)) F +
      (koszulSign _ (compositeDegree n inA J.1.length - f.1)
          (wordsDegree n inA (J.1 :: Is) + compositeDegree n inA K.1.length - m.1) :
            LaurentSeries ℂ) •
        simpleOperator oN inA K.1 (oneTerm (J.1 :: Is) m)
          (simpleOperator oN inA J.1 (oneTerm [] f) F) :=
  derivative_simpleOperator oN inA hn hF J (fun h => (K.2 h).elim) Is m f

/-- **A derivative after a multiplication** (p.57): `∫ f δ/δ𝔸^i` after `∫ m [𝔸^i]` is the constant
`± ∫ m f` and the two acting independently. -/
theorem derivative_after_multiplication (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) (i : ι)
    (m f : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator oN inA [i] (oneTerm [] f) (simpleOperator oN inA [] (oneTerm [[i]] m) F) =
      (koszulSign _ m.1 (compositeDegree n inA 1 - f.1) * integralSeries oN (wedgeSide m f) :
          LaurentSeries ℂ) • F +
      (koszulSign _ (compositeDegree n inA 1 - f.1) (compositeDegree n inA 1 + n - m.1) :
            LaurentSeries ℂ) •
        simpleOperator oN inA [] (oneTerm [[i]] m)
          (simpleOperator oN inA [i] (oneTerm [] f) F) := by
  have h : wordsDegree n inA [[i]] + compositeDegree n inA ([] : List ι).length - m.1 =
      compositeDegree n inA 1 + n - m.1 := by
    cases inA <;> simp [wordsDegree, compositeDegree]
  refine (derivative_simpleOperator oN inA hn hF ⟨[i], List.cons_ne_nil _ _⟩ (fun _ => rfl) [] m
    f).trans ?_
  rw [h, simpleOperator_constant oN inA hn hF]
  refine congrArg (· + _) ?_
  rw [integralSeries, mul_smul]
  refine congrArg (_ • ·) (funext fun l => ?_)
  simp [← HahnSeries.single_zero_mul_eq_smul]

/-- **The Leibniz rule** (p.56) for the de Rham differential of the composite fields: it takes the
functional `S = ∫ m [𝔸^{I¹}] ⋯ [𝔸^{Iʳ}]` to that of `-dm`, and `S • F` to `± S • dF` with that
functional times `F` added. -/
theorem leibniz (hn : n ≠ 0) (hA : IsClopen aPart)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (Is : List (List ι)) (m : SideForm n N (bif inA then aPart else aPartᶜ)) :
    fieldDerivation (ρ := ρ) (deg := deg) (simpleOperator oN inA [] (oneTerm Is m) one) =
      -simpleOperator oN inA [] (oneTerm Is (derivativeSide hA m)) one ∧
    fieldDerivation (simpleOperator oN inA [] (oneTerm Is m) F) =
      (koszulSign _ 1 (wordsDegree n inA Is + n - m.1) : LaurentSeries ℂ) •
        simpleOperator oN inA [] (oneTerm Is m) (fieldDerivation F) -
      simpleOperator oN inA [] (oneTerm Is (derivativeSide hA m)) F := by
  refine ⟨fieldDerivation_simpleOperator_one oN inA hn hA Is m,
    (fieldDerivation_simpleOperator_oneTerm oN inA hn hA hF [] Is m).trans ?_⟩
  have h : compositeDegree n inA ([] : List ι).length = n := by
    cases inA <;> simp [compositeDegree]
  rw [h]

end FieldTheoryResults.BVBFV.SimpleOperatorSanity

end
