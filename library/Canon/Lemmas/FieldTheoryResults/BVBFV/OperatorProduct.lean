/-
The composition rule of simple operators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleSeries
import Canon.Lemmas.FieldTheoryResults.BVBFV.SimpleOperator

/-!
# The composition of simple operators

A derivative after a simple operator hits one of the composite fields that the operator multiplies,
or both act on the functional independently.

## Main results

* `FieldTheoryResults.BVBFV.derivative_simpleOperator`: a derivative after a simple operator.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The scalar of a product with fields comes out. -/
theorem foldl_timesField_scalar {R : Type} [CommRing R] {s : Set N} (c : R) (f : SideForm n N s)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) :
    S.foldl timesField (c, f) =
      (c * (S.foldl timesField ((1 : R), f)).1, (S.foldl timesField ((1 : R), f)).2) := by
  induction S generalizing c f with
  | nil => simp
  | cons x S ih =>
    obtain ⟨r | ⟨inA, I, q⟩, α⟩ := x
    · exact ih c f
    · rw [List.foldl_cons, List.foldl_cons]
      refine (ih _ _).trans (Eq.trans ?_ (congrArg (fun σ : R × SideForm n N s => (c * σ.1, σ.2))
        (ih _ _)).symm)
      simp only [one_mul, mul_assoc]

/-- The degree of a composite field of two words put together. -/
theorem compositeDegree_add (inA : Bool) (p q : ℕ) :
    compositeDegree n inA (p + q) = compositeDegree n inA p + compositeDegree n inA q - n := by
  cases inA
  all_goals
    simp only [compositeDegree, Bool.false_eq_true, if_false, if_true]
    push_cast
    ring

/-- The total degree of the composite fields of some words. -/
def wordsDegree (n : ℕ) (inA : Bool) (Is : List (List ι)) : ℤ :=
  (Is.map fun I => compositeDegree n inA I.length).sum

/-- Dividing a word. -/
theorem length_of_mem_wordSplits {R : Type} [Ring R] {c : ℤ} {I : List ι} :
    ∀ {s}, s ∈ wordSplits R c I → s.1.length + s.2.1.length = I.length := by
  induction I with
  | nil => simp [wordSplits]
  | cons i I ih =>
    intro s hs
    simp only [wordSplits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨t, ht, rfl | rfl⟩ := hs
    · simp only [List.length_cons, ← ih ht]
      omega
    · simp only [List.length_cons, ← ih ht]
      omega

/-- Taking letters out changes the degree by that of their field. -/
theorem wordsDegree_of_mem_lettersOut {R : Type} [Ring R] {inA : Bool} {Is : List (List ι)} :
    ∀ {d}, d ∈ lettersOut R n inA Is →
      wordsDegree n inA Is = wordsDegree n inA d.1 + compositeDegree n inA d.2.1.length - n := by
  induction Is with
  | nil => simp [lettersOut]
  | cons I Is ih =>
    intro d hd
    simp only [lettersOut, List.mem_append, List.mem_map, List.mem_filter] at hd
    rcases hd with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have h := compositeDegree_add (n := n) inA s.1.length s.2.1.length
      rw [length_of_mem_wordSplits hs.1] at h
      simp only [wordsDegree, List.map_cons, List.sum_cons, h]
      ring
    · have h := ih hs
      simp only [wordsDegree, List.map_cons, List.sum_cons] at h ⊢
      rw [h]
      ring

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- A variable is moved past the new field. -/
theorem valueAtField_cons (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) (K : List ι)
    (σ : LaurentSeries ℂ × SideForm n N (bif inA then aPart else aPartᶜ))
    (y : (compositeSpace n N ι ρ aPart deg).Point)
    (T : List (compositeSpace n N ι ρ aPart deg).Point) :
    valueAtField oN inA K σ F (y :: T) =
      koszulSign _ ((compositeSpace n N ι ρ aPart deg).degree y.1)
          (compositeDegree n inA K.length - σ.2.1) *
        valueAtField oN inA K σ (fun k => F (y :: k)) T := by
  by_cases hK : K = []
  · subst hK
    rw [valueAtField_nil hn, valueAtField_nil hn]
    by_cases hq : σ.2.1 = n
    · have h0 : compositeDegree n inA ([] : List ι).length - σ.2.1 = 0 := by
        rw [hq]
        cases inA <;> simp [compositeDegree]
      rw [h0, koszulSign_zero_right, one_mul]
    · have h0 : Manifold.integral (𝓡 n) oN σ.2.2.1 = 0 := by
        simp [Manifold.integral, hq]
      rw [h0]
      simp
  · rw [valueAtField_field oN inA ⟨K, hK⟩ σ F, valueAtField_field oN inA ⟨K, hK⟩ σ]
    have h := hF.2.2 [] T (fieldVariable inA ⟨K, hK⟩ σ.2) y
    rw [List.nil_append, List.nil_append] at h
    rw [h, koszulSign_comm, mul_left_comm]
    rfl

omit [T2Space N] [CompactSpace N] in
/-- The degree of fields on a part: that of their words less their form degrees. -/
theorem listDegree_of_onPart {S : List (compositeSpace n N ι ρ aPart deg).Point}
    (hS : OnPart inA S) :
    (compositeSpace n N ι ρ aPart deg).listDegree S = wordsDegree n inA (S.map fieldWord) -
      ((S.map QuantisationTheory.BVBFV.fieldDegree).sum : ℕ) := by
  induction S with
  | nil => simp [GradedSpace.listDegree, wordsDegree]
  | cons x S ih =>
    have hx := hS x List.mem_cons_self
    rw [listDegree_cons, ih fun z hz => hS z (List.mem_cons_of_mem _ hz)]
    obtain ⟨r | ⟨b, I, q⟩, α⟩ := x
    · obtain ⟨I, hI⟩ := hx
      simp [CompositeIndex.block?] at hI
    · obtain ⟨I', hI⟩ := hx
      obtain rfl : b = inA := congrArg Prod.fst (Option.some.inj hI)
      simp only [wordsDegree, List.map_cons, List.sum_cons]
      push_cast
      show compositeDegree n b I.1.length - (q : ℤ) + _ = compositeDegree n b I.1.length + _ -
        ((q : ℤ) + _)
      ring

/-- The sign of moving a variable past the multiplied fields of a term is that of moving it past
the operator, once it stands before the new field. -/
theorem koszulSign_mul_valueAtField (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {S : List (compositeSpace n N ι ρ aPart deg).Point} (hS : OnPart inA S) (K : List ι)
    (c : LaurentSeries ℂ) (f : SideForm n N (bif inA then aPart else aPartᶜ))
    {Is Is' : List (List ι)} {d : ℤ} (hd : Is' = Is → Even (wordsDegree n inA (S.map fieldWord) +
      compositeDegree n inA K.length - f.1 - d))
    (y : (compositeSpace n N ι ρ aPart deg).Point)
    (T : List (compositeSpace n N ι ρ aPart deg).Point) :
    koszulSign _ ((compositeSpace n N ι ρ aPart deg).degree y.1)
        ((compositeSpace n N ι ρ aPart deg).listDegree S) *
      valueAtField oN inA K (S.foldl timesField (c, oneTerm Is f Is')) F (y :: T) =
    koszulSign _ ((compositeSpace n N ι ρ aPart deg).degree y.1) d *
      valueAtField oN inA K (S.foldl timesField (c, oneTerm Is f Is')) (fun k => F (y :: k)) T := by
  by_cases h : Is' = Is
  · rw [valueAtField_cons oN inA hn hF, ← mul_assoc, ← koszulSign_add_right]
    refine congrArg (· * _) ?_
    have h1 : (S.foldl timesField (c, oneTerm Is f Is')).2.1 =
        f.1 + (S.map QuantisationTheory.BVBFV.fieldDegree).sum := by
      refine (congrArg Sigma.fst (foldl_timesField S hS (c, oneTerm Is f Is')).2).trans ?_
      rw [oneTerm, if_pos h]
      rfl
    set q : ℕ := (S.map QuantisationTheory.BVBFV.fieldDegree).sum
    rw [h1, listDegree_of_onPart inA hS, show wordsDegree n inA (S.map fieldWord) - (q : ℤ) +
        (compositeDegree n inA K.length - ((f.1 + q : ℕ) : ℤ)) =
        d + (wordsDegree n inA (S.map fieldWord) + compositeDegree n inA K.length - f.1 - d -
          ((q : ℤ) + q)) by push_cast; ring,
      koszulSign_add_right, koszulSign_of_even _ ((hd h).sub (Even.add_self _)), mul_one]
  · rw [valueAtField_oneTerm_eq_zero oN inA h f K c S _ fun hK k => field_zero hF ..,
      valueAtField_oneTerm_eq_zero oN inA h f K c S T fun hK k => ?_, mul_zero, mul_zero]
    exact ResidualStates.map_zero_vector hF [y] T (Sum.inr (inA, ⟨K, hK⟩, k))

/-- The same for all terms of a division. -/
theorem koszulSign_mul_multipliedValue (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {S : List (compositeSpace n N ι ρ aPart deg).Point} (hS : OnPart inA S) (K : List ι)
    (f : SideForm n N (bif inA then aPart else aPartᶜ)) (Is : List (List ι))
    (y : (compositeSpace n N ι ρ aPart deg).Point)
    (T : List (compositeSpace n N ι ρ aPart deg).Point) :
    koszulSign _ ((compositeSpace n N ι ρ aPart deg).degree y.1)
        ((compositeSpace n N ι ρ aPart deg).listDegree S) *
      multipliedValue oN inA K (oneTerm Is f) F S (y :: T) =
    koszulSign _ ((compositeSpace n N ι ρ aPart deg).degree y.1)
        (wordsDegree n inA Is + compositeDegree n inA K.length - f.1) *
      multipliedValue oN inA K (oneTerm Is f) (fun k => F (y :: k)) S T := by
  rw [multipliedValue, multipliedValue, mul_add, mul_add,
    koszulSign_mul_valueAtField oN inA hn hF hS K 1 f (fun h => ?_) y T]
  · refine congrArg₂ (· + ·) rfl ?_
    split_ifs with hK
    · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
      refine koszulSign_mul_valueAtField oN inA hn hF hS d.2.1 d.2.2 f (fun h => ?_) y T
      have h0 : compositeDegree n inA K.length = n := by
        subst hK
        cases inA <;> simp [compositeDegree]
      rw [wordsDegree_of_mem_lettersOut hd, h, h0]
      exact ⟨compositeDegree n inA d.2.1.length - n, by ring⟩
    · rw [mul_zero, mul_zero]
  · rw [h, sub_self]
    exact Even.zero

omit [T2Space N] [CompactSpace N] in
/-- The product of a term with a form. -/
theorem wedgeSide_oneTerm {s t : Set N} (I : List ι) (Is Is' : List (List ι)) (m : SideForm n N s)
    (f : SideForm n N t) :
    wedgeSide (oneTerm (I :: Is) m (I :: Is')) f = oneTerm Is (wedgeSide m f) Is' := by
  by_cases h : Is' = Is
  · rw [oneTerm, oneTerm, if_pos h, if_pos (congrArg _ h)]
  · rw [oneTerm, oneTerm, if_neg h, if_neg fun h' => h (List.cons.inj h').2]
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun y => ?_)))
    have h := Manifold.WedgeAlgebra.wedgeAt_smul_left (E := EuclideanSpace ℝ (Fin n)) (0 : ℝ)
      (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin m.1]→L[ℝ] ℝ)
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin f.1]→L[ℝ] ℝ from f.2.1 y)
    rw [zero_smul, zero_smul] at h
    exact h

/-- A derivative that hits one of the fields of an operator multiplies its coefficient.  If the
operator has no derivative of its own the field is to be one letter, which cannot be divided. -/
theorem multipliedValue_cons {K : List ι} (J : {J : List ι // J ≠ []})
    (hJ : K = [] → J.1.length = 1) (Is : List (List ι))
    (m f : SideForm n N (bif inA then aPart else aPartᶜ))
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) :
    multipliedValue oN inA K (oneTerm (J.1 :: Is) m) F (fieldVariable inA J f :: S) T =
      koszulSign _ m.1 (compositeDegree n inA J.1.length - f.1) *
        multipliedValue oN inA K (oneTerm Is (wedgeSide m f)) F S T := by
  have hv : ∀ (I : List ι) (c : LaurentSeries ℂ) (ws : List (List ι)),
      valueAtField oN inA I ((fieldVariable inA J f :: S).foldl timesField
        (c, oneTerm (J.1 :: Is) m (J.1 :: ws))) F T =
      koszulSign _ m.1 (compositeDegree n inA J.1.length - f.1) * valueAtField oN inA I
        (S.foldl timesField (c, oneTerm Is (wedgeSide m f) ws)) F T := fun I c ws => by
    have h1 : (oneTerm (J.1 :: Is) m (J.1 :: ws)).1 = m.1 := by
      unfold oneTerm
      split_ifs <;> rfl
    rw [List.foldl_cons, timesField_fieldVariable, wedgeSide_oneTerm, foldl_timesField_scalar,
      foldl_timesField_scalar c, valueAtField, valueAtField, ← mul_assoc, ← mul_assoc, h1,
      mul_comm c]
  have hw : (fieldVariable (ρ := ρ) (deg := deg) inA J f :: S).map fieldWord =
      J.1 :: S.map fieldWord := rfl
  rw [multipliedValue, multipliedValue, hw, hv, mul_add]
  refine congrArg₂ (· + ·) rfl ?_
  split_ifs with hK
  · have hl : lettersOut (LaurentSeries ℂ) n inA (J.1 :: S.map fieldWord) =
        (lettersOut (LaurentSeries ℂ) n inA (S.map fieldWord)).map fun s => (J.1 :: s.1, s.2) := by
      obtain ⟨i, hi⟩ := List.length_eq_one_iff.1 (hJ hK)
      simp [hi, lettersOut, wordSplits]
    rw [hl, List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun d _ => hv d.2.1 d.2.2 d.1)
  · rw [mul_zero]

/-- A simple operator on a list with a new field: the field is one of those that the operator
multiplies, or the operator does not see it. -/
theorem simpleOperator_fieldVariable (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {K : List ι} (J : {J : List ι // J ≠ []}) (hJ : K = [] → J.1.length = 1) (Is : List (List ι))
    (m f : SideForm n N (bif inA then aPart else aPartᶜ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    simpleOperator oN inA K (oneTerm (J.1 :: Is) m) F (fieldVariable inA J f :: l) =
      koszulSign _ m.1 (compositeDegree n inA J.1.length - f.1) *
        simpleOperator oN inA K (oneTerm Is (wedgeSide m f)) F l +
      koszulSign _ (compositeDegree n inA J.1.length - f.1)
          (wordsDegree n inA (J.1 :: Is) + compositeDegree n inA K.length - m.1) *
        simpleOperator oN inA K (oneTerm (J.1 :: Is) m) (insertion (fieldVariable inA J f) F)
          l := by
  rw [simpleOperator_eq_splitSum, simpleOperator_eq_splitSum, simpleOperator_eq_splitSum,
    splitSum_cons, ← splitSum_const_mul, ← splitSum_const_mul]
  refine congrArg₂ (· + ·) (splitSum_congr fun S T _ => ?_) (splitSum_congr fun S T _ => ?_)
  · have h : OnPart inA (fieldVariable (ρ := ρ) (deg := deg) inA J f :: S) ↔ OnPart inA S :=
      ⟨fun h z hz => h z (List.mem_cons_of_mem _ hz), fun h => List.forall_mem_cons.2 ⟨⟨_, rfl⟩, h⟩⟩
    by_cases hS : OnPart inA S
    · rw [divisionTerm, divisionTerm, if_pos hS, if_pos (h.2 hS), multipliedValue_cons oN inA J hJ]
    · rw [divisionTerm, divisionTerm, if_neg hS, if_neg fun h' => hS (h.1 h'), mul_zero]
  · by_cases hS : OnPart inA S
    · rw [divisionTerm, divisionTerm, if_pos hS, if_pos hS]
      exact koszulSign_mul_multipliedValue oN inA hn hF hS K m (J.1 :: Is) _ T
    · rw [divisionTerm, divisionTerm, if_neg hS, if_neg hS, mul_zero, mul_zero]

omit [T2Space N] [CompactSpace N] in
/-- The product with the zero form is zero. -/
theorem wedgeSide_zero {s t : Set N} (f : SideForm n N s) (q : ℕ) :
    wedgeSide f (⟨q, 0⟩ : SideForm n N t) = ⟨f.1 + q, 0⟩ := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun y => ?_)))
  have h := Manifold.WedgeAlgebra.wedgeAt_smul_right (E := EuclideanSpace ℝ (Fin n)) (0 : ℝ)
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin f.1]→L[ℝ] ℝ from f.2.1 y)
    (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ)
  rw [zero_smul, zero_smul] at h
  exact h

/-- The image of a simple operator vanishes at the zero form. -/
theorem simpleOperator_zero_form (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (K : List ι) (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (J : {J : List ι // J ≠ []}) (q : ℕ) (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    simpleOperator oN inA K L F (fieldVariable inA J ⟨q, 0⟩ :: l) = 0 := by
  have h1 : ∀ (I : List ι) c f (S T : List (compositeSpace n N ι ρ aPart deg).Point),
      valueAtField oN inA I (S.foldl timesField (timesField (c, f) (fieldVariable inA J ⟨q, 0⟩)))
        F T = 0 := fun I c f S T => by
      have h : timesField (c, f) (fieldVariable (ρ := ρ) (aPart := aPart) (deg := deg) inA J
          ⟨q, 0⟩) = (c * koszulSign _ f.1 (compositeDegree n inA J.1.length - q), ⟨f.1 + q, 0⟩) :=
        Prod.ext rfl (wedgeSide_zero f q)
      obtain ⟨c', k, h'⟩ := foldl_timesField_zero (R := LaurentSeries ℂ) (n := n) (N := N)
        (s := bif inA then aPart else aPartᶜ)
        (c * koszulSign _ f.1 (compositeDegree n inA J.1.length - q)) (f.1 + q) S
      rw [h, h']
      exact valueAtField_zero_form oN inA I c' k fun hI => field_zero hF ..
  have h2 : ∀ (I : List ι) σ (T : List (compositeSpace n N ι ρ aPart deg).Point),
      valueAtField oN inA I σ F (fieldVariable inA J ⟨q, 0⟩ :: T) = 0 := fun I σ T => by
    by_cases hI : I = []
    · rw [hI, valueAtField_nil hn, field_zero hF, smul_zero, mul_zero]
    · refine (valueAtField_field oN inA ⟨I, hI⟩ σ F _).trans ?_
      exact (congrArg _ (ResidualStates.map_zero_vector hF [_] T _)).trans (mul_zero _)
  rw [simpleOperator_eq_splitSum, splitSum_cons]
  simp [splitSum, divisionTerm, multipliedValue, h1, h2]

/-- **A derivative after a simple operator** hits one of the composite fields that the operator
multiplies, or both act on the functional independently. -/
theorem derivative_simpleOperator (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {K : List ι} (J : {J : List ι // J ≠ []}) (hJ : K = [] → J.1.length = 1) (Is : List (List ι))
    (m f : SideForm n N (bif inA then aPart else aPartᶜ)) :
    simpleOperator oN inA J.1 (oneTerm [] f) (simpleOperator oN inA K (oneTerm (J.1 :: Is) m) F) =
      (koszulSign _ m.1 (compositeDegree n inA J.1.length - f.1) : LaurentSeries ℂ) •
        simpleOperator oN inA K (oneTerm Is (wedgeSide m f)) F +
      (koszulSign _ (compositeDegree n inA J.1.length - f.1)
          (wordsDegree n inA (J.1 :: Is) + compositeDegree n inA K.length - m.1) :
            LaurentSeries ℂ) •
        simpleOperator oN inA K (oneTerm (J.1 :: Is) m)
          (simpleOperator oN inA J.1 (oneTerm [] f) F) := by
  funext l
  rw [simpleOperator_derivative oN inA J (simpleOperator_zero_form oN inA hn hF K _ J) f l,
    simpleOperator_fieldVariable oN inA hn hF J hJ,
    show simpleOperator oN inA J.1 (oneTerm [] f) F = insertion (fieldVariable inA J f) F from
      funext fun k => simpleOperator_derivative oN inA J (field_zero hF inA J) f k]
  rfl

end FieldTheoryResults.BVBFV
