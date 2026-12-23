/-
The derivation of the composite fields after a simple operator.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.DerivationBracket
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleDerivation
import Canon.Lemmas.FieldTheoryResults.BVBFV.OperatorProduct

/-!
# Simple operators and the de Rham differential

The derivation of the composite fields by their de Rham differential passes a simple operator up to
the operator with the differential of its coefficient.  For operators without derivative this is the
Leibniz rule for the product with a local functional.

## Main definitions

* `FieldTheoryResults.BVBFV.derivativeSide`: the differential of a form on a part of the boundary.

## Main results

* `FieldTheoryResults.BVBFV.fieldDerivation_simpleOperator`: the derivation of the image.
* `FieldTheoryResults.BVBFV.fieldDerivation_simpleOperator_oneTerm`: the same for one coefficient.
* `FieldTheoryResults.BVBFV.fieldDerivation_simpleOperator_one`: the derivation of a local functional.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The de Rham differential of a form on a part of the boundary. -/
def derivativeSide (hA : IsClopen aPart) {inA : Bool}
    (f : SideForm n N (bif inA then aPart else aPartᶜ)) :
    SideForm n N (bif inA then aPart else aPartᶜ) :=
  ⟨f.1 + 1, (derivativeForm (sideGraded f)).2, derivativeForm_mem hA f.2.2⟩

/-- The differentials of the coefficients of one term. -/
theorem derivativeSide_oneTerm (hA : IsClopen aPart) {inA : Bool} (Is : List (List ι))
    (m : SideForm n N (bif inA then aPart else aPartᶜ)) :
    (fun Is' => derivativeSide hA (oneTerm Is m Is')) = oneTerm Is (derivativeSide hA m) := by
  funext Is'
  unfold oneTerm
  split_ifs
  · rfl
  · exact congrArg (Sigma.mk (m.1 + 1))
      (Subtype.ext (map_zero (Manifold.extDerivLinear (𝓡 n) N m.1)))

/-- The constant one has no fields to derive. -/
theorem fieldDerivation_one :
    fieldDerivation (one : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) =
      0 := by
  have h : ∀ pre l, fieldDerivationAux
      (one : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) pre l = 0 := by
    intro pre l
    induction l generalizing pre with
    | nil => rfl
    | cons x l ih => simp [fieldDerivationAux, ih, one]
  exact funext (h [])

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- The derivation of the value of a coefficient on collapsed and other variables. -/
theorem derivation_collapsedSeries (hA : IsClopen aPart)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {γ : GradedForm n N} (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1)
    {S : List (compositeSpace n N ι ρ aPart deg).Point} (hS : OnPart inA S)
    (T : List (compositeSpace n N ι ρ aPart deg).Point) (J : List ι) :
    derivation (fieldMap ι ρ deg hA) (fun S' => collapsedSeries oN inA J γ F S' T) S +
        koszulSign _ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree S) *
          derivation (fieldMap ι ρ deg hA) (fun T' => collapsedSeries oN inA J γ F S T') T =
      koszulSign _ 1 ((compositeSpace n N ι ρ aPart deg).listDegree S + insertedDegree inA J γ S) *
          collapsedSeries oN inA J γ (derivation (fieldMap ι ρ deg hA) F) S T -
        collapsedSeries oN inA J (derivativeForm γ) F S T := by
  ext m
  have h := derivation_frontTerm oN [] hF hA hγ hS T m (J := J)
  have h0 : ∀ (γ : GradedForm n N) (G : List (compositeSpace n N ι ρ aPart deg).Point →
      LaurentSeries ℂ) (S' T' : List (compositeSpace n N ι ρ aPart deg).Point),
      frontTerm oN inA J γ G [] S' T' m = (collapsedSeries oN inA J γ G S' T').coeff m :=
    fun γ G S' T' => by
      rw [coeff_collapsedSeries, frontTerm]
      simp [GradedSpace.listDegree, koszulSign]
  simp only [h0] at h
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, QuantisationTheory.BVBFV.coeff_koszulSign_mul,
    QuantisationTheory.BVBFV.coeff_koszulSign_mul, coeff_derivation, coeff_derivation, h]
  simp [GradedSpace.listDegree, signParity, koszulSign]

/-- The derivation of a term of an operator whose degree has the parity of `d`. -/
theorem derivation_collapsedSeries_of_even (hA : IsClopen aPart)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {S : List (compositeSpace n N ι ρ aPart deg).Point} (hS : OnPart inA S)
    (T : List (compositeSpace n N ι ρ aPart deg).Point) (K : List ι)
    {f : SideForm n N (bif inA then aPart else aPartᶜ)} {d : ℤ}
    (hd : f.2 = 0 ∨ Even (wordsDegree n inA (S.map fieldWord) +
      compositeDegree n inA K.length - f.1 - d)) :
    derivation (fieldMap ι ρ deg hA)
        (fun S' => collapsedSeries oN inA K (sideGraded f) F S' T) S +
        koszulSign _ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree S) *
          derivation (fieldMap ι ρ deg hA)
            (fun T' => collapsedSeries oN inA K (sideGraded f) F S T') T =
      koszulSign _ 1 d * collapsedSeries oN inA K (sideGraded f)
          (derivation (fieldMap ι ρ deg hA) F) S T -
        collapsedSeries oN inA K (sideGraded (derivativeSide hA f)) F S T := by
  rw [derivation_collapsedSeries oN inA hA hF f.2.2 hS T K]
  refine congrArg (· - collapsedSeries oN inA K (derivativeForm (sideGraded f)) F S T) ?_
  rcases hd with hf | ⟨k, hk⟩
  · have h2 : collapsedSeries oN inA K (sideGraded f) (derivation (fieldMap ι ρ deg hA) F) S T =
        0 := by
      rw [sideGraded, hf]
      exact collapsedSeries_zero (derivation_mem _ hF) K f.1 S T
    rw [h2, mul_zero, mul_zero]
  · set q : ℕ := (S.map QuantisationTheory.BVBFV.fieldDegree).sum
    by_cases h0 : K = [] ∧ f.1 + q ≠ n
    · have h2 : collapsedSeries oN inA K (sideGraded f) (derivation (fieldMap ι ρ deg hA) F) S T =
          0 := by
        ext m
        rw [coeff_collapsedSeries]
        have h3 := frontTerm_eq_zero_of_degree_ne oN (F := derivation (fieldMap ι ρ deg hA) F)
          (inA := inA) [] (sideGraded f) S T m h0.1 h0.2
        rw [frontTerm] at h3
        simpa [GradedSpace.listDegree, koszulSign] using h3
      rw [h2, mul_zero, mul_zero]
    · have h2 : (compositeSpace n N ι ρ aPart deg).listDegree S +
          insertedDegree inA K (sideGraded f) S = d + 2 * (k - q) := by
        rw [listDegree_of_onPart inA hS, insertedDegree]
        split_ifs with hK
        · have h3 : f.1 + q = n := by_contra fun h3 => h0 ⟨hK, h3⟩
          have h4 : compositeDegree n inA K.length = f.1 + q := by
            rw [hK, ← Nat.cast_add, h3]
            cases inA <;> simp [compositeDegree]
          rw [h4] at hk
          linarith
        · show _ - (q : ℤ) + (_ - ((f.1 + q : ℕ) : ℤ)) = _
          rw [Nat.cast_add]
          linarith
      rw [h2, koszulSign_add_right, koszulSign_of_even _ (even_two_mul _), mul_one]

omit [T2Space N] [CompactSpace N] in
/-- Variables of the same kinds are on a part together and have the same words. -/
theorem onPart_congr {S S' : List (compositeSpace n N ι ρ aPart deg).Point}
    (h : (S'.map fun x => CompositeIndex.block? x.1) = S.map fun x => CompositeIndex.block? x.1) :
    (OnPart inA S' ↔ OnPart inA S) ∧ S'.map fieldWord = S.map fieldWord := by
  have hon : ∀ l : List (compositeSpace n N ι ρ aPart deg).Point,
      OnPart inA l ↔ ∀ o ∈ l.map (fun x => CompositeIndex.block? x.1), ∃ I, o = some (inA, I) :=
    fun l => by
      simp only [OnPart, List.mem_map]
      exact ⟨fun h _ ⟨x, hx, hxo⟩ => hxo ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
  have hw : ∀ l : List (compositeSpace n N ι ρ aPart deg).Point, l.map fieldWord =
      (l.map fun x => CompositeIndex.block? x.1).map fun o => (o.getD (true, [])).2 := fun l => by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => (getD_block_snd true x).symm
  exact ⟨by rw [hon, h, ← hon], by rw [hw, h, ← hw]⟩

/-- The terms of a division: the words of the coefficient, and the word that is put in. -/
def operatorTerms (n : ℕ) (inA : Bool) (J : List ι) (Is : List (List ι)) :
    List (LaurentSeries ℂ × List ι × List (List ι)) :=
  (1, J, Is) ::
    if J = [] then (lettersOut _ n inA Is).map fun d => (d.2.2, d.2.1, d.1) else []

/-- A division as the sum of its terms. -/
theorem divisionTerm_eq_sum (hn : n ≠ 0) {S : List (compositeSpace n N ι ρ aPart deg).Point}
    (hS : OnPart inA S) (J : List ι)
    (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (T : List (compositeSpace n N ι ρ aPart deg).Point) :
    divisionTerm oN inA J L F S T = ((operatorTerms n inA J (S.map fieldWord)).map fun t =>
      t.1 * collapsedSeries oN inA t.2.1 (sideGraded (L t.2.2)) F S T).sum := by
  rw [divisionTerm_of_onPart hn hS, operatorTerms, List.map_cons, List.sum_cons, one_mul]
  refine congrArg₂ (· + ·) rfl ?_
  split_ifs
  · rw [List.map_map]
    rfl
  · rfl

/-- The contribution of a division to the derivation of a simple operator. -/
theorem derivation_divisionTerm (hn : n ≠ 0) (hA : IsClopen aPart)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (J : List ι) {L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ)} {d : ℤ}
    (hL : ∀ Is, (L Is).2 = 0 ∨
      Even (wordsDegree n inA Is + compositeDegree n inA J.length - (L Is).1 - d))
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) :
    derivation (fieldMap ι ρ deg hA) (fun S' => divisionTerm oN inA J L F S' T) S +
        koszulSign _ (-1) ((compositeSpace n N ι ρ aPart deg).listDegree S) *
          derivation (fieldMap ι ρ deg hA) (fun T' => divisionTerm oN inA J L F S T') T =
      koszulSign _ 1 d * divisionTerm oN inA J L (derivation (fieldMap ι ρ deg hA) F) S T -
        divisionTerm oN inA J (fun Is => derivativeSide hA (L Is)) F S T := by
  by_cases hS : OnPart inA S
  · rw [derivation_fieldMap_congr hA S (g := fun S' => ((operatorTerms n inA J
        (S.map fieldWord)).map fun t => t.1 *
          collapsedSeries oN inA t.2.1 (sideGraded (L t.2.2)) F S' T).sum)
        fun S' h => by
          rw [divisionTerm_eq_sum oN inA hn ((onPart_congr inA h).1.2 hS), (onPart_congr inA h).2]]
    simp only [divisionTerm_eq_sum oN inA hn hS]
    rw [FurtherNotions.BVBFV.derivation_sum_map, FurtherNotions.BVBFV.derivation_sum_map]
    have hd : ∀ t ∈ operatorTerms n inA J (S.map fieldWord), (L t.2.2).2 = 0 ∨
        Even (wordsDegree n inA (S.map fieldWord) + compositeDegree n inA t.2.1.length -
          (L t.2.2).1 - d) := by
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hL _
      · split_ifs at ht with hJ
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
          refine (hL s.1).imp_right fun ⟨k, hk⟩ => ⟨k + compositeDegree n inA s.2.1.length - n, ?_⟩
          have h0 : compositeDegree n inA J.length = n := by
            rw [hJ]
            cases inA <;> simp [compositeDegree]
          rw [h0] at hk
          rw [wordsDegree_of_mem_lettersOut hs]
          linarith
        · exact absurd ht List.not_mem_nil
    generalize operatorTerms n inA J (S.map fieldWord) = ts at hd
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have h1 := derivation_collapsedSeries_of_even oN inA hA hF hS T t.2.1 (hd t (by simp))
      have h2 : ∀ (g : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) l,
          derivation (fieldMap ι ρ deg hA) (fun k => t.1 * g k) l =
            t.1 * derivation (fieldMap ι ρ deg hA) g l := fun g l =>
        congrFun (derivation_smul (fieldMap ι ρ deg hA) t.1 g) l
      simp only [List.map_cons, List.sum_cons, h2]
      linear_combination t.1 * h1 + ih fun t' ht' => hd t' (List.mem_cons_of_mem _ ht')
  · have h0 : ∀ (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
        (G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) S' T',
        ¬ OnPart inA S' → divisionTerm oN inA J L G S' T' = 0 := fun L G S' T' h => if_neg h
    rw [derivation_fieldMap_congr hA S (g := 0) fun S' h =>
      h0 _ _ _ _ fun h' => hS ((onPart_congr inA h).1.1 h')]
    simp only [h0 _ _ S _ hS]
    have h1 := congrFun (derivation_zero_functional (R := LaurentSeries ℂ) (fieldMap ι ρ deg hA)) T
    rw [mul_zero, sub_zero]
    exact (congrArg₂ (· + ·) (congrFun (derivation_zero_functional _) S)
      (congrArg (_ * ·) h1)).trans (by simp)

/-- **The derivation of the fields after a simple operator**, whose degree has the parity of `d`, is
the operator after the derivation less the one with the differentials of the coefficients. -/
theorem fieldDerivation_simpleOperator (hn : n ≠ 0) (hA : IsClopen aPart)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (J : List ι) {L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ)} {d : ℤ}
    (hL : ∀ Is, (L Is).2 = 0 ∨
      Even (wordsDegree n inA Is + compositeDegree n inA J.length - (L Is).1 - d)) :
    fieldDerivation (simpleOperator oN inA J L F) =
      (koszulSign _ 1 d : LaurentSeries ℂ) • simpleOperator oN inA J L (fieldDerivation F) -
        simpleOperator oN inA J (fun Is => derivativeSide hA (L Is)) F := by
  have h0 : ∀ (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
      (G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ),
      simpleOperator oN inA J L G = splitSum (divisionTerm oN inA J L G) := fun L G =>
    funext (simpleOperator_eq_splitSum J L)
  rw [fieldDerivation_eq_derivation_fieldMap hA, fieldDerivation_eq_derivation_fieldMap hA]
  funext l
  rw [h0, derivation_splitSum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, h0,
    ← splitSum_const_mul, eq_sub_iff_add_eq, ← splitSum_add]
  exact splitSum_congr fun S T _ => by
    rw [derivation_divisionTerm oN inA hn hA hF J hL, sub_add_cancel]

/-- **It after a simple operator with one coefficient.** -/
theorem fieldDerivation_simpleOperator_oneTerm (hn : n ≠ 0) (hA : IsClopen aPart)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (J : List ι) (Is : List (List ι)) (m : SideForm n N (bif inA then aPart else aPartᶜ)) :
    fieldDerivation (simpleOperator oN inA J (oneTerm Is m) F) =
      (koszulSign _ 1 (wordsDegree n inA Is + compositeDegree n inA J.length - m.1) :
        LaurentSeries ℂ) • simpleOperator oN inA J (oneTerm Is m) (fieldDerivation F) -
        simpleOperator oN inA J (oneTerm Is (derivativeSide hA m)) F := by
  rw [fieldDerivation_simpleOperator oN inA hn hA hF J, derivativeSide_oneTerm]
  intro Is'
  by_cases h : Is' = Is
  · subst h
    refine Or.inr ?_
    rw [oneTerm, if_pos rfl, sub_self]
    exact Even.zero
  · exact Or.inl (by rw [oneTerm, if_neg h])

/-- **The derivation of a local functional** is that of the differential of its coefficient. -/
theorem fieldDerivation_simpleOperator_one (hn : n ≠ 0) (hA : IsClopen aPart) (Is : List (List ι))
    (m : SideForm n N (bif inA then aPart else aPartᶜ)) :
    fieldDerivation (ρ := ρ) (deg := deg) (simpleOperator oN inA [] (oneTerm Is m) one) =
      -simpleOperator oN inA [] (oneTerm Is (derivativeSide hA m)) one := by
  have h0 : simpleOperator oN inA [] (oneTerm Is m)
      (0 : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) = 0 := by
    have h : ∀ J σ rest, valueAtField oN inA J σ
        (0 : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) rest = 0 :=
      fun J σ rest => by
        unfold valueAtField
        split_ifs <;> simp
    refine funext fun l => List.sum_eq_zero fun x hx => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    simp [multipliedValue, h]
  rw [fieldDerivation_simpleOperator_oneTerm oN inA hn hA one_mem, fieldDerivation_one, h0,
    smul_zero, zero_sub]

end FieldTheoryResults.BVBFV
