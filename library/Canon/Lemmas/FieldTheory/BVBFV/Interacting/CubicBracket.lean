/-
The master equation of cubic interactions with constant coefficients.
-/
import Canon.FieldTheory.BVBFV.Interaction
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue

/-!
# The bracket of a cubic interaction

For an interaction of three fields with constant coefficients the bracket at a word is a sum over
the ways to spread four letters over the word of a product of two halves, one for each derivative.
It vanishes when the contraction of the halves has vanishing cyclic sum in the last three letters.

* `BVBFV.sum_cubic_bracket`: the bracket in halves.
* `BVBFV.sum_spreading_eq_zero_of_cyclic`: the criterion.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {ι : Type}

/-- The sign of deriving the factor `a` of a monomial of three fields from the left. -/
def leadSign (n : ℕ) (F : Fin 3 → ι ⊕ ι) (a : Fin 3) : ℤˣ :=
  sortingSign (((0 : ℤ), 1) ::
    (List.finRange 3).map fun p => (fieldDegree n (F p), if p = a then (0 : ℕ) else 1))

/-- The sign of spreading four fields over the places `τ` of a word. -/
def spreadSign (n : ℕ) {L : ℕ} (u : Fin 4 → ι ⊕ ι) (τ : Fin 4 → Fin L) : ℤˣ :=
  sortingSign [(fieldDegree n (u 0), τ 0), (fieldDegree n (u 1), τ 1),
    (fieldDegree n (u 2), τ 2), (fieldDegree n (u 3), τ 3)]

/-- The left derivative by `l` of the monomials with fields `F` and constants `C`, at the two
remaining fields `x`, `y`. -/
def derivativeHalf [DecidableEq ι] {S : Type} [Fintype S] (n : ℕ) (F : S → Fin 3 → ι ⊕ ι)
    (C : S → ℝ) (l x y : ι ⊕ ι) : ℝ :=
  ∑ a : Fin 3, ∑ s : S,
    if F s a = l ∧ F s (a.succAbove 0) = x ∧ F s (a.succAbove 1) = y then
      ((leadSign n (F s) a : ℤ) : ℝ) * C s else 0

/-- The product of two constants. -/
theorem wedgeValue_constant_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c d : ℝ)
    {q : ℕ} (v : Fin q → V) :
    wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c⟩ : HomForm V),
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) d⟩] v =
      if q = 0 then c * d else 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h1 : ∀ (e : ℝ) (u : Fin 0 → V),
        wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) e⟩ : HomForm V)] u =
          e := fun e u => by
      rw [wedgeValue_cons _ [] (d := 0) (N := 0) rfl rfl]
      simp [wedgeValue_nil]
    rw [wedgeValue_cons _ _ (d := 0) (N := 0) rfl rfl]
    simp [h1]
  · rw [if_neg hq.ne', wedgeValue_of_degree_ne _ (by simp [degreeSum]; omega)]

private theorem sum_reorder {I S T : Type*} [Fintype I] [Fintype S] [Fintype T]
    (f : I → S → S → Fin 3 → Fin 3 → T → ℝ) :
    ∑ i, ∑ s, ∑ t, ∑ a, ∑ b, ∑ τ, f i s t a b τ =
      ∑ τ, ∑ i, ∑ a, ∑ s, ∑ b, ∑ t, f i s t a b τ := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun z => (z.2.2.2.2.2, z.1, z.2.2.2.1, z.2.1, z.2.2.2.2.1, z.2.2.1),
      fun z => (z.2.1, z.2.2.2.1, z.2.2.2.2.2, z.2.2.1, z.2.2.2.2.1, z.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

/-- Deleting the two coefficients of degree zero from the list of a product of two monomials. -/
theorem sortingSign_two_coefficients {L : ℕ} (d₀ d₁ d₂ d₃ : ℤ) (x₀ x₁ x₂ x₃ : Fin L) :
    sortingSign (α := WithBot (Fin L)) [(0, ⊥), (d₀, (x₀ : WithBot (Fin L))),
      (d₁, (x₁ : WithBot (Fin L))), (0, ⊥), (d₂, (x₂ : WithBot (Fin L))),
      (d₃, (x₃ : WithBot (Fin L)))] =
    sortingSign [(d₀, x₀), (d₁, x₁), (d₂, x₂), (d₃, x₃)] := by
  simp [sortingSign, sortingParity, List.filter_cons, WithBot.coe_lt_coe]
  congr 1
  split_ifs <;> simp

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The list of a product of two monomials of three fields with `a`, `b` removed. -/
theorem sortingSign_product_list {L : ℕ} (Fs Ft : Fin 3 → ι ⊕ ι) (a b : Fin 3)
    (σ : ({p : Fin 3 // p ≠ a} ⊕ {p : Fin 3 // p ≠ b}) → Fin L) :
    sortingSign (α := WithBot (Fin L))
      ((((0 : ℕ) : ℤ), ⊥) ::
        (List.finRange 3).filterMap (fun p => if h : p ≠ a then
          some (fieldDegree n (Fs p), ((σ (Sum.inl ⟨p, h⟩) : Fin L) : WithBot (Fin L)))
          else none) ++
        (((0 : ℕ) : ℤ), ⊥) ::
        (List.finRange 3).filterMap (fun p => if h : p ≠ b then
          some (fieldDegree n (Ft p), ((σ (Sum.inr ⟨p, h⟩) : Fin L) : WithBot (Fin L)))
          else none)) =
    sortingSign
      [(fieldDegree n (Fs (a.succAbove 0)), σ (Sum.inl (finSuccAboveEquiv a 0))),
        (fieldDegree n (Fs (a.succAbove 1)), σ (Sum.inl (finSuccAboveEquiv a 1))),
        (fieldDegree n (Ft (b.succAbove 0)), σ (Sum.inr (finSuccAboveEquiv b 0))),
        (fieldDegree n (Ft (b.succAbove 1)), σ (Sum.inr (finSuccAboveEquiv b 1)))] := by
  rw [← sortingSign_two_coefficients]
  fin_cases a <;> fin_cases b <;> rfl

/-- The bracket of monomials of three fields with constant coefficients, in halves. -/
theorem sum_cubic_bracket {S : Type} [Fintype S] (F : S → Fin 3 → ι ⊕ ι) (C : S → ℝ)
    (w : List (ι ⊕ ι)) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℕ}
    (v : Fin q → V) :
    (∑ i : ι, ∑ s : S, ∑ t : S, ∑ a : Fin 3, ∑ b : Fin 3,
      ∑ σ : ({p : Fin 3 // p ≠ a} ⊕ {p : Fin 3 // p ≠ b}) → Fin w.length,
        if F s a = Sum.inl i ∧ F t b = Sum.inr i ∧ Function.Bijective σ ∧
            (∀ p, w.get (σ (Sum.inl p)) = F s p.1) ∧
            (∀ p, w.get (σ (Sum.inr p)) = F t p.1) then
          ((leadSign n (F s) a * leadSign n (F t) b *
              sortingSign (α := WithBot (Fin w.length))
                ((((0 : ℕ) : ℤ), ⊥) ::
                  (List.finRange 3).filterMap (fun p => if h : p ≠ a then
                    some (fieldDegree n (F s p),
                      ((σ (Sum.inl ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none) ++
                  (((0 : ℕ) : ℤ), ⊥) ::
                  (List.finRange 3).filterMap (fun p => if h : p ≠ b then
                    some (fieldDegree n (F t p),
                      ((σ (Sum.inr ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none)) :
              ℤˣ) : ℤ) *
            wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (C s)⟩ :
              HomForm V), ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (C t)⟩] v
        else 0) =
      (if q = 0 then 1 else 0) * ∑ τ : Fin 4 → Fin w.length,
        if Function.Bijective τ then
          ((spreadSign n (w.get ∘ τ) τ : ℤ) : ℝ) * ∑ i : ι,
            derivativeHalf n F C (Sum.inl i) (w.get (τ 0)) (w.get (τ 1)) *
              derivativeHalf n F C (Sum.inr i) (w.get (τ 2)) (w.get (τ 3))
        else 0 := by
  let e : ∀ a b : Fin 3, Fin 4 ≃ {p : Fin 3 // p ≠ a} ⊕ {p : Fin 3 // p ≠ b} := fun a b =>
    (finSumFinEquiv (m := 2) (n := 2)).symm.trans
      ((finSuccAboveEquiv a).sumCongr (finSuccAboveEquiv b))
  have he : ∀ a b, e a b 0 = Sum.inl (finSuccAboveEquiv a 0) ∧
      e a b 1 = Sum.inl (finSuccAboveEquiv a 1) ∧ e a b 2 = Sum.inr (finSuccAboveEquiv b 0) ∧
      e a b 3 = Sum.inr (finSuccAboveEquiv b 1) := fun a b => ⟨rfl, rfl, rfl, rfl⟩
  calc _ = ∑ i : ι, ∑ s : S, ∑ t : S, ∑ a : Fin 3, ∑ b : Fin 3, ∑ τ : Fin 4 → Fin w.length,
        (if F s a = Sum.inl i ∧ F s (a.succAbove 0) = w.get (τ 0) ∧
            F s (a.succAbove 1) = w.get (τ 1) then ((leadSign n (F s) a : ℤ) : ℝ) * C s else 0) *
        (if F t b = Sum.inr i ∧ F t (b.succAbove 0) = w.get (τ 2) ∧
            F t (b.succAbove 1) = w.get (τ 3) then ((leadSign n (F t) b : ℤ) : ℝ) * C t else 0) *
        (if Function.Bijective τ then
          (if q = 0 then 1 else 0) * ((spreadSign n (w.get ∘ τ) τ : ℤ) : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        refine Fintype.sum_equiv ((e a b).symm.arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
        obtain ⟨h0, h1, h2, h3⟩ := he a b
        rw [sortingSign_product_list, wedgeValue_constant_pair]
        have hτ : (e a b).symm.arrowCongr (Equiv.refl _) σ = σ ∘ e a b := rfl
        have hb : Function.Bijective (σ ∘ e a b) ↔ Function.Bijective σ :=
          Function.Bijective.of_comp_iff _ (e a b).bijective
        simp only [hτ, hb, Function.comp_apply, h0, h1, h2, h3]
        by_cases hc : F s a = Sum.inl i ∧ F t b = Sum.inr i ∧ Function.Bijective σ ∧
            (∀ p : {p // p ≠ a}, w.get (σ (Sum.inl p)) = F s p.1) ∧
            ∀ p : {p // p ≠ b}, w.get (σ (Sum.inr p)) = F t p.1
        · obtain ⟨ha, hb', hσ, hA, hB⟩ := hc
          have e0 : w.get (σ (Sum.inl (finSuccAboveEquiv a 0))) = F s (a.succAbove 0) :=
            hA (finSuccAboveEquiv a 0)
          have e1 : w.get (σ (Sum.inl (finSuccAboveEquiv a 1))) = F s (a.succAbove 1) :=
            hA (finSuccAboveEquiv a 1)
          have e2 : w.get (σ (Sum.inr (finSuccAboveEquiv b 0))) = F t (b.succAbove 0) :=
            hB (finSuccAboveEquiv b 0)
          have e3 : w.get (σ (Sum.inr (finSuccAboveEquiv b 1))) = F t (b.succAbove 1) :=
            hB (finSuccAboveEquiv b 1)
          have cA : F s a = Sum.inl i ∧
              F s (a.succAbove 0) = w.get (σ (Sum.inl (finSuccAboveEquiv a 0))) ∧
              F s (a.succAbove 1) = w.get (σ (Sum.inl (finSuccAboveEquiv a 1))) :=
            ⟨ha, e0.symm, e1.symm⟩
          have cB : F t b = Sum.inr i ∧
              F t (b.succAbove 0) = w.get (σ (Sum.inr (finSuccAboveEquiv b 0))) ∧
              F t (b.succAbove 1) = w.get (σ (Sum.inr (finSuccAboveEquiv b 1))) :=
            ⟨hb', e2.symm, e3.symm⟩
          rw [if_pos (And.intro ha (And.intro hb' (And.intro hσ (And.intro hA hB)))), if_pos cA,
            if_pos cB, if_pos hσ]
          simp only [spreadSign, Function.comp_apply, h0, h1, h2, h3, e0, e1, e2, e3]
          split_ifs <;> push_cast <;> ring
        · rw [if_neg hc]
          split_ifs with A B D
          all_goals first
            | (simp; done)
            | (exfalso
               refine hc ⟨A.1, B.1, D, fun p => ?_, fun p => ?_⟩
               · obtain ⟨k, rfl⟩ := (finSuccAboveEquiv a).surjective p
                 fin_cases k
                 exacts [A.2.1.symm, A.2.2.symm]
               · obtain ⟨k, rfl⟩ := (finSuccAboveEquiv b).surjective p
                 fin_cases k
                 exacts [B.2.1.symm, B.2.2.symm])
    _ = _ := by
        rw [sum_reorder, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτ : Function.Bijective τ
        · simp only [if_pos hτ, derivativeHalf, Finset.sum_mul]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun t _ => by ring
        · simp only [if_neg hτ, mul_zero, Finset.sum_const_zero]

/-- The exponent of the sign of sorting four factors, pair by pair. -/
theorem sortingParity_four {α : Type*} [LinearOrder α] (p₀ p₁ p₂ p₃ : ℤ) (a₀ a₁ a₂ a₃ : α) :
    sortingParity [(p₀, a₀), (p₁, a₁), (p₂, a₂), (p₃, a₃)] =
      (if a₁ < a₀ then p₀ * p₁ else 0) + (if a₂ < a₀ then p₀ * p₂ else 0) +
        (if a₃ < a₀ then p₀ * p₃ else 0) + (if a₂ < a₁ then p₁ * p₂ else 0) +
        (if a₃ < a₁ then p₁ * p₃ else 0) + (if a₃ < a₂ then p₂ * p₃ else 0) := by
  have step : ∀ (p : ℤ) (a : α) (x : ℤ × α) (l : List (ℤ × α)),
      p * (((x :: l).filter fun y => y.2 < a).map Prod.fst).sum =
        (if x.2 < a then p * x.1 else 0) + p * ((l.filter fun y => y.2 < a).map Prod.fst).sum :=
    fun p a x l => by
      by_cases h : x.2 < a <;> simp [h, mul_add]
  simp only [sortingParity, step, List.filter_nil, List.map_nil, List.sum_nil, mul_zero]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Cycling three odd fields does not change the sign. -/
theorem spreadSign_comp_cycle {L : ℕ} (u : Fin 4 → ι ⊕ ι) (τ : Fin 4 → Fin L)
    (hτ : Function.Injective τ) (h1 : fieldDegree n (u 1) = 1) (h2 : fieldDegree n (u 2) = 1)
    (h3 : fieldDegree n (u 3) = 1) :
    spreadSign n (u ∘ ![0, 2, 3, 1]) (τ ∘ ![0, 2, 3, 1]) = spreadSign n u τ := by
  have flip : ∀ i j, i ≠ j →
      (if τ i < τ j then (1 : ℤ) else 0) + (if τ j < τ i then 1 else 0) = 1 := fun i j h => by
    rcases lt_or_gt_of_ne (hτ.ne h) with h' | h' <;> simp [h', not_lt.2 h'.le]
  have e12 := flip 1 2 (by decide)
  have e13 := flip 1 3 (by decide)
  simp only [spreadSign, sortingSign, sortingParity_four, Function.comp_apply, Matrix.cons_val,
    h1, h2, h3, mul_one]
  rw [Int.negOnePow_eq_iff, Int.even_iff]
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- A contraction with vanishing cyclic sum in three odd fields spreads to zero over a word. -/
theorem sum_spreading_eq_zero_of_cyclic (w : List (ι ⊕ ι))
    (Φ : ι ⊕ ι → ι ⊕ ι → ι ⊕ ι → ι ⊕ ι → ℝ)
    (hcyc : ∀ x₀ x₁ x₂ x₃, Φ x₀ x₁ x₂ x₃ + Φ x₀ x₂ x₃ x₁ + Φ x₀ x₃ x₁ x₂ = 0)
    (hodd : ∀ x₀ x₁ x₂ x₃, fieldDegree n x₁ ≠ 1 ∨ fieldDegree n x₂ ≠ 1 ∨ fieldDegree n x₃ ≠ 1 →
      Φ x₀ x₁ x₂ x₃ = 0) :
    (∑ τ : Fin 4 → Fin w.length, if Function.Bijective τ then
      ((spreadSign n (w.get ∘ τ) τ : ℤ) : ℝ) *
        Φ (w.get (τ 0)) (w.get (τ 1)) (w.get (τ 2)) (w.get (τ 3)) else 0) = 0 := by
  let c : Fin 4 ≃ Fin 4 :=
    ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  set f : (Fin 4 → Fin w.length) → ℝ := fun τ => if Function.Bijective τ then
    ((spreadSign n (w.get ∘ τ) τ : ℤ) : ℝ) *
      Φ (w.get (τ 0)) (w.get (τ 1)) (w.get (τ 2)) (w.get (τ 3)) else 0 with hf
  let E : (Fin 4 → Fin w.length) ≃ (Fin 4 → Fin w.length) := c.symm.arrowCongr (Equiv.refl _)
  have hE : ∀ τ, E τ = τ ∘ c := fun _ => rfl
  have key : ∀ τ, f τ + f (E τ) + f (E (E τ)) = 0 := fun τ => by
    have hb1 : Function.Bijective (τ ∘ c) ↔ Function.Bijective τ :=
      Function.Bijective.of_comp_iff _ c.bijective
    have hb2 : Function.Bijective ((τ ∘ c) ∘ c) ↔ Function.Bijective (τ ∘ c) :=
      Function.Bijective.of_comp_iff _ c.bijective
    simp only [hf, hE, hb1, hb2]
    by_cases hτ : Function.Bijective τ
    · simp only [if_pos hτ]
      show _ * Φ _ _ _ _ + _ * Φ (w.get (τ 0)) (w.get (τ 2)) (w.get (τ 3)) (w.get (τ 1)) +
        _ * Φ (w.get (τ 0)) (w.get (τ 3)) (w.get (τ 1)) (w.get (τ 2)) = 0
      by_cases hd : fieldDegree n (w.get (τ 1)) = 1 ∧ fieldDegree n (w.get (τ 2)) = 1 ∧
          fieldDegree n (w.get (τ 3)) = 1
      · have s1 : spreadSign n (w.get ∘ τ ∘ c) (τ ∘ c) = spreadSign n (w.get ∘ τ) τ :=
          spreadSign_comp_cycle (w.get ∘ τ) τ hτ.injective hd.1 hd.2.1 hd.2.2
        have s2 : spreadSign n (w.get ∘ (τ ∘ c) ∘ c) ((τ ∘ c) ∘ c) =
            spreadSign n (w.get ∘ τ ∘ c) (τ ∘ c) :=
          spreadSign_comp_cycle (w.get ∘ τ ∘ c) (τ ∘ c) (hb1.2 hτ).injective hd.2.1 hd.2.2 hd.1
        rw [s2, s1, ← mul_add, ← mul_add, hcyc, mul_zero]
      · rw [hodd _ _ _ _ (by tauto), hodd _ (w.get (τ 2)) _ _ (by tauto),
          hodd _ (w.get (τ 3)) _ _ (by tauto)]
        simp
    · simp only [if_neg hτ, add_zero]
  have h0 : ∑ τ, (f τ + f (E τ) + f (E (E τ))) = 0 := Finset.sum_eq_zero fun τ _ => key τ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp E f,
    Equiv.sum_comp E (fun τ => f (E τ)), Equiv.sum_comp E f] at h0
  show ∑ τ, f τ = 0
  linarith

end BVBFV
