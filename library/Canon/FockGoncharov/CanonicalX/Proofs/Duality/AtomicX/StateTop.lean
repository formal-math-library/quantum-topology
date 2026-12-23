import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.States

/-!
# The states of weight zero

The weight of a state at the own coordinates of an `X`-point is at most zero. The states of
weight zero are the unions of whole classes of parallel closed leaves, each class taken
completely or not at all, and each union occurs with the coefficient one.

## Main results

* `exists_ixStates_eq_add`: the polynomial of the states up to terms of negative weight.
* `sum_coeff_ixStates`: the coefficients.
-/

namespace ConjectureProofs.FGDuality.IXStates

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint IXFlip

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} [Fintype E]
  (l : XTropicalPoint Γ)

/-- The weight of an exponent of the states at the own coordinates. -/
def stateWeight : (E →₀ ℕ) →+ ℤ where
  toFun n := ∑ e, (n e : ℤ) * l.coord e
  map_zero' := by simp
  map_add' m n := by simp [add_mul, Finset.sum_add_distrib]

/-- The weight of one edge is its coordinate. -/
theorem stateWeight_single (e : E) : stateWeight l (Finsupp.single e 1) = l.coord e := by
  simp [stateWeight, Finsupp.single_apply, ite_mul]

/-- The edges along `n` pieces of a leaf. -/
noncomputable def orbitCount (s : (E × Bool) × ℤ) (n : ℕ) : E →₀ ℕ :=
  ∑ i ∈ Finset.range n, Finsupp.single (l.next^[i] s).1.1 1

/-- The edges along all the leaves parallel to a closed leaf. -/
noncomputable def fullCount (s : (E × Bool) × ℤ) : E →₀ ℕ :=
  l.mult s • orbitCount l s (Function.minimalPeriod l.next s)

omit [Fintype E] in
/-- The edges along several turns of a closed leaf. -/
theorem orbitCount_mul {s : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P] s = s) (k : ℕ) :
    orbitCount l s (P * k) = k • orbitCount l s P := by
  induction k with
  | zero => simp [orbitCount]
  | succ k ih =>
    rw [succ_nsmul, ← ih, Nat.mul_succ, orbitCount, Finset.sum_range_add]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Nat.add_comm, Function.iterate_add_apply,
      Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next P s from h) k]

/-- All exponents of the polynomial have a weight below `t`. -/
def WeightBelow (Q : MvPolynomial E ℕ) (t : ℤ) : Prop :=
  ∀ m ∈ Q.support, stateWeight l m < t

variable {l}

/-- The zero polynomial is below every weight. -/
theorem weightBelow_zero (t : ℤ) : WeightBelow l 0 t := fun m hm => by simp at hm

/-- A bound stays a bound above. -/
theorem WeightBelow.mono {Q : MvPolynomial E ℕ} {t u : ℤ} (h : WeightBelow l Q t) (htu : t ≤ u) :
    WeightBelow l Q u := fun m hm => lt_of_lt_of_le (h m hm) htu

/-- The bound of a sum. -/
theorem WeightBelow.add {Q R : MvPolynomial E ℕ} {t : ℤ} (hQ : WeightBelow l Q t)
    (hR : WeightBelow l R t) : WeightBelow l (Q + R) t := by
  intro m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  exacts [hQ m h, hR m h]

/-- The bound of a product. -/
theorem WeightBelow.mul {Q R : MvPolynomial E ℕ} {t u : ℤ} (hQ : WeightBelow l Q t)
    (hR : WeightBelow l R u) : WeightBelow l (Q * R) (t + u - 1) := by
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul Q R hm)
  rw [map_add]
  have h1 := hQ p hp
  have h2 := hR q hq
  omega

/-- The bound of one exponent. -/
theorem weightBelow_monomial {n : E →₀ ℕ} {c : ℕ} {t : ℤ} (h : stateWeight l n < t) :
    WeightBelow l (MvPolynomial.monomial n c) t := fun m hm => by
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)]
  exact h

/-- The bound after multiplication by a variable. -/
theorem WeightBelow.mul_X {Q : MvPolynomial E ℕ} {t u : ℤ} (hQ : WeightBelow l Q t) (e : E)
    (hu : t + l.coord e ≤ u) : WeightBelow l (Q * MvPolynomial.X e) u :=
  (hQ.mul (weightBelow_monomial (t := l.coord e + 1)
    (by rw [stateWeight_single]; omega))).mono (by omega)

variable (l)

/-- The weight along the pieces telescopes. -/
theorem stateWeight_orbitCount (s : (E × Bool) × ℤ) (n : ℕ) :
    stateWeight l (orbitCount l s n) =
      ((l.next^[n] s).2 - l.coord (l.next^[n] s).1.1) - (s.2 - l.coord s.1.1) := by
  simp only [orbitCount, map_sum, stateWeight_single]
  have h := sum_coord_eq l s n
  rw [Finset.sum_range_succ] at h
  linarith

/-- **The highest terms of the states along a stretch of a leaf.** -/
theorem stateTransport_tops (s : (E × Bool) × ℤ) (n : ℕ) :
    (∃ R, WeightBelow l R 0 ∧ stateTransport l MvPolynomial.X s n 0 0 = 1 + R) ∧
      WeightBelow l (stateTransport l MvPolynomial.X s n 0 1)
        ((l.next^[n] s).2 - l.coord (l.next^[n] s).1.1 + 1) ∧
      WeightBelow l (stateTransport l MvPolynomial.X s n 1 0) (-(s.2 - l.coord s.1.1)) ∧
      ∃ R, WeightBelow l R (stateWeight l (orbitCount l s n)) ∧
        stateTransport l MvPolynomial.X s n 1 1 =
          MvPolynomial.monomial (orbitCount l s n) 1 + R := by
  induction n with
  | zero =>
    simp only [stateTransport_zero, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    exact ⟨⟨0, weightBelow_zero _, by simp⟩, weightBelow_zero _, weightBelow_zero _,
      0, weightBelow_zero _, by simp [orbitCount]⟩
  | succ n ih =>
    obtain ⟨⟨R₀, hR₀, h00⟩, h01, h10, R₁, hR₁, h11⟩ := ih
    have hfull : orbitCount l s (n + 1) =
        orbitCount l s n + Finsupp.single (l.next^[n] s).1.1 1 := Finset.sum_range_succ _ _
    have hW : stateWeight l (orbitCount l s (n + 1)) =
        stateWeight l (orbitCount l s n) + l.coord (l.next^[n] s).1.1 := by
      rw [hfull, map_add, stateWeight_single]
    have hS := stateWeight_orbitCount l s n
    have hnext : (l.next^[n + 1] s).2 - l.coord (l.next^[n + 1] s).1.1 = (l.next^[n] s).2 := by
      rw [Function.iterate_succ_apply']
      unfold XTropicalPoint.next
      split_ifs <;> simp
    rw [stateTransport_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stateStep, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [h00, h11]
    refine ⟨⟨R₀ + _, hR₀.add ?_, add_assoc 1 R₀ _⟩, ?_, ?_,
      stateTransport l MvPolynomial.X s n 1 0 * (if 0 ≤ (l.next^[n] s).2 then 1 else 0) +
        R₁ * MvPolynomial.X (l.next^[n] s).1.1, ?_, by
      rw [hfull, add_mul, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      abel⟩
    · split_ifs with hneg
      · exact h01.mul_X _ (by omega)
      · rw [mul_zero]
        exact weightBelow_zero _
    · rw [hnext]
      refine WeightBelow.add ?_ (h01.mul_X _ (by omega))
      split_ifs with hnn
      · rw [mul_one]
        exact WeightBelow.add (weightBelow_monomial (n := 0) (c := 1)
          (by rw [map_zero]; omega)) (hR₀.mono (by omega))
      · rw [mul_zero]
        exact weightBelow_zero _
    · refine h10.add ?_
      split_ifs with hneg
      · exact WeightBelow.mul_X (WeightBelow.add
          (weightBelow_monomial (t := stateWeight l (orbitCount l s n) + 1) (by omega))
          (hR₁.mono (by omega))) _ (by omega)
      · rw [mul_zero]
        exact weightBelow_zero _
    · refine WeightBelow.add ?_ (hR₁.mul_X _ (by omega))
      split_ifs with hnn
      · rw [mul_one]
        exact h10.mono (by omega)
      · rw [mul_zero]
        exact weightBelow_zero _

/-- Whole classes of closed leaves have weight zero. -/
theorem stateWeight_fullCount (s : (E × Bool) × ℤ) : stateWeight l (fullCount l s) = 0 := by
  have h : l.next^[Function.minimalPeriod l.next s] s = s := Function.iterate_minimalPeriod
  rw [fullCount, ← orbitCount_mul l h, stateWeight_orbitCount,
    Function.IsPeriodicPt.mul_const
      (show Function.IsPeriodicPt l.next (Function.minimalPeriod l.next s) s from h) _, sub_self]

/-- **The highest terms around a class of parallel closed leaves.** -/
theorem trace_tops (s : (E × Bool) × ℤ) :
    ∃ R, WeightBelow l R 0 ∧
      Matrix.trace
          (stateTransport l MvPolynomial.X s (Function.minimalPeriod l.next s) ^ l.mult s) =
        1 + MvPolynomial.monomial (fullCount l s) 1 + R := by
  have h : l.next^[Function.minimalPeriod l.next s] s = s := Function.iterate_minimalPeriod
  obtain ⟨⟨R₀, hR₀, h00⟩, -, -, R₁, hR₁, h11⟩ :=
    stateTransport_tops l s (Function.minimalPeriod l.next s * l.mult s)
  rw [orbitCount_mul l h, ← fullCount] at h11
  rw [orbitCount_mul l h, ← fullCount, stateWeight_fullCount] at hR₁
  refine ⟨R₀ + R₁, hR₀.add hR₁, ?_⟩
  rw [stateTransport_pow l _ h, Matrix.trace_fin_two, h00, h11]
  abel

/-- Polynomials that differ from polynomials of weight at most zero by terms of negative weight
have products that differ by terms of negative weight. -/
theorem prod_tops {ι : Type*} (T : Finset ι) (f g : ι → MvPolynomial E ℕ)
    (hg : ∀ i ∈ T, WeightBelow l (g i) 1)
    (hf : ∀ i ∈ T, ∃ R, WeightBelow l R 0 ∧ f i = g i + R) :
    WeightBelow l (∏ i ∈ T, g i) 1 ∧
      ∃ R, WeightBelow l R 0 ∧ ∏ i ∈ T, f i = (∏ i ∈ T, g i) + R := by
  classical
  induction T using Finset.induction with
  | empty =>
    exact ⟨by simpa using weightBelow_monomial (l := l) (n := 0) (c := 1) (t := 1) (by simp),
      0, weightBelow_zero _, by simp⟩
  | insert a T ha ih =>
    obtain ⟨hprod, R, hR, hfR⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨R', hR', hfa⟩ := hf a (Finset.mem_insert_self a T)
    have hga := hg a (Finset.mem_insert_self a T)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hfa, hfR]
    refine ⟨(hga.mul hprod).mono (by omega), g a * R + R' * (∏ i ∈ T, g i) + R' * R,
      (((hga.mul hR).mono (by omega)).add ((hR'.mul hprod).mono (by omega))).add
        ((hR'.mul hR).mono (by omega)), by ring⟩

/-- **The polynomial of the states up to terms of negative weight**: one monomial for each union
of classes of parallel closed leaves. -/
theorem exists_ixStates_eq_add :
    ∃ R, WeightBelow l R 0 ∧ ixStates l = (∑ T ∈ (closedReps l).powerset,
      MvPolynomial.monomial (∑ s ∈ T, fullCount l s) 1) + R := by
  classical
  have h1 := prod_tops l (closedReps l)
    (fun s => Matrix.trace (stateTransport l MvPolynomial.X s
      (Function.minimalPeriod l.next s) ^ l.mult s))
    (fun s => 1 + MvPolynomial.monomial (fullCount l s) 1)
    (fun s _ => WeightBelow.add (weightBelow_monomial (n := 0) (c := 1) (by simp))
      (weightBelow_monomial (by rw [stateWeight_fullCount]; omega)))
    (fun s _ => trace_tops l s)
  have h2 := prod_tops l (arcReps l)
    (fun s => stateTransport l MvPolynomial.X s (l.lastTime s) 0 0) (fun _ => 1)
    (fun _ _ => weightBelow_monomial (n := 0) (c := 1) (by simp))
    (fun s _ => (stateTransport_tops l s _).1)
  obtain ⟨hg, R₁, hR₁, hc⟩ := h1
  obtain ⟨-, R₂, hR₂, ha⟩ := h2
  rw [Finset.prod_const_one] at ha
  refine ⟨R₁ + ((∏ s ∈ closedReps l, (1 + MvPolynomial.monomial (fullCount l s) 1)) + R₁) * R₂,
    hR₁.add (((hg.add (hR₁.mono (by omega))).mul hR₂).mono (by omega)), ?_⟩
  rw [show ∑ T ∈ (closedReps l).powerset, MvPolynomial.monomial (∑ s ∈ T, fullCount l s) 1 =
      ∏ s ∈ closedReps l, (1 + MvPolynomial.monomial (fullCount l s) (1 : ℕ)) by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun T _ => (MvPolynomial.monomial_sum_one T _)]
  rw [ixStates, hc, ha]
  ring

open Classical in
/-- **The coefficients at weight zero.** The coefficients at any exponents of weight zero add up
to the number of sets of representatives whose whole classes give one of them. -/
theorem sum_coeff_ixStates {A : Finset (E →₀ ℕ)} (hA : ∀ n ∈ A, stateWeight l n = 0) :
    ∑ n ∈ A, MvPolynomial.coeff n (ixStates l) =
      ((closedReps l).powerset.filter fun T => ∑ s ∈ T, fullCount l s ∈ A).card := by
  obtain ⟨R, hR, h⟩ := exists_ixStates_eq_add l
  have h0 : ∀ n ∈ A, MvPolynomial.coeff n R = 0 := fun n hn =>
    MvPolynomial.notMem_support_iff.1 fun hm => absurd (hR n hm) (by rw [hA n hn]; omega)
  rw [h, Finset.card_filter]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl fun n hn => by rw [h0 n hn, add_zero], Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => Finset.sum_ite_eq A _ fun _ => (1 : ℕ)

end ConjectureProofs.FGDuality.IXStates
