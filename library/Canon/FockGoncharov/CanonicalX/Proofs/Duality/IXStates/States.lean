import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.Bookkeeping
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical
import Canon.Lemmas.FockGoncharov.MatrixValue
import Mathlib.Algebra.Group.Submonoid.Basic

/-!
# The function of the curves in one chart

For a point `l` of the `X`-space without negative hole sum and with coordinates `x`, the function
of the curves is `a ^ x` times a polynomial with natural coefficients and constant term one in
the monomials of the projections of the `X`-coordinates; the exponents of this polynomial are
sums of counts of segments entered by a right turn and left by a left turn and of periods of
closed leaves.

## Main results

* `curveValue_eq`, `evalLP_ixPoly`: the function of the curves.
* `exists_state_of_mem_support`, `one_le_coeff_ixPoly`: support and leading coefficient.
* `isTopWeight_ixPoly`: the segment criterion.
* `sum_coord_mul_nonpos`: the velocity inequality and its equality case.
-/

namespace ConjectureProofs.FGDuality.IXStates

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint IXFlip
open scoped Pointwise

universe u

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- The exponent of the projection of the coordinate of an edge of the `X`-space. -/
def shearVec (Γ : TrivalentRibbonGraph E) (e : E) : E → ℤ :=
  Pi.single (Γ.rot (e, false)).1 1 + Pi.single (Γ.rot (e, true)).1 1 -
    (Pi.single (Γ.rot (Γ.rot (e, false))).1 1 + Pi.single (Γ.rot (Γ.rot (e, true))).1 1)

variable [Fintype E]

/-- The exponent of a product of the projections of the coordinates. -/
def stateShift (Γ : TrivalentRibbonGraph E) (n : E → ℕ) : E → ℤ :=
  ∑ e, (n e : ℤ) • shearVec Γ e

/-- The weight of the projection of a coordinate is the shear. -/
theorem pairing_shearVec (a : E → ℤ) (e : E) : pairing a (shearVec Γ e) = shear Γ a e := by
  simp only [pairing, shearVec, shear, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The weight of a product of projections of coordinates. -/
theorem pairing_stateShift (a : E → ℤ) (n : E → ℕ) :
    pairing a (stateShift Γ n) = ∑ e, (n e : ℤ) * shear Γ a e := by
  simp only [← pairing_shearVec, stateShift, pairing, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

variable (l : XTropicalPoint Γ)

omit [Fintype E] in
/-- How often the `k + 1` pieces from `s` on run along each edge. -/
def segCount (s : (E × Bool) × ℤ) (k : ℕ) : E → ℕ :=
  ∑ i ∈ Finset.range (k + 1), Pi.single (l.next^[i] s).1.1 1

/-- The leaves of the coordinates are those of the point. -/
theorem leafNext_coord : leafNext Γ l.coord = l.next :=
  rfl

/-- A linear form on the counts of a segment is the sum along the segment. -/
theorem sum_segCount_mul (v : E → ℤ) (s : (E × Bool) × ℤ) (k : ℕ) :
    ∑ e, (segCount l s k e : ℤ) * v e = segmentSum Γ l.coord v s k := by
  simp only [segCount, segmentSum, leafNext_coord, Finset.sum_apply, Nat.cast_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (l.next^[i] s).1.1
    (fun e _ he => by rw [Pi.single_eq_of_ne he]; simp)
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  simp

/-- The counts of the periods of the closed leaves. -/
def periodCounts : Set (E → ℕ) :=
  {n | ∃ s k, l.IsSwitch s ∧ l.next^[k + 1] s = s ∧ n = segCount l s k}

/-- The counts of the segments entered by a right turn and left by a left turn, and of the
periods of the closed leaves. -/
def stateGens : Set (E → ℕ) :=
  {n | ∃ s k, l.coord s.1.1 ≤ s.2 ∧ (l.next^[k] s).2 < 0 ∧ n = segCount l s k} ∪ periodCounts l

/-- The exponents of the states. -/
def states : AddSubmonoid (E → ℕ) :=
  AddSubmonoid.closure (stateGens l)

/-- All exponents of the polynomial lie in the set. -/
def SuppIn (Q : MvPolynomial E ℕ) (A : Set (E → ℕ)) : Prop :=
  ∀ n ∈ Q.support, (⇑n : E → ℕ) ∈ A

omit [Fintype E] [DecidableEq E] in
/-- The exponents of a sum. -/
theorem SuppIn.add {Q R : MvPolynomial E ℕ} {A : Set (E → ℕ)} (hQ : SuppIn Q A)
    (hR : SuppIn R A) : SuppIn (Q + R) A := by
  classical
  intro n hn
  rcases Finset.mem_union.1 (MvPolynomial.support_add hn) with h | h
  exacts [hQ n h, hR n h]

omit [Fintype E] [DecidableEq E] in
/-- The exponents of a product. -/
theorem SuppIn.mul {Q R : MvPolynomial E ℕ} {A B C : Set (E → ℕ)} (hQ : SuppIn Q A)
    (hR : SuppIn R B) (h : ∀ m ∈ A, ∀ n ∈ B, m + n ∈ C) : SuppIn (Q * R) C := by
  classical
  intro n hn
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul Q R hn)
  rw [Finsupp.coe_add]
  exact h _ (hQ p hp) _ (hR q hq)

omit [Fintype E] [DecidableEq E] in
/-- The zero polynomial has no exponent. -/
theorem suppIn_zero (A : Set (E → ℕ)) : SuppIn (0 : MvPolynomial E ℕ) A := fun n hn => by
  simp at hn

omit [Fintype E] [DecidableEq E] in
/-- The exponent of the unit polynomial. -/
theorem suppIn_one {A : Set (E → ℕ)} (h : 0 ∈ A) : SuppIn (1 : MvPolynomial E ℕ) A := fun n hn => by
  classical
  rw [MvPolynomial.support_one] at hn
  simpa [Finset.mem_singleton.1 hn] using h

omit [Fintype E] in
/-- The exponent of a variable. -/
theorem suppIn_X {A : Set (E → ℕ)} (e : E) (h : (Pi.single e 1 : E → ℕ) ∈ A) :
    SuppIn (MvPolynomial.X e : MvPolynomial E ℕ) A := fun n hn => by
  rw [MvPolynomial.support_X] at hn
  rwa [Finset.mem_singleton.1 hn, Finsupp.single_eq_pi_single]

omit [Fintype E] in
/-- Exponents that begin a segment: an open segment up to before the `n`-th piece after `s`. -/
def openCounts (s : (E × Bool) × ℤ) (n : ℕ) : Set (E → ℕ) :=
  {c | ∃ p ∈ states l, ∃ i ≤ n, 0 < i ∧ l.coord (l.next^[i] s).1.1 ≤ (l.next^[i] s).2 ∧
    c = p + ∑ k ∈ Finset.Ico i n, Pi.single (l.next^[k] s).1.1 1}

omit [Fintype E] in
/-- Exponents that end a segment begun before `s`. -/
def closingCounts (s : (E × Bool) × ℤ) (n : ℕ) : Set (E → ℕ) :=
  {c | ∃ p ∈ states l, ∃ j < n, (l.next^[j] s).2 < 0 ∧ c = segCount l s j + p}

omit [Fintype E] in
/-- Exponents from the second state to itself. -/
def throughCounts (s : (E × Bool) × ℤ) (n : ℕ) : Set (E → ℕ) :=
  {c | c = ∑ k ∈ Finset.range n, Pi.single (l.next^[k] s).1.1 1} ∪
    {c | ∃ p ∈ closingCounts l s n, ∃ q ∈ openCounts l s n, c = p + q}

omit [Fintype E] in
/-- **The exponents of the products of the state matrices.** -/
theorem suppIn_stateTransport (s : (E × Bool) × ℤ) (n : ℕ) :
    SuppIn (stateTransport l MvPolynomial.X s n 0 0) (states l) ∧
      SuppIn (stateTransport l MvPolynomial.X s n 0 1) (openCounts l s n) ∧
      SuppIn (stateTransport l MvPolynomial.X s n 1 0) (closingCounts l s n) ∧
      SuppIn (stateTransport l MvPolynomial.X s n 1 1) (throughCounts l s n) := by
  induction n with
  | zero =>
    rw [stateTransport_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using suppIn_one (A := (states l : Set (E → ℕ))) (zero_mem (states l))
    · simpa using suppIn_zero _
    · simpa using suppIn_zero _
    · exact suppIn_one (Or.inl (by simp))
  | succ n ih =>
    obtain ⟨h00, h01, h10, h11⟩ := ih
    have hI : ∀ i ≤ n, ∑ k ∈ Finset.Ico i (n + 1), (Pi.single (l.next^[k] s).1.1 1 : E → ℕ) =
        ∑ k ∈ Finset.Ico i n, Pi.single (l.next^[k] s).1.1 1 +
          Pi.single (l.next^[n] s).1.1 1 := fun i hi => Finset.sum_Ico_succ_top hi _
    have hR : ∑ k ∈ Finset.range (n + 1), (Pi.single (l.next^[k] s).1.1 1 : E → ℕ) =
        ∑ k ∈ Finset.range n, Pi.single (l.next^[k] s).1.1 1 +
          Pi.single (l.next^[n] s).1.1 1 := Finset.sum_range_succ _ _
    set v := l.next^[n] s with hv
    have hX : SuppIn (MvPolynomial.X v.1.1 : MvPolynomial E ℕ) {Pi.single v.1.1 1} :=
      suppIn_X _ rfl
    have hseg : (l.next^[n] s).2 < 0 → ∀ i ≤ n, l.coord (l.next^[i] s).1.1 ≤ (l.next^[i] s).2 →
        ∑ k ∈ Finset.Ico i (n + 1), (Pi.single (l.next^[k] s).1.1 1 : E → ℕ) ∈ states l := by
      intro hneg i hi hs
      refine AddSubmonoid.subset_closure (Or.inl ⟨l.next^[i] s, n - i, hs, ?_, ?_⟩)
      · rw [← Function.iterate_add_apply, show n - i + i = n by omega]
        exact hneg
      · rw [segCount, Finset.sum_Ico_eq_sum_range, show n + 1 - i = n - i + 1 by omega]
        exact Finset.sum_congr rfl fun k _ => by rw [← Function.iterate_add_apply, add_comm k i]
    have hopen : 0 ≤ v.2 → ∀ p ∈ states l, p ∈ openCounts l s (n + 1) := by
      intro hnn p hp
      refine ⟨p, hp, n + 1, le_rfl, n.succ_pos, ?_, by simp⟩
      rw [Function.iterate_succ_apply']
      exact coord_le_next l hnn
    have hclose : ∀ c ∈ closingCounts l s n, c ∈ closingCounts l s (n + 1) :=
      fun c ⟨p, hp, j, hj, h⟩ => ⟨p, hp, j, by omega, h⟩
    rw [stateTransport_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stateStep, ← hv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      refine h00.add ?_
      split_ifs with hneg
      · refine h01.mul hX fun c hc x hx => ?_
        obtain ⟨p, hp, i, hi, -, hs, rfl⟩ := hc
        rw [Set.mem_singleton_iff.1 hx, add_assoc, ← hI i hi]
        exact add_mem hp (hseg hneg i hi hs)
      · simp only [mul_zero]
        exact suppIn_zero _
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine SuppIn.add ?_ (h01.mul hX fun c hc x hx => ?_)
      · split_ifs with hnn
        · rw [mul_one]
          exact fun m hm => hopen hnn _ (h00 m hm)
        · simp only [mul_zero]
          exact suppIn_zero _
      · obtain ⟨p, hp, i, hi, hi0, hs, rfl⟩ := hc
        exact ⟨p, hp, i, by omega, hi0, hs, by rw [Set.mem_singleton_iff.1 hx, add_assoc, hI i hi]⟩
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      refine SuppIn.add (fun m hm => hclose _ (h10 m hm)) ?_
      split_ifs with hneg
      · refine h11.mul hX fun c hc x hx => ?_
        rw [Set.mem_singleton_iff.1 hx]
        rcases hc with rfl | ⟨c₁, ⟨p, hp, j, hj, hj', rfl⟩, c₂, ⟨q, hq, i, hi, -, hs, rfl⟩, rfl⟩
        · exact ⟨0, zero_mem _, n, by omega, hneg, by rw [add_zero, ← hR]; rfl⟩
        · refine ⟨p + (q + ∑ k ∈ Finset.Ico i (n + 1), Pi.single (l.next^[k] s).1.1 1),
            add_mem hp (add_mem hq (hseg hneg i hi hs)), j, by omega, hj', ?_⟩
          rw [hI i hi]
          abel
      · simp only [mul_zero]
        exact suppIn_zero _
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine SuppIn.add ?_ (h11.mul hX fun c hc x hx => ?_)
      · split_ifs with hnn
        · rw [mul_one]
          refine fun m hm => Or.inr ⟨_, hclose _ (h10 m hm), 0, hopen hnn 0 (zero_mem _),
            (add_zero _).symm⟩
        · simp only [mul_zero]
          exact suppIn_zero _
      · rw [Set.mem_singleton_iff.1 hx]
        rcases hc with rfl | ⟨c₁, hc₁, c₂, ⟨q, hq, i, hi, hi0, hs, rfl⟩, rfl⟩
        · exact Or.inl hR.symm
        · refine Or.inr ⟨c₁, hclose _ hc₁, q + ∑ k ∈ Finset.Ico i (n + 1),
            Pi.single (l.next^[k] s).1.1 1, ⟨q, hq, i, by omega, hi0, hs, rfl⟩, ?_⟩
          rw [hI i hi]
          abel

omit [Fintype E] in
/-- The state matrices along consecutive stretches of a leaf. -/
theorem stateTransport_add {R : Type*} [CommSemiring R] (X : E → R) (s : (E × Bool) × ℤ)
    (m n : ℕ) : stateTransport l X s (m + n) =
      stateTransport l X s m * stateTransport l X (l.next^[m] s) n := by
  induction n with
  | zero => simp [stateTransport_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, stateTransport_succ, ih, stateTransport_succ, mul_assoc,
      ← Function.iterate_add_apply, Nat.add_comm n m]

omit [Fintype E] in
/-- The powers of the states around a closed leaf. -/
theorem stateTransport_pow {R : Type*} [CommSemiring R] (X : E → R) {s : (E × Bool) × ℤ} {P : ℕ}
    (h : l.next^[P] s = s) (k : ℕ) :
    stateTransport l X s P ^ k = stateTransport l X s (P * k) := by
  induction k with
  | zero => simp [stateTransport_zero]
  | succ k ih =>
    rw [pow_succ, ih, Nat.mul_succ, stateTransport_add,
      Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next P s from h) k]

omit [Fintype E] in
/-- **The exponents of the trace around a closed leaf.** -/
theorem suppIn_trace {s : (E × Bool) × ℤ} {n : ℕ} (hsw : l.IsSwitch s) (hn : 0 < n)
    (h : l.next^[n] s = s) :
    SuppIn (Matrix.trace (stateTransport l MvPolynomial.X s n)) (states l) := by
  obtain ⟨h00, -, -, h11⟩ := suppIn_stateTransport l s n
  rw [Matrix.trace_fin_two]
  refine SuppIn.add h00 fun m hm => ?_
  rcases h11 m hm with hc | ⟨c₁, ⟨p, hp, j, hj, hj', rfl⟩, c₂, ⟨q, hq, i, hi, -, hs, rfl⟩, hc⟩
  · refine hc ▸ AddSubmonoid.subset_closure (Or.inr ⟨s, n - 1, hsw, ?_, ?_⟩)
    · rwa [show n - 1 + 1 = n by omega]
    · rw [segCount, show n - 1 + 1 = n by omega]
  · rw [SetLike.mem_coe, hc, show segCount l s j + p + (q + ∑ k ∈ Finset.Ico i n,
      (Pi.single (l.next^[k] s).1.1 1 : E → ℕ)) = p + q + (∑ k ∈ Finset.Ico i n,
        Pi.single (l.next^[k] s).1.1 1 + segCount l s j) by abel]
    refine add_mem (add_mem hp hq) (AddSubmonoid.subset_closure
      (Or.inl ⟨l.next^[i] s, n - i + j, hs, ?_, ?_⟩))
    · rw [← Function.iterate_add_apply, show n - i + j + i = j + n by omega,
        Function.iterate_add_apply, h]
      exact hj'
    · rw [segCount, segCount, Finset.sum_Ico_eq_sum_range,
        show n - i + j + 1 = n - i + (j + 1) by omega, Finset.sum_range_add _ (n - i) (j + 1)]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by rw [← Function.iterate_add_apply, add_comm k i]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Function.iterate_add_apply, show n - i + k + i = k + n by omega,
          Function.iterate_add_apply, h]

omit [Fintype E] in
/-- Without the projections only the main states remain. -/
theorem stateTransport_zero_values (s : (E × Bool) × ℤ) (n : ℕ) :
    stateTransport l (fun _ => (0 : ℕ)) s n 0 0 = 1 ∧
      stateTransport l (fun _ => (0 : ℕ)) s n 1 0 = 0 ∧
      (0 < n → stateTransport l (fun _ => (0 : ℕ)) s n 1 1 = 0) := by
  induction n with
  | zero => simp [stateTransport_zero]
  | succ n ih =>
    rw [stateTransport_succ]
    simp [Matrix.mul_apply, Fin.sum_univ_two, stateStep, ih.1, ih.2.1]

/-- The representatives of the classes of closed leaves. -/
noncomputable def closedReps : Finset ((E × Bool) × ℤ) :=
  (exists_reps l).choose

/-- The representatives of the leaves that join two holes. -/
noncomputable def arcReps : Finset ((E × Bool) × ℤ) :=
  (exists_reps l).choose_spec.choose

/-- The polynomial of the states of all the curves. -/
noncomputable def ixStates : MvPolynomial E ℕ :=
  (∏ s ∈ closedReps l, Matrix.trace
      (stateTransport l MvPolynomial.X s (Function.minimalPeriod l.next s) ^ l.mult s)) *
    ∏ s ∈ arcReps l, stateTransport l MvPolynomial.X s (l.lastTime s) 0 0

/-- The weight of a class of closed leaves is positive. -/
theorem mult_pos {s : (E × Bool) × ℤ} (hs : s ∈ l.closed) : 0 < l.mult s := by
  classical
  exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩

/-- The exponents of the polynomial of the states. -/
theorem mem_states_of_mem_support : SuppIn (ixStates l) (states l) := by
  classical
  have hprod : ∀ (W : Finset ((E × Bool) × ℤ)) (f : (E × Bool) × ℤ → MvPolynomial E ℕ),
      (∀ s ∈ W, SuppIn (f s) (states l)) → SuppIn (∏ s ∈ W, f s) (states l) := fun W f hf =>
    Finset.prod_induction f (fun Q => SuppIn Q (states l))
      (fun _ _ hQ hR => hQ.mul hR fun _ hm _ hn => add_mem hm hn)
      (suppIn_one (zero_mem _)) hf
  refine (hprod _ _ fun s hs => ?_).mul (hprod _ _ fun s _ => (suppIn_stateTransport l s _).1)
    fun _ hm _ hn => add_mem hm hn
  have hs' : s ∈ l.closed := (exists_reps l).choose_spec.choose_spec.1.1 hs
  obtain ⟨P, hp, -, hmp, -⟩ := exists_period_of_mem_closed l hs'
  rw [hmp, stateTransport_pow l _ hp]
  exact suppIn_trace l ((mem_closed_iff l s).1 hs').1
    (Nat.mul_pos P.succ_pos (mult_pos l hs'))
    (Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (P + 1) s from hp) _)

/-- The constant term of the polynomial of the states is one. -/
theorem constantCoeff_ixStates : MvPolynomial.constantCoeff (ixStates l) = 1 := by
  have hmap : ∀ (s : (E × Bool) × ℤ) (n : ℕ) (i j : Fin 2),
      MvPolynomial.constantCoeff (stateTransport l MvPolynomial.X s n i j) =
        stateTransport l (fun _ => (0 : ℕ)) s n i j := by
    intro s n i j
    have h := congrFun (congrFun (stateTransport_map l
      (MvPolynomial.constantCoeff : MvPolynomial E ℕ →+* ℕ) MvPolynomial.X s n) i) j
    simpa using h
  rw [ixStates, map_mul, map_prod, map_prod]
  rw [Finset.prod_eq_one fun s hs => ?_, Finset.prod_eq_one fun s _ => ?_, mul_one]
  · rw [hmap, (stateTransport_zero_values l s _).1]
  · have hs' : s ∈ l.closed := (exists_reps l).choose_spec.choose_spec.1.1 hs
    obtain ⟨P, hp, -, hmp, -⟩ := exists_period_of_mem_closed l hs'
    rw [hmp, stateTransport_pow l _ hp, Matrix.trace_fin_two, map_add, hmap, hmap,
      (stateTransport_zero_values l s _).1,
      (stateTransport_zero_values l s _).2.2 (Nat.mul_pos P.succ_pos (mult_pos l hs')), add_zero]

variable {K : Type u} [Field K] (a : E → K)

/-- The projection of a coordinate is the monomial of its exponent. -/
theorem shearTerm_eq_prod (ha : ∀ e, a e ≠ 0) (e : E) :
    shearTerm Γ a e = ∏ f, a f ^ shearVec Γ e f := by
  simp only [shearVec, shearTerm, Pi.sub_apply, Pi.add_apply, zpow_sub₀ (ha _),
    zpow_add₀ (ha _), Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_zpow_single, zpow_one]

/-- **The function of the curves in one chart.** -/
theorem curveValue_eq (hl : ∀ p, 0 ≤ l.holeSum p) (ha : ∀ e, a e ≠ 0) :
    l.curveValue a = (∏ e, a e ^ l.coord e) *
      MvPolynomial.eval₂Hom (Nat.castRingHom K) (shearTerm Γ a) (ixStates l) := by
  classical
  obtain ⟨⟨hR, hRinj, hRimg⟩, ⟨hW, hWinj, hWimg⟩, htot⟩ := (exists_reps l).choose_spec.choose_spec
  set f := MvPolynomial.eval₂Hom (Nat.castRingHom K) (shearTerm Γ a) with hf
  have hX : (fun e => f (MvPolynomial.X e)) = shearTerm Γ a := by
    funext e
    simp [hf]
  have hclosed : ∀ dec : DecidableEq (Sym2 (Cycle (E × Bool)) × K),
      ∏ p ∈ @Finset.image _ _ dec (fun s => (routeClass (l.route s),
        Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ l.mult s))) l.closed,
          p.2 = (∏ e, a e ^ (∑ s ∈ closedReps l,
            l.mult s • orbitExp l s (Function.minimalPeriod l.next s)) e) *
            f (∏ s ∈ closedReps l, Matrix.trace (stateTransport l MvPolynomial.X s
              (Function.minimalPeriod l.next s) ^ l.mult s)) := by
    intro dec
    rw [prod_image_pair dec (fun s => routeClass (l.route s))
      (fun s => Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ l.mult s))
      (fun x hx y hy hxy => by
        obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l a ha hx hy hxy
        simp only [h1]
        exact h2 _) hR hRinj hRimg, prod_zpow_sum a ha, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hs' : s ∈ l.closed := hR hs
    obtain ⟨P, hp, -, hmp, -⟩ := exists_period_of_mem_closed l hs'
    rw [hmp, trace_transport_pow l a ha hp, Matrix.trace_fin_two (stateTransport l
      MvPolynomial.X s (P + 1) ^ l.mult s), map_add]
    congr 1
    · rw [← Finset.prod_congr rfl fun i _ => (mainCoef_eq l a (l.next^[i] s)).symm,
        ← prod_zpow_sum a ha, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [← zpow_natCast (a e ^ _), ← zpow_mul, Pi.smul_apply, nsmul_eq_mul, mul_comm]
      rfl
    · rw [stateTransport_pow l _ hp, stateTransport_pow l _ hp, Matrix.trace_fin_two]
      rw [← hX, ← stateTransport_map l f MvPolynomial.X]
      rfl
  have harc : ∀ dec : DecidableEq (Sym2 ((E × Bool) × ℤ) × K),
      ∏ p ∈ @Finset.image _ _ dec (fun s => (s(s, l.rev (l.lastSwitch s)),
        (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1)) l.initial, p.2 =
          (∏ e, a e ^ (∑ s ∈ arcReps l, orbitExp l s (l.lastTime s + 1)) e) *
            f (∏ s ∈ arcReps l, stateTransport l MvPolynomial.X s (l.lastTime s) 0 0) := by
    intro dec
    rw [prod_image_pair dec (fun s => s(s, l.rev (l.lastSwitch s)))
      (fun s => (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1)
      (fun x _ y hy hxy => arc_eq_of_name_eq l a hy hxy) hW hWinj hWimg, prod_zpow_sum a ha,
      map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [arc_transport l a ha hl (hW hs)]
    congr 1
    · rw [orbitExp, prod_zpow_sum a ha]
      exact Finset.prod_congr rfl fun i _ => mainCoef_eq l a _
    · rw [← hX, ← stateTransport_map l f MvPolynomial.X]
      rfl
  have hexp : ∏ e, a e ^ l.coord e = (∏ e, a e ^ (∑ s ∈ closedReps l,
      l.mult s • orbitExp l s (Function.minimalPeriod l.next s)) e) *
        ∏ e, a e ^ (∑ s ∈ arcReps l, orbitExp l s (l.lastTime s + 1)) e := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← zpow_add₀ (ha e)]
    exact congrArg _ (congrFun htot e).symm
  unfold XTropicalPoint.curveValue
  rw [hclosed, harc, hexp, ixStates, map_mul]
  ring

/-- The Laurent polynomial of the function of the curves. -/
noncomputable def ixPoly : LPoly E :=
  ∑ n ∈ (ixStates l).support,
    AddMonoidAlgebra.single (l.coord + stateShift Γ n) ((MvPolynomial.coeff n (ixStates l) : ℕ) : ℤ)

/-- The coefficients of the polynomial of the function of the curves. -/
theorem coeff_ixPoly (m : E → ℤ) :
    (ixPoly l).coeff m = ∑ n ∈ (ixStates l).support.filter (fun n : E →₀ ℕ =>
      l.coord + stateShift Γ n = m), ((MvPolynomial.coeff n (ixStates l) : ℕ) : ℤ) := by
  classical
  rw [ixPoly, Finset.sum_filter]
  simp [AddMonoidAlgebra.coeff_sum, Finsupp.single_apply]

/-- Every exponent is the coordinate vector plus an exponent of the states. -/
theorem exists_state_of_mem_support {m : E → ℤ} (hm : m ∈ (ixPoly l).coeff.support) :
    ∃ n ∈ states l, m = l.coord + stateShift Γ n := by
  rw [Finsupp.mem_support_iff, coeff_ixPoly] at hm
  obtain ⟨n, hn, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
  exact ⟨n, mem_states_of_mem_support l n hn1, hn2.symm⟩

/-- The constant term is a term of the coefficient at the coordinate vector. -/
theorem zero_mem_support_ixStates : (0 : E →₀ ℕ) ∈ (ixStates l).support := by
  rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq, constantCoeff_ixStates]
  exact one_ne_zero

/-- **The coefficient at the coordinate vector is positive.** -/
theorem one_le_coeff_ixPoly : 1 ≤ (ixPoly l).coeff l.coord := by
  rw [coeff_ixPoly]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun n _ => Int.natCast_nonneg _)
    (Finset.mem_filter.2 ⟨zero_mem_support_ixStates l, by simp [stateShift]⟩))
  rw [← MvPolynomial.constantCoeff_eq, constantCoeff_ixStates, Nat.cast_one]

omit [DecidableEq E] in
/-- The value of a sum of monomials. -/
theorem evalLP_sum_single {ι : Type*} (s : Finset ι) (m : ι → E → ℤ) (c : ι → ℤ) :
    evalLP a (∑ i ∈ s, AddMonoidAlgebra.single (m i) (c i)) =
      ∑ i ∈ s, (c i : K) * ∏ e, a e ^ m i e := by
  classical
  unfold evalLP
  rw [AddMonoidAlgebra.coeff_sum, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- **The polynomial has the value of the function of the curves.** -/
theorem evalLP_ixPoly (hl : ∀ p, 0 ≤ l.holeSum p) (ha : ∀ e, a e ≠ 0) :
    evalLP a (ixPoly l) = l.curveValue a := by
  rw [curveValue_eq l a hl ha, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
    Finset.mul_sum, ixPoly, evalLP_sum_single]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Int.cast_natCast, eq_natCast, mul_left_comm]
  congr 1
  rw [show ∏ e, a e ^ (l.coord + stateShift Γ (⇑n)) e = (∏ e, a e ^ l.coord e) *
      ∏ e, a e ^ stateShift Γ (⇑n) e by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => zpow_add₀ (ha e) _ _]
  congr 1
  rw [stateShift, prod_zpow_sum a ha]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [shearTerm_eq_prod a ha, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

omit [Fintype E] in
/-- The sum along a multiple of a period. -/
theorem sum_range_mul_period {s : (E × Bool) × ℤ} {Q : ℕ} (h : l.next^[Q] s = s) (v : E → ℤ)
    (m : ℕ) : ∑ i ∈ Finset.range (Q * m), v (l.next^[i] s).1.1 =
      m * ∑ i ∈ Finset.range Q, v (l.next^[i] s).1.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    push_cast
    rw [add_mul, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm, Function.iterate_add_apply,
      Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next Q s from h) m]

/-- The segment criterion bounds the periods of the closed leaves too. -/
theorem period_nonpos {v : E → ℤ} (hv : RightLeftNonpos Γ l.coord v) {s : (E × Bool) × ℤ}
    {k : ℕ} (hsw : l.IsSwitch s) (h : l.next^[k + 1] s = s) :
    segmentSum Γ l.coord v s k ≤ 0 := by
  unfold segmentSum
  rw [leafNext_coord]
  set per := ∑ i ∈ Finset.range (k + 1), v (l.next^[i] s).1.1 with hper
  by_contra hpos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, |v s.1.1| < (m : ℤ) * per ∧ 0 < m :=
    ⟨(v s.1.1).natAbs + 1, by push_cast; rw [Int.abs_eq_natAbs]; nlinarith, by omega⟩
  have hmul := sum_range_mul_period l h v
  rcases hsw with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hk : (l.next^[k] s).2 < 0 := by
      by_contra hk
      have h2 := coord_le_next l (not_lt.1 hk)
      rw [← Function.iterate_succ_apply' l.next, h] at h2
      omega
    have hk1 : 0 < k := by
      by_contra hk0
      rw [show k = 0 by omega] at hk
      exact absurd hk (not_lt.2 h0)
    obtain ⟨j, hj⟩ : ∃ j, (k + 1) * (m + 1) = j + 2 := ⟨(k + 1) * (m + 1) - 2, by
      have : 2 ≤ (k + 1) * (m + 1) := by nlinarith
      omega⟩
    have h2 := hv (l.next s) (coord_le_next l h0) j (by
      rw [leafNext_coord, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
        show j + 1 = k + (k + 1) * m by rw [Nat.mul_succ] at hj; omega, Function.iterate_add_apply,
        Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (k + 1) s from h) m]
      exact hk)
    rw [segmentSum, leafNext_coord] at h2
    have h3 := hmul (m + 1)
    rw [hj, Finset.sum_range_succ'] at h3
    simp only [← Function.iterate_succ_apply] at h2
    have h4 : per * ((m : ℤ) + 1) - v s.1.1 ≤ 0 := by
      simp only [Function.iterate_zero, id_eq] at h3
      push_cast at h3
      rw [mul_comm]
      linarith
    nlinarith [le_abs_self (v s.1.1), hm.1]
  · have h2 := hv s h0 ((k + 1) * m) (by
      rw [leafNext_coord,
        Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (k + 1) s from h) m]
      exact h1)
    rw [segmentSum, leafNext_coord, Finset.sum_range_succ, hmul,
      Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (k + 1) s from h) m] at h2
    nlinarith [neg_abs_le (v s.1.1), hm.1]

/-- The segment criterion makes the weight of every state at most zero. -/
theorem sum_mul_nonpos {v : E → ℤ} (hv : RightLeftNonpos Γ l.coord v) {n : E → ℕ}
    (hn : n ∈ states l) : ∑ e, (n e : ℤ) * v e ≤ 0 := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨s, k, h0, h1, rfl⟩ | ⟨s, k, h0, h1, rfl⟩
    · rw [sum_segCount_mul]
      exact hv s h0 k h1
    · rw [sum_segCount_mul]
      exact period_nonpos l hv h0 h1
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    omega

/-- **The weight of an exponent under the segment criterion.** -/
theorem pairing_le {a : E → ℤ} (h : RightLeftNonpos Γ l.coord (shear Γ a)) {m : E → ℤ}
    (hm : m ∈ (ixPoly l).coeff.support) : pairing a m ≤ pairing a l.coord := by
  obtain ⟨n, hn, rfl⟩ := exists_state_of_mem_support l hm
  rw [pairing_add_right, pairing_stateShift]
  linarith [sum_mul_nonpos l h hn]

/-- **The segment criterion: the coordinate monomial carries the tropical value.** -/
theorem isTopWeight_ixPoly {a : E → ℤ} (h : RightLeftNonpos Γ l.coord (shear Γ a)) :
    IsTopWeight a (ixPoly l) (pairing a l.coord) :=
  ⟨fun _ hm => pairing_le l h hm, l.coord,
    Finsupp.mem_support_iff.2 (by have := one_le_coeff_ixPoly l; omega), rfl⟩

omit [Fintype E] in
/-- The positions along a leaf are the running sums of the coordinates. -/
theorem sum_coord_eq (s : (E × Bool) × ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), l.coord (l.next^[i] s).1.1 =
      (l.next^[k] s).2 - s.2 + l.coord s.1.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']
    unfold XTropicalPoint.next
    split_ifs <;> ring

/-- **Velocity:** a segment entered by a right turn and left by a left turn lowers the position. -/
theorem segmentSum_coord_neg {s : (E × Bool) × ℤ} {k : ℕ} (h0 : l.coord s.1.1 ≤ s.2)
    (h1 : (l.next^[k] s).2 < 0) : segmentSum Γ l.coord l.coord s k < 0 := by
  rw [segmentSum, leafNext_coord, sum_coord_eq]
  omega

/-- A period of a closed leaf keeps the position. -/
theorem segmentSum_coord_period {s : (E × Bool) × ℤ} {k : ℕ} (h : l.next^[k + 1] s = s) :
    segmentSum Γ l.coord l.coord s k = 0 := by
  have h1 := sum_coord_eq l s (k + 1)
  rw [Finset.sum_range_succ, h, sub_self, zero_add] at h1
  rw [segmentSum, leafNext_coord]
  linarith

/-- **Velocity of the states:** the own coordinates pair non-positively with every state, and to
zero only with sums of periods of closed leaves. -/
theorem sum_coord_mul_nonpos {n : E → ℕ} (hn : n ∈ states l) :
    ∑ e, (n e : ℤ) * l.coord e ≤ 0 ∧
      (∑ e, (n e : ℤ) * l.coord e = 0 → n ∈ AddSubmonoid.closure (periodCounts l)) := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨s, k, h0, h1, rfl⟩ | ⟨s, k, h0, h1, rfl⟩
    · have := segmentSum_coord_neg l h0 h1
      rw [sum_segCount_mul]
      exact ⟨this.le, fun h => absurd h this.ne⟩
    · rw [sum_segCount_mul, segmentSum_coord_period l h1]
      exact ⟨le_rfl, fun _ => AddSubmonoid.subset_closure ⟨s, k, h0, h1, rfl⟩⟩
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    exact ⟨by omega, fun h => add_mem (hx.2 (by omega)) (hy.2 (by omega))⟩

end ConjectureProofs.FGDuality.IXStates
