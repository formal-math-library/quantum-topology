import Canon.GaussDiagram.Formula.Pairing
import Canon.GaussDiagram.Formula.Witnesses.SecondOrder
import Canon.Lemmas.GaussDiagram.Formula.Inversion
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The Gauss diagram formula of the Casson invariant

The formula pairs a long Gauss diagram with two crossed arrows, met from the basepoint as tail,
head, head, tail, in the four signed versions, each with the product of its signs.  The value is the
signed count of such pairs of arrows, which the Reidemeister moves preserve.

## Main results

* `Checks.CassonFormula.pairing_formula`: the formula is the signed count.
* `Checks.CassonFormula.pairing_formula_eq_of_isMove`: the moves preserve it.
-/

open Finset BasedGaussDiagram

namespace Checks.CassonFormula

/-- Two crossed arrows, with signs `a` and `b`, met as tail, head, head, tail. -/
def crossedPair (a b : ℤˣ) : BasedGaussDiagram where
  arrows := 2
  partner := (![2, 3, 0, 1] : Fin 4 → Fin 4)
  isHead := (![false, true, true, false] : Fin 4 → Bool)
  sign := (![a, b, a, b] : Fin 4 → ℤˣ)
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := fun i => by fin_cases i <;> rfl

/-- The formula of the Casson invariant: the four signed versions of the crossed pair, each with the
product of its signs. -/
noncomputable def formula : ZGD :=
  ∑ s : ℤˣ × ℤˣ, Finsupp.single (crossedPair s.1 s.2) ((s.1 * s.2 : ℤˣ) : ℤ)

variable {D : BasedGaussDiagram}

/-- The subdiagram of a set of arrows is the crossed pair exactly when the set consists of two
arrows that cross in this way. -/
theorem restrict_eq_crossedPair_iff {S : Finset (Fin (2 * D.arrows))} (hS : S ⊆ D.heads)
    (s : ℤˣ × ℤˣ) : D.restrict S = crossedPair s.1 s.2 ↔
      ∃ x y, S = {x, y} ∧ D.isHead x = true ∧ D.isHead y = true ∧
        (D.partner x < y ∧ y < x ∧ x < D.partner y) ∧ (D.sign x, D.sign y) = s := by
  constructor
  · intro h
    obtain ⟨ι, hι, hr, hs⟩ : ∃ ι : Fin (2 * (crossedPair s.1 s.2).arrows) → Fin (2 * D.arrows),
        StrictMono ι ∧ (∀ i, (∃ j, ι j = i) ↔ D.headOf i ∈ S) ∧
          ∀ j, ι ((crossedPair s.1 s.2).partner j) = D.partner (ι j) ∧
            (crossedPair s.1 s.2).isHead j = D.isHead (ι j) ∧
              (crossedPair s.1 s.2).sign j = D.sign (ι j) := by
      rw [← h]
      exact ⟨_, D.strictMono_restrictPlace S, D.exists_restrictPlace_eq S, D.restrictPlace_spec S⟩
    change Fin 4 → Fin (2 * D.arrows) at ι
    have lt {i j : Fin 4} (hij : i < j) : ι i < ι j := hι hij
    have b0 : D.isHead (ι 0) = false := (hs (0 : Fin 4)).2.1.symm
    have b1 : D.isHead (ι 1) = true := (hs (1 : Fin 4)).2.1.symm
    have b2 : D.isHead (ι 2) = true := (hs (2 : Fin 4)).2.1.symm
    have b3 : D.isHead (ι 3) = false := (hs (3 : Fin 4)).2.1.symm
    have p1 : ι 3 = D.partner (ι 1) := (hs (1 : Fin 4)).1
    have p2 : ι 0 = D.partner (ι 2) := (hs (2 : Fin 4)).1
    have m (i) (hi : D.isHead i = true) (hj : ∃ j, ι j = i) : i ∈ S := by
      have := (hr i).1 hj
      rwa [headOf, if_pos hi] at this
    refine ⟨ι 2, ι 1, ?_, b2, b1, ⟨p2 ▸ lt (by decide), lt (by decide), p1 ▸ lt (by decide)⟩,
      Prod.ext (hs (2 : Fin 4)).2.2.symm (hs (1 : Fin 4)).2.2.symm⟩
    ext i
    rw [mem_insert, mem_singleton]
    refine ⟨fun hi => ?_, fun hi => hi.elim (· ▸ m _ b2 ⟨2, rfl⟩) (· ▸ m _ b1 ⟨1, rfl⟩)⟩
    have hh : D.isHead i = true := (mem_filter.1 (hS hi)).2
    obtain ⟨j, rfl⟩ := (hr i).2 (by rwa [headOf, if_pos hh])
    fin_cases j
    · exact absurd (b0.symm.trans hh) (by decide)
    · exact .inr rfl
    · exact .inl rfl
    · exact absurd (b3.symm.trans hh) (by decide)
  · rintro ⟨x, y, rfl, hx, hy, ⟨h1, h2, h3⟩, rfl⟩
    refine eq_of_strictMono_of_range_eq (D := D)
      (ι' := (![D.partner x, y, x, D.partner y] : Fin 4 → Fin (2 * D.arrows)))
      (D.strictMono_restrictPlace _) ?_ ?_ (D.restrictPlace_spec _) fun j => ?_
    · refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
      fin_cases j
      exacts [h1, h2, h3]
    · ext i
      have hp {z} : i = D.partner z ↔ D.partner i = z :=
        ⟨fun h => h ▸ D.partner_partner z, fun h => h ▸ (D.partner_partner i).symm⟩
      change (∃ j, D.restrictPlace {x, y} j = i) ↔
        i ∈ Set.range (![D.partner x, y, x, D.partner y] : Fin 4 → Fin (2 * D.arrows))
      rw [D.exists_restrictPlace_eq, mem_insert, mem_singleton, headOf]
      simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
        Set.mem_singleton_iff, hp]
      cases h : D.isHead i
      · have n {z} (hz : D.isHead z = true) : i ≠ z := fun e => by simp [e, hz] at h
        simp [n hx, n hy]
      · have n {z} (hz : D.isHead z = true) : D.partner i ≠ z := fun e => by
          simp [← e, D.isHead_partner, h] at hz
        simp [n hx, n hy, or_comm]
    · fin_cases j
      · exact ⟨(D.partner_partner x).symm, by simp [D.isHead_partner, hx, crossedPair],
          (D.sign_partner x).symm⟩
      · exact ⟨rfl, hy.symm, rfl⟩
      · exact ⟨rfl, hx.symm, rfl⟩
      · exact ⟨(D.partner_partner y).symm, by simp [D.isHead_partner, hy, crossedPair],
          (D.sign_partner y).symm⟩

/-- The pairing is the sum of the coefficients over the subdiagrams. -/
theorem pairing_eq_sum (A : ZGD) (D : BasedGaussDiagram) :
    pairing A D = ∑ S ∈ D.heads.powerset, A (D.restrict S) := by
  classical
  simp only [pairing, subdiagramMap_single_eq_sum, Finsupp.finsetSum_apply, mul_sum, Finsupp.sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · exact (not_not.1 h).symm

/-- The coefficient of a crossed pair in the formula. -/
theorem formula_crossedPair (s : ℤˣ × ℤˣ) :
    formula (crossedPair s.1 s.2) = ((s.1 * s.2 : ℤˣ) : ℤ) := by
  classical
  rw [formula, Finsupp.finsetSum_apply, sum_eq_single s]
  · simp
  · intro t _ ht
    refine Finsupp.single_eq_of_ne fun h => ht ?_
    have h := eq_of_heq (BasedGaussDiagram.mk.inj h).2.2.2
    exact Prod.ext (congrFun h (0 : Fin 4)).symm (congrFun h (1 : Fin 4)).symm
  · simp

/-- The formula has no other diagrams. -/
theorem exists_of_formula_ne_zero {E : BasedGaussDiagram} (h : formula E ≠ 0) :
    ∃ s : ℤˣ × ℤˣ, E = crossedPair s.1 s.2 := by
  classical
  by_contra! hE
  refine h ?_
  rw [formula, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun s _ => Finsupp.single_eq_of_ne (hE s)

/-- **The formula counts crossed pairs**: the pairs of arrows met as tail of the first, head of the
second, head of the first, tail of the second, each with the product of its signs. -/
theorem pairing_formula (D : BasedGaussDiagram) : pairing formula D = D.crossedSum := by
  have hc {x y} (h : D.crossedTerm x y ≠ 0) : D.partner x < y ∧ y < x ∧ x < D.partner y :=
    by_contra fun hn => h (if_neg hn)
  rw [pairing_eq_sum, crossedSum, ← sum_product']
  symm
  refine sum_bij_ne_zero (fun p _ _ => {p.1, p.2}) (fun p hp _ => ?_) (fun p hp h q hq h' e => ?_)
    (fun T hT h => ?_) fun p hp h => ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    exact mem_powerset.2 (insert_subset h1 (singleton_subset_iff.2 h2))
  · have h := (hc h).2.1
    have h' := (hc h').2.1
    rcases Set.pair_eq_pair_iff.1 (by simpa using congrArg SetLike.coe e) with e | e
    · exact Prod.ext e.1 e.2
    · exact absurd (e.1 ▸ e.2 ▸ h) h'.asymm
  · obtain ⟨s, hs⟩ := exists_of_formula_ne_zero h
    have hT := mem_powerset.1 hT
    obtain ⟨x, y, rfl, -, -, hxy, rfl⟩ := (restrict_eq_crossedPair_iff hT s).1 hs
    refine ⟨(x, y), mem_product.2 ⟨hT (mem_insert_self _ _),
      hT (mem_insert_of_mem (mem_singleton_self _))⟩, ?_, rfl⟩
    rw [crossedTerm, if_pos hxy]
    exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [(restrict_eq_crossedPair_iff (insert_subset h1 (singleton_subset_iff.2 h2))
      (D.sign p.1, D.sign p.2)).2 ⟨p.1, p.2, rfl, (mem_filter.1 h1).2, (mem_filter.1 h2).2, hc h,
        rfl⟩, formula_crossedPair (D.sign p.1, D.sign p.2), crossedTerm, if_pos (hc h),
      Units.val_mul]

/-- The Reidemeister moves preserve the formula. -/
theorem pairing_formula_eq_of_isMove {D D' : BasedGaussDiagram} (h : IsReidemeisterMove D D') :
    pairing formula D = pairing formula D' := by
  rw [pairing_formula, pairing_formula, crossedSum_eq_of_isMove h]

end Checks.CassonFormula
