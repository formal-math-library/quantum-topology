import Canon.ClassicalLanglands.DModule.OrderFiltration
import Mathlib.Algebra.DirectSum.Basic

/-!
# The graded ring of a filtration as a direct sum

The Rees ring of a filtration modulo the polynomials whose coefficients lie one step lower is the
direct sum of the quotients of consecutive steps, and classes multiply by their representatives.

## Main results

* `ClassicalLanglands.exists_directSum_equiv_gradedQuotient`.
-/

universe u

noncomputable section

open DirectSum Polynomial

namespace ClassicalLanglands

variable {D : Type u} [Ring D] {F : ℕ → AddSubgroup D} (hF : IsCommutatorFiltration F)

/-- The map from the `p`-th step of a filtration to the graded ring. -/
def gradedClassHom (p : ℕ) : F p →+ GradedQuotient hF :=
  AddMonoidHom.mk' (fun P => gradedClass hF P.1 P.2) fun P Q =>
    (congrArg (Ideal.Quotient.mk (reesIdeal hF))
      (Subtype.ext (map_add (monomial p) P.1 Q.1))).trans
        (map_add (Ideal.Quotient.mk (reesIdeal hF)) _ _)

/-- A sum of classes of different degrees vanishes exactly when each of them does. -/
theorem sum_gradedClass_eq_zero_iff (s : Finset ℕ) (P : ∀ p, F p) :
    ∑ p ∈ s, gradedClass hF (P p).1 (P p).2 = 0 ↔ ∀ p ∈ s, (P p).1 ∈ belowDegree F p := by
  have hc : ∀ q, (∑ p ∈ s, reesMonomial hF (P p).1 (P p).2).1.coeff q =
      if q ∈ s then (P q).1 else 0 := fun q => by
    rw [AddSubmonoidClass.coe_finsetSum, finsetSum_coeff]
    exact (Finset.sum_congr rfl fun p _ => coeff_monomial).trans (Finset.sum_ite_eq' s q _)
  refine (Eq.congr_left (map_sum (Ideal.Quotient.mk (reesIdeal hF))
    (fun p => reesMonomial hF (P p).1 (P p).2) s).symm).trans
      (Ideal.Quotient.eq_zero_iff_mem.trans ⟨fun h p hp => ?_, fun h q => ?_⟩)
  · simpa only [hc, if_pos hp] using h p
  · rw [hc]
    split_ifs with hq
    exacts [h q hq, zero_mem _]

/-- **The graded ring is the direct sum of the quotients of consecutive steps**, and classes
multiply by their representatives. -/
theorem exists_directSum_equiv_gradedQuotient :
    ∃ e : (⨁ p, F p ⧸ (belowDegree F p).addSubgroupOf (F p)) ≃+ GradedQuotient hF,
      (∀ (p : ℕ) (P : F p), e (of _ p (QuotientAddGroup.mk P)) = gradedClass hF P.1 P.2) ∧
      ∀ (p q : ℕ) (P : F p) (Q : F q),
        e (of _ p (QuotientAddGroup.mk P)) * e (of _ q (QuotientAddGroup.mk Q)) =
          e (of _ (p + q) (QuotientAddGroup.mk ⟨P.1 * Q.1, hF.mul_mem P.2 Q.2⟩)) := by
  classical
  let φ : (⨁ p, F p ⧸ (belowDegree F p).addSubgroupOf (F p)) →+ GradedQuotient hF :=
    toAddMonoid fun p => QuotientAddGroup.lift _ (gradedClassHom hF p) fun P hP => by
      have := (sum_gradedClass_eq_zero_iff hF {p} (Function.update 0 p P)).2
      simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton,
        Function.update_self] at this
      exact this hP
  have hφ : ∀ (p : ℕ) (P : F p), φ (of _ p (QuotientAddGroup.mk P)) = gradedClass hF P.1 P.2 :=
    fun p P => toAddMonoid_of _ p _
  have hsum : ∀ (s : Finset ℕ) (P : ∀ p, F p),
      φ (∑ p ∈ s, of _ p (QuotientAddGroup.mk (P p))) = ∑ p ∈ s, gradedClass hF (P p).1 (P p).2 :=
    fun s P => (map_sum φ _ s).trans (Finset.sum_congr rfl fun p _ => hφ p (P p))
  refine ⟨AddEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, fun y => ?_⟩, hφ,
    fun p q P Q => ?_⟩
  · choose P hP using fun p => QuotientAddGroup.mk_surjective (x p)
    have hx' : x = ∑ p ∈ DFinsupp.support x, of _ p (QuotientAddGroup.mk (P p)) :=
      (sum_support_of x).symm.trans (Finset.sum_congr rfl fun p _ => congrArg _ (hP p).symm)
    rw [hx', hsum, sum_gradedClass_eq_zero_iff] at hx
    rw [hx']
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [(QuotientAddGroup.eq_zero_iff (P p)).2 (hx p hp), map_zero]
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨∑ p ∈ f.1.support, of _ p (QuotientAddGroup.mk ⟨f.1.coeff p, f.2 p⟩),
      (hsum _ fun p => ⟨f.1.coeff p, f.2 p⟩).trans ?_⟩
    refine (map_sum (Ideal.Quotient.mk (reesIdeal hF))
      (fun p => reesMonomial hF (f.1.coeff p) (f.2 p)) f.1.support).symm.trans
        (congrArg _ (Subtype.ext ?_))
    rw [AddSubmonoidClass.coe_finsetSum]
    exact f.1.sum_monomial_eq
  · refine (congrArg₂ (· * ·) (hφ p P) (hφ q Q)).trans
      ((gradedClass_mul hF P.2 Q.2).trans (hφ (p + q) ⟨_, hF.mul_mem P.2 Q.2⟩).symm)

end ClassicalLanglands
