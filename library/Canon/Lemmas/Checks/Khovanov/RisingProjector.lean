import Canon.Lemmas.BarNatan.JonesWenzl.ProjectorClass

/-!
# Finite type and the direction of the differentials

Finite type asks that the shifts of the summands tend to infinity in low degrees.  For complexes
whose differentials fall this is how the projectors are; in a projector whose differentials rise,
the limit of the complexes of the full twists, all shifts are at most zero, and the grading in
which its summands tend to infinity is minus the shift.

## Main results

* `Checks.RisingProjector.not_isFiniteType`: a projector on two strands whose differentials rise
  does not have finite type.
-/

open CategoryTheory HahnSeries BarNatan
open TemperleyLiebB (Diagram TL)
open scoped LaurentSeries

namespace Checks.RisingProjector

/-- The series of a shifted smoothing has no power above the shift plus the number of circles. -/
theorem coeff_single_mul_loopSeries_pow (l : ℕ) (s m : ℤ) (h : s + l < m) :
    (single s (1 : ℚ) * loopSeries ^ l).coeff m = 0 := by
  induction l generalizing m with
  | zero =>
    rw [pow_zero, mul_one, coeff_single_of_ne]
    simp only [Nat.cast_zero] at h
    omega
  | succ l ih =>
    push_cast at h
    rw [pow_succ, ← mul_assoc, loopSeries, mul_add, coeff_add]
    conv_lhs =>
      congr
      · rw [show m = m - 1 + 1 by ring, coeff_mul_single_add]
      · rw [show m = m + 1 + -1 by ring, coeff_mul_single_add]
    have h1 := ih (m - 1) (by omega)
    have h2 := ih (m + 1) (by omega)
    rw [loopSeries] at h1 h2
    rw [h1, h2]
    simp

/-- **A projector on two strands whose differentials rise does not have finite type**: its class
would be the Jones–Wenzl element, which has infinitely many powers of `q`, but as its shifts are
at most zero only finitely many summands would be left. -/
theorem not_isFiniteType (P : CochainComplex (Mat_ (ShiftedDotted ℚ (2 + 2))) ℤ)
    (hP : IsCategorifiedProjector (Or.inl rfl) P) : ¬ IsFiniteType P := by
  intro hfin
  -- all summands have low degree at most zero, so they are finite in number
  have hlow : ∀ x : Σ p, (P.X p).ι, ((P.X x.1).X x.2).lowDegree < 1 := fun x => by
    have := hP.shift_nonpos (by simp) x
    unfold ShiftedDotted.lowDegree
    omega
  have hall : (Set.univ : Set (Σ p, (P.X p).ι)).Finite := (hfin.2 1).subset fun x _ => hlow x
  obtain ⟨M, hM⟩ := (hall.image fun x : Σ p, (P.X p).ι =>
    ((P.X x.1).X x.2).shift + ((P.X x.1).X x.2).smoothing.loopCount).bddAbove
  -- so the coefficients at the turnback vanish from some power on
  have hzero : ∀ m : ℤ, M < m →
      eulerCoeff P (Diagram.cupCap 0 (Nat.lt_succ_self 1)) m = 0 := fun m hm =>
    finsum_eq_zero_of_forall_eq_zero fun x => by
      have hx := hM ⟨x, Set.mem_univ x, rfl⟩
      rw [ShiftedDotted.series, coeff_single_mul_loopSeries_pow _ _ _ (lt_of_le_of_lt hx hm),
        mul_zero, ite_self]
  -- but the class is the Jones–Wenzl element
  have h : eulerClass P hfin =
      laurentExpand (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 2) := by
    obtain ⟨x, hx⟩ := hP.exists_identity
    rw [eulerClass_eq_signedClass]
    exact signedClass_eq_laurentExpand (Or.inl rfl) _ hP.boundedAbove ⟨x, hx⟩
      fun i hi => (hP.turnback_contractible i hi).1
  rw [laurentExpand_jonesWenzl_two_eq, ← TL.basis_id] at h
  have key : ofSuppBddBelow (eulerCoeff P (Diagram.cupCap 0 (Nat.lt_succ_self 1)))
      (bddBelow_support_eulerCoeff hfin _) = (TL.basis ℚ⸨X⸩ loopSeries 2).repr
        (eulerClass P hfin) (Diagram.cupCap 0 (Nat.lt_succ_self 1)) := by
    rw [eulerClass, Module.Basis.repr_sum_self]
  simp only [h, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
    if_neg (show Diagram.id 2 ≠ Diagram.cupCap 0 (Nat.lt_succ_self 1) by decide),
    if_pos, mul_one, zero_sub] at key
  have hc := congrFun (congrArg HahnSeries.coeff key) (2 * (M.natAbs : ℤ) + 1)
  rw [coeff_ofSuppBddBelow, hzero _ (by omega), coeff_neg,
    (coeff_q_mul_inv_one_add_sq M.natAbs).1] at hc
  exact neg_ne_zero.2 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hc.symm

end Checks.RisingProjector
