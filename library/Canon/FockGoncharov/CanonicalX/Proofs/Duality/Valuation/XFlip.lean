import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Line

/-!
# Valuations and a flip of the `X`-space

A flip at `k` changes a Laurent polynomial line by line in the direction of `k`, so the weights
stay below the same bounds at the tropically flipped point.

## Main definitions

* `afterEnds`, `beforeEnds`: the edges of the ends after and before the two ends of an edge.

## Main statements

* `forall_pairing_le_xFlip`: the bounds on the weights go to the tropically flipped point.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- The edges of the two ends that come after the ends of `k`, as an exponent. -/
def afterEnds : E → ℤ :=
  Pi.single (Γ.rot (k, false)).1 1 + Pi.single (Γ.rot (k, true)).1 1

/-- The edges of the two ends that come before the ends of `k`, as an exponent. -/
def beforeEnds : E → ℤ :=
  Pi.single (Γ.rot (Γ.rot (k, false))).1 1 + Pi.single (Γ.rot (Γ.rot (k, true))).1 1

/-- The flipped edge is not among the edges at the ends after it. -/
theorem afterEnds_self (hk : ¬ Γ.IsLoop k) : afterEnds Γ k k = 0 := by
  obtain ⟨hp, -, hr, -⟩ := fst_ne_of_not_isLoop Γ k hk
  simp [afterEnds, hp.symm, hr.symm]

/-- The flipped edge is not among the edges at the ends before it. -/
theorem beforeEnds_self (hk : ¬ Γ.IsLoop k) : beforeEnds Γ k k = 0 := by
  obtain ⟨-, hq, -, hs⟩ := fst_ne_of_not_isLoop Γ k hk
  simp [beforeEnds, hq.symm, hs.symm]

/-- A flip exchanges the ends after and before the flipped edge. -/
theorem afterEnds_flip (hk : ¬ Γ.IsLoop k) : afterEnds (Γ.flip k) k = beforeEnds Γ k := by
  obtain ⟨r1, r2, -, r4, r5, -⟩ := flip_rot Γ k hk
  simp only [afterEnds, beforeEnds, r1, r4]

/-- A flip exchanges the ends before and after the flipped edge. -/
theorem beforeEnds_flip (hk : ¬ Γ.IsLoop k) : beforeEnds (Γ.flip k) k = afterEnds Γ k := by
  obtain ⟨r1, r2, -, r4, r5, -⟩ := flip_rot Γ k hk
  simp only [afterEnds, beforeEnds, r1, r2, r4, r5, add_comm]

variable [Fintype E]

/-- The weight of the ends after an edge. -/
theorem pairing_afterEnds (m : E → ℤ) :
    pairing m (afterEnds Γ k) = m (Γ.rot (k, false)).1 + m (Γ.rot (k, true)).1 := by
  simp only [afterEnds, pairing_add_right, pairing_single, mul_one]

/-- The weight of the ends before an edge. -/
theorem pairing_beforeEnds (m : E → ℤ) : pairing m (beforeEnds Γ k) =
    m (Γ.rot (Γ.rot (k, false))).1 + m (Γ.rot (Γ.rot (k, true))).1 := by
  simp only [beforeEnds, pairing_add_right, pairing_single, mul_one]

/-- The shear is the difference of the two weights. -/
theorem shear_eq_pairing (m : E → ℤ) :
    shear Γ m k = pairing m (afterEnds Γ k) - pairing m (beforeEnds Γ k) := by
  rw [pairing_afterEnds, pairing_beforeEnds]
  rfl

/-- The weight after a change of one entry. -/
theorem pairing_update (v m : E → ℤ) (e : E) (c : ℤ) :
    pairing v (Function.update m e c) = pairing v m + v e * (c - m e) := by
  unfold pairing
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e),
    ← Finset.add_sum_erase Finset.univ (fun i => v i * m i) (Finset.mem_univ e),
    Function.update_self, Finset.sum_congr rfl fun i hi =>
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  ring

/-- The tropical flip of the `A`-space where the shear is not negative. -/
theorem tropAFlip_eq_update_afterEnds (hk : ¬ Γ.IsLoop k) (m : E → ℤ) (h : 0 ≤ shear Γ m k) :
    tropAFlip Γ k m = Function.update m k (pairing m (afterEnds Γ k) - m k) := by
  funext e
  by_cases he : e = k
  · subst he
    rw [Function.update_self, (tropAFlip_self_eq Γ e hk m).1, pairing_afterEnds,
      max_eq_left (by omega : -shear Γ m e ≤ 0), add_zero]
  · rw [Function.update_of_ne he, tropAFlip_of_ne Γ k m e he]

/-- The tropical flip of the `A`-space where the shear is not positive. -/
theorem tropAFlip_eq_update_beforeEnds (hk : ¬ Γ.IsLoop k) (m : E → ℤ) (h : shear Γ m k ≤ 0) :
    tropAFlip Γ k m = Function.update m k (pairing m (beforeEnds Γ k) - m k) := by
  funext e
  by_cases he : e = k
  · subst he
    rw [Function.update_self, (tropAFlip_self_eq Γ e hk m).2, pairing_beforeEnds,
      max_eq_left h, add_zero]
  · rw [Function.update_of_ne he, tropAFlip_of_ne Γ k m e he]

/-- The weight at a tropically flipped point of the `X`-space. -/
theorem pairing_tropXFlip (hk : ¬ Γ.IsLoop k) (v n : E → ℤ) :
    pairing (tropXFlip Γ k v) n = pairing v n - 2 * (v k * n k) +
      max 0 (v k) * pairing n (afterEnds Γ k) - max 0 (-v k) * pairing n (beforeEnds Γ k) := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k hk
  rw [pairing_afterEnds, pairing_beforeEnds]
  unfold pairing
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ (fun e => v e * n e) (Finset.mem_univ k),
    tropXFlip_self Γ k hk]
  rw [Finset.sum_congr rfl fun e he => by
    rw [tropXFlip_apply Γ k hk v e (Finset.ne_of_mem_erase he)]]
  simp only [sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true, if_pos hp, if_pos hq,
    if_pos hr, if_pos hs]
  ring

variable {K : Type*} [Field K] {x : E → K} {P Q : LPoly E} {v m n : E → ℤ} {t : ℤ}

/-- The monomial of an exponent with one changed entry. -/
theorem prod_zpow_update (y : E → K) (n : E → ℤ) (e : E) (c : ℤ) :
    ∏ i, y i ^ Function.update n e c i = y e ^ c * ∏ i ∈ Finset.univ.erase e, y i ^ n i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

/-- The monomials after a flip of the `X`-space. -/
theorem prod_xFlip_zpow (hk : ¬ Γ.IsLoop k) (hx : ∀ e, x e ≠ 0) (h1 : 1 + x k ≠ 0)
    (n : E → ℤ) : ∏ e, xFlip Γ k x e ^ n e =
      (∏ e, x e ^ Function.update n k (pairing n (beforeEnds Γ k) - n k) e) *
        (1 + x k) ^ shear Γ n k := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k hk
  have hw : (1 + (x k)⁻¹)⁻¹ = x k * (1 + x k)⁻¹ := by
    have hk0 := hx k
    field_simp
    rw [add_comm (x k) 1]
    field_simp
  have hL : ∀ e ∈ Finset.univ.erase k, xFlip Γ k x e ^ n e = x e ^ n e *
      ((if (Γ.rot (k, false)).1 = e then (1 + x k) ^ n e else 1) *
        (if (Γ.rot (k, true)).1 = e then (1 + x k) ^ n e else 1)) *
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then (x k * (1 + x k)⁻¹) ^ n e else 1) *
        (if (Γ.rot (Γ.rot (k, true))).1 = e then (x k * (1 + x k)⁻¹) ^ n e else 1)) := by
    intro e he
    simp only [xFlip, if_neg hk, if_neg (Finset.ne_of_mem_erase he), hw, mul_zpow]
    simp only [← mul_zpow]
    split_ifs <;> simp [mul_zpow]
  rw [prod_zpow_update, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Finset.prod_congr rfl hL]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_erase, Finset.mem_univ,
    and_true, if_pos hp, if_pos hq, if_pos hr, if_pos hs, 
    xFlip_self Γ k hk, inv_zpow, mul_zpow, shear_eq_pairing, pairing_afterEnds,
    pairing_beforeEnds, zpow_sub₀ (hx k), zpow_sub₀ h1, zpow_add₀ (hx k), zpow_add₀ h1]
  have := zpow_ne_zero (n k) (hx k)
  field_simp

/-- Lines of increasing exponent of `k` for a flip of the `X`-space. -/
theorem binomialChange_below (hk : ¬ Γ.IsLoop k) (hx : AlgebraicIndependent ℤ x) :
    BinomialChange x (xFlip Γ k x)
      (fun n => Function.update n k (pairing n (beforeEnds Γ k) - n k)) (fun n => shear Γ n k)
      (Pi.single k 1) (Pi.single k 1) where
  independent := hx
  monomial n := by
    have h1 : 1 + x k ≠ 0 := fun h => by
      have h' : (1 + AddMonoidAlgebra.single (Pi.single k 1) 1 : LPoly E) = 0 :=
        evalLP_injective hx (by
          simp [evalLP_add, evalLP_one, evalLP_single, evalLP_zero, Pi.single_apply, apply_ite,
            Finset.prod_ite_eq', h])
      have := congrArg (fun R : LPoly E => R.coeff 0) h'
      simp [AddMonoidAlgebra.one_def, Pi.single_eq_zero_iff] at this
    rw [prod_xFlip_zpow Γ k hk hx.ne_zero h1]
    simp [Pi.single_apply, apply_ite, Finset.prod_ite_eq']
  injective a b hab := by
    have hne : ∀ e, e ≠ k → a e = b e := fun e he => by simpa [he] using congrFun hab e
    have hB : pairing a (beforeEnds Γ k) = pairing b (beforeEnds Γ k) :=
      Finset.sum_congr rfl fun e _ => by
        by_cases he : e = k
        · rw [he, beforeEnds_self Γ k hk, mul_zero, mul_zero]
        · rw [hne e he]
    funext e
    by_cases he : e = k
    · subst he
      simpa [hB] using congrFun hab e
    · exact hne e he
  shift n := by
    funext e
    rw [pairing_add_left, pairing_comm (Pi.single k 1), pairing_single, beforeEnds_self Γ k hk]
    by_cases he : e = k
    · subst he
      simp
      ring
    · simp [he]

/-- Lines of decreasing exponent of `k` for a flip of the `X`-space. -/
theorem binomialChange_above (hk : ¬ Γ.IsLoop k) (hx : AlgebraicIndependent ℤ x) :
    BinomialChange x (xFlip Γ k x)
      (fun n => Function.update n k (pairing n (afterEnds Γ k) - n k)) (fun n => shear Γ n k)
      (Pi.single k (-1)) (Pi.single k (-1)) where
  independent := hx
  monomial n := by
    have hb := binomialChange_below Γ k hk hx
    have h1 : 1 + x k ≠ 0 := by
      simpa [Pi.single_apply, apply_ite, Finset.prod_ite_eq'] using hb.one_add_ne_zero
    rw [prod_xFlip_zpow Γ k hk hx.ne_zero h1, prod_zpow_update, prod_zpow_update]
    have hu : 1 + ∏ e, x e ^ (Pi.single k (-1) : E → ℤ) e = (1 + x k) * (x k)⁻¹ := by
      simp [Pi.single_apply, apply_ite, Finset.prod_ite_eq', add_mul, hx.ne_zero k, add_comm]
    rw [hu, mul_zpow, inv_zpow']
    simp only [shear_eq_pairing]
    rw [show pairing n (beforeEnds Γ k) - n k = (pairing n (afterEnds Γ k) - n k) +
        -(pairing n (afterEnds Γ k) - pairing n (beforeEnds Γ k)) by ring,
      zpow_add₀ (hx.ne_zero k)]
    ring
  injective a b hab := by
    have hne : ∀ e, e ≠ k → a e = b e := fun e he => by simpa [he] using congrFun hab e
    have hA : pairing a (afterEnds Γ k) = pairing b (afterEnds Γ k) :=
      Finset.sum_congr rfl fun e _ => by
        by_cases he : e = k
        · rw [he, afterEnds_self Γ k hk, mul_zero, mul_zero]
        · rw [hne e he]
    funext e
    by_cases he : e = k
    · subst he
      simpa [hA] using congrFun hab e
    · exact hne e he
  shift n := by
    funext e
    rw [pairing_add_left, pairing_comm (Pi.single k (-1)), pairing_single,
      afterEnds_self Γ k hk]
    by_cases he : e = k
    · subst he
      simp
      ring
    · simp [he]

variable (hx : AlgebraicIndependent ℤ x) (hy : AlgebraicIndependent ℤ (xFlip Γ k x))
  (h : evalLP (xFlip Γ k x) Q = evalLP x P)

include hx in
/-- At a loop the two polynomials are equal. -/
theorem eq_of_isLoop_xFlip (hk : Γ.IsLoop k) (h : evalLP (xFlip Γ k x) Q = evalLP x P) :
    Q = P :=
  evalLP_injective hx (by rwa [xFlip_of_isLoop Γ k hk] at h)

include hx h in
/-- The coordinates and polynomials read in the flipped graph. -/
theorem evalLP_xFlip_symm (hk : ¬ Γ.IsLoop k) :
    xFlip (Γ.flip k) k (xFlip Γ k x) = x ∧
      evalLP (xFlip (Γ.flip k) k (xFlip Γ k x)) P = evalLP (xFlip Γ k x) Q := by
  have h1 : 1 + x k ≠ 0 := by
    simpa [Pi.single_apply, apply_ite, Finset.prod_ite_eq'] using
      (binomialChange_below Γ k hk hx).one_add_ne_zero
  rw [xFlip_xFlip Γ k x h1]
  exact ⟨rfl, h.symm⟩

include hx h in
/-- Upper bounds for the weights go to the tropically flipped point. -/
theorem pairing_le_xFlip (hk : ¬ Γ.IsLoop k) (ht : ∀ m ∈ P.coeff.support, pairing v m ≤ t) :
    ∀ n ∈ Q.coeff.support, pairing (tropXFlip Γ k v) n ≤ t := by
  rcases le_total 0 (v k) with hv | hv
  · refine (binomialChange_above Γ k hk hx).pairing_le h (fun n => ?_) ?_ ht
    · rw [pairing_tropXFlip Γ k hk, pairing_update, max_eq_right hv,
        max_eq_left (by omega : -v k ≤ 0)]
      ring
    · rw [pairing_single]
      omega
  · refine (binomialChange_below Γ k hk hx).pairing_le h (fun n => ?_) ?_ ht
    · rw [pairing_tropXFlip Γ k hk, pairing_update, max_eq_left hv,
        max_eq_right (by omega : 0 ≤ -v k)]
      ring
    · rw [pairing_single]
      omega

include hx hy h in
/-- **The upper bounds for the weights are the same in the flipped chart.** -/
theorem forall_pairing_le_xFlip :
    (∀ m ∈ P.coeff.support, pairing v m ≤ t) ↔
      ∀ n ∈ Q.coeff.support, pairing (tropXFlip Γ k v) n ≤ t := by
  by_cases hk : Γ.IsLoop k
  · rw [tropXFlip_of_isLoop Γ k hk, eq_of_isLoop_xFlip Γ k hx hk h]
  refine ⟨pairing_le_xFlip Γ k hx h hk, fun hb => ?_⟩
  have := pairing_le_xFlip (Γ.flip k) k hy (evalLP_xFlip_symm Γ k hx h hk).2
    (not_isLoop_flip Γ k hk) hb
  rwa [tropXFlip_tropXFlip] at this

end ConjectureProofs.FGDuality
