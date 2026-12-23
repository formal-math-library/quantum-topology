import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.XFlip

/-!
# Valuations and a flip of the `A`-space

A flip at `k` changes a Laurent polynomial line by line in the direction of the difference of the
exponents of the two sides of the exchange relation: the weights stay below the same bounds at
the tropically flipped point, and the coefficient of an exponent that is extreme on its line goes
to an exponent on the image of the line.

## Main statements

* `forall_pairing_le_aFlip`: the bounds on the weights go to the tropically flipped point.
* `coeff_aFlip_of_above`: the transport of the coefficient of an extreme exponent.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- The tropical flip of the `X`-space where the coordinate is not negative. -/
theorem tropXFlip_eq_add_afterEnds (hk : ¬ Γ.IsLoop k) (m : E → ℤ) (h : 0 ≤ m k) :
    tropXFlip Γ k m = Function.update m k (-m k) + m k • afterEnds Γ k := by
  funext e
  by_cases he : e = k
  · subst he
    simp [tropXFlip_self Γ e hk, afterEnds_self Γ e hk]
  · rw [tropXFlip_apply Γ k hk m e he, max_eq_right h, max_eq_left (by omega : -m k ≤ 0)]
    simp [afterEnds, he, Pi.single_apply, eq_comm (a := e)]

/-- The exponent of a monomial on the other side of the exchange relation, twice. -/
theorem update_add_smul_twice {C : E → ℤ} (hC : C k = 0) (m : E → ℤ) :
    Function.update (Function.update m k (-m k) + m k • C) k
        (-(Function.update m k (-m k) + m k • C) k) +
      (Function.update m k (-m k) + m k • C) k • C = m := by
  funext e
  by_cases he : e = k
  · subst he
    simp [hC]
  · simp [he, hC]

variable [Fintype E] {K : Type*} [Field K] {x : E → K} {P Q : LPoly E} {v m n : E → ℤ} {t : ℤ}

/-- The monomial of the exponents of two edges. -/
theorem prod_zpow_single_add_single (hx : ∀ e, x e ≠ 0) (p r : E) :
    ∏ e, x e ^ (Pi.single p 1 + Pi.single r 1 : E → ℤ) e = x p * x r := by
  simp only [Pi.add_apply, fun e a b => zpow_add₀ (hx e) a b, Finset.prod_mul_distrib]
  simp [Pi.single_apply, apply_ite, Finset.prod_ite_eq']

/-- The monomials after a flip of the `A`-space. -/
theorem prod_aFlip_zpow (hk : ¬ Γ.IsLoop k) (hx : ∀ e, x e ≠ 0) (n : E → ℤ) :
    ∏ e, aFlip Γ k x e ^ n e = (∏ e, x e ^ Function.update n k (-n k) e) *
      ((∏ e, x e ^ afterEnds Γ k e) + ∏ e, x e ^ beforeEnds Γ k e) ^ n k := by
  rw [afterEnds, beforeEnds, prod_zpow_single_add_single hx, prod_zpow_single_add_single hx,
    prod_zpow_update, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Finset.prod_congr (g := fun e => x e ^ n e) rfl fun e he => by
      rw [aFlip_of_ne Γ k x e (Finset.ne_of_mem_erase he)],
    aFlip, if_neg hk, Function.update_self, div_zpow, zpow_neg]
  ring

/-- Lines of a flip of the `A`-space, for the two sides `C` and `D` of the exchange relation in
either order. -/
theorem binomialChange_aFlip (hk : ¬ Γ.IsLoop k) (hx : AlgebraicIndependent ℤ x)
    {C D : E → ℤ} (hC : C k = 0) (hD : D k = 0)
    (hCD : (∏ e, x e ^ C e) + ∏ e, x e ^ D e =
      (∏ e, x e ^ afterEnds Γ k e) + ∏ e, x e ^ beforeEnds Γ k e) :
    BinomialChange x (aFlip Γ k x) (fun n => Function.update n k (-n k) + n k • C)
      (fun n => n k) (D - C) (C - D) where
  independent := hx
  monomial n := by
    have h0 : ∀ e, x e ≠ 0 := hx.ne_zero
    have hC0 : (∏ e, x e ^ C e) ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => zpow_ne_zero _ (h0 e)
    have hfac : (∏ e, x e ^ C e) + ∏ e, x e ^ D e =
        (∏ e, x e ^ C e) * (1 + ∏ e, x e ^ (D - C) e) := by
      simp only [Pi.sub_apply, fun e a b => zpow_sub₀ (h0 e) a b, Finset.prod_div_distrib]
      field_simp
    rw [prod_aFlip_zpow Γ k hk h0, ← hCD, hfac, mul_zpow]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fun e a b => zpow_add₀ (h0 e) a b,
      Finset.prod_mul_distrib, ← Finset.prod_zpow, ← zpow_mul, mul_comm (n k)]
    ring
  injective a b hab := by
    have := congrArg (fun u : E → ℤ => Function.update u k (-u k) + u k • C) hab
    dsimp only at this
    rwa [update_add_smul_twice k hC, update_add_smul_twice k hC] at this
  shift n := by
    funext e
    by_cases he : e = k
    · subst he
      simp [hC, hD]
    · simp [he, hC, hD]
      ring

/-- The orientation of the lines from the ends after the flipped edge. -/
theorem binomialChange_aFlip_above (hk : ¬ Γ.IsLoop k) (hx : AlgebraicIndependent ℤ x) :
    BinomialChange x (aFlip Γ k x) (fun n => Function.update n k (-n k) + n k • afterEnds Γ k)
      (fun n => n k) (beforeEnds Γ k - afterEnds Γ k) (afterEnds Γ k - beforeEnds Γ k) :=
  binomialChange_aFlip Γ k hk hx (afterEnds_self Γ k hk) (beforeEnds_self Γ k hk) rfl

/-- The orientation of the lines from the ends before the flipped edge. -/
theorem binomialChange_aFlip_below (hk : ¬ Γ.IsLoop k) (hx : AlgebraicIndependent ℤ x) :
    BinomialChange x (aFlip Γ k x) (fun n => Function.update n k (-n k) + n k • beforeEnds Γ k)
      (fun n => n k) (afterEnds Γ k - beforeEnds Γ k) (beforeEnds Γ k - afterEnds Γ k) :=
  binomialChange_aFlip Γ k hk hx (beforeEnds_self Γ k hk) (afterEnds_self Γ k hk) (add_comm _ _)

/-- The weight at the tropically flipped point where the shear is not negative. -/
theorem pairing_tropAFlip_of_nonneg (hk : ¬ Γ.IsLoop k) (hv : 0 ≤ shear Γ v k) (n : E → ℤ) :
    pairing (tropAFlip Γ k v) n =
      pairing v (Function.update n k (-n k) + n k • afterEnds Γ k) := by
  rw [tropAFlip_eq_update_afterEnds Γ k hk v hv, pairing_comm, pairing_update, pairing_comm n v,
    pairing_add_right, pairing_smul_right, pairing_update]
  ring

/-- The weight at the tropically flipped point where the shear is not positive. -/
theorem pairing_tropAFlip_of_nonpos (hk : ¬ Γ.IsLoop k) (hv : shear Γ v k ≤ 0) (n : E → ℤ) :
    pairing (tropAFlip Γ k v) n =
      pairing v (Function.update n k (-n k) + n k • beforeEnds Γ k) := by
  rw [tropAFlip_eq_update_beforeEnds Γ k hk v hv, pairing_comm, pairing_update, pairing_comm n v,
    pairing_add_right, pairing_smul_right, pairing_update]
  ring

variable (hx : AlgebraicIndependent ℤ x) (hy : AlgebraicIndependent ℤ (aFlip Γ k x))
  (h : evalLP (aFlip Γ k x) Q = evalLP x P)

include hx in
/-- At a loop the two polynomials are equal. -/
theorem eq_of_isLoop_aFlip (hk : Γ.IsLoop k) (h : evalLP (aFlip Γ k x) Q = evalLP x P) :
    Q = P :=
  evalLP_injective hx (by rwa [aFlip_of_isLoop Γ k hk] at h)

include hx h in
/-- The polynomials read in the flipped graph. -/
theorem evalLP_aFlip_symm (hk : ¬ Γ.IsLoop k) :
    evalLP (aFlip (Γ.flip k) k (aFlip Γ k x)) P = evalLP (aFlip Γ k x) Q := by
  have h0 : ∀ e, x e ≠ 0 := hx.ne_zero
  have h1 : x (Γ.rot (k, false)).1 * x (Γ.rot (k, true)).1 +
      x (Γ.rot (Γ.rot (k, false))).1 * x (Γ.rot (Γ.rot (k, true))).1 ≠ 0 := by
    rw [← prod_zpow_single_add_single h0, ← prod_zpow_single_add_single h0,
      ← afterEnds, ← beforeEnds]
    have hd := (binomialChange_aFlip_above Γ k hk hx).one_add_ne_zero
    have hA : (∏ e, x e ^ afterEnds Γ k e) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun e _ => zpow_ne_zero _ (h0 e)
    simp only [Pi.sub_apply, fun e a b => zpow_sub₀ (h0 e) a b, Finset.prod_div_distrib] at hd
    rw [one_add_div hA] at hd
    exact fun he => hd (by rw [he, zero_div])
  rw [aFlip_flip_cancel Γ k x (h0 k) (by simpa [aFlip, hk] using div_ne_zero h1 (h0 k)), h]

include hx h in
/-- Upper bounds for the weights go to the tropically flipped point. -/
theorem pairing_le_aFlip (hk : ¬ Γ.IsLoop k) (ht : ∀ m ∈ P.coeff.support, pairing v m ≤ t) :
    ∀ n ∈ Q.coeff.support, pairing (tropAFlip Γ k v) n ≤ t := by
  rcases le_total 0 (shear Γ v k) with hv | hv
  · exact (binomialChange_aFlip_above Γ k hk hx).pairing_le h
      (pairing_tropAFlip_of_nonneg Γ k hk hv)
      (by rw [pairing_sub_right]; rw [shear_eq_pairing] at hv; omega) ht
  · exact (binomialChange_aFlip_below Γ k hk hx).pairing_le h
      (pairing_tropAFlip_of_nonpos Γ k hk hv)
      (by rw [pairing_sub_right]; rw [shear_eq_pairing] at hv; omega) ht

include hx hy h in
/-- **The upper bounds for the weights are the same in the flipped chart.** -/
theorem forall_pairing_le_aFlip :
    (∀ m ∈ P.coeff.support, pairing v m ≤ t) ↔
      ∀ n ∈ Q.coeff.support, pairing (tropAFlip Γ k v) n ≤ t := by
  by_cases hk : Γ.IsLoop k
  · rw [tropAFlip_of_isLoop Γ k hk, eq_of_isLoop_aFlip Γ k hx hk h]
  refine ⟨pairing_le_aFlip Γ k hx h hk, fun hb => ?_⟩
  have := pairing_le_aFlip (Γ.flip k) k hy (evalLP_aFlip_symm Γ k hx h hk)
    (not_isLoop_flip Γ k hk) hb
  rwa [tropAFlip_tropAFlip] at this

include hx hy h in
/-- An exponent with nothing beyond it on its line, towards the ends after the flipped edge,
keeps its coefficient. -/
theorem coeff_aFlip_of_above (hk : ¬ Γ.IsLoop k)
    (hm : ∀ i : ℕ, 0 < i → P.coeff (m + i • (afterEnds Γ k - beforeEnds Γ k)) = 0) :
    Q.coeff (Function.update m k (-m k) + m k • afterEnds Γ k) = P.coeff m := by
  have := (binomialChange_aFlip_below (Γ.flip k) k (not_isLoop_flip Γ k hk) hy).coeff_eq
    (evalLP_aFlip_symm Γ k hx h hk) m
    (fun i hi => Or.inl (by
      rw [afterEnds_flip Γ k hk, beforeEnds_flip Γ k hk]; exact hm i hi))
    (by
      by_cases hd : afterEnds Γ k = beforeEnds Γ k
      · exact Or.inr (Or.inr (by simpa [hd] using hm 1 one_pos))
      · exact Or.inl (by
          rw [afterEnds_flip Γ k hk, beforeEnds_flip Γ k hk]
          exact sub_ne_zero.2 (Ne.symm hd)))
  rwa [beforeEnds_flip Γ k hk] at this

include hx h in
/-- Every exponent after the flip comes from one that is at least as far on its line, towards
the ends before the flipped edge, as the transported exponent. -/
theorem exists_mem_support_aFlip_below (hk : ¬ Γ.IsLoop k) (hn : n ∈ Q.coeff.support) :
    ∃ i : ℕ, Function.update n k (-n k) + n k • beforeEnds Γ k -
      i • (afterEnds Γ k - beforeEnds Γ k) ∈ P.coeff.support := by
  obtain ⟨i, hi, -⟩ := (binomialChange_aFlip_below Γ k hk hx).exists_mem_support h hn
  exact ⟨i, hi⟩

end ConjectureProofs.FGDuality
