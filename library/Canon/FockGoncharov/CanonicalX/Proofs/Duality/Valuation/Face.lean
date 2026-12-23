import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Charts

/-!
# Top faces along positive flips

Along flips at edges where the shear of a point `v` of the `A`-space is positive the exponents of
largest weight at `v` move by a linear map, with the same coefficients.

## Main definitions

* `afterFlip`, `afterChart`: the linear map of one flip and of a word.

## Main statements

* `coeff_afterChart`: the coefficient of an exponent of largest weight along a positive word.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The branch of the tropical flip of the `X`-space for a coordinate that is not negative: the
coordinate of `k` changes its sign and is added at the ends after `k`. -/
def afterFlip (k : E) (m : E → ℤ) : E → ℤ :=
  Function.update m k (-m k) + m k • afterEnds Γ k

/-- The composite of these branches along a word. -/
def afterChart : TrivalentRibbonGraph E → (E → ℤ) → List E → E → ℤ
  | _, m, [] => m
  | Δ, m, k :: w => afterChart (Δ.flip k) (afterFlip Δ k m) w

/-- The map of a flip is additive. -/
theorem afterFlip_add (k : E) (m n : E → ℤ) :
    afterFlip Γ k (m + n) = afterFlip Γ k m + afterFlip Γ k n := by
  funext e
  by_cases he : e = k
  · subst he
    simp only [afterFlip, Pi.add_apply, Function.update_self, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [afterFlip, Pi.add_apply, Function.update_of_ne he, Pi.smul_apply, smul_eq_mul]
    ring

/-- The map of a flip commutes with multiplication by an integer. -/
theorem afterFlip_smul (k : E) (c : ℤ) (m : E → ℤ) :
    afterFlip Γ k (c • m) = c • afterFlip Γ k m := by
  funext e
  by_cases he : e = k
  · subst he
    simp only [afterFlip, Pi.add_apply, Function.update_self, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [afterFlip, Pi.add_apply, Function.update_of_ne he, Pi.smul_apply, smul_eq_mul]
    ring

/-- The map of two words one after the other. -/
theorem afterChart_append (m : E → ℤ) (u w : List E) :
    afterChart Γ m (u ++ w) = afterChart (flips Γ u) (afterChart Γ m u) w := by
  induction u generalizing Γ m with
  | nil => rfl
  | cons k u ih => exact ih (Γ.flip k) (afterFlip Γ k m)

/-- The map is the tropical flip where the coordinate is not negative. -/
theorem afterFlip_eq_tropXFlip {k : E} (hk : ¬ Γ.IsLoop k) {m : E → ℤ} (h : 0 ≤ m k) :
    afterFlip Γ k m = tropXFlip Γ k m :=
  (tropXFlip_eq_add_afterEnds Γ k hk m h).symm

variable [Fintype E]

/-- The map of a flip keeps the weight at a point with a positive shear at the flipped edge. -/
theorem pairing_afterFlip {k : E} (hk : ¬ Γ.IsLoop k) {v : E → ℤ} (hv : 0 ≤ shear Γ v k)
    (m : E → ℤ) : pairing (tropAFlip Γ k v) (afterFlip Γ k m) = pairing v m := by
  rw [pairing_tropAFlip_of_nonneg Γ k hk hv, afterFlip,
    update_add_smul_twice k (afterEnds_self Γ k hk)]

/-- The map of a positive word keeps the weight. -/
theorem pairing_afterChart {v : E → ℤ} {w : List E} (hw : PosWord Γ v w) (m : E → ℤ) :
    pairing (tropAChart Γ v w) (afterChart Γ m w) = pairing v m := by
  induction w generalizing Γ v m with
  | nil => rfl
  | cons k w ih =>
    exact (ih (Γ.flip k) hw.2.2 _).trans (pairing_afterFlip Γ hw.1 hw.2.1.le m)

/-- An exponent of largest weight keeps its coefficient at a flip where the shear is
positive. -/
theorem coeff_afterFlip {K : Type*} [Field K] {x : E → K} {k : E} {P Q : LPoly E}
    (hx : AlgebraicIndependent ℤ x) (hy : AlgebraicIndependent ℤ (aFlip Γ k x))
    (h : evalLP (aFlip Γ k x) Q = evalLP x P) (hk : ¬ Γ.IsLoop k) {v m : E → ℤ} {t : ℤ}
    (hv : 0 < shear Γ v k) (ht : ∀ n ∈ P.coeff.support, pairing v n ≤ t)
    (hm : pairing v m = t) : Q.coeff (afterFlip Γ k m) = P.coeff m :=
  coeff_aFlip_of_above Γ k hx hy h hk fun i hi => by
    by_contra hne
    have hle := ht _ (Finsupp.mem_support_iff.2 hne)
    rw [← natCast_zsmul, pairing_add_right, pairing_smul_right, pairing_sub_right,
      ← shear_eq_pairing, hm] at hle
    have hi' : (0 : ℤ) < i := by exact_mod_cast hi
    nlinarith

/-- **An exponent of largest weight keeps its coefficient along a positive word.** -/
theorem coeff_afterChart {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (aAtlas Γ)) {w u : List E} {P Q : LPoly E}
    (hP : evalLP (aAtlas Γ w) P = f) (hQ : evalLP (aAtlas Γ (w ++ u)) Q = f)
    {v m : E → ℤ} {t : ℤ} (hu : PosWord (flips Γ w) v u)
    (ht : ∀ n ∈ P.coeff.support, pairing v n ≤ t) (hm : pairing v m = t) :
    Q.coeff (afterChart (flips Γ w) m u) = P.coeff m := by
  induction u using List.reverseRecOn generalizing Q with
  | nil =>
    rw [List.append_nil] at hQ
    rw [evalLP_injective (algebraicIndependent_aAtlas Γ w) (hQ.trans hP.symm)]
    rfl
  | append_singleton u k ih =>
    obtain ⟨R, hR⟩ := exists_evalLP_aAtlas Γ hf (w ++ u)
    obtain ⟨hu', hk, hpos⟩ := (posWord_concat (flips Γ w) v u k).1 hu
    rw [← List.append_assoc,
      show aAtlas Γ (w ++ u ++ [k]) = _ from aChart_concat Γ k coord (w ++ u)] at hQ
    rw [← flips_append] at hk hpos
    rw [afterChart_append, ← flips_append, ← ih hR hu']
    exact coeff_afterFlip (flips Γ (w ++ u)) (algebraicIndependent_aAtlas Γ (w ++ u))
      (algebraicIndependent_aFlip_aAtlas Γ (w ++ u) k) (hQ.trans hR.symm) hk hpos
      ((forall_pairing_le_aAtlas Γ hf hP hR).1 ht)
      (by rw [pairing_afterChart _ hu', hm])

end ConjectureProofs.FGDuality
