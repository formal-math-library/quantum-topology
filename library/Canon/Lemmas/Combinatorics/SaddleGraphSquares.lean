/-
Pulling back along graphs of births and saddles, with the squares of the variables put to zero.
-/
import Canon.Lemmas.Combinatorics.SaddleGraphPullback

/-!
# Pulling back when the squares of the lower variables vanish

A saddle multiplies the variables of its two ends to the same product, up to squares.  So where
the squares of the lower variables act as zero, the variables of all vertices of one component
pull back to one action.

## Main results

* `SaddleGraph.bornCoeff_mul_X_inl`: a lower variable passes through the coefficient of the
  births.
* `SaddleGraph.map_pullback_mul_eq_of_component_eq`: the variables of one component have one
  action.
-/

noncomputable section

open MvPolynomial Finsupp

namespace SaddleGraph

variable {ι κ β : Type*}

section Fintype

variable [Fintype β]

/-- A lower variable passes through the coefficient of the births. -/
theorem bornCoeff_mul_X_inl (p : MvPolynomial (ι ⊕ β) ℤ) (k : ι) :
    bornCoeff ι β (p * X (Sum.inl k)) = X k * bornCoeff ι β p := by
  induction p using induction_on_mul with
  | hadd p q hp hq => simp only [add_mul, bornCoeff_add, hp, hq, mul_add]
  | hmul a b =>
    rw [mul_right_comm, ← rename_X Sum.inl k, ← map_mul, bornCoeff_rename_mul,
      bornCoeff_rename_mul, mul_comm a (X k), mul_assoc]

/-- A square of a birth kills the coefficient of the births. -/
theorem bornCoeff_mul_X_inr_sq (p : MvPolynomial (ι ⊕ β) ℤ) (b : β) :
    bornCoeff ι β (p * (X (Sum.inr b) * X (Sum.inr b))) = 0 := by
  classical
  induction p using induction_on_mul with
  | hadd p q hp hq => simp only [add_mul, bornCoeff_add, hp, hq, add_zero]
  | hmul a c =>
    rw [mul_assoc, ← rename_X (R := ℤ) Sum.inr b, ← map_mul, ← map_mul, bornCoeff_rename_mul,
      ← mul_assoc c]
    have h0 : coeff (Finsupp.equivFunOnFinite.symm 1) (c * X b * X b) = 0 := by
      rw [coeff_mul_X', if_pos (by simp), coeff_mul_X', if_neg (by simp)]
    rw [h0, map_zero, mul_zero]

end Fintype

variable {M : Type*} [AddCommGroup M] (g : SaddleGraph ι κ) {ψ : MvPolynomial ι ℤ →+ M}
  (hψ : ∀ k q, ψ (X k * (X k * q)) = 0)

include hψ in
/-- **The variables of one component have one action**, where the squares of the lower variables
act as zero. -/
theorem map_pullback_mul_eq_of_component_eq (u v : ι ⊕ g.born)
    (h : g.component u = g.component v) :
    ψ (bornCoeff ι g.born (g.poly * X u)) = ψ (bornCoeff ι g.born (g.poly * X v)) := by
  have hsq : ∀ (w : ι ⊕ g.born) p, ψ (bornCoeff ι g.born (p * (X w * X w))) = 0 := by
    rintro (k | b) p
    · rw [← mul_assoc, bornCoeff_mul_X_inl, bornCoeff_mul_X_inl, hψ]
    · rw [bornCoeff_mul_X_inr_sq, map_zero]
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel u v huv =>
    classical
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem huv
    have hp : g.poly = (X u + X v) * (t.map fun e => X e.1 + X e.2).prod := by
      rw [poly, ht, Multiset.map_cons, Multiset.prod_cons]
    set r : MvPolynomial (ι ⊕ g.born) ℤ := (t.map fun e => X e.1 + X e.2).prod
    have e : g.poly * X u + r * (X v * X v) = g.poly * X v + r * (X u * X u) := by
      rw [hp]
      ring
    have := congrArg (fun p => ψ (bornCoeff ι g.born p)) e
    simpa only [bornCoeff_add, map_add, hsq, add_zero] using this
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

include hψ in
/-- The variable of an upper circle acts as that of any lower circle of its component times the
action of `1`. -/
theorem map_pullback_X_of_component_eq {i : ι} {j : κ}
    (h : g.component (.inl i) = g.component (g.root j)) :
    ψ (g.pullback (X j)) = ψ (X i * g.pullback 1) := by
  have := g.map_pullback_mul_eq_of_component_eq hψ _ _ h
  rw [bornCoeff_mul_X_inl] at this
  rw [pullback, pullback, rename_X, map_one, mul_one]
  exact this.symm

end SaddleGraph

end
