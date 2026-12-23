import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingStruts

/-!
# Translation under a Gaussian gluing

Struts from glued colours to kept ones shift the glued colours: gluing `x ⊔ exp Γ` with the
weight `w` gives the exponential of half the struts induced between the kept colours times the
gluing of `x` with every glued colour shifted.

## Main definitions and results

* `DiagramSpace.shiftMove`: the derivation of the shift.
* `DiagramSpace.wick_pow_mul`: the rule for one power of the struts.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

/-- **A recursion with a linear and a quadratic term.** If `Φ (γ * x) = Φ (D x)` for a derivation
`D` and `D γ` acts after `Φ` as multiplication by `q`, which `D` kills, then `Φ` turns the
exponential of `γ` into that of `q / 2` and of `D`, here power by power. -/
theorem inv_factorial_smul_map_pow_mul {k A B : Type*} [CommRing k] [Algebra ℚ k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] (Φ : A →ₗ[k] B) (D : Derivation k A A) (γ : A)
    (q : B) (hγ : ∀ x, Φ (γ * x) = Φ (D x)) (hq : ∀ x, Φ (D γ * x) = q * Φ x)
    (n : ℕ) (x : A) :
    algebraMap ℚ k ((n.factorial : ℚ)⁻¹) • Φ (γ ^ n * x) =
      ∑ i ∈ Finset.range (n + 1), if 2 * i ≤ n then
        algebraMap ℚ k (((2 ^ i * i.factorial * (n - 2 * i).factorial : ℕ) : ℚ)⁻¹) •
          (q ^ i * Φ ((⇑D)^[n - 2 * i] x)) else 0 := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases n with _ | n
    · simp
    have hcast : ∀ (m : ℕ) (r : ℚ) (y : B), (m : ℕ) • (algebraMap ℚ k r • y) =
        algebraMap ℚ k (m * r) • y := fun m r y => by
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul]
    have hdiv : ∀ (r : ℚ) (y : B), algebraMap ℚ k r • y =
        algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹ • ((n + 1 : ℕ) • (algebraMap ℚ k r • y)) := fun r y => by
      rw [hcast, smul_smul, ← map_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero), one_mul]
    rw [hdiv]
    have hstep : (n + 1 : ℕ) • (algebraMap ℚ k (((n + 1).factorial : ℚ))⁻¹ •
        Φ (γ ^ (n + 1) * x)) =
        (if n = 0 then 0 else q * (algebraMap ℚ k (((n - 1).factorial : ℚ))⁻¹ •
          Φ (γ ^ (n - 1) * x))) +
        algebraMap ℚ k ((n.factorial : ℚ))⁻¹ • Φ (γ ^ n * D x) := by
      have hr : ((n + 1 : ℕ) : ℚ) * (((n + 1).factorial : ℚ))⁻¹ = ((n.factorial : ℚ))⁻¹ := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      rw [hcast, hr, pow_succ', mul_assoc, hγ, Derivation.leibniz, Derivation.leibniz_pow, map_add,
        smul_add, add_comm]
      congr 1
      rcases n with _ | m
      · simp
      rw [if_neg m.succ_ne_zero, Nat.add_sub_cancel]
      simp only [smul_eq_mul, mul_smul_comm, map_nsmul]
      rw [show x * (γ ^ m * D γ) = D γ * (γ ^ m * x) by ring, hq, smul_comm, hcast]
      congr 2
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [hstep, ih n (Nat.lt_succ_self n) (D x)]
    have hleft : (if n = 0 then (0 : B) else q * (algebraMap ℚ k (((n - 1).factorial : ℚ))⁻¹ •
          Φ (γ ^ (n - 1) * x))) =
        ∑ i ∈ Finset.range (n + 2), if 2 * i ≤ n + 1 then
          (2 * i) • (algebraMap ℚ k
            (((2 ^ i * i.factorial * (n + 1 - 2 * i).factorial : ℕ) : ℚ)⁻¹) •
            (q ^ i * Φ ((⇑D)^[n + 1 - 2 * i] x))) else 0 := by
      rw [Finset.sum_range_succ']
      rcases n with _ | m
      · simp
      rw [if_neg m.succ_ne_zero, Nat.add_sub_cancel, ih m (by omega), Finset.mul_sum,
        Finset.sum_range_succ (n := m + 1)]
      simp only [mul_zero, zero_smul, ite_self, add_zero]
      rw [if_neg (by omega : ¬ 2 * (m + 1 + 1) ≤ m + 1 + 1), add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_congr (show 2 * (i + 1) ≤ m + 1 + 1 ↔ 2 * i ≤ m by omega) rfl rfl]
      split_ifs with h
      · rw [show m + 1 + 1 - 2 * (i + 1) = m - 2 * i by omega, hcast, mul_smul_comm,
          ← mul_assoc, ← pow_succ']
        congr 2
        rw [Nat.factorial_succ i]
        push_cast
        field_simp
        ring
      · rw [mul_zero]
    have hright : (∑ i ∈ Finset.range (n + 1), if 2 * i ≤ n then
          algebraMap ℚ k (((2 ^ i * i.factorial * (n - 2 * i).factorial : ℕ) : ℚ)⁻¹) •
            (q ^ i * Φ ((⇑D)^[n - 2 * i] (D x))) else 0) =
        ∑ i ∈ Finset.range (n + 2), if 2 * i ≤ n + 1 then
          (n + 1 - 2 * i) • (algebraMap ℚ k
            (((2 ^ i * i.factorial * (n + 1 - 2 * i).factorial : ℕ) : ℚ)⁻¹) •
            (q ^ i * Φ ((⇑D)^[n + 1 - 2 * i] x))) else 0 := by
      rw [Finset.sum_range_succ (n := n + 1), if_neg (by omega : ¬ 2 * (n + 1) ≤ n + 1), add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 2 * i ≤ n
      · rw [if_pos h, if_pos (by omega), show n + 1 - 2 * i = (n - 2 * i) + 1 by omega,
          Function.iterate_succ_apply, hcast]
        congr 2
        rw [Nat.factorial_succ (n - 2 * i)]
        push_cast
        field_simp
      · rw [if_neg h]
        split_ifs with h'
        · rw [show n + 1 - 2 * i = 0 by omega, zero_smul]
        · rfl
    rw [hleft, hright, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [← add_smul, show 2 * i + (n + 1 - 2 * i) = n + 1 by omega]
      exact (hdiv _ _).symm
    · rw [add_zero, smul_zero]

namespace DiagramSpace

variable {k : Type u} [CommRing k] {C S ι : Type} [Fintype ι] (δ : k) (w : Sym2 S → k)
  (r : ι → k) (a : ι → S) (c : ι → C)

/-- The struts from the glued colours `a i` to the kept colours `c i`, with coefficients `r i`. -/
def shiftStruts : DiagramSpace k (C ⊕ S) :=
  ∑ i, r i • strut k (Sum.inr (a i)) (Sum.inl (c i))

/-- The derivation that moves a leg to the kept colour `c i` with the weight of its colour and
`a i`, times `r i`. -/
def shiftMove : Derivation k (DiagramSpace k (C ⊕ S)) (DiagramSpace k (C ⊕ S)) :=
  ∑ i, r i • legMove (fun j => rightWeight w s(Sum.inr (a i), j)) (Sum.inl (c i))

/-- The derivation as a sum. -/
theorem shiftMove_apply (x : DiagramSpace k (C ⊕ S)) :
    shiftMove w r a c x = ∑ i, r i •
      legMoveHom (fun j => rightWeight w s(Sum.inr (a i), j)) (Sum.inl (c i)) x := by
  rw [shiftMove, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

/-- The struts induced between the kept colours. -/
def shiftQuad : DiagramSpace k C :=
  ∑ i, ∑ j, (r i * r j * w s(a i, a j)) • strut k (c i) (c j)

/-- The derivation turns the struts into those induced between the kept colours. -/
theorem shiftMove_shiftStruts :
    shiftMove w r a c (shiftStruts r a c) = recolour k Sum.inl (shiftQuad w r a c) := by
  simp only [shiftMove_apply, shiftStruts, shiftQuad, map_sum, map_smul, recolour_strut]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [strut_eq, legMoveHom_of, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique,
    strut_eq]
  simp only [strutColours, Sum.elim_inl, Sum.elim_inr, rightWeight_inl', rightWeight_inr,
    zero_smul, add_zero, smul_smul]
  refine congrArg₂ (· • ·) (mul_assoc _ _ _).symm
    (congrArg (of k (strutsGraph Unit)) (funext fun l => ?_))
  rcases l with l | l <;> rfl

variable [Algebra ℚ k]

/-- **A power of the struts under the gluing.** -/
theorem wick_pow_mul (n : ℕ) (x : DiagramSpace k (C ⊕ S)) :
    algebraMap ℚ k ((n.factorial : ℚ)⁻¹) • wick δ w (shiftStruts r a c ^ n * x) =
      ∑ i ∈ Finset.range (n + 1), if 2 * i ≤ n then
        algebraMap ℚ k (((2 ^ i * i.factorial * (n - 2 * i).factorial : ℕ) : ℚ)⁻¹) •
          (shiftQuad w r a c ^ i *
            wick δ w ((⇑(shiftMove w r a c))^[n - 2 * i] x)) else 0 := by
  refine inv_factorial_smul_map_pow_mul (wick δ w) (shiftMove w r a c) (shiftStruts r a c)
    (shiftQuad w r a c) (fun y => ?_) (fun y => ?_) n x
  · rw [shiftMove_apply, mul_comm, shiftStruts, Finset.mul_sum, map_sum, map_sum]
    simp only [mul_smul_comm, map_smul, wick_mul_strut]
  · rw [shiftMove_shiftStruts, mul_comm, wick_mul_inl, mul_comm]

end DiagramSpace

end FiniteTypeFoundations

end
