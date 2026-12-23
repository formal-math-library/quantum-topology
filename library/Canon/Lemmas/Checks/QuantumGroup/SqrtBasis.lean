import Canon.Lemmas.QuantumGroup.HadicPBW.TopologicalBasis
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.QuantumGroup.UhCore

/-!
# The topological basis `e_h(n)` of `U_h` and of `U_√h`

Let `w` be a reduced word of the longest element of the Weyl group and `k` a field of characteristic
zero.  The monomials `e_h(n) = F^(n₁) K_(n₁) H^(n₂) E^(n₃)` of `w` are a topological basis of the
`h`-adic quantum group at every parameter `t ≠ 0`: every element is a sum `∑ a_n • e_h(n)` with
coefficients `a_n` in `k⟦X⟧` tending to zero, and the `a_n` are unique.  At `t = 1/2` this is the
basis of `U_h` of Habiro and Lê, and at `t = X / 2` it is the basis of `U_√h`, which has therefore
the same basis over `k⟦√h⟧` as `U_h` over `k⟦h⟧`.
-/

open PowerSeries QuantumGroup

namespace Checks.SqrtBasis

variable (k : Type*) [Field k] [Algebra ℚ k] (t : k⟦X⟧)

/-- For `t ≠ 0` the series `q = e^{t X}` is not a root of unity. -/
theorem q_pow_ne_one (ht : t ≠ 0) (n : ℕ) (hn : n ≠ 0) : UhB.q k t ^ n ≠ 1 := by
  have : CharZero k := algebraRat.charZero k
  have : CharZero k⟦X⟧ := algebraRat.charZero _
  intro h
  have hs : HasSubst (X * t) := HasSubst.of_constantCoeff_zero' (by simp)
  have hd' : d⁄dX k ((UhB.q k t : k⟦X⟧ˣ) : k⟦X⟧) = (UhB.q k t : k⟦X⟧ˣ) * d⁄dX k (X * t) := by
    change d⁄dX k ((exp k).subst (X * t)) = (exp k).subst (X * t) * _
    rw [derivative_subst hs, derivative_exp]
  have hd := congrArg (fun u : k⟦X⟧ˣ => d⁄dX k (u : k⟦X⟧)) h
  simp only [Units.val_pow_eq_pow_val, Units.val_one, Derivation.leibniz_pow, hd',
    Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul] at hd
  rw [mul_eq_zero_iff_left (Nat.cast_ne_zero.2 hn),
    mul_eq_zero_iff_left (pow_ne_zero _ (Units.ne_zero _)),
    mul_eq_zero_iff_left (Units.ne_zero _)] at hd
  have h0 : X * t = X * 0 := by
    rw [mul_zero]
    exact derivative.ext (by rw [hd, map_zero]) (by simp)
  exact ht (mul_left_cancel₀ X_ne_zero h0)

variable {I : Type*} [DecidableEq I] (C : CartanDatum I) {w : List I} (hw : C.IsLongestWord w)

include hw in
/-- **The monomials `e_h(n)` of a longest reduced word are a topological basis** of the `h`-adic
quantum group at every parameter `t ≠ 0`. -/
theorem isTopologicalBasis_pbwElement (ht : t ≠ 0) :
    Hadic.IsTopologicalBasis k
      fun n : (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℕ) =>
        UhB.pbwElement k C t w (n.1, n.2.2, n.2.1) := by
  have : Finite I := CartanDatum.IsLongestWord.finite C hw
  let _ : Fintype I := Fintype.ofFinite I
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw
  have hq : ∀ n : ℕ, n ≠ 0 → UhB.qFrac k t ^ n ≠ 1 := fun n hn h => by
    refine q_pow_ne_one k t ht n hn (Units.map_injective
      (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)) ?_)
    rw [map_pow, map_one]
    exact h
  obtain ⟨hdeg, -, hE, hF⟩ := Uq.linearIndependent_pbwMonomial (k := FractionRing k⟦X⟧) hC hq hw
  exact UhB.isTopologicalBasis_pbwFamily k C t hC hq w hw hE hF hdeg

include hw in
/-- **`U_√h` has the topological basis of `U_h`**: the monomials `e_h(n)` of a longest reduced word
are a topological basis of `U_√h` over `k⟦X⟧`, `X = √h`. -/
theorem isTopologicalBasis_uhSqrt :
    Hadic.IsTopologicalBasis k (V := UhSqrt k C)
      fun n : (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℕ) =>
        UhB.pbwElement k C (UhSqrt.parameter k) w (n.1, n.2.2, n.2.1) := by
  refine isTopologicalBasis_pbwElement k _ C hw ?_
  rw [UhSqrt.parameter, smul_ne_zero_iff]
  exact ⟨by norm_num, X_ne_zero⟩

end Checks.SqrtBasis
