/-
The unitarity of the symmetrised quantum dilogarithms.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Symmetry

/-!
# The unitarity of the symmetrised quantum dilogarithms

The entries of the matrix quantum dilogarithm of a tetrahedron are the complex conjugates of those
of the inverse one, for the conjugate moduli and the opposite states, up to an `N`-th root of unity.
This is the unitarity property in the appendix of Baseilhac and Benedetti.

## Main results

* `Checks.QuantumHyperbolic.conj_omega_neg_mul`: the conjugate of `ω`.
* `Checks.QuantumHyperbolic.exists_conj_dilogH_mul`: the conjugate of `h`.
* `Checks.QuantumHyperbolic.exists_conj_symDilog`: the unitarity property.
-/

noncomputable section

open Finset QuantumHyperbolic SpineCalculus.Dilogarithm ComplexConjugate

namespace Checks.QuantumHyperbolic

variable {N : ℕ} [NeZero N] {u v : ℂ}

/-- Conjugation inverts the values of the character. -/
theorem conj_chi (a : ZMod N) : conj (chi N a) = chi N (-a) := by
  rw [AddChar.map_neg_eq_conj]

/-- The conjugate of `ω` at an opposite argument is the inverse of the shifted `ω` at the conjugate
point of the curve. -/
theorem conj_omega_neg_mul (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) (n : ZMod N) :
    conj (omega N u v 1 (-n)) * omega N (conj u * chi N (-1)) (conj v) 1 n = 1 := by
  have hc' : conj u ^ N + conj v ^ N = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, hc, map_one]
  have hv' : conj v ≠ 0 := by simpa using hv
  induction n using zmod_induction with
  | h0 => simp [omega_zero]
  | hs n ih =>
    have a := congrArg conj (omega_rec hc hv (-n))
    have b := omega_rec (curve_shift hc') hv' (n + 1)
    rw [map_mul, map_mul, map_sub, map_mul, map_one, conj_chi, neg_neg,
      show -n - 1 = -(n + 1) by ring] at a
    rw [add_sub_cancel_right, mul_assoc, ← AddChar.map_add_eq_mul,
      show -1 + (n + 1) = n by ring] at b
    refine mul_right_cancel₀ (mul_ne_zero hv' (one_sub_ne_zero (pow_ne_one hc' hv') n)) ?_
    linear_combination -omega N (conj u * chi N (-1)) (conj v) 1 (n + 1) *
      (1 - conj u * chi N n) * a + conj (omega N u v 1 (-n)) * (1 - conj u * chi N n) * b +
      conj v * (1 - conj u * chi N n) * ih

/-- Conjugation exchanges the two weighted products. -/
theorem conj_weightedProd (x : ℂ) : conj (weightedProd N x) = coweightedProd N (conj x) := by
  rw [weightedProd, map_prod, coweightedProd]
  refine Fintype.prod_equiv (Equiv.neg _) _ _ fun a => ?_
  rw [map_pow, map_sub, map_one, map_mul, conj_chi, Equiv.neg_apply, neg_neg]

/-- The product of the conjugate of `h (x)` and the value of `h` at the conjugate point is the
bracket `[1 / x]` of that point, up to an `N`-th root of unity. -/
theorem exists_conj_dilogH_mul (hN : Odd N) {x : ℂ} (h0 : x ≠ 0) (hx : x ^ N ≠ 1) :
    RootEq N (conj (dilogH N x) * dilogH N (conj x)) (geomMean N (conj x)⁻¹) := by
  have h0' : conj x ≠ 0 := by simpa using h0
  have hx' : conj x ^ N ≠ 1 := fun h => hx (by simpa using congrArg conj h)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hg : geomMean N (conj x)⁻¹ ≠ 0 := by
    refine div_ne_zero (fun h => hx' ?_) hN0
    have := mul_neg_geom_sum (conj x)⁻¹ N
    rw [h, mul_zero, inv_pow] at this
    exact inv_eq_one.1 (by linear_combination this)
  refine rootEq_of_pow_eq hg ?_
  have h1 : weightedProd N (1 : ℂ) * coweightedProd N 1 = (N : ℂ) ^ N := by
    simpa using weightedProd_mul_coweightedProd (N := N) 1
  have hs : (conj x)⁻¹ ^ (N - 1) * ∑ k ∈ range N, conj x ^ k =
      ∑ k ∈ range N, (conj x)⁻¹ ^ k := by
    rw [mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N - 1 := by have := mem_range.1 hk; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk'
    rw [hm, Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h0', one_pow,
      mul_one]
  have h2 : N / 2 * N + N / 2 * N = (N - 1) * N := by
    obtain ⟨p, hp⟩ := hN
    rw [← add_mul]
    congr 1
    omega
  rw [mul_pow, ← map_pow, dilogH_pow, dilogH_pow, map_div₀, map_mul, map_pow, map_inv₀,
    conj_weightedProd, conj_weightedProd, map_one, geomMean, ← hs, div_pow, mul_pow, ← pow_mul,
    ← h2, pow_add, ← weightedProd_mul_coweightedProd, ← h1]
  ring

variable {q : Fin 3 → ℂ} {c₀ c₁ : ℤ}

/-- Unitarity, for the entries of a positive tetrahedron. -/
theorem exists_conj_dilogEntry_pos (hN : Odd N) {P P' : Prop} [Decidable P] [Decidable P']
    (hP : P) (hP' : ¬ P') (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (hne : ∀ i, q i ≠ 0) :
    ∃ η : ℂ, η ^ N = 1 ∧ ∀ α β γ δ, conj (dilogEntry N P q c₀ c₁ (-α) (-β) (-γ) (-δ)) =
      η * dilogEntry N P' (fun i => conj (q i)) c₀ c₁ α β γ δ := by
  simp only [dilogEntry_pos_eq hP, dilogEntry_neg_eq hP']
  have hu : -(conj (q 1)) / conj (q 2) = conj (-(q 1) / q 2) := by simp
  have hv : -(conj (q 0)) / conj (q 2) = conj (-(q 0) / q 2) := by simp
  have hs : chargeScalar N (fun i => conj (q i)) c₀ c₁ = conj (chargeScalar N q c₀ c₁) := by
    simp [chargeScalar]
  rw [hu, hv, hs]
  have hc : (-(q 1) / q 2) ^ N + (-(q 0) / q 2) ^ N = 1 := curve_of_roots hN hq (hne 2)
  have hu0 : -(q 1) / q 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 1)) (hne 2)
  have hv0 : -(q 0) / q 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hne 0)) (hne 2)
  generalize -(q 1) / q 2 = u at hc hu0
  generalize -(q 0) / q 2 = v at hc hv0
  have hu1 : u⁻¹ ^ N ≠ 1 := fun h => pow_ne_one hc hv0 (by simpa using h)
  obtain ⟨η, hη, h⟩ := exists_conj_dilogH_mul hN (inv_ne_zero hu0) hu1
  have hu2 : conj u⁻¹ ^ N ≠ 1 := fun h => hu1 (by simpa using congrArg conj h)
  have hH := dilogH_ne_zero (N := N) (x := conj u⁻¹) (by simpa using hu0) hu2
  rw [map_inv₀, inv_inv] at h
  rw [map_inv₀] at hH
  refine ⟨η, hη, fun α β γ δ => ?_⟩
  by_cases hβ : γ + δ = β
  · rw [if_pos hβ, if_pos (by rw [← hβ]; ring)]
    have hω := conj_omega_neg_mul hc hv0 (γ + half N * c₀ - α)
    rw [show -(γ + half N * c₀ - α) = -γ - half N * c₀ - -α by ring] at hω
    rw [map_mul, map_mul, map_mul, conj_chi, eq_inv_of_mul_eq_one_left hω,
      eq_div_of_mul_eq hH h,
      show -(half N * (c₁ : ZMod N) * (-γ - -α) + -α * -δ + half N * (-α) ^ 2) =
        half N * c₁ * (γ - α) - α * δ - half N * α ^ 2 by ring]
    ring
  · rw [if_neg hβ, if_neg fun h => hβ (neg_injective (by rw [← h]; ring)), map_zero, mul_zero]

/-- Unitarity, for the entries of a tetrahedron of either sign. -/
theorem exists_conj_dilogEntry (hN : Odd N) {P P' : Prop} [Decidable P] [Decidable P']
    (hP : P' ↔ ¬ P) (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (hne : ∀ i, q i ≠ 0) :
    ∃ η : ℂ, η ^ N = 1 ∧ ∀ α β γ δ, conj (dilogEntry N P q c₀ c₁ (-α) (-β) (-γ) (-δ)) =
      η * dilogEntry N P' (fun i => conj (q i)) c₀ c₁ α β γ δ := by
  by_cases h : P
  · exact exists_conj_dilogEntry_pos hN h (fun h' => hP.1 h' h) hq hne
  · obtain ⟨η, hη, e⟩ := exists_conj_dilogEntry_pos (q := fun i => conj (q i)) (c₀ := c₀)
      (c₁ := c₁) hN (hP.2 h) h (by simp only [← map_pow, ← map_add, hq, map_zero])
      fun i => by simpa using hne i
    have hη0 : η ≠ 0 := fun h => by simp [h, NeZero.ne N] at hη
    refine ⟨(conj η)⁻¹, by rw [inv_pow, ← map_pow, hη, map_one, inv_one], fun α β γ δ => ?_⟩
    have e' := congrArg conj (e (-α) (-β) (-γ) (-δ))
    simp only [neg_neg, Complex.conj_conj, map_mul] at e'
    rw [e', inv_mul_cancel_left₀ (by simpa using hη0)]

/-- **Unitarity.** Let `D` and `D'` be charged tetrahedra of opposite index with the same charges at
the edges of their branchings, and let their moduli be given by complex conjugate roots.  The
entries of their symmetrised quantum dilogarithms at opposite states are complex conjugate, up to
one `N`-th root of unity. -/
theorem exists_conj_symDilog (hN : Odd N) {D D' : ChargedTetrahedron}
    (hi : D'.index = 1 ↔ D.index ≠ 1) (hc : D'.edgeCharge = D.edgeCharge) (r : D.Roots N)
    (r' : D'.Roots N) (w w' : Fin 3 → rootsOfUnity N ℂ)
    (hr : ∀ i, r'.turn w' i = conj (r.turn w i)) :
    ∃ η : ℂ, η ^ N = 1 ∧ ∀ α β γ δ, conj (symDilog N D r (-α) (-β) (-γ) (-δ) w) =
      η * symDilog N D' r' α β γ δ w' := by
  simp only [symDilog_eq, hc, show r'.turn w' = fun i => conj (r.turn w i) from funext hr]
  exact exists_conj_dilogEntry hN hi (turn_pow_sum r w) (r.turn_ne_zero w)

end Checks.QuantumHyperbolic

end
