/-
The normalisation of the symmetrised multivariable Alexander polynomial.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Alexander.Multivariable

/-!
# The normalisation of the symmetrised multivariable Alexander polynomial

A multivariable Alexander polynomial of a link with `l` components is defined up to units of
`ℤ[ℤˡ]`, that is up to sign and monomials; the symmetrised one, with rational exponents, is
invariant under the inversion of all the variables up to the sign `(-1) ^ l` and so is defined
up to sign.  This file recovers the symmetrised polynomial from a symmetric multiple of an
unnormalised one: if `X`, invariant under the inversion of the variables, is a unit times the
product of the `1 - t_k` with a multivariable Alexander polynomial of `K`, then `X` is, up to
sign, the product of the `t_k^(1/2) - t_k^(-1/2)` with every symmetrised Alexander polynomial
of `K` (`Knot.Link.exists_eq_smul_prod_mul_of_mapDomain_neg_eq`).  The product of the `1 - t_k`
is a sign and a monomial times that of the `t_k^(1/2) - t_k^(-1/2)`
(`Knot.Link.prod_one_sub_single_single`), which the inversion of the variables changes by
`(-1) ^ l` (`Knot.Link.mapDomain_neg_prod_single_sub_single`).
-/

open scoped Manifold

namespace Knot

namespace Link

open AddMonoidAlgebra Metric

variable {l : ℕ}

/-- The product of the `1 - t_k` is the product of the `t_k^(1/2) - t_k^(-1/2)` times the sign
`(-1) ^ l` and the monomial with all exponents `1/2`. -/
theorem prod_one_sub_single_single (l : ℕ) :
    ∏ k : Fin l, (1 - single (Pi.single k 1 : Fin l → ℚ) (1 : ℤ)) =
      (-1) ^ l * single (fun _ : Fin l => (1 / 2 : ℚ)) (1 : ℤ) *
        ∏ k : Fin l, (single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) -
          single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ)) := by
  have hfac : ∀ k : Fin l, (1 - single (Pi.single k 1 : Fin l → ℚ) (1 : ℤ) :
      AddMonoidAlgebra ℤ (Fin l → ℚ)) = -single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) *
        (single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) - single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ)) := by
    intro k
    have h1 : (Pi.single k (1 / 2 : ℚ) : Fin l → ℚ) + Pi.single k (-1 / 2 : ℚ) = 0 := by
      rw [← Pi.single_add]
      norm_num
    have h2 : (Pi.single k (1 / 2 : ℚ) : Fin l → ℚ) + Pi.single k (1 / 2 : ℚ) =
        (Pi.single k 1 : Fin l → ℚ) := by
      rw [← Pi.single_add]
      norm_num
    rw [neg_mul, mul_sub, single_mul_single, single_mul_single, h1, h2, mul_one, one_def, neg_sub]
  rw [Finset.prod_congr rfl (fun k _ => hfac k), Finset.prod_mul_distrib, Finset.prod_neg,
    AddMonoidAlgebra.prod_single, Finset.prod_const_one, Finset.univ_sum_single,
    Finset.card_univ, Fintype.card_fin]

/-- The product of the `t_k^(1/2) - t_k^(-1/2)` is not zero. -/
theorem prod_single_sub_single_ne_zero (l : ℕ) :
    (∏ k : Fin l, (single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) -
      single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ)) : AddMonoidAlgebra ℤ (Fin l → ℚ)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun k _ h => ?_
  have h1 : (Pi.single k (1 / 2 : ℚ) : Fin l → ℚ) = Pi.single k (-1 / 2 : ℚ) :=
    (single_left_inj (one_ne_zero (α := ℤ))).1 (sub_eq_zero.1 h)
  have h2 := congrFun h1 k
  rw [Pi.single_eq_same, Pi.single_eq_same] at h2
  norm_num at h2

/-- The inversion of the variables changes the product of the `t_k^(1/2) - t_k^(-1/2)` by the
sign `(-1) ^ l`. -/
theorem mapDomain_neg_prod_single_sub_single (l : ℕ) :
    mapDomain (fun v : Fin l → ℚ => -v)
        (∏ k : Fin l, (single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) -
          single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ))) =
      (-1) ^ l * ∏ k : Fin l, (single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) -
        single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ)) := by
  change mapDomainRingHom ℤ (negAddMonoidHom : (Fin l → ℚ) →+ (Fin l → ℚ)) _ = _
  rw [map_prod]
  have hfac : ∀ k : Fin l, mapDomainRingHom ℤ (negAddMonoidHom : (Fin l → ℚ) →+ (Fin l → ℚ))
      (single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) - single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ)) =
      -(single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) - single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ)) := by
    intro k
    rw [map_sub]
    change mapDomain (fun v : Fin l → ℚ => -v) (single _ _) -
      mapDomain (fun v : Fin l → ℚ => -v) (single _ _) = _
    rw [mapDomain_single, mapDomain_single, ← Pi.single_neg, ← Pi.single_neg, neg_sub]
    norm_num
  rw [Finset.prod_congr rfl (fun k _ => hfac k), Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin]

/-- **The normalisation of the symmetrised multivariable Alexander polynomial.**  Let `Δ₀` be a
multivariable Alexander polynomial of a link `K` with `l` components and let `X` be an integral
combination of monomials with rational exponents that is invariant under the inversion of all
the variables.  If `X` is, up to a unit, the product of the `1 - t_k` with `Δ₀`, then `K` has
a symmetrised Alexander polynomial, and `X` is, up to sign, the product of the
`t_k^(1/2) - t_k^(-1/2)` with every symmetrised Alexander polynomial of `K`. -/
theorem exists_eq_smul_prod_mul_of_mapDomain_neg_eq
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    {Δ₀ : AddMonoidAlgebra ℤ (Fin l → ℤ)} (hΔ₀ : K.IsMultivariableAlexanderPolynomial Δ₀)
    {X : AddMonoidAlgebra ℤ (Fin l → ℚ)} (hsym : mapDomain (fun v : Fin l → ℚ => -v) X = X)
    (hX : ∃ U : AddMonoidAlgebra ℤ (Fin l → ℚ), IsUnit U ∧
      X = U * ((∏ k : Fin l, (1 - single (Pi.single k 1 : Fin l → ℚ) (1 : ℤ))) *
        mapDomain (fun (u : Fin l → ℤ) (i : Fin l) => (u i : ℚ)) Δ₀)) :
    (∃ Δ : AddMonoidAlgebra ℤ (Fin l → ℚ), K.IsSymmetrizedAlexanderPolynomial Δ) ∧
      ∀ Δ : AddMonoidAlgebra ℤ (Fin l → ℚ), K.IsSymmetrizedAlexanderPolynomial Δ →
        ∃ ε : ℤˣ, X = (ε : ℤ) • ((∏ k : Fin l, (single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) -
          single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ))) * Δ) := by
  have := K.pathConnectedSpace_complement_sphere
  set P : AddMonoidAlgebra ℤ (Fin l → ℚ) := ∏ k : Fin l,
    (single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) - single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ))
    with hP
  set D : AddMonoidAlgebra ℤ (Fin l → ℚ) :=
    mapDomain (fun (u : Fin l → ℤ) (i : Fin l) => (u i : ℚ)) Δ₀ with hD
  have hP0 : P ≠ 0 := prod_single_sub_single_ne_zero l
  have hPinv : mapDomain (fun v : Fin l → ℚ => -v) P = (-1) ^ l * P :=
    mapDomain_neg_prod_single_sub_single l
  have hmul : ∀ p q : AddMonoidAlgebra ℤ (Fin l → ℚ),
      mapDomain (fun v : Fin l → ℚ => -v) (p * q) =
        mapDomain (fun v : Fin l → ℚ => -v) p * mapDomain (fun v : Fin l → ℚ => -v) q :=
    fun p q => mapDomain_mul (R := ℤ) (negAddMonoidHom : (Fin l → ℚ) →+ (Fin l → ℚ)) p q
  have hsmul : ∀ (z : ℤ) (p : AddMonoidAlgebra ℤ (Fin l → ℚ)),
      mapDomain (fun v : Fin l → ℚ => -v) (z • p) = z • mapDomain (fun v : Fin l → ℚ => -v) p :=
    fun z p => map_zsmul (mapDomainRingHom ℤ (negAddMonoidHom : (Fin l → ℚ) →+ (Fin l → ℚ))) z p
  have hsq : ((-1 : AddMonoidAlgebra ℤ (Fin l → ℚ)) ^ l) * (-1) ^ l = 1 := by
    rw [← mul_pow]
    simp
  have hunit : ∀ ε : ℤˣ, ∀ p q : AddMonoidAlgebra ℤ (Fin l → ℚ),
      (ε : ℤ) • p = (ε : ℤ) • q → p = q := by
    intro ε p q h
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using h
    · simpa using h
  -- the first normal form: a unit is a monomial up to sign
  obtain ⟨ε, s, hε⟩ : ∃ (ε : ℤˣ) (s : Fin l → ℚ), X = (ε : ℤ) • (P * (single s (1 : ℤ) * D)) := by
    obtain ⟨U, hU, h⟩ := hX
    obtain ⟨a, ha⟩ := AddMonoidAlgebra.int_isUnit_iff.1 hU
    have hs : (single (a + fun _ => (1 / 2 : ℚ)) (1 : ℤ) : AddMonoidAlgebra ℤ (Fin l → ℚ)) =
        single a (1 : ℤ) * single (fun _ => (1 / 2 : ℚ)) (1 : ℤ) := by
      rw [single_mul_single, mul_one]
    rcases ha with ha | ha
    · refine ⟨(-1) ^ l, a + fun _ => (1 / 2 : ℚ), ?_⟩
      rw [h, ha, prod_one_sub_single_single, ← hP, hs, zsmul_eq_mul]
      push_cast
      ring
    · refine ⟨-(-1) ^ l, a + fun _ => (1 / 2 : ℚ), ?_⟩
      rw [h, ha, single_neg, prod_one_sub_single_single, ← hP, hs, zsmul_eq_mul]
      push_cast
      ring
  set Δ : AddMonoidAlgebra ℤ (Fin l → ℚ) := single s (1 : ℤ) * D with hΔ
  -- the symmetry
  have hΔsym : mapDomain (fun v : Fin l → ℚ => -v) Δ = (-1) ^ l * Δ := by
    have h1 := hsym
    rw [hε, hsmul, hmul, hPinv] at h1
    have h2 := hunit ε _ _ h1
    have h3 : P * ((-1) ^ l * mapDomain (fun v : Fin l → ℚ => -v) Δ) = P * Δ := by
      rw [← h2]
      ring
    have h4 := mul_left_cancel₀ hP0 h3
    calc mapDomain (fun v : Fin l → ℚ => -v) Δ
        = (-1) ^ l * ((-1) ^ l * mapDomain (fun v : Fin l → ℚ => -v) Δ) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = (-1) ^ l * Δ := by rw [h4]
  have hΔS : K.IsSymmetrizedAlexanderPolynomial Δ := by
    refine ⟨Δ₀, s, hΔ₀, rfl, ?_⟩
    rcases neg_one_pow_eq_or (AddMonoidAlgebra ℤ (Fin l → ℚ)) l with h | h
    · left
      rw [hΔsym, h, one_mul]
    · right
      rw [hΔsym, h, neg_one_mul]
  refine ⟨⟨Δ, hΔS⟩, fun Δ' hΔ' => ?_⟩
  by_cases h0 : Δ = 0
  · have hD0 : D = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 (by
          intro h2
          have h3 := congrArg (fun p : AddMonoidAlgebra ℤ (Fin l → ℚ) => p.coeff s) h2
          simp at h3)
      · exact h1
    have hΔ₀0 : Δ₀ = 0 := by
      have hinj : Function.Injective
          (mapDomain (fun (u : Fin l → ℤ) (i : Fin l) => (u i : ℚ)) :
            AddMonoidAlgebra ℤ (Fin l → ℤ) → AddMonoidAlgebra ℤ (Fin l → ℚ)) :=
        mapDomain_injective fun u v h => by
          funext i
          have h1 := congrFun h i
          exact_mod_cast h1
      apply hinj
      rw [mapDomain_zero]
      exact hD0
    obtain ⟨Δ₀', s', hΔ₀', rfl, -⟩ := hΔ'
    have h1 : Δ₀' = 0 := by
      have h2 := hΔ₀.associated hΔ₀'
      rw [hΔ₀0] at h2
      exact (associated_zero_iff_eq_zero _).1 h2.symm
    refine ⟨1, ?_⟩
    rw [hε, h0, h1, mapDomain_zero, mul_zero, mul_zero, mul_zero, smul_zero, smul_zero]
  · rcases hΔS.eq_or_eq_neg hΔ' h0 with rfl | rfl
    · exact ⟨ε, hε⟩
    · refine ⟨-ε, ?_⟩
      rw [hε, Units.val_neg, neg_smul, mul_neg, smul_neg, neg_neg]

end Link

end Knot
