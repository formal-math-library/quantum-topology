/-
The genus two Macdonald family is unique for every choice of the two parameters.
-/
import Canon.DAHA.GenusTwo.Twist
import Canon.Lemmas.DAHA.GenusTwo.Laurent

/-!
# Uniqueness of the Macdonald family

The Pieri rules determine a Macdonald family whatever the two units are.  The polynomial of an
admissible triple `j` has degree at most `(j₁ + j₂ + j₃) / 2` and a non-zero coefficient at the
exponent `((jₖ₊₁ + jₖ₊₂ - jₖ) / 2)ₖ`.  Multiplication by `x + x⁻¹` raises this degree by one,
and only the top term of the right side of the Pieri rule can match it, so its coefficient is
non-zero wherever a family exists at all and the top term is determined.

In particular the three operators `A_k` of twist automorphisms are diagonal in one common family.

## Main results

* `GenusTwoDAHA.IsMacdonaldFamily.unique`: two families for the same units are equal.
* `GenusTwoDAHA.IsAAutomorphism.unique`: two automorphisms `a_k` are equal.
* `GenusTwoDAHA.exists_common_family_of_isAAutomorphism`: automorphisms `a_1`, `a_2`, `a_3` are
  adjoint actions for one common family.
* `GenusTwoDAHA.isTwistFamily_of_each`: so no generality is gained by a family for each `k`.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K] {u w : Kˣ} {Ψ Ψ' : (Fin 3 → ℤ) → RatFun K}

/-- The monomial of a unit vector is the variable, or its inverse. -/
private theorem monomialHom_single (k : Fin 3) (a : ℤ) :
    monomialHom (K := K) (Multiplicative.ofAdd (Pi.single k a)) = X k ^ a := by
  simp [monomialHom, Pi.single_apply]

/-- Coefficients of a Laurent polynomial times `x + x⁻¹`. -/
private theorem coeff_symVar_mul (k : Fin 3) (p : AddMonoidAlgebra K (Fin 3 → ℤ))
    (e : Fin 3 → ℤ) :
    ((AddMonoidAlgebra.single (Pi.single k 1) 1 + AddMonoidAlgebra.single (Pi.single k (-1)) 1) *
        p).coeff e = p.coeff (e - Pi.single k 1) + p.coeff (e + Pi.single k 1) := by
  have e1 : ∀ v : Fin 3 → ℤ, (AddMonoidAlgebra.single v (1 : K) * p).coeff e = p.coeff (e - v) :=
    fun v => by rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  simp [add_mul, e1, Pi.single_neg]

/-- The exponent of the leading monomial of the polynomial of the triple `j`. -/
private def topExponent (j : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun k => (j (k + 1) + j (k + 2) - j k) / 2

/-- `f` is a Laurent polynomial of degree at most half the sum of the entries of `j`. -/
private def HasDegreeLE (f : RatFun K) (j : Fin 3 → ℤ) (p : AddMonoidAlgebra K (Fin 3 → ℤ)) :
    Prop :=
  AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom p = f ∧
    ∀ e, p.coeff e ≠ 0 → 2 * (e 0 + e 1 + e 2) ≤ j 0 + j 1 + j 2

/-- The induction: agreement of two families, the degree bound and the leading coefficient. -/
private theorem eq_and_exists_top (h : IsMacdonaldFamily u w Ψ)
    (h' : IsMacdonaldFamily u w Ψ') (n : ℕ) : ∀ j, IsAdmissible j → j 0 + j 1 + j 2 ≤ n →
      Ψ j = Ψ' j ∧ ∃ p, HasDegreeLE (Ψ j) j p ∧ p.coeff (topExponent j) ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hn
    by_cases h0 : j = 0
    · subst h0
      have ht : topExponent (0 : Fin 3 → ℤ) = 0 := funext fun k => by simp [topExponent]
      refine ⟨h.2.1.trans h'.2.1.symm, 1, ⟨by simp [h.2.1], fun e he => ?_⟩, ?_⟩
      · obtain rfl : e = 0 := by
          by_contra hne
          exact he (by simp [AddMonoidAlgebra.one_def, Ne.symm hne])
        simp
      · simp [ht, AddMonoidAlgebra.one_def]
    obtain ⟨hnn, htri, m, hm⟩ := hj
    have := hnn 0; have := hnn 1; have := hnn 2
    have t0 : j 0 ≤ j 1 + j 2 := htri 0
    have t1 : j 1 ≤ j 2 + j 0 := htri 1
    have t2 : j 2 ≤ j 0 + j 1 := htri 2
    obtain ⟨k, hk⟩ : ∃ k, j k < j (k + 1) + j (k + 2) := by
      by_contra! hle
      refine h0 (funext fun i => ?_)
      have e0 : j 1 + j 2 ≤ j 0 := hle 0
      have e1 : j 2 + j 0 ≤ j 1 := hle 1
      have e2 : j 0 + j 1 ≤ j 2 := hle 2
      fin_cases i <;> simp <;> omega
    set i : Fin 3 → ℤ := j - Pi.single (k + 1) 1 - Pi.single (k + 2) 1 with hi
    have hsum : i 0 + i 1 + i 2 + 2 = j 0 + j 1 + j 2 := by
      rw [hi]; fin_cases k <;> simp <;> omega
    have hia : IsAdmissible i := by
      refine ⟨fun l => ?_, fun l => ?_, m - 1, by omega⟩ <;> rw [hi] <;>
        fin_cases k <;> fin_cases l <;> simp at * <;> omega
    have hn2 : 2 ≤ n := by
      have := hia.1 0; have := hia.1 1; have := hia.1 2
      omega
    -- the lower terms agree and have low degree
    have low : ∀ l : Fin 3 → ℤ, l 0 + l 1 + l 2 ≤ i 0 + i 1 + i 2 →
        Ψ l = Ψ' l ∧ ∃ p, HasDegreeLE (Ψ l) l p := by
      intro l hl
      by_cases hla : IsAdmissible l
      · obtain ⟨he, p, hp, -⟩ := ih (n - 2) (by omega) l hla (by omega)
        exact ⟨he, p, hp⟩
      · exact ⟨by rw [h.1 l hla, h'.1 l hla], 0, by simp [h.1 l hla], fun e he => absurd (by simp) he⟩
    obtain ⟨hei, pi, ⟨hpi, hpib⟩, htop⟩ := ih (n - 2) (by omega) i hia (by omega)
    have hsingle : ∀ a b : ℤ, (i + Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) 0 +
        (i + Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) 1 +
          (i + Pi.single (k + 1) a + Pi.single (k + 2) b : Fin 3 → ℤ) 2 =
            i 0 + i 1 + i 2 + (a + b) :=
      fun a b => by fin_cases k <;> simp <;> ring
    obtain ⟨e₁, p₁, hp₁, hb₁⟩ := low (i + Pi.single (k + 1) 1 + Pi.single (k + 2) (-1))
      (by rw [hsingle]; omega)
    obtain ⟨e₂, p₂, hp₂, hb₂⟩ := low (i + Pi.single (k + 1) (-1) + Pi.single (k + 2) 1)
      (by rw [hsingle]; omega)
    obtain ⟨e₃, p₃, hp₃, hb₃⟩ := low (i + Pi.single (k + 1) (-1) + Pi.single (k + 2) (-1))
      (by rw [hsingle]; omega)
    have ej : i + Pi.single (k + 1) 1 + Pi.single (k + 2) 1 = j := by rw [hi]; abel
    set c := fun a b : ℤ => pieriCoefficient u w a b (i (k + 1)) (i (k + 2)) (i k) with hc
    set R := (AddMonoidAlgebra.single (Pi.single k 1) 1 +
        AddMonoidAlgebra.single (Pi.single k (-1)) 1) * pi -
      (c 1 (-1) • p₁ + c (-1) 1 • p₂ + c (-1) (-1) • p₃) with hR
    have rule := h.2.2.1 i hia k
    have rule' := h'.2.2.1 i hia k
    simp only [pieriRightSide, Finset.sum_insert (show (1 : ℤ) ∉ ({-1} : Finset ℤ) by simp),
      Finset.sum_singleton, ej] at rule rule'
    have hlift : AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom R = c 1 1 • Ψ j := by
      rw [hR, map_sub, map_mul, map_add, map_add, map_add, map_smul, map_smul, map_smul, hpi,
        hp₁, hp₂, hp₃, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single,
        monomialHom_single, monomialHom_single, zpow_one, zpow_neg_one, one_smul, one_smul, rule]
      simp only [hc]
      abel
    -- the coefficient at the leading exponent
    set L : Fin 3 → ℤ := topExponent i + Pi.single k 1 with hL
    have hLj : L = topExponent j := by
      funext l
      rw [hL, hi]
      fin_cases k <;> fin_cases l <;> simp [topExponent] at * <;> omega
    have hLsum : 2 * (L 0 + L 1 + L 2) = i 0 + i 1 + i 2 + 2 := by
      obtain ⟨-, -, m', hm'⟩ := hia
      rw [hL]
      fin_cases k <;> simp [topExponent] <;> omega
    have hRb : ∀ e, j 0 + j 1 + j 2 ≤ 2 * (e 0 + e 1 + e 2) →
        R.coeff e = pi.coeff (e - Pi.single k 1) := by
      intro e he
      have z : ∀ {p : AddMonoidAlgebra K (Fin 3 → ℤ)} {l : Fin 3 → ℤ} {f : Fin 3 → ℤ},
          (∀ x, p.coeff x ≠ 0 → 2 * (x 0 + x 1 + x 2) ≤ l 0 + l 1 + l 2) →
            l 0 + l 1 + l 2 < 2 * (f 0 + f 1 + f 2) → p.coeff f = 0 := fun {p l f} hp hlt => by
        by_contra hne
        have := hp f hne
        omega
      simp only [hR, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
        coeff_symVar_mul, z hb₁ (f := e) (by rw [hsingle]; omega),
        z hb₂ (f := e) (by rw [hsingle]; omega), z hb₃ (f := e) (by rw [hsingle]; omega),
        z hpib (f := e + Pi.single k 1) (by fin_cases k <;> simp <;> omega)]
      simp
    have hRL : R.coeff L ≠ 0 := by
      rw [hRb L (by omega), hL, add_sub_cancel_right]
      exact htop
    have hC : c 1 1 ≠ 0 := by
      intro h0c
      rw [h0c, zero_smul] at hlift
      have : R = 0 := lift_monomialHom_injective (hlift.trans (map_zero _).symm)
      exact hRL (by simp [this])
    refine ⟨smul_right_injective _ hC ?_, (c 1 1)⁻¹ • R, ⟨?_, fun e he => ?_⟩, ?_⟩
    · show c 1 1 • Ψ j = c 1 1 • Ψ' j
      rw [hei, rule', ← e₁, ← e₂, ← e₃] at rule
      exact (add_right_cancel (add_right_cancel rule)).symm
    · rw [map_smul, hlift, inv_smul_smul₀ hC]
    · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at he
      by_contra! hlt
      have hz : pi.coeff (e - Pi.single k 1) = 0 := by
        by_contra hne
        have := hpib _ hne
        have : (e - Pi.single k 1 : Fin 3 → ℤ) 0 + (e - Pi.single k 1 : Fin 3 → ℤ) 1 +
            (e - Pi.single k 1 : Fin 3 → ℤ) 2 = e 0 + e 1 + e 2 - 1 := by
          fin_cases k <;> simp <;> ring
        omega
      rw [hRb e hlt.le, hz, mul_zero] at he
      exact he rfl
    · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, ← hLj]
      exact mul_ne_zero (inv_ne_zero hC) hRL

/-- The genus two Macdonald family is unique, whatever the units `u` and `w` are. -/
theorem IsMacdonaldFamily.unique (h : IsMacdonaldFamily u w Ψ)
    (h' : IsMacdonaldFamily u w Ψ') : Ψ = Ψ' := by
  funext j
  by_cases hj : IsAdmissible j
  · exact (eq_and_exists_top h h' (j 0 + j 1 + j 2).toNat j hj (Int.self_le_toNat _)).1
  · rw [h.1 j hj, h'.1 j hj]

/-- The adjoint action `a_k` is unique, whatever the units `u` and `w` and the two families of
Macdonald polynomials are. -/
theorem IsAAutomorphism.unique {k : Fin 3}
    {P P' : (Fin 3 → ℤ) → symmetricPolynomials K}
    {α α' : Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K)}
    (h : IsAAutomorphism u w P k α) (h' : IsAAutomorphism u w P' k α') : α = α' := by
  obtain ⟨hP, hspan, G, hG, hα⟩ := h
  obtain ⟨hP', -, G', hG', hα'⟩ := h'
  obtain rfl : P = P' := funext fun j => Subtype.ext (congrFun (hP.unique hP') j)
  have hGG : G.toLinearMap = G'.toLinearMap := by
    refine LinearMap.ext_on_range hspan fun j => ?_
    by_cases hj : IsAdmissible j
    · exact (hG j hj).trans (hG' j hj).symm
    · rw [show P j = 0 from Subtype.ext (hP.1 j hj), map_zero, map_zero]
  refine AlgEquiv.ext fun f => ?_
  rw [hα, hα', LinearEquiv.toLinearMap_injective hGG]

/-- Adjoint actions `a_1`, `a_2`, `a_3`, each given with a family of its own, belong to one common
family, all the families being equal. -/
theorem exists_common_family_of_isAAutomorphism
    {α : Fin 3 → (Module.End K (symmetricPolynomials K) ≃ₐ[K]
      Module.End K (symmetricPolynomials K))}
    (h : ∀ k, ∃ P, IsAAutomorphism u w P k (α k)) :
    ∃ P : (Fin 3 → ℤ) → symmetricPolynomials K, ∀ k, IsAAutomorphism u w P k (α k) := by
  obtain ⟨P, hP⟩ := h 0
  refine ⟨P, fun k => ?_⟩
  obtain ⟨P', hP'⟩ := h k
  obtain rfl : P = P' := funext fun j => Subtype.ext (congrFun (hP.1.unique hP'.1) j)
  exact hP'

/-- A family whose `A` twists are adjoint actions, each for a family of Macdonald polynomials of
its own, and whose `B` twists come from the automorphisms `b_{ij}` consists of twist
automorphisms: the three families are one. -/
theorem isTwistFamily_of_each {τ : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)}
    (hA : ∀ k : Fin 3, ∃ P α, IsAAutomorphism u w P k α ∧
      ∀ a, (τ (.A k) a : Module.End K (symmetricPolynomials K)) =
        α (a : Module.End K (symmetricPolynomials K)))
    (hB : ∀ k : Fin 3, ∃ β, IsBAutomorphism u k β ∧
      ∀ (a : sphericalDAHA u w) (d : qDifferenceOperators K (u ^ 2)),
        IsRestriction (a : Module.End K (symmetricPolynomials K)) d →
          IsRestriction (τ (.B k) a : Module.End K (symmetricPolynomials K)) (β d)) :
    IsTwistFamily u w τ := by
  choose P α hα hτ using hA
  obtain ⟨Q, hQ⟩ := exists_common_family_of_isAAutomorphism fun k => ⟨P k, hα k⟩
  exact ⟨⟨Q, fun k => ⟨α k, hQ k, hτ k⟩⟩, hB⟩

end GenusTwoDAHA
