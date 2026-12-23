/-
Knots with a prescribed Alexander polynomial.
-/
import Canon.Alexander.Normalized
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Braid.ConwayRealisation
import Canon.Lemmas.Braid.GammaGroup.KnotClosure

/-!
# Seifert's realisation of Alexander polynomials

Every integral Laurent polynomial `Δ` that is symmetric up to a unit and takes the value `± 1`
at `1` is an Alexander polynomial of a knot of the 3-sphere.  Its Conway-normalised associate is
`C(T - T⁻¹)` in `T = t^{1/2}` for a polynomial `C` in `z²` with constant term `1`, which is the
Conway polynomial of a closed braid (`Braid.exists_isCycleOn_conwayPolynomial_eq`).

## Main results

* `Alexander.IsConwayNormalized.exists_knot`: the normalised case.
* `Alexander.exists_knot_of_associated_invert`: the case up to units.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace Alexander

/-- The polynomial `C` with `C(T - T⁻¹) = Δ(T²)` is even. -/
theorem coeff_odd_eq_zero_of_aeval_eq {Δ : ℤ[T;T⁻¹]} {C : Polynomial ℤ}
    (hC : Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ) (k : ℕ) : C.coeff (2 * k + 1) = 0 := by
  -- the substitution `T ↦ -T` fixes `Δ(T²)` and negates `T - T⁻¹`
  set σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := eval₂ LaurentPolynomial.C (-((isUnit_T (R := ℤ) 1).unit)) with hσ
  have hT : ∀ j : ℤ, σ (T j) = ((-(isUnit_T (R := ℤ) 1).unit) ^ j : ℤ[T;T⁻¹]ˣ) :=
    fun j => eval₂_T _ _ j
  have hu : ((isUnit_T (R := ℤ) 1).unit⁻¹).val = T (-1) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [IsUnit.unit_spec, ← T_add]; simp
  have hfix : σ (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ) =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ := by
    clear hC
    induction Δ using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [AddMonoidAlgebra.mapDomain_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [mapDomain_two_mul_C_mul_T, map_mul, hT, hσ, eval₂_C, (even_two_mul n).neg_zpow]
      congr 1
      have hz : ∀ j : ℤ, (((isUnit_T (R := ℤ) 1).unit ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T j := by
        intro j
        induction j using Int.induction_on with
        | zero => simp
        | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
        | pred i ih => rw [zpow_sub_one, Units.val_mul, ih, hu, ← T_add, sub_eq_add_neg]
      exact hz _
  have h : Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (C.comp (-Polynomial.X)) =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ := by
    rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, ← hfix, ← hC,
      Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext_int _ _
    · rw [map_sub, hT, hT, zpow_one, zpow_neg_one, Units.val_neg, inv_neg, Units.val_neg, hu,
        IsUnit.unit_spec]
      ring
  have he := congrArg (fun P : Polynomial ℤ => P.coeff (2 * k + 1))
    (aeval_T_sub_T_neg_injective (h.trans hC.symm))
  simp only [show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X by simp,
    Polynomial.comp_C_mul_X_coeff, (odd_two_mul_add_one k).neg_one_pow] at he
  linarith

/-- **Seifert's realisation theorem, normalised.**  Every Conway-normalised Laurent polynomial
is an Alexander polynomial of a knot of the 3-sphere. -/
theorem IsConwayNormalized.exists_knot {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) :
    ∃ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsAlexanderPolynomial ↥k.toSphere.complement Δ := by
  obtain ⟨P, hP, -⟩ := h.existsUnique_aeval_eq
  obtain ⟨M, β, hcyc, hβ⟩ := Braid.exists_isCycleOn_conwayPolynomial_eq
    (h.coeff_zero_eq_one hP) (coeff_odd_eq_zero_of_aeval_eq hP)
  obtain ⟨k, hk⟩ := Braid.exists_isClosure_of_sameCycle (by omega)
    (fun x y => hcyc.2 (Set.mem_univ x) (Set.mem_univ y))
  have hβ' : Burau.alexander β = Δ := by
    refine AddMonoidAlgebra.mapDomain_injective
      (fun a b hab => (mul_right_inj' two_ne_zero).1 hab) ?_
    rw [← hP, ← hβ, Burau.aeval_conwayPolynomial_of_even β
      (Burau.even_sub_toAdd_exponentSum_of_isCycleOn β hcyc)]
  exact ⟨k, (isAlexanderPolynomial_iff_of_isClosure (Knot.Link.IsotopicB.refl _) hk Δ).2
    ⟨0, Or.inl (by rw [hβ']; simp)⟩⟩

/-- **Seifert's realisation theorem.**  A Laurent polynomial that is symmetric up to a unit and
takes the value `± 1` at `1` is an Alexander polynomial of a knot of the 3-sphere. -/
theorem exists_knot_of_associated_invert {Δ : ℤ[T;T⁻¹]}
    (h1 : IsUnit (eval₂ (RingHom.id ℤ) 1 Δ)) (hs : Associated (invert Δ) Δ) :
    ∃ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsAlexanderPolynomial ↥k.toSphere.complement Δ := by
  obtain ⟨Δ', ⟨ha, hn⟩, -⟩ := existsUnique_isConwayNormalized_of_associated_invert h1 hs
  obtain ⟨k, hk⟩ := hn.exists_knot
  exact ⟨k, hk.of_associated ha.symm⟩

end Alexander
