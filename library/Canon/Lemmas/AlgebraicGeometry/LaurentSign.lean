import Canon.Lemmas.AlgebraicGeometry.PositiveOneChart

/-!
# The change of sign of the torus of rank one

The substitution `x ↦ -x` is an automorphism of the ring `ℚ[x^±¹]` of Laurent polynomials in one
variable, and so of the torus `Spec ℚ[x^±¹]`. The function `-x` is not a quotient of non-zero
Laurent polynomials with non-negative coefficients: at `x = 1` such a quotient is positive.

* `negEquiv`: the ring automorphism `x ↦ -x`.
* `negIso`: the automorphism `x ↦ -x` of the torus.
* `neg_x_mul_ne`: `-x · b ≠ a` for non-zero Laurent polynomials `a`, `b` with non-negative
  coefficients.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.LaurentRealPoint

/-- The coordinate `x` of the torus of rank one is an invertible Laurent polynomial. -/
theorem isUnit_x :
    IsUnit (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ)) :=
  IsUnit.of_mul_eq_one _ (single_mul_single_neg (Finsupp.single 0 1))

/-- A ring endomorphism of the Laurent polynomials in one variable with `x ↦ -x`. -/
theorem exists_ringHom_x_eq_neg :
    ∃ e : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ),
      e (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ)) =
        -AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ) := by
  obtain ⟨e, he⟩ := PositiveOneChart.exists_ringHom_coordinate_eq
    (K := AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) fun _ => -isUnit_x.unit
  refine ⟨e, ?_⟩
  rw [he, Units.val_neg, IsUnit.unit_spec]

/-- The ring endomorphism `x ↦ -x` of the Laurent polynomials in one variable. -/
def negHom : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) :=
  exists_ringHom_x_eq_neg.choose

theorem negHom_x :
    negHom (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ)) =
      -AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ) :=
  exists_ringHom_x_eq_neg.choose_spec

/-- The substitution `x ↦ -x` is an involution. -/
theorem negHom_comp_negHom : negHom.comp negHom = RingHom.id _ :=
  PositiveOneChart.ringHom_ext_coordinate fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [RingHom.comp_apply, negHom_x, map_neg, negHom_x, neg_neg, RingHom.id_apply]

/-- The ring automorphism `x ↦ -x` of the Laurent polynomials in one variable. -/
def negEquiv : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) :=
  RingEquiv.ofRingHom negHom negHom negHom_comp_negHom negHom_comp_negHom

theorem negEquiv_x :
    negEquiv (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ)) =
      -AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ) :=
  negHom_x

/-- The automorphism `x ↦ -x` of the torus of rank one. -/
def negIso : Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ))) ≅
    Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ))) :=
  Scheme.Spec.mapIso negEquiv.symm.toCommRingCatIso.op

theorem negIso_inv :
    negIso.inv = Spec.map (CommRingCat.ofHom
      (negEquiv : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ))) :=
  rfl

/-- The function `-x` is not a quotient of non-zero Laurent polynomials with non-negative
coefficients: the value of such a quotient at `x = 1` is positive. -/
theorem neg_x_mul_ne {a b : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)} (ha : a ≠ 0) (hb : b ≠ 0)
    (hac : ∀ m, 0 ≤ a.coeff m) (hbc : ∀ m, 0 ≤ b.coeff m) :
    -AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ) * b ≠ a := by
  intro h
  have he : ∀ j : Fin 1, 0 < evalAt (fun _ => 1)
      (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) := fun j => by
    rw [evalAt_x]
    exact one_pos
  have h1 := PositiveOneChart.pos_of_coeff_nonneg he ha hac
  have h2 := PositiveOneChart.pos_of_coeff_nonneg he hb hbc
  rw [← h, map_mul, map_neg, evalAt_x, Units.val_one] at h1
  linarith

end AlgebraicGeometry.LaurentRealPoint
