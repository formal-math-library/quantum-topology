import Canon.Alexander.RationalModule
import Canon.Lemmas.RingTheory.ModuleOrderBaseChange
import Canon.Lemmas.Alexander.Module
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The rational Alexander module

The rational Alexander module `Alexander.rationalModule φ hφ` of a group with a surjection `φ`
onto the integers is the Alexander module tensored with the rational Laurent polynomials.  This
file proves what is needed to compute with its presentation matrices:

* a presentation matrix of the integral Alexander module, read with rational coefficients,
  presents the rational one (`Alexander.isPresentationMatrix_rationalModule_map`);
* isomorphic pairs `(G, φ)` have the same presentation matrices
  (`Alexander.isPresentationMatrix_rationalModule_congr`);
* passing from `φ` to `φ⁻¹` applies `T ↦ T⁻¹` to the presentation matrices
  (`Alexander.isPresentationMatrix_rationalModule_inv`);
* the module has one element when the kernel of `φ` consists of elements of finite order, in
  particular when `φ` is injective
  (`Alexander.subsingleton_rationalModule_of_forall_isOfFinOrder`,
  `Alexander.subsingleton_rationalModule_of_ker_eq_bot`).

It also contains the elementary facts on the substitution `Alexander.squareVariable`, on the
passage from integral to rational Laurent polynomials, and the uniqueness of a generator of an
ideal of rational Laurent polynomials that is unchanged by `T ↦ T⁻¹` and has a prescribed
value at `1`, not `0` (`Alexander.eq_of_associated_of_invert_eq`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open LaurentPolynomial TensorProduct

namespace Alexander

/-! ### The substitution `T ↦ T ^ 2` and the rational coefficients -/

/-- The substitution `T ↦ T ^ 2` doubles the exponent of a monomial. -/
theorem squareVariable_C_mul_T (a : ℚ) (n : ℤ) :
    squareVariable (C a * T n) = C a * T (2 * n) := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n a) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  simp [mul_comm]

/-- The substitution `T ↦ T ^ 2` sends `T ^ n` to `T ^ (2 n)`. -/
theorem squareVariable_T (n : ℤ) : squareVariable (T n) = T (2 * n) := by
  have h := squareVariable_C_mul_T 1 n
  rwa [map_one, one_mul, one_mul] at h

/-- The substitution `T ↦ T ^ 2` fixes the constants. -/
theorem squareVariable_C (a : ℚ) : squareVariable (C a) = C a := by
  have h := squareVariable_C_mul_T a 0
  rwa [mul_zero, T_zero, mul_one] at h

/-- The substitution `T ↦ T ^ 2` commutes with the substitution `T ↦ T⁻¹`. -/
theorem invert_squareVariable (p : ℚ[T;T⁻¹]) :
    invert (squareVariable p) = squareVariable (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [squareVariable_C_mul_T, map_mul, map_mul, invert_C, invert_T, invert_T,
      squareVariable_C_mul_T, mul_neg]

/-- The substitution `T ↦ T ^ 2` does not change the value at `1`. -/
theorem eval₂_one_squareVariable (p : ℚ[T;T⁻¹]) :
    eval₂ (RingHom.id ℚ) 1 (squareVariable p) = eval₂ (RingHom.id ℚ) 1 p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a => rw [squareVariable_C_mul_T]; simp

/-- The value at `-1` after the substitution `T ↦ T ^ 2` is the value at `1`. -/
theorem eval₂_neg_one_squareVariable (p : ℚ[T;T⁻¹]) :
    eval₂ (RingHom.id ℚ) (-1) (squareVariable p) = eval₂ (RingHom.id ℚ) 1 p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a => rw [squareVariable_C_mul_T]; simp [zpow_mul]

/-- The substitution `T ↦ T ^ 2` is injective. -/
theorem squareVariable_injective : Function.Injective squareVariable := by
  refine AddMonoidAlgebra.mapDomain_injective fun a b h => ?_
  simpa using h

/-- An integral Laurent polynomial, read with rational coefficients: the monomial `a T ^ n`
stays the monomial `a T ^ n`. -/
theorem mapRingHom_C_mul_T (a : ℤ) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (C a * T n) = C (a : ℚ) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single]
  rfl

/-- Passing to rational coefficients sends `T ^ n` to `T ^ n`. -/
theorem mapRingHom_T (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (T n) = T n := by
  have h := mapRingHom_C_mul_T 1 n
  rwa [map_one, one_mul, Int.cast_one, map_one, one_mul] at h

/-- Passing to rational coefficients commutes with the substitution `T ↦ T⁻¹`. -/
theorem invert_mapRingHom (p : ℤ[T;T⁻¹]) :
    invert (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p) =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [mapRingHom_C_mul_T, map_mul, map_mul, invert_C, invert_T, invert_C, invert_T,
      mapRingHom_C_mul_T]

/-- Passing to rational coefficients does not change the value at `1`. -/
theorem eval₂_one_mapRingHom (p : ℤ[T;T⁻¹]) :
    eval₂ (RingHom.id ℚ) 1 (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p) =
      ((eval₂ (RingHom.id ℤ) 1 p : ℤ) : ℚ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, Int.cast_add]
  | C_mul_T n a => rw [mapRingHom_C_mul_T]; simp

/-- **The normalisation singles out one generator.** Two rational Laurent polynomials that differ
by a unit, are both unchanged by `T ↦ T⁻¹` and have the same value at `1`, which is not `0`, are
equal. -/
theorem eq_of_associated_of_invert_eq {Δ Δ' : ℚ[T;T⁻¹]} (h : Associated Δ Δ')
    (hs : invert Δ = Δ) (hs' : invert Δ' = Δ') (h1 : eval₂ (RingHom.id ℚ) 1 Δ ≠ 0)
    (h1' : eval₂ (RingHom.id ℚ) 1 Δ' = eval₂ (RingHom.id ℚ) 1 Δ) : Δ = Δ' := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨n, a, ha, hu⟩ := isUnit_iff_exists_C_mul_T.mp u.isUnit
  have hΔ : Δ ≠ 0 := by
    rintro rfl
    exact h1 (map_zero _)
  rw [hu] at hs' h1' ⊢
  rw [map_mul, hs, map_mul, invert_C, invert_T] at hs'
  have h4 : (C a * T (-n) : ℚ[T;T⁻¹]) = C a * T n := mul_left_cancel₀ hΔ hs'
  have h5 : (T (-n) : ℚ[T;T⁻¹]) = T n :=
    mul_left_cancel₀ (ha.map C).ne_zero h4
  have h6 : -n = n := T_injective h5
  have h7 : n = 0 := by omega
  subst h7
  rw [map_mul, map_mul, eval₂_C, eval₂_T] at h1'
  simp only [RingHom.id_apply, zpow_zero, Units.val_one, mul_one] at h1'
  have h8 : a = 1 := mul_left_cancel₀ h1 (h1'.trans (mul_one _).symm)
  rw [h8, T_zero, map_one, mul_one, mul_one]

/-! ### Presentation matrices of the rational Alexander module -/

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

/-- A presentation matrix of the Alexander module over the integral Laurent polynomials, read
with rational coefficients, is a presentation matrix of the rational Alexander module. -/
theorem isPresentationMatrix_rationalModule_map {s r : ℕ} {P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ) P) :
    _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ hφ)
      (P.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))) := by
  let _ : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
  exact _root_.Module.IsPresentationMatrix.baseChange hP

/-- The rational Alexander modules of isomorphic pairs `(G, φ)` and `(H, ψ)` have the same
presentation matrices. -/
theorem isPresentationMatrix_rationalModule_congr {H : Type*} [Group H]
    (ψ : H →* Multiplicative ℤ) (hψ : Function.Surjective ψ) (e : G ≃* H)
    (he : ψ.comp e.toMonoidHom = φ) {s r : ℕ} {P : Matrix (Fin s) (Fin r) ℚ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ hφ) P) :
    _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule ψ hψ) P := by
  let _ : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
  exact _root_.Module.IsPresentationMatrix.map_linearEquiv
    ((Module.congr φ hφ ψ hψ e he).baseChange ℤ[T;T⁻¹] ℚ[T;T⁻¹] _ _) hP

/-- The rational Alexander module of `(G, φ⁻¹)` is that of `(G, φ)` with the action of the
Laurent polynomials twisted by `T ↦ T⁻¹`: a presentation matrix of the first becomes one of the
second when `T ↦ T⁻¹` is applied to its entries. -/
theorem isPresentationMatrix_rationalModule_inv (hφ' : Function.Surjective ⇑φ⁻¹) {s r : ℕ}
    {P : Matrix (Fin s) (Fin r) ℚ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ⁻¹ hφ') P) :
    _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ hφ) (P.map invert) := by
  let _ : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
  obtain ⟨E, hE⟩ := _root_.Module.exists_addEquiv_baseChange_semilinear
    (A := ℚ[T;T⁻¹]) (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingEquiv
    (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).toRingEquiv (fun p => invert_mapRingHom p)
    (Module.addEquivOfKerEq φ hφ hφ' (ker_inv φ)) (Module.addEquivOfKerEq_inv_smul φ hφ hφ')
  exact _root_.Module.IsPresentationMatrix.map_ringEquiv
    (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).toRingEquiv E hE hP

/-- The rational Alexander module of a surjection whose kernel consists of elements of finite
order has one element: the abelianised kernel is a torsion group, and it is tensored with a
rational vector space. -/
theorem subsingleton_rationalModule_of_forall_isOfFinOrder
    (h : ∀ k : G, φ k = 1 → IsOfFinOrder k) : Subsingleton (rationalModule φ hφ) := by
  let _ : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
  have key : ∀ x : Alexander.Module φ hφ, ∃ n : ℕ, 0 < n ∧ (C (n : ℤ) : ℤ[T;T⁻¹]) • x = 0 := by
    intro x
    induction x using Module.induction_on with
    | h k =>
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (h k (MonoidHom.mem_ker.mp k.2))
      refine ⟨n, hn, ?_⟩
      have h2 : k ^ n = 1 := Subtype.ext (by rw [Subgroup.coe_pow, hpow]; rfl)
      rw [show (C ((n : ℕ) : ℤ) : ℤ[T;T⁻¹]) = ((n : ℕ) : ℤ[T;T⁻¹]) from map_natCast C n,
        Nat.cast_smul_eq_nsmul]
      change n • Additive.ofMul (Abelianization.of k) = 0
      rw [← ofMul_pow, ← map_pow, h2, map_one]
      rfl
  refine ⟨fun z w => ?_⟩
  have hz : ∀ z : ℚ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] (Alexander.Module φ hφ), z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a x =>
      obtain ⟨n, hn, hx⟩ := key x
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have h1 : a = (C (n : ℤ) : ℤ[T;T⁻¹]) • (C ((n : ℚ)⁻¹) * a) := by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ← mul_assoc]
        have h2 : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (C (n : ℤ)) *
            C ((n : ℚ)⁻¹) = 1 := by
          have h3 := mapRingHom_C_mul_T (n : ℤ) 0
          rw [T_zero, mul_one, T_zero, mul_one] at h3
          rw [h3, ← map_mul]
          simp [hn0]
        rw [h2, one_mul]
      rw [h1, TensorProduct.smul_tmul, hx, TensorProduct.tmul_zero]
    | add z w hz hw => rw [hz, hw, add_zero]
  exact (hz z).trans (hz w).symm

/-- The rational Alexander module of a surjection with trivial kernel has one element. -/
theorem subsingleton_rationalModule_of_ker_eq_bot (hker : φ.ker = ⊥) :
    Subsingleton (rationalModule φ hφ) := by
  refine subsingleton_rationalModule_of_forall_isOfFinOrder φ hφ fun k hk => ?_
  have h1 : k ∈ φ.ker := MonoidHom.mem_ker.mpr hk
  rw [hker, Subgroup.mem_bot] at h1
  rw [h1]
  exact IsOfFinOrder.one

end Alexander
