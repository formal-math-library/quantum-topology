import Canon.Lemmas.AlgebraicGeometry.SpecOrder
import Canon.Lemmas.AlgebraicGeometry.LatticeAlgebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

open CategoryTheory

namespace LaurentPolynomial

/-- The kernel of the evaluation of Laurent polynomials over `ℚ` at a non-zero rational number
`c` is the principal ideal of `T - c`. -/
theorem ker_eval₂_id (c : ℚˣ) :
    RingHom.ker (eval₂ (RingHom.id ℚ) c) = Ideal.span {T 1 - C (c : ℚ)} := by
  apply le_antisymm
  · intro p hp
    obtain ⟨n, q, hq⟩ := exists_T_pow p
    have hroot : q.IsRoot (c : ℚ) := by
      have h := congrArg (eval₂ (RingHom.id ℚ) c) hq
      rw [eval₂_toLaurent, map_mul, RingHom.mem_ker.mp hp, zero_mul] at h
      exact h
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rw [Ideal.mem_span_singleton]
    refine ⟨Polynomial.toLaurent r * T (-n), ?_⟩
    have h1 : p = Polynomial.toLaurent q * T (-n) := by
      rw [hq, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    rw [h1, hr, map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, mul_assoc]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      eval₂_T, eval₂_C, zpow_one, RingHom.id_apply, sub_self]

/-- The evaluation of Laurent polynomials over `ℚ` at a non-zero rational number is onto. -/
theorem eval₂_id_surjective (c : ℚˣ) : Function.Surjective (eval₂ (RingHom.id ℚ) c) :=
  fun r => ⟨C r, by rw [eval₂_C, RingHom.id_apply]⟩

/-- The Laurent polynomial `T - c` is not zero. -/
theorem T_sub_C_ne_zero (c : ℚ) : (T 1 - C c : ℚ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h1 : (T 1 - C c : ℚ[T;T⁻¹]).coeff 1 = 0 := by rw [h]; rfl
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h1
  have h2 : (T 1 : ℚ[T;T⁻¹]).coeff 1 = 1 := by
    change (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)).coeff 1 = 1
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have h3 : (C c : ℚ[T;T⁻¹]).coeff 1 = 0 := by
    change (AddMonoidAlgebra.single (0 : ℤ) c).coeff 1 = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by norm_num)]
  rw [h2, h3] at h1
  norm_num at h1

/-- The Laurent polynomial `T + 1` is not zero. -/
theorem T_add_one_ne_zero : (T 1 + 1 : ℚ[T;T⁻¹]) ≠ 0 := by
  have h := T_sub_C_ne_zero (-1)
  rwa [map_neg, map_one, sub_neg_eq_add] at h

/-- The coefficients of the Laurent polynomial `T + 1` are natural numbers. -/
theorem exists_natCast_coeff_T_add_one (v : ℤ) : ∃ n : ℕ, (T 1 + 1 : ℚ[T;T⁻¹]).coeff v = n :=
  AddMonoidAlgebra.exists_natCast_coeff_add
    (fun w => by simpa using AddMonoidAlgebra.exists_natCast_coeff_single (1 : ℤ) 1 w)
    AddMonoidAlgebra.exists_natCast_coeff_one v

/-- The coefficients of the Laurent polynomial `T - 1` are integers. -/
theorem exists_intCast_coeff_T_sub_one (v : ℤ) : ∃ n : ℤ, (T 1 - 1 : ℚ[T;T⁻¹]).coeff v = n := by
  classical
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  change ∃ n : ℤ, (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)).coeff v -
    (AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ)).coeff v = n
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  exact ⟨(if 1 = v then 1 else 0) - (if 0 = v then 1 else 0), by push_cast; rfl⟩

end LaurentPolynomial

namespace AlgebraicGeometry

open LaurentPolynomial

/-- The field of rational functions of the multiplicative group over `ℚ` as an algebra over the
ring of Laurent polynomials. -/
noncomputable local instance : Algebra ℚ[T;T⁻¹] (Spec (CommRingCat.of ℚ[T;T⁻¹])).functionField :=
  instAlgebraCarrierFunctionFieldSpec (CommRingCat.of ℚ[T;T⁻¹])

/-- The point `x = c` of the multiplicative group over `ℚ`, the spectrum of the ring of Laurent
polynomials: the kernel of the evaluation at the non-zero rational number `c`. -/
noncomputable def gmPoint (c : ℚˣ) : Spec (CommRingCat.of ℚ[T;T⁻¹]) :=
  (⟨RingHom.ker (eval₂ (RingHom.id ℚ) c), RingHom.ker_isPrime _⟩ : PrimeSpectrum ℚ[T;T⁻¹])

/-- The prime ideal of the point `x = c` is the kernel of the evaluation at `c`. -/
theorem asIdeal_gmPoint (c : ℚˣ) :
    (gmPoint c).asIdeal = RingHom.ker (eval₂ (RingHom.id ℚ) c) := rfl

/-- A point of the multiplicative group over `ℚ` whose prime ideal is the kernel of the
evaluation at `c` is the point `x = c`. -/
theorem eq_gmPoint {c : ℚˣ} {z : Spec (CommRingCat.of ℚ[T;T⁻¹])}
    (hz : z.asIdeal = RingHom.ker (eval₂ (RingHom.id ℚ) c)) : z = gmPoint c :=
  PrimeSpectrum.ext hz

/-- The point `x = c` of the multiplicative group has codimension one. -/
theorem coheight_gmPoint (c : ℚˣ) : Order.coheight (gmPoint c) = 1 :=
  Spec.coheight_eq_one_of_span_eq (R := CommRingCat.of ℚ[T;T⁻¹]) (gmPoint c)
    (T_sub_C_ne_zero c) (ker_eval₂_id c).symm

/-- The function `T - c` vanishes to order one at the point `x = c` of the multiplicative group
and has order zero at every other point. -/
theorem ord_T_sub_C (c : ℚˣ) (z : Spec (CommRingCat.of ℚ[T;T⁻¹])) [Decidable (z = gmPoint c)] :
    Scheme.ord (algebraMap ℚ[T;T⁻¹]
      (Spec (CommRingCat.of ℚ[T;T⁻¹])).functionField (T 1 - C (c : ℚ))) z =
      if z = gmPoint c then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Spec.ord_algebraMap_eq_one (R := CommRingCat.of ℚ[T;T⁻¹]) _ (coheight_gmPoint c)
      (ker_eval₂_id c).symm
  · refine Spec.ord_algebraMap_eq_zero (R := CommRingCat.of ℚ[T;T⁻¹]) z fun hmem => h ?_
    have hle : RingHom.ker (eval₂ (RingHom.id ℚ) c) ≤ z.asIdeal := by
      rw [ker_eval₂_id, Ideal.span_le, Set.singleton_subset_iff]
      exact hmem
    have hmax : (RingHom.ker (eval₂ (RingHom.id ℚ) c)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ (eval₂_id_surjective c)
    exact eq_gmPoint (hmax.eq_of_le z.isPrime.ne_top hle).symm

end AlgebraicGeometry
