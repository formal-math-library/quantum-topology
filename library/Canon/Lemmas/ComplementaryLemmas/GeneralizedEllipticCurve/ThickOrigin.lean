import Canon.Lemmas.FurtherNotions.StableMap.DoubleCover
import Canon.Lemmas.FurtherNotions.StableMap.GluedBaseChange

/-!
# The affine line with a thickened origin

The ring `R[t, ε]` with `t ε = ε² = 0` consists of the functions on the affine line over `R` with
one tangent direction added at the origin.  Where `t` is invertible, it is the ring of Laurent
polynomials.

## Main definitions

* `ComplementaryLemmas.ThickOrigin`: the ring.
* `ComplementaryLemmas.ThickOrigin.lift`: maps out of it.

## Main results

* `ComplementaryLemmas.ThickOrigin.isLocalization_restrict_one`: where `t` is invertible, only the
  multiplicative group is left.
-/

universe u

open CategoryTheory MvPolynomial
open LaurentPolynomial (T invert)
open scoped LaurentPolynomial

noncomputable section

namespace ComplementaryLemmas

/-- The ring `R[t, ε]` with `t ε = ε² = 0`. -/
abbrev ThickOrigin (R : Type u) [CommRing R] : Type u :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) R), X 1 ^ 2}

namespace ThickOrigin

variable (R : Type u) [CommRing R]

/-- The coordinate `t`. -/
def coord : ThickOrigin R := Ideal.Quotient.mk _ (X 0)

/-- The nilpotent function `ε`. -/
def eps : ThickOrigin R := Ideal.Quotient.mk _ (X 1)

/-- The coordinate kills `ε`. -/
theorem coord_mul_eps : coord R * eps R = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert _ _))

/-- The square of `ε` is zero. -/
theorem eps_sq : eps R ^ 2 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

variable {K : Type u} [CommRing K] [Algebra K R]

variable (K) in
/-- The constants. -/
def const : R →ₐ[K] ThickOrigin R := IsScalarTower.toAlgHom K R (ThickOrigin R)

variable {R} {B : Type u} [CommRing B] [Algebra K B]

/-- A map out of the ring is given by a map out of `R` and the images of `t` and `ε`. -/
def lift (f : R →ₐ[K] B) (a b : B) (hab : a * b = 0) (hb : b ^ 2 = 0) : ThickOrigin R →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ (aevalTower f ![a, b]) fun x hx => by
    have h : Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) R), X 1 ^ 2} ≤
        RingHom.ker (aevalTower f ![a, b]).toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | rfl)
      · exact (map_mul _ _ _).trans (by simpa using hab)
      · exact (map_pow _ _ _).trans (by simpa using hb)
    exact h hx

variable (f : R →ₐ[K] B) (a b : B) (hab : a * b = 0) (hb : b ^ 2 = 0)

/-- The image of `t`. -/
@[simp]
theorem lift_coord : lift f a b hab hb (coord R) = a :=
  (Ideal.Quotient.lift_mk ..).trans (by simp)

/-- The image of `ε`. -/
@[simp]
theorem lift_eps : lift f a b hab hb (eps R) = b :=
  (Ideal.Quotient.lift_mk ..).trans (by simp)

/-- The images of the constants. -/
@[simp]
theorem lift_const (r : R) : lift f a b hab hb (const R K r) = f r :=
  aevalTower_C f _ r

/-- A map out of the ring is determined by the constants and the images of `t` and `ε`. -/
theorem ringHom_ext {B : Type*} [CommRing B] {g h : ThickOrigin R →+* B}
    (h0 : ∀ r, g (algebraMap R _ r) = h (algebraMap R _ r)) (h1 : g (coord R) = h (coord R))
    (h2 : g (eps R) = h (eps R)) : g = h :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext h0 (Fin.forall_fin_two.2 ⟨h1, h2⟩))

/-- The same for maps of algebras. -/
theorem algHom_ext {g h : ThickOrigin R →ₐ[K] B} (h0 : g.comp (const R K) = h.comp (const R K))
    (h1 : g (coord R) = h (coord R)) (h2 : g (eps R) = h (eps R)) : g = h :=
  AlgHom.coe_ringHom_injective (ringHom_ext (fun r => DFunLike.congr_fun h0 r) h1 h2)

/-! ### The part where the coordinate is invertible -/

/-- The restriction of functions to the part where `t` is invertible, with `t` as the `n`-th power
of the coordinate of the multiplicative group. -/
def restrict (n : ℤ) : ThickOrigin R →ₐ[K] R[T;T⁻¹] :=
  lift (IsScalarTower.toAlgHom K R R[T;T⁻¹]) (T n) 0 (mul_zero _) (zero_pow two_ne_zero)

/-- The restriction of a constant. -/
@[simp]
theorem restrict_const (n : ℤ) (r : R) :
    restrict (K := K) n (const R K r) = LaurentPolynomial.C r :=
  lift_const _ _ _ _ _ r

/-- The restriction of `t`. -/
@[simp]
theorem restrict_coord (n : ℤ) : restrict (K := K) n (coord R) = T n :=
  lift_coord _ _ _ _ _

/-- The restriction of `ε` is zero. -/
@[simp]
theorem restrict_eps (n : ℤ) : restrict (K := K) n (eps R) = 0 :=
  lift_eps _ _ _ _ _

/-- The restriction to the line itself. -/
def toPolynomial : ThickOrigin R →ₐ[R] Polynomial R :=
  lift (Algebra.ofId R _) Polynomial.X 0 (mul_zero _) (zero_pow two_ne_zero)

/-- The restriction to the multiplicative group goes through the line itself. -/
theorem restrict_eq (x : ThickOrigin R) :
    restrict (K := K) 1 x = Polynomial.toLaurent (toPolynomial x) := by
  refine DFunLike.congr_fun (ringHom_ext (g := (restrict (K := K) 1).toRingHom)
    (h := Polynomial.toLaurent.comp toPolynomial.toRingHom) (fun r => ?_) ?_ ?_) x
  · refine (restrict_const (K := K) 1 r).trans (Eq.trans ?_
      (congrArg Polynomial.toLaurent (lift_const (K := R) _ _ _ _ _ r)).symm)
    exact (Polynomial.toLaurent_C r).symm
  · refine (restrict_coord (K := K) 1).trans (Eq.trans ?_
      (congrArg Polynomial.toLaurent (lift_coord (K := R) _ _ _ _ _)).symm)
    exact Polynomial.toLaurent_X.symm
  · refine (restrict_eps (K := K) 1).trans (Eq.trans ?_
      (congrArg Polynomial.toLaurent (lift_eps (K := R) _ _ _ _ _)).symm)
    exact (map_zero _).symm

/-- Up to a multiple of `ε`, a function is a polynomial in `t`. -/
theorem exists_aeval_add (x : ThickOrigin R) :
    ∃ y, x = Polynomial.aeval (coord R) (toPolynomial x) + y * eps R := by
  let I : Ideal (ThickOrigin R) := Ideal.span {eps R}
  have h : (Ideal.Quotient.mk I).comp
      ((Polynomial.aeval (coord R)).toRingHom.comp toPolynomial.toRingHom) =
      Ideal.Quotient.mk I := by
    refine ringHom_ext (B := ThickOrigin R ⧸ I) (fun r => ?_) ?_ ?_
    · exact congrArg (Ideal.Quotient.mk I) ((congrArg (Polynomial.aeval (coord R))
        (lift_const (K := R) _ _ _ _ _ r)).trans (Polynomial.aeval_C _ r))
    · exact congrArg (Ideal.Quotient.mk I) ((congrArg (Polynomial.aeval (coord R))
        (lift_coord (K := R) _ _ _ _ _)).trans (Polynomial.aeval_X _))
    · refine (congrArg (fun y => Ideal.Quotient.mk I (Polynomial.aeval (coord R) y))
        (lift_eps (K := R) _ _ _ _ _)).trans ?_
      rw [map_zero, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)).symm
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun h x).symm)
  exact ⟨y, (sub_eq_iff_eq_add'.1 hy.symm)⟩

/-- Up to a multiple of `t`, a function is determined by its restriction to the line. -/
theorem coord_mul_aeval (x : ThickOrigin R) :
    coord R * Polynomial.aeval (coord R) (toPolynomial x) = coord R * x := by
  obtain ⟨y, hy⟩ := exists_aeval_add x
  linear_combination -coord R * hy - y * coord_mul_eps R

/-- Where `t` is invertible, the thickening disappears. -/
theorem isLocalization_restrict_one : letI := (restrict (R := R) (K := K) 1).toRingHom.toAlgebra
    IsLocalization.Away (coord R) R[T;T⁻¹] := by
  let := (restrict (R := R) (K := K) 1).toRingHom.toAlgebra
  have h (x : ThickOrigin R) : algebraMap _ R[T;T⁻¹] x = Polynomial.toLaurent (toPolynomial x) :=
    restrict_eq x
  have hX : toPolynomial (coord R) = Polynomial.X := lift_coord (K := R) _ _ _ _ _
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {x y} hxy => ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow, h, hX, Polynomial.toLaurent_X]
    exact (LaurentPolynomial.isUnit_T 1).pow n
  · obtain ⟨n, p, hp⟩ := z.exists_T_pow
    refine ⟨(Polynomial.aeval (coord R) p, ⟨_, n, rfl⟩), ?_⟩
    have hq : toPolynomial (Polynomial.aeval (coord R) p) = p := by
      rw [← Polynomial.aeval_algHom_apply, hX, Polynomial.aeval_X_left_apply]
    rw [h, h, map_pow, hX, hq, hp, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow]
    simp
  · rw [h, h] at hxy
    refine ⟨⟨_, 1, rfl⟩, ?_⟩
    change coord R ^ 1 * x = coord R ^ 1 * y
    rw [pow_one, ← coord_mul_aeval, Polynomial.toLaurent_injective hxy, coord_mul_aeval]

/-- The same for the inverse of the coordinate of the multiplicative group. -/
theorem isLocalization_restrict_neg_one :
    letI := (restrict (R := R) (K := K) (-1)).toRingHom.toAlgebra
    IsLocalization.Away (coord R) R[T;T⁻¹] := by
  have h : (restrict (K := K) (-1)).toRingHom =
      ((invert.toRingEquiv : R[T;T⁻¹] ≃+* R[T;T⁻¹]) : R[T;T⁻¹] →+* R[T;T⁻¹]).comp
        (restrict (K := K) 1).toRingHom := by
    refine ringHom_ext (fun r => ?_) ?_ ?_
    · refine (restrict_const (K := K) _ r).trans (Eq.trans ?_
        (congrArg invert (restrict_const (K := K) _ r)).symm)
      exact (LaurentPolynomial.invert_C r).symm
    · refine (restrict_coord (K := K) _).trans (Eq.trans ?_
        (congrArg invert (restrict_coord (K := K) _)).symm)
      exact (LaurentPolynomial.invert_T 1).symm
    · refine (restrict_eps (K := K) _).trans (Eq.trans ?_
        (congrArg invert (restrict_eps (K := K) _)).symm)
      exact (map_zero _).symm
  rw [h]
  exact FurtherNotions.StableMap.isLocalization_away_comp (isLocalization_restrict_one (K := K)) _

end ThickOrigin

end ComplementaryLemmas
