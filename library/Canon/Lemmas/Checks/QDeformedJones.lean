/-
The operators behind Q-deformed A-polynomials at `a = q²`.
-/
import Canon.Homfly.QDeformedAPolynomial
import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.Homfly.SymmetricColoured.SatelliteValue
import Canon.Lemmas.Homfly.SymmetricColoured.ValueFormula
import Canon.Lemmas.FurtherNotions.ColouredJones.LinkValue
import Canon.Lemmas.QuantumInvariant.ColoredJonesValues

/-!
# Q-deformed A-polynomials and the coloured Jones function

The operator that kills the symmetrically coloured HOMFLY-PT invariants of a knot has two limits.
At `q = 1` it is the Q-deformed A-polynomial.  At `a = q²` it is an operator that kills the coloured
Jones function.

## Main results

* `Checks.specialises_jones`: the coloured Jones function from the HOMFLY-PT invariants.
* `Checks.exists_isRecursion_jones`: the two limits of the operator.
-/

open Homfly Homfly.SymColour Polynomial QHolonomic
open scoped LaurentPolynomial Manifold

noncomputable section

namespace Checks

section Specialise

variable {L : Type*} [Field L] [Algebra ℚ L] (u : Lˣ) (g : ℤ)

/-- The map of `ℤ[a^±1, q^±1]` with `a ↦ u ^ g` and `q ↦ u`. -/
abbrev specialise {L : Type*} [CommRing L] (u : Lˣ) (g : ℤ) : ℤ[T;T⁻¹][T;T⁻¹] →+* L :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom L) (u ^ g)) u

/-- A Laurent polynomial in `a` and `q` has its value at `a = u ^ g` and `q = u`. -/
theorem specialises_laurentToAQField (p : ℤ[T;T⁻¹][T;T⁻¹]) :
    Specialises (powHom u g) (laurentToAQField p) (specialise u g p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' h h' =>
    rw [map_add, map_add]
    exact h.add h'
  | C_mul_T n r =>
    rw [laurentToAQField, specialise, LaurentPolynomial.eval₂_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
    refine Specialises.mul ?_ ((specialises_q u g).zpow u.ne_zero n)
    induction r using LaurentPolynomial.induction_on' with
    | add p p' h h' =>
      rw [map_add, map_add]
      exact h.add h'
    | C_mul_T m c =>
      rw [LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
        Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
      refine Specialises.mul ?_ ((specialises_a u g).zpow (Units.ne_zero _) m)
      simpa using Specialises.algebraMap (φ := powHom u g) (c : MvPolynomial (Fin 2) ℚ)

/-- A recursion of a sequence in `ℚ(a, q)` holds at `a = u ^ g` and `q = u`. -/
theorem isRecursion_specialise {f : ℕ → AQField} {f' : ℕ → L}
    (hf : ∀ n, Specialises (powHom u g) (f n) (f' n)) {γ : ℤ[T;T⁻¹][T;T⁻¹][X][X]}
    (h : IsRecursion ((AQField.q : AQField) ^ 2) f (γ.map (mapRingHom laurentToAQField))) :
    IsRecursion ((u : L) ^ 2) f' (γ.map (mapRingHom (specialise u g))) := fun n => by
  have h₁ := h n
  rw [sum_over_range' _ (fun i => by simp) (γ.natDegree + 1)
    (Nat.lt_succ_of_le natDegree_map_le)] at h₁ ⊢
  refine Specialises.unique (φ := powHom u g) (x := 0) ?_ Specialises.zero
  rw [← h₁]
  refine Specialises.sum _ fun i _ => ?_
  simp only [coeff_map, coe_mapRingHom, eval_map, eval₂_eq_sum_range, smul_eq_mul]
  exact (Specialises.sum _ fun j _ => (specialises_laurentToAQField u g _).mul
    ((((specialises_q u g).pow 2).pow n).pow j)).mul (hf _)

end Specialise

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : ℕ → AQField} {J : ℤ → ℤ[T;T⁻¹]}

/-- **The coloured Jones function from the HOMFLY-PT invariants**: at `a = q ^ 2` and `q = t ^ 2`
the invariant coloured by `n` boxes is the coloured Jones function at the dimension `n + 1`. -/
theorem specialises_jones (hP : IsSymmetricColouredHomfly K P)
    (hJ : ColoredJones.IsJonesFunction K.toSphere J) (n : ℕ) :
    Specialises (powHom (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ 2) 2) (P n)
      (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (J (n + 1))) := by
  obtain ⟨L', hL, hs, hy⟩ := hP n
  refine specialises_linkValue (n := 1) hL (hs 0 L' rfl rfl) hy
    ((colLen_symmetricColour n).trans one_le_two) rfl ?_
  rw [weight_symmetricColour]
  convert (FurtherNotions.ColouredJones.isLinkValue_iff_eq_eval₂ hJ
    QuantumInvariant.not_isOfFinOrder_ratFuncX n _).2 rfl using 3
  simp

/-- Ring homomorphisms on Laurent polynomials agree if they agree on the constants and at the
variable. -/
theorem ringHom_ext_laurent {R A : Type*} [CommRing R] [CommRing A] {f g : R[T;T⁻¹] →+* A}
    (hC : f.comp LaurentPolynomial.C = g.comp LaurentPolynomial.C)
    (hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (X : R[X])) (Polynomial.ringHom_ext
    (fun a => ?_) ?_)
  · simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using congr($hC a)
  · simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using hT

/-- Homomorphisms with `a ↦ b ^ 2` and `q ↦ b` factor through the substitution `a = q ^ 2`. -/
theorem comp_specialise {A : Type*} [CommRing A] {φ : ℤ[T;T⁻¹][T;T⁻¹] →+* A} {b : Aˣ}
    (hq : φ (LaurentPolynomial.T 1) = b)
    (ha : φ (LaurentPolynomial.C (LaurentPolynomial.T 1)) = (b : A) ^ 2) :
    (LaurentPolynomial.eval₂ (Int.castRingHom A) b).comp
      (specialise (LaurentPolynomial.isUnit_T 1).unit 2) = φ := by
  refine ringHom_ext_laurent (ringHom_ext_laurent (RingHom.ext_int _ _) ?_) ?_
  · simp [specialise, ha]
  · simp [specialise, hq]

/-- The substitution of `t ^ 2` in a Laurent polynomial is injective. -/
theorem eval₂_sq_injective :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ 2)) := by
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) := (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ 2)).toAlgebra
  exact algebraMap_injective_of_T (N := 2) two_ne_zero (by
    rw [RingHom.algebraMap_toAlgebra, LaurentPolynomial.eval₂_T, zpow_one, Units.val_pow_eq_pow_val,
      Units.val_mk0])

/-- A homomorphism that takes the same value at `a` and `q ^ 2` vanishes where the substitution
`a = q ^ 2` does. -/
theorem eq_zero_of_specialise_eq_zero {A : Type*} [CommRing A] (φ : ℤ[T;T⁻¹][T;T⁻¹] →+* A)
    (h : φ (LaurentPolynomial.C (LaurentPolynomial.T 1) - LaurentPolynomial.T 2) = 0)
    {p : ℤ[T;T⁻¹][T;T⁻¹]}
    (hp : specialise (LaurentPolynomial.isUnit_T 1).unit 2 p = (0 : ℤ[T;T⁻¹])) : φ p = 0 := by
  rw [← comp_specialise (φ := φ) (b := ((LaurentPolynomial.isUnit_T 1).map φ).unit) rfl ?_,
    RingHom.comp_apply, hp, map_zero]
  rw [IsUnit.unit_spec, ← map_pow, LaurentPolynomial.T_pow]
  simpa [sub_eq_zero] using h

/-- A Laurent polynomial in `a` and `q` that vanishes after `a = q ^ 2` is a multiple of
`a - q ^ 2`. -/
theorem sub_dvd_of_specialise_eq_zero {p : ℤ[T;T⁻¹][T;T⁻¹]}
    (hp : specialise (LaurentPolynomial.isUnit_T 1).unit 2 p = (0 : ℤ[T;T⁻¹])) :
    LaurentPolynomial.C (LaurentPolynomial.T 1) - LaurentPolynomial.T 2 ∣ p := by
  set d : ℤ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.T 1) - LaurentPolynomial.T 2
  let I : Ideal ℤ[T;T⁻¹][T;T⁻¹] := Ideal.span {d}
  have h : Ideal.Quotient.mk I d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self d)
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (eq_zero_of_specialise_eq_zero (A := ℤ[T;T⁻¹][T;T⁻¹] ⧸ I) (Ideal.Quotient.mk I) h hp))

/-- A recursion may be tested after an injective homomorphism of the values. -/
theorem isRecursion_of_map {R S : Type*} [CommRing R] [CommRing S] {ψ : R →+* S}
    (hψ : Function.Injective ψ) {q : R} {f : ℕ → R} {α : R[X][X]}
    (h : IsRecursion (ψ q) (fun n => ψ (f n)) (α.map (mapRingHom ψ))) : IsRecursion q f α :=
  fun n => hψ <| by
    have h₁ := h n
    rw [sum_over_range' _ (fun i => by simp) (α.natDegree + 1)
      (Nat.lt_succ_of_le natDegree_map_le)] at h₁
    rw [sum_over_range _ (fun i => by simp), map_zero, ← h₁, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map, coe_mapRingHom, smul_eq_mul, smul_eq_mul, map_mul, ← map_pow, eval_map,
      eval₂_at_apply]

/-- The substitution `a = q ^ 2`, `q = t ^ 2`. -/
abbrev atJones : ℤ[T;T⁻¹][T;T⁻¹] →+* ℤ[T;T⁻¹] := specialise (LaurentPolynomial.isUnit_T 2).unit 2

/-- **The two limits of the operator**: some operator that kills the coloured HOMFLY-PT invariants
of a knot has the Q-deformed A-polynomial as its value at `q = 1`, and at `a = q ^ 2` and
`q = t ^ 2` it does not vanish and kills the coloured Jones function. -/
theorem exists_isRecursion_jones (hP : IsSymmetricColouredHomfly K P)
    (hJ : ColoredJones.IsJonesFunction K.toSphere J) {A : ℤ[T;T⁻¹][X][X]}
    (hA : IsQDeformedAPolynomial P A) :
    ∃ γ : ℤ[T;T⁻¹][T;T⁻¹][X][X],
      IsRecursion ((AQField.q : AQField) ^ 2) P (γ.map (mapRingHom laurentToAQField)) ∧
      γ.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)) = A ∧
      γ.map (mapRingHom atJones) ≠ 0 ∧
      IsRecursion (LaurentPolynomial.T 4) (fun n => J (n + 1)) (γ.map (mapRingHom atJones)) := by
  obtain ⟨γ, hγ, hrec, -, rfl⟩ := hA
  set t := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  have hψ : (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) t).comp atJones =
      specialise (t ^ 2) 2 :=
    ringHom_ext_laurent (ringHom_ext_laurent (RingHom.ext_int _ _)
      (by simp [specialise, ← pow_mul])) (by simp [specialise])
  refine ⟨γ, hrec, rfl, fun h0 => ?_, isRecursion_of_map
    QuantumInvariant.eval₂_ratFuncX_injective ?_⟩
  · have h := hγ (C (LaurentPolynomial.C (LaurentPolynomial.T 1) - LaurentPolynomial.T 2)) <|
      (C_dvd_iff_dvd_coeff _ _).2 fun i => (C_dvd_iff_dvd_coeff _ _).2 fun j =>
        sub_dvd_of_specialise_eq_zero <| eval₂_sq_injective <| by
          have h1 : atJones ((γ.coeff i).coeff j) = 0 := by
            simpa using congr(($h0).coeff i |>.coeff j)
          rw [← RingHom.comp_apply, comp_specialise (φ := specialise (t ^ 2) 2)
            (by simp [specialise, t]) (by simp [specialise, t]), ← hψ, RingHom.comp_apply, h1,
            map_zero, map_zero]
    have h1 := (isUnit_C.1 h).map (specialise (1 : ℤˣ) 0)
    simp [specialise] at h1
  · have h := isRecursion_specialise (t ^ 2) 2 (specialises_jones hP hJ) hrec
    have e : LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) t (LaurentPolynomial.T 4) =
        ((t ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 := by simp [← pow_mul]
    rwa [Polynomial.map_map, mapRingHom_comp, hψ, e]

end Checks
