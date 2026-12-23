/-
Curves with a rational coordinate, their function fields and places; the affine line as a curve.
-/
import Canon.AlgebraicSet.Curve
import Canon.Lemmas.AlgebraicSet.Line

/-!
# Rational curves and the affine line as a curve

* General facts on the function field of a curve: the kernel of restriction, and every rational
  function as a quotient of regular functions.
* `AlgebraicSet.Curve.ratFuncEquiv`: for a curve `C` with a coordinate, that is a homomorphism
  `φ : k[X] →ₐ[k] A` injective modulo the functions vanishing on `C` and such that every regular
  function is on `C` a quotient of two polynomials in the coordinate, the function field of `C`
  is the field of rational functions `RatFunc k`.
* `AlgebraicSet.placeAt a`, `AlgebraicSet.placeInfty k`: the places of `RatFunc k` at a point of
  the line and at infinity; `AlgebraicSet.Curve.placeOfRatFunc` transports a place of `RatFunc k`
  to the function field of a curve with a coordinate.
* `AlgebraicSet.lineCurve k`: the affine line over an algebraically closed field, as a curve,
  with `AlgebraicSet.lineFieldEquiv` and `AlgebraicSet.linePlace`. A place of its function field
  at which a polynomial function has a pole is the place at infinity, and the places are those
  of the points of the line and the place at infinity.
-/

open Topology Polynomial

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*}

namespace Curve

variable [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A)

/-- A regular function is zero in the function field exactly when it vanishes on the curve. -/
theorem algebraMap_functionField_eq_zero_iff (f : A) :
    algebraMap A C.functionField f = 0 ↔ ∀ x ∈ C.carrier, (f : V → k) x = 0 :=
  Ideal.algebraMap_residueField_eq_zero

/-- Every rational function on a curve is a quotient of two regular functions, the denominator
not vanishing identically on the curve. -/
theorem exists_eq_algebraMap_div (z : C.functionField) :
    ∃ f g : A, algebraMap A C.functionField g ≠ 0 ∧
      z = algebraMap A C.functionField f / algebraMap A C.functionField g := by
  obtain ⟨a, b, hb, rfl⟩ :=
    IsFractionRing.div_surjective (A := A ⧸ vanishingIdeal A C.carrier) z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨f, g, ?_, rfl⟩
  exact (map_ne_zero_iff _ (IsFractionRing.injective (A ⧸ vanishingIdeal A C.carrier)
    C.functionField)).2 (nonZeroDivisors.ne_zero hb)

/-- Two regular functions have the same restriction to a curve exactly when they agree at
every point of the curve. -/
theorem restrict_eq_restrict_iff (f g : A) :
    C.restrict f = C.restrict g ↔ ∀ x ∈ C.carrier, (f : V → k) x = (g : V → k) x := by
  rw [← sub_eq_zero, ← map_sub, algebraMap_functionField_eq_zero_iff]
  refine forall₂_congr fun x _ => ?_
  simp [sub_eq_zero]

section Coordinate

variable (φ : k[X] →ₐ[k] A)

/-- A polynomial in a coordinate, as a rational function on the curve. -/
noncomputable def polyToField : k[X] →ₐ[k] C.functionField :=
  (IsScalarTower.toAlgHom k A C.functionField).comp φ

/-- The value of `polyToField`. -/
theorem polyToField_apply (p : k[X]) :
    C.polyToField φ p = algebraMap A C.functionField (φ p) :=
  rfl

/-- At a place of a curve where a coordinate is regular, all polynomials in the coordinate are
regular. -/
theorem algebraMap_mem_of_algebraMap_X_mem (x : Place k C.functionField)
    (hX : algebraMap A C.functionField (φ X) ∈ x.ring) (p : k[X]) :
    algebraMap A C.functionField (φ p) ∈ x.ring := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact x.ring.add_mem _ _ hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      ← Polynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    exact x.ring.mul_mem _ _ (x.algebraMap_mem a) (x.ring.pow_mem hX n)

variable (hφ : ∀ p : k[X], (∀ x ∈ C.carrier, (φ p : V → k) x = 0) → p = 0)
  (hsurj : ∀ f : A, ∃ p q : k[X], q ≠ 0 ∧
    ∀ x ∈ C.carrier, (φ q : V → k) x * (f : V → k) x = (φ p : V → k) x)

include hφ in
/-- A polynomial in the coordinate that is zero as a rational function on the curve is zero. -/
theorem polyToField_injective : Function.Injective (C.polyToField φ) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  exact hφ p ((C.algebraMap_functionField_eq_zero_iff (φ p)).1 hp)

include hφ hsurj in
/-- Every regular function is, in the function field, a quotient of polynomials in the
coordinate. -/
theorem exists_polyToField_div (f : A) :
    ∃ p q : k[X], C.polyToField φ q ≠ 0 ∧
      algebraMap A C.functionField f = C.polyToField φ p / C.polyToField φ q := by
  obtain ⟨p, q, hq, h⟩ := hsurj f
  have hq0 : C.polyToField φ q ≠ 0 :=
    (map_ne_zero_iff _ (C.polyToField_injective φ hφ)).2 hq
  refine ⟨p, q, hq0, ?_⟩
  rw [eq_div_iff hq0, polyToField_apply, polyToField_apply, ← map_mul, ← sub_eq_zero, ← map_sub,
    algebraMap_functionField_eq_zero_iff]
  intro x hx
  have := h x hx
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, Pi.sub_apply, Pi.mul_apply]
  rw [mul_comm, this, sub_self]

/-- The function field of a curve with a coordinate is the field of rational functions in one
variable. -/
noncomputable def ratFuncEquiv : RatFunc k ≃ₐ[k] C.functionField :=
  AlgEquiv.ofBijective
    (RatFunc.liftAlgHom (C.polyToField φ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (C.polyToField_injective φ hφ)))
    ⟨RatFunc.liftAlgHom_injective _ (C.polyToField_injective φ hφ), fun z => by
      obtain ⟨f, g, hg, rfl⟩ := C.exists_eq_algebraMap_div z
      obtain ⟨p, q, hq, hf⟩ := C.exists_polyToField_div φ hφ hsurj f
      obtain ⟨p', q', hq', hg'⟩ := C.exists_polyToField_div φ hφ hsurj g
      refine ⟨(algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) /
        (algebraMap k[X] (RatFunc k) p' / algebraMap k[X] (RatFunc k) q'), ?_⟩
      rw [map_div₀, RatFunc.liftAlgHom_apply_div, RatFunc.liftAlgHom_apply_div, hf, hg']⟩

/-- Under `ratFuncEquiv`, a polynomial corresponds to the polynomial in the coordinate. -/
theorem ratFuncEquiv_algebraMap (p : k[X]) :
    C.ratFuncEquiv φ hφ hsurj (algebraMap k[X] (RatFunc k) p) =
      algebraMap A C.functionField (φ p) := by
  have h := RatFunc.liftAlgHom_apply_div (C.polyToField φ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (C.polyToField_injective φ hφ)) p 1
  simp only [map_one, div_one] at h
  exact h

/-- A place of the field of rational functions, as a place of the function field of a curve
with a coordinate. -/
noncomputable def placeOfRatFunc (y : Place k (RatFunc k)) : Place k C.functionField where
  ring := y.ring.comap
    ((C.ratFuncEquiv φ hφ hsurj).symm.toRingEquiv : C.functionField →+* RatFunc k)
  algebraMap_mem c := by
    rw [ValuationSubring.mem_comap]
    simpa using y.algebraMap_mem c
  isDiscreteValuationRing :=
    @ValuationSubring.isDiscreteValuationRing_comap _ _ _ _ y.ring y.isDiscreteValuationRing
      (C.ratFuncEquiv φ hφ hsurj).symm.toRingEquiv

/-- A rational function on the curve is regular at the transported place exactly when the
corresponding rational function in one variable is regular at the original place. -/
theorem ratFuncEquiv_mem_placeOfRatFunc_iff (y : Place k (RatFunc k)) (z : RatFunc k) :
    C.ratFuncEquiv φ hφ hsurj z ∈ (C.placeOfRatFunc φ hφ hsurj y).ring ↔ z ∈ y.ring := by
  change (C.ratFuncEquiv φ hφ hsurj).symm _ ∈ y.ring ↔ _
  rw [AlgEquiv.symm_apply_apply]

/-- A polynomial in the coordinate is regular at the transported place exactly when the
polynomial is regular at the original place. -/
theorem algebraMap_mem_placeOfRatFunc_iff (y : Place k (RatFunc k)) (p : k[X]) :
    algebraMap A C.functionField (φ p) ∈ (C.placeOfRatFunc φ hφ hsurj y).ring ↔
      algebraMap k[X] (RatFunc k) p ∈ y.ring := by
  rw [← C.ratFuncEquiv_algebraMap φ hφ hsurj, ratFuncEquiv_mem_placeOfRatFunc_iff]

/-- A place of the function field of a curve with a coordinate, as a place of the field of
rational functions. -/
noncomputable def placeToRatFunc (x : Place k C.functionField) : Place k (RatFunc k) where
  ring := x.ring.comap
    ((C.ratFuncEquiv φ hφ hsurj).toRingEquiv : RatFunc k →+* C.functionField)
  algebraMap_mem c := by
    rw [ValuationSubring.mem_comap]
    change (C.ratFuncEquiv φ hφ hsurj) (algebraMap k (RatFunc k) c) ∈ x.ring
    rw [AlgEquiv.commutes]
    exact x.algebraMap_mem c
  isDiscreteValuationRing :=
    @ValuationSubring.isDiscreteValuationRing_comap _ _ _ _ x.ring x.isDiscreteValuationRing
      (C.ratFuncEquiv φ hφ hsurj).toRingEquiv

/-- A rational function in one variable is regular at the place obtained from a place of the
curve exactly when the corresponding rational function on the curve is regular there. -/
theorem mem_placeToRatFunc_iff (x : Place k C.functionField) (z : RatFunc k) :
    z ∈ (C.placeToRatFunc φ hφ hsurj x).ring ↔ C.ratFuncEquiv φ hφ hsurj z ∈ x.ring :=
  Iff.rfl

/-- Every place of a curve with a coordinate comes from a place of the field of rational
functions. -/
theorem placeOfRatFunc_placeToRatFunc (x : Place k C.functionField) :
    (C.placeOfRatFunc φ hφ hsurj (C.placeToRatFunc φ hφ hsurj x)).ring = x.ring := by
  ext z
  change (C.ratFuncEquiv φ hφ hsurj) ((C.ratFuncEquiv φ hφ hsurj).symm z) ∈ x.ring ↔ _
  rw [AlgEquiv.apply_symm_apply]

/-- Two places of the field of rational functions with the same valuation ring give places of
the curve with the same valuation ring. -/
theorem placeOfRatFunc_ring_congr {y y' : Place k (RatFunc k)} (h : y.ring = y'.ring) :
    (C.placeOfRatFunc φ hφ hsurj y).ring = (C.placeOfRatFunc φ hφ hsurj y').ring := by
  change y.ring.comap _ = y'.ring.comap _
  rw [h]

end Coordinate

end Curve

/-! ### The places of the field of rational functions -/

/-- The place of the field of rational functions at a point `a` of the line. -/
noncomputable def placeAt (a : k) : Place k (RatFunc k) where
  ring := RatFunc.ringAt a
  algebraMap_mem c := by
    rw [RatFunc.algebraMap_eq_C]
    exact RatFunc.C_mem_ringAt a c
  isDiscreteValuationRing := RatFunc.isDiscreteValuationRing_ringAt a

/-- The place of the field of rational functions at infinity. -/
noncomputable def placeInfty (k : Type*) [Field k] : Place k (RatFunc k) where
  ring := RatFunc.ringAtInfty k
  algebraMap_mem c := by
    rw [RatFunc.algebraMap_eq_C]
    exact RatFunc.C_mem_ringAtInfty c
  isDiscreteValuationRing := RatFunc.isDiscreteValuationRing_ringAtInfty

/-! ### The places of a curve with a coordinate -/

namespace Curve

variable [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A) (φ : k[X] →ₐ[k] A)
  (hφ : ∀ p : k[X], (∀ x ∈ C.carrier, (φ p : V → k) x = 0) → p = 0)
  (hsurj : ∀ f : A, ∃ p q : k[X], q ≠ 0 ∧
    ∀ x ∈ C.carrier, (φ q : V → k) x * (f : V → k) x = (φ p : V → k) x)

include hφ hsurj in
/-- A place of a curve with a coordinate at which some polynomial in the coordinate has a pole
is the place at infinity. -/
theorem ring_eq_placeOfRatFunc_placeInfty_of_notMem (x : Place k C.functionField) (p : k[X])
    (hp : algebraMap A C.functionField (φ p) ∉ x.ring) :
    x.ring = (C.placeOfRatFunc φ hφ hsurj (placeInfty k)).ring := by
  set y := C.placeToRatFunc φ hφ hsurj x with hy
  have hC : ∀ c : k, RatFunc.C c ∈ y.ring := fun c => by
    rw [← RatFunc.algebraMap_eq_C]
    exact y.algebraMap_mem c
  have hp' : algebraMap k[X] (RatFunc k) p ∉ y.ring := by
    rw [hy, mem_placeToRatFunc_iff, ratFuncEquiv_algebraMap]
    exact hp
  have h := RatFunc.eq_ringAtInfty_of_algebraMap_notMem y.ring hC p hp'
  rw [← C.placeOfRatFunc_placeToRatFunc φ hφ hsurj x]
  exact C.placeOfRatFunc_ring_congr φ hφ hsurj h

include hφ hsurj in
/-- A place of a curve with a coordinate `t` at which `t` is regular and `1 / (t - a)` has a
pole is the place of the point `t = a`. -/
theorem ring_eq_placeOfRatFunc_placeAt_of_inv_notMem (x : Place k C.functionField) (a : k)
    (hX : algebraMap A C.functionField (φ X) ∈ x.ring)
    (h : (algebraMap A C.functionField (φ (X - Polynomial.C a)))⁻¹ ∉ x.ring) :
    x.ring = (C.placeOfRatFunc φ hφ hsurj (placeAt a)).ring := by
  set y := C.placeToRatFunc φ hφ hsurj x with hy
  have hC : ∀ c : k, RatFunc.C c ∈ y.ring := fun c => by
    rw [← RatFunc.algebraMap_eq_C]
    exact y.algebraMap_mem c
  have hX' : RatFunc.X ∈ y.ring := by
    rw [← RatFunc.algebraMap_X, hy, mem_placeToRatFunc_iff, ratFuncEquiv_algebraMap]
    exact hX
  have h' : (algebraMap k[X] (RatFunc k) (X - Polynomial.C a))⁻¹ ∉ y.ring := by
    rw [hy, mem_placeToRatFunc_iff, map_inv₀, ratFuncEquiv_algebraMap]
    exact h
  have h2 := RatFunc.eq_ringAt_of_inv_X_sub_C_notMem y.ring hC hX' a h'
  rw [← C.placeOfRatFunc_placeToRatFunc φ hφ hsurj x]
  exact C.placeOfRatFunc_ring_congr φ hφ hsurj (y' := placeAt a) h2

include hφ hsurj in
/-- Over an algebraically closed field, every place of a curve with a coordinate is the place
at infinity or the place of a value of the coordinate. -/
theorem ring_eq_placeOfRatFunc_placeInfty_or_placeAt
    (x : Place k C.functionField) :
    x.ring = (C.placeOfRatFunc φ hφ hsurj (placeInfty k)).ring ∨
      ∃ a : k, x.ring = (C.placeOfRatFunc φ hφ hsurj (placeAt a)).ring := by
  set y := C.placeToRatFunc φ hφ hsurj x with hy
  have hC : ∀ c : k, RatFunc.C c ∈ y.ring := fun c => by
    rw [← RatFunc.algebraMap_eq_C]
    exact y.algebraMap_mem c
  rw [← C.placeOfRatFunc_placeToRatFunc φ hφ hsurj x]
  rcases RatFunc.eq_ringAtInfty_or_exists_eq_ringAt y.ring hC with h | ⟨a, h⟩
  · exact Or.inl (C.placeOfRatFunc_ring_congr φ hφ hsurj h)
  · exact Or.inr ⟨a, C.placeOfRatFunc_ring_congr φ hφ hsurj (y' := placeAt a) h⟩

end Curve

/-! ### The affine line as a curve -/

section Line

variable (k) [IsAlgClosed k]

/-- The affine line over an algebraically closed field, as a curve. -/
noncomputable def lineCurve : Curve (line k) where
  carrier := Set.univ
  isClosed := @isClosed_univ _ (zariskiTopology (line k))
  isIrreducible := line.isIrreducible_of_infinite Set.infinite_univ
  dim_eq_one := line.dim_eq_one_of_infinite Set.infinite_univ
  finiteType := finiteType_quotient _ _
  existsUnique_eval := existsUnique_eval_of_isClosed _ line.eq_of_forall_eq line.exists_eval
    (@isClosed_univ _ (zariskiTopology (line k)))

/-- A polynomial whose polynomial function vanishes on the line is zero. -/
theorem eq_zero_of_ofPoly_apply_eq_zero (p : k[X])
    (h : ∀ x ∈ (lineCurve k).carrier, (line.ofPoly p : k → k) x = 0) : p = 0 :=
  Polynomial.funext fun x => by simpa [line.ofPoly_apply] using h x trivial

/-- Every regular function on the line is a polynomial function. -/
theorem exists_ofPoly_mul_eq (f : line k) :
    ∃ p q : k[X], q ≠ 0 ∧ ∀ x ∈ (lineCurve k).carrier,
      (line.ofPoly q : k → k) x * (f : k → k) x = (line.ofPoly p : k → k) x := by
  obtain ⟨p, rfl⟩ := line.exists_eq_ofPoly f
  exact ⟨p, 1, one_ne_zero, fun x _ => by simp [line.ofPoly_apply]⟩

/-- The function field of the affine line is the field of rational functions in one
variable. -/
noncomputable def lineFieldEquiv : RatFunc k ≃ₐ[k] (lineCurve k).functionField :=
  (lineCurve k).ratFuncEquiv line.ofPoly (eq_zero_of_ofPoly_apply_eq_zero k)
    (exists_ofPoly_mul_eq k)

/-- A place of the field of rational functions, as a place of the function field of the
line. -/
noncomputable def linePlace (y : Place k (RatFunc k)) : Place k (lineCurve k).functionField :=
  (lineCurve k).placeOfRatFunc line.ofPoly (eq_zero_of_ofPoly_apply_eq_zero k)
    (exists_ofPoly_mul_eq k) y

/-- A place of the function field of the line at which some polynomial function has a pole is
the place at infinity. -/
theorem ring_eq_linePlace_placeInfty_of_notMem (x : Place k (lineCurve k).functionField)
    (p : k[X])
    (hp : algebraMap (line k) (lineCurve k).functionField (line.ofPoly p) ∉ x.ring) :
    x.ring = (linePlace k (placeInfty k)).ring :=
  (lineCurve k).ring_eq_placeOfRatFunc_placeInfty_of_notMem _ _ _ x p hp

/-- Over an algebraically closed field, every place of the function field of the line is the
place at infinity or the place of a point of the line. -/
theorem ring_eq_linePlace_placeInfty_or_placeAt
    (x : Place k (lineCurve k).functionField) :
    x.ring = (linePlace k (placeInfty k)).ring ∨
      ∃ a : k, x.ring = (linePlace k (placeAt a)).ring :=
  (lineCurve k).ring_eq_placeOfRatFunc_placeInfty_or_placeAt _ _ _ x

end Line

end AlgebraicSet
