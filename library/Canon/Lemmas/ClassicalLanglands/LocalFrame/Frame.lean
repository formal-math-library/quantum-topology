/-
The differential frame of an algebra with coordinates.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Basic
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf

/-!
# Frames of differential operators

Coordinates of an algebra in characteristic zero make its ring of differential operators, and the
sections of `D_X` on an affine open with coordinates, rings with a differential frame: the lifts
are the coordinate derivations.

## Main results

* `DerivedGeometry.CoordinateSystem.differentialFrame`: the frame of `D(A/k)`.
* `DerivedGeometry.differentialFrameOn`: the frame of `D_X(U)`.
* `DerivedGeometry.CoordinateSystem.span_range_deriv`: the frame is one of coordinates.
-/

universe u

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D E : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}

/-- Monomials in commuting elements are computed as powers of the elements. -/
theorem monomialHom_single (op : Fin n → D) (h : ∀ i j, Commute (op i) (op j)) (i : Fin n)
    (e : ℕ) : monomialHom op h (Multiplicative.ofAdd (Finsupp.single i e)) = op i ^ e := by
  show evalCommuting op h (monomial (Finsupp.single i e) 1) = _
  simp [evalCommuting, ← X_pow_eq_monomial]

/-- A ring homomorphism carries monomials in commuting elements to monomials in their images. -/
theorem map_monomialHom (φ : D →+* E) (op : Fin n → D) (h : ∀ i j, Commute (op i) (op j))
    (m : Multiplicative (Fin n →₀ ℕ)) :
    φ (monomialHom op h m) = monomialHom (fun i => φ (op i)) (fun i j => (h i j).map φ) m := by
  induction m using Multiplicative.rec with
  | ofAdd m =>
    induction m using Finsupp.induction with
    | zero => simp
    | single_add i e f _ _ ih =>
      rw [ofAdd_add, map_mul, map_mul, map_mul, ih, monomialHom_single, monomialHom_single, map_pow]

/-- A frame moved along an isomorphism of rings. -/
def mapEquiv (F : DifferentialFrame R D n) (e : D ≃+* E) : DifferentialFrame R E n where
  coeff := e.toRingHom.comp F.coeff
  der := F.der
  op i := e (F.op i)
  op_commute i j := (F.op_commute i j).map e.toRingHom
  op_coeff i f := by simp [← map_mul, ← map_add, F.op_coeff i f]
  normalForm_bijective := by
    convert e.bijective.comp F.normalForm_bijective using 1
    funext p
    induction p using MvPolynomial.induction_on' with
    | monomial m a =>
      unfold normalFormHom
      simp only [Function.comp_apply]
      erw [AddMonoidAlgebra.liftNC_single, AddMonoidAlgebra.liftNC_single]
      rw [map_mul]
      exact congrArg _ (map_monomialHom e.toRingHom _ F.op_commute _).symm
    | add p q hp hq => simp only [Function.comp_apply, map_add] at hp hq ⊢; rw [hp, hq]

end DifferentialFrame

namespace DerivedGeometry

namespace CoordinateSystem

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] {n : ℕ}
  (c : CoordinateSystem k A (Fin n))

omit [CharZero k] in
/-- The gradients of functions span all vectors. -/
theorem span_range_deriv :
    Submodule.span A (Set.range fun (f : A) (i : Fin n) => c.deriv i f) = ⊤ := by
  classical
  refine eq_top_iff.2 ((Pi.basisFun A (Fin n)).span_eq.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨j, rfl⟩
  refine ⟨c.coord j, funext fun i => ?_⟩
  simp [Pi.single_apply]

/-- The coordinate derivations as differential operators. -/
def derivOperator (i : Fin n) : differentialOperators k A :=
  ⟨(c.deriv i : A →ₗ[k] A), 1, Derivation.isDifferentialOperatorLE_one _⟩

omit [CharZero k] in
theorem derivOperator_commute (i j : Fin n) : Commute (c.derivOperator i) (c.derivOperator j) :=
  Subtype.ext (LinearMap.ext fun a => c.deriv_commute i j a)

omit [CharZero k] in
theorem coe_monomialHom (m : Fin n →₀ ℕ) :
    ((DifferentialFrame.monomialHom c.derivOperator c.derivOperator_commute
      (Multiplicative.ofAdd m)) : Module.End k A) = c.derivMonomial m := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i e f _ _ ih =>
    rw [ofAdd_add, map_mul, MulMemClass.coe_mul, ih, c.derivMonomial_add,
      DifferentialFrame.monomialHom_single]
    congr 1
    simp [derivMonomial, derivOperator, ← X_pow_eq_monomial]

omit [CharZero k] in
theorem coe_normalFormHom (p : MvPolynomial (Fin n) A) :
    ((DifferentialFrame.normalFormHom ((mulOperator (k := k)).toRingHom) c.derivOperator
      c.derivOperator_commute p) : Module.End k A) = c.operator p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [DifferentialFrame.normalFormHom]
    erw [AddMonoidAlgebra.liftNC_single]
    rw [MulMemClass.coe_mul, coe_monomialHom, operator_monomial]
    rfl
  | add p q hp hq => rw [map_add, map_add, AddMemClass.coe_add, hp, hq]

/-- The frame of the differential operators of an algebra with coordinates. -/
def differentialFrame : DifferentialFrame A (differentialOperators k A) n where
  coeff := (mulOperator (k := k)).toRingHom
  der i := (c.deriv i).restrictScalars ℤ
  op := c.derivOperator
  op_commute := c.derivOperator_commute
  op_coeff i f := Subtype.ext (LinearMap.ext fun a => by
    change c.deriv i (f * a) = f * c.deriv i a + c.deriv i f * a
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring)
  normalForm_bijective := by
    refine ⟨fun p q h => c.operator_injective ?_, fun Q => ?_⟩
    · rw [← c.coe_normalFormHom, h, c.coe_normalFormHom]
    · obtain ⟨p, hp⟩ := c.mem_differentialOperators_iff.1 Q.2
      exact ⟨p, Subtype.ext ((c.coe_normalFormHom p).trans hp)⟩

end CoordinateSystem

open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}

attribute [local instance] sectionsAlgebra

/-- The frame of `D_X(U)` for an affine open with coordinates. -/
def differentialFrameOn (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n :=
  c.differentialFrame.mapEquiv (AlgEquiv.ofBijective (evalOperators X hU.isCompact)
    (evalOperators_bijective X hU c)).symm.toRingEquiv

theorem coe_differentialFrameOn_coeff (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    (f : Γ(X.left, U)) : (differentialFrameOn X hU c).coeff f = mulOn X U f := by
  refine evalOperators_injective X hU ?_
  refine ((AlgEquiv.ofBijective _ (evalOperators_bijective X hU c)).apply_symm_apply
    (c.differentialFrame.coeff f)).trans (Subtype.ext (LinearMap.ext fun a => ?_))
  change f * a = restrictSections X le_rfl f * a
  rw [restrictSections_self]

end DerivedGeometry
