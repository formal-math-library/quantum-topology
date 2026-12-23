import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke.Lemmas
import Canon.RingTheory.NilHecke.Schubert.Leaves
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The nil affine Hecke algebra acts on polynomials from both sides

The nil affine Hecke algebra of any rank and over any commutative ring acts on polynomials: the dots
multiply by the variables, the crossings are divided differences.  The same operators give an action
from the right.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u v

section Lift

variable {k : Type u} [CommRing k] {m : ℕ} {A : Type v} [Ring A] [Algebra k A]

/-- Elements of an algebra that satisfy the relations of the dots and crossings of the nil affine
Hecke algebra. -/
structure IsAction (x : Fin m → A) (t : Fin (m - 1) → A) : Prop where
  comm (a b : Fin m) : x a * x b = x b * x a
  sq (i : Fin (m - 1)) : t i * t i = 0
  far (i j : Fin (m - 1)) (h : (i : ℕ) + 1 < j) : t i * t j = t j * t i
  braid (i j : Fin (m - 1)) (h : (j : ℕ) = i + 1) : t i * t j * t i = t j * t i * t j
  mixed (i : Fin (m - 1)) (a : Fin m) : t i * x a = x (sw i a) * t i +
    if a = lft i then -1 else if a = rgt i then 1 else 0

variable {x : Fin m → A} {t : Fin (m - 1) → A}

variable (k x t) in
/-- The images of the generators of the nil affine Hecke algebra. -/
def onGen : Gen Unit m → A
  | .idem _ => 1
  | .dot a _ => x a
  | .cross i _ => t i

/-- The relations of the nil affine Hecke algebra hold for the images of the generators. -/
theorem IsAction.rel (h : IsAction x t) ⦃a b : FreeAlgebra k (Gen Unit m)⦄
    (hab : Rel (0 : Matrix Unit Unit (MvPolynomial (Fin 2) k)) a b ∨
      a ∈ ({FreeAlgebra.ι k (Gen.idem fun _ => ()) - 1} : Set _) ∧ b = 0) :
    FreeAlgebra.lift k (onGen x t) a = FreeAlgebra.lift k (onGen x t) b := by
  rcases hab with hab | ⟨rfl, rfl⟩
  · cases hab with
    | idem ν ν' =>
      obtain rfl : ν = ν' := Subsingleton.elim _ _
      simp [onGen]
    | dot a ν => simp [onGen]
    | cross i ν => simp [onGen]
    | dot_comm a b ν => simpa [onGen] using h.comm a b
    | quad i ν => simpa [onGen, evalMul] using h.sq i
    | far i j ν hij =>
      rcases hij with hij | hij
      · simpa [onGen] using h.far i j hij
      · simpa [onGen] using (h.far j i hij).symm
    | braid i j ν hij => simpa [onGen, braidRHS, sub_eq_zero] using (h.braid i j hij).symm
    | mixed i a ν =>
      have := h.mixed i a
      simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, onGen, if_true]
      rw [this, add_sub_cancel_left]
      split_ifs <;> simp [onGen]
  · simp [onGen]

/-- The homomorphism from the nil affine Hecke algebra that belongs to elements with its
relations. -/
def IsAction.lift (h : IsAction x t) : NilAffineHecke k m →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (onGen x t), h.rel⟩

/-- The image of a dot. -/
theorem IsAction.lift_dot (h : IsAction x t) (a : Fin m) :
    h.lift (NilAffineHecke.dot k m a) = x a := by
  rw [IsAction.lift, NilAffineHecke.dot, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, onGen]

/-- A family indexed by the crossings, continued by `1` to all natural numbers. -/
def atIndex (t : Fin (m - 1) → A) (j : ℕ) : A := if hj : j < m - 1 then t ⟨j, hj⟩ else 1

/-- The image of a crossing. -/
theorem IsAction.lift_T (h : IsAction x t) (j : ℕ) :
    h.lift (NilAffineHecke.T k m j) = atIndex t j := by
  rw [NilAffineHecke.T, atIndex]
  split_ifs
  · rw [IsAction.lift, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      onGen]
  · exact map_one _

/-- The relations are kept by homomorphisms. -/
theorem IsAction.map {B : Type*} [Ring B] (h : IsAction x t) (φ : A →+* B) :
    IsAction (fun a => φ (x a)) (fun i => φ (t i)) where
  comm a b := by rw [← map_mul, h.comm, map_mul]
  sq i := by rw [← map_mul, h.sq, map_zero]
  far i j hij := by rw [← map_mul, h.far i j hij, map_mul]
  braid i j hij := by
    rw [← map_mul, ← map_mul, h.braid i j hij, map_mul, map_mul]
  mixed i a := by
    rw [← map_mul, h.mixed, map_add, map_mul]
    split_ifs <;> simp

/-- The relations also hold in the opposite algebra. -/
theorem IsAction.op (h : IsAction x t) :
    IsAction (fun a => MulOpposite.op (x a)) (fun i => MulOpposite.op (t i)) where
  comm a b := by rw [← MulOpposite.op_mul, h.comm, MulOpposite.op_mul]
  sq i := by rw [← MulOpposite.op_mul, h.sq, MulOpposite.op_zero]
  far i j hij := by rw [← MulOpposite.op_mul, ← h.far i j hij, MulOpposite.op_mul]
  braid i j hij := by
    simp only [← MulOpposite.op_mul, ← mul_assoc, h.braid i j hij]
  mixed i a := by
    refine MulOpposite.unop_injective ?_
    have := h.mixed i (sw i a)
    have hs : sw i (sw i a) = a := swap_apply_self ..
    rw [hs] at this
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op, MulOpposite.unop_add,
      MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op, this]
    have hne : rgt i ≠ lft i := NilAffineHecke.lft_ne_rgt m i
    by_cases hl : a = lft i
    · subst hl
      simp [sw, hne]
    by_cases hr : a = rgt i
    · subst hr
      simp [sw, hne]
    · simp [sw, swap_apply_of_ne_of_ne hl hr, hl, hr]

end Lift

section Extend

variable (k : Type u) [CommRing k] {σ : Type v}

/-- The extension of an additive operator on the integral polynomials to the polynomials over
`k`. -/
def extend : Module.End ℤ (MvPolynomial σ ℤ) →ₐ[ℤ] Module.End k (MvPolynomial σ k) :=
  ((algebraTensorAlgEquiv (σ := σ) ℤ k).toLinearEquiv.conjAlgEquiv ℤ).toAlgHom.comp
    (Module.End.baseChangeHom ℤ k (MvPolynomial σ ℤ))

/-- The extended operator on integral polynomials. -/
theorem extend_map (φ : Module.End ℤ (MvPolynomial σ ℤ)) (f : MvPolynomial σ ℤ) :
    extend k φ (map (algebraMap ℤ k) f) = map (algebraMap ℤ k) (φ f) := by
  change algebraTensorAlgEquiv ℤ k (φ.baseChange k ((algebraTensorAlgEquiv ℤ k).symm
    (map (algebraMap ℤ k) f))) = _
  rw [algebraTensorAlgEquiv_symm_map, LinearMap.baseChange_tmul, algebraTensorAlgEquiv_tmul,
    one_smul]

variable {k} {M : Type*} [AddCommGroup M] [Module k M]

/-- Linear maps from the polynomials over `k` that agree on the integral polynomials are equal. -/
theorem linearMap_ext_map {φ ψ : MvPolynomial σ k →ₗ[k] M}
    (h : ∀ f : MvPolynomial σ ℤ, φ (map (algebraMap ℤ k) f) = ψ (map (algebraMap ℤ k) f)) :
    φ = ψ :=
  (basisMonomials σ k).ext fun s => by
    simpa using h (monomial s 1)

end Extend

section DividedDifference

/-- The divided difference at two neighbours among `m` variables. -/
def dd : (m : ℕ) → Fin (m - 1) → Module.End ℤ (MvPolynomial (Fin m) ℤ)
  | 0, _ => 0
  | n + 1, j => demazure ℤ (n := n) j

/-- The defining property of the divided difference. -/
theorem mul_dd {m : ℕ} (j : Fin (m - 1)) (f : MvPolynomial (Fin m) ℤ) :
    (X (rgt j) - X (lft j)) * dd m j f = f - rename (sw j) f := by
  cases m with
  | zero => exact j.elim0
  | succ n => exact mul_demazure_eq_sub_rename ℤ (n := n) j f

/-- The denominator of the divided difference can be cancelled. -/
theorem dd_unique {m : ℕ} (j : Fin (m - 1)) {f g : MvPolynomial (Fin m) ℤ}
    (h : (X (rgt j) - X (lft j)) * g = f - rename (sw j) f) : dd m j f = g :=
  mul_left_cancel₀ (sub_ne_zero.2 fun h => NilAffineHecke.lft_ne_rgt m j (X_injective h))
    ((mul_dd j f).trans h.symm)

/-- The divided differences and the multiplications by the variables satisfy the relations of the
nil affine Hecke algebra. -/
theorem isAction_dd (m : ℕ) : IsAction (fun a => LinearMap.mulLeft ℤ (X a)) (dd m) where
  comm a b := LinearMap.ext fun f => mul_left_comm _ _ _
  sq i := by
    cases m with
    | zero => exact i.elim0
    | succ n =>
      exact (neg_mul_neg _ _).symm.trans (divDiff_sq_eq_zero ℤ (n := n) i)
  far i j h := by
    cases m with
    | zero => exact i.elim0
    | succ n =>
      exact (neg_mul_neg _ _).symm.trans ((divDiff_far_comm ℤ (n := n) i j h).trans
        (neg_mul_neg (dd (n + 1) j) (dd (n + 1) i)))
  braid i j h := by
    cases m with
    | zero => exact i.elim0
    | succ n =>
      have h₃ (a b c : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) :
          -(a * b * c) = -a * -b * -c := by noncomm_ring
      exact neg_injective ((h₃ _ _ _).trans ((divDiff_neighbour_braid ℤ (n := n) i j h).trans
        (h₃ _ _ _).symm))
  mixed i a := by
    refine LinearMap.ext fun f => dd_unique i ?_
    have h := mul_dd i f
    change (X (rgt i) - X (lft i)) * (X (sw i a) * dd m i f + _) =
      X a * f - rename (sw i) (X a * f)
    rw [map_mul, rename_X]
    by_cases hl : a = lft i
    · subst hl
      rw [if_pos rfl, sw, swap_apply_left, ← sw]
      change _ * (_ + -f) = _
      linear_combination X (rgt i) * h
    by_cases hr : a = rgt i
    · subst hr
      rw [if_neg hl, if_pos rfl, sw, swap_apply_right, ← sw]
      change _ * (_ + f) = _
      linear_combination X (lft i) * h
    · rw [if_neg hl, if_neg hr, sw, swap_apply_of_ne_of_ne hl hr, ← sw]
      change _ * (_ + 0) = _
      linear_combination X a * h

/-- The composite of the divided differences along a word. -/
def wordOp (m : ℕ) (u : List ℕ) : Module.End ℤ (MvPolynomial (Fin m) ℤ) :=
  (u.map (atIndex (dd m))).prod

variable (k : Type u) [CommRing k] (m : ℕ)

/-- The extensions of the operators satisfy the relations, too. -/
theorem isAction_extend : IsAction (fun a => extend k (LinearMap.mulLeft ℤ (X a)))
    fun j => extend k (dd m j) :=
  (isAction_dd m).map (extend k (σ := Fin m)).toRingHom

/-- The extension of the multiplication by a variable. -/
theorem extend_mulLeft_X {σ : Type v} (a : σ) :
    extend k (LinearMap.mulLeft ℤ (X a)) = LinearMap.mulLeft k (X a) :=
  linearMap_ext_map fun f => by
    rw [extend_map, LinearMap.mulLeft_apply, map_mul, map_X, LinearMap.mulLeft_apply]

/-- The action of the nil affine Hecke algebra on polynomials from the left. -/
def leftRep : NilAffineHecke k m →ₐ[k] Module.End k (MvPolynomial (Fin m) k) :=
  (isAction_extend k m).lift

/-- The action of the nil affine Hecke algebra on polynomials from the right. -/
def rightRep : NilAffineHecke k m →ₐ[k] (Module.End k (MvPolynomial (Fin m) k))ᵐᵒᵖ :=
  (isAction_extend k m).op.lift

variable {k m}

/-- Polynomials in the dots act by multiplication. -/
theorem leftRep_poly (g f : MvPolynomial (Fin m) k) :
    leftRep k m (NilAffineHecke.poly k m g) f = g * f := by
  have h : (leftRep k m).comp ((NilAffineHecke.Dots k m).val.comp (NilAffineHecke.ev k m)) =
      Algebra.lmul k (MvPolynomial (Fin m) k) := by
    refine algHom_ext fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, NilAffineHecke.ev_X, leftRep,
      IsAction.lift_dot, extend_mulLeft_X]
    rfl
  rw [NilAffineHecke.poly_eq_ev]
  exact LinearMap.congr_fun (DFunLike.congr_fun h g) f

/-- A dot acts from the right by multiplication. -/
theorem rightRep_poly_X (a : Fin m) (f : MvPolynomial (Fin m) k) :
    (rightRep k m (NilAffineHecke.poly k m (X a))).unop f = X a * f := by
  rw [NilAffineHecke.poly_eq_ev, NilAffineHecke.ev_X, rightRep, IsAction.lift_dot,
    extend_mulLeft_X]
  rfl

/-- A crossing acts from the left by the divided difference. -/
theorem leftRep_T (j : ℕ) : leftRep k m (NilAffineHecke.T k m j) = extend k (atIndex (dd m) j) := by
  rw [leftRep, IsAction.lift_T, atIndex, atIndex]
  split_ifs
  · rfl
  · exact (map_one _).symm

/-- A crossing acts from the right by the divided difference. -/
theorem rightRep_T (j : ℕ) :
    (rightRep k m (NilAffineHecke.T k m j)).unop = extend k (atIndex (dd m) j) := by
  rw [rightRep, IsAction.lift_T, atIndex, atIndex]
  split_ifs
  · rfl
  · exact (map_one _).symm

/-- A product of crossings acts from the left by the divided differences along the word. -/
theorem leftRep_prod (u : List ℕ) :
    leftRep k m (u.map (NilAffineHecke.T k m)).prod = extend k (wordOp m u) := by
  induction u with
  | nil => exact (map_one _).trans (map_one _).symm
  | cons j u ih =>
    rw [List.map_cons, List.prod_cons, map_mul, leftRep_T, ih, ← map_mul]
    rfl

/-- A product of crossings acts from the right by the divided differences along the reversed
word. -/
theorem rightRep_prod (u : List ℕ) :
    (rightRep k m (u.map (NilAffineHecke.T k m)).prod).unop = extend k (wordOp m u.reverse) := by
  induction u with
  | nil => exact (congrArg MulOpposite.unop (map_one _)).trans (map_one _).symm
  | cons j u ih =>
    rw [List.map_cons, List.prod_cons, map_mul, MulOpposite.unop_mul, rightRep_T, ih, ← map_mul,
      List.reverse_cons, wordOp, wordOp, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]

end DividedDifference

end ComplementaryLemmas.SlTwoMultiplicity
