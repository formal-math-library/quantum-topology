/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.PositiveCone
import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Subtraction-free rational functions and their values in semifields

The rational functions in indeterminates that are quotients of two nonzero polynomials with
natural coefficients form a positive cone.  A ring map from the polynomials with natural
coefficients that sends nonzero ones to units extends to the cone, additively and
multiplicatively: this is the universal property of the semifield of subtraction-free rational
functions.  A coefficient semifield becomes such a target after adjoining a zero.

## Main definitions

* `Cluster.Farey.subtractionFree`: the positive cone of subtraction-free rational functions.
* `Cluster.Farey.sfEval`: the extension of a ring map to it.
* `Cluster.Farey.AdjoinZero`: a coefficient semifield with a zero adjoined, a semiring.
* `Cluster.Farey.semifieldValue`: the value of a subtraction-free rational function in a
  coefficient semifield.
-/

namespace Cluster.Farey

open MvPolynomial

/-- The field of rational functions over the integers in indeterminates indexed by `σ`. -/
abbrev RationalFunctions (σ : Type*) : Type _ :=
  FractionRing (MvPolynomial σ ℤ)

variable {σ : Type*}

/-- The rational function of a polynomial with natural coefficients. -/
noncomputable def ofNatPoly : MvPolynomial σ ℕ →+* RationalFunctions σ :=
  (algebraMap (MvPolynomial σ ℤ) (RationalFunctions σ)).comp
    (MvPolynomial.map (Nat.castRingHom ℤ))

/-- The embedding of polynomials with natural coefficients is injective. -/
theorem ofNatPoly_injective : Function.Injective (ofNatPoly (σ := σ)) :=
  (IsFractionRing.injective (MvPolynomial σ ℤ) (RationalFunctions σ)).comp
    (MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective)

/-- A nonzero polynomial with natural coefficients is a nonzero rational function. -/
theorem ofNatPoly_ne_zero {p : MvPolynomial σ ℕ} (hp : p ≠ 0) : ofNatPoly p ≠ 0 :=
  fun h => hp (ofNatPoly_injective (h.trans (map_zero _).symm))

/-- The sum of two polynomials with natural coefficients vanishes only if both do. -/
theorem natPoly_add_ne_zero {p q : MvPolynomial σ ℕ} (hp : p ≠ 0) : p + q ≠ 0 := by
  intro h
  refine hp (MvPolynomial.ext _ _ fun m => ?_)
  have := congrArg (coeff m) h
  rw [coeff_add, coeff_zero] at this
  rw [coeff_zero]
  omega

/-- The product of two nonzero polynomials with natural coefficients is not zero. -/
theorem natPoly_mul_ne_zero {p q : MvPolynomial σ ℕ} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  intro h
  have : ofNatPoly p * ofNatPoly q = 0 := by rw [← map_mul, h, map_zero]
  exact (mul_eq_zero.1 this).elim (ofNatPoly_ne_zero hp) (ofNatPoly_ne_zero hq)

/-- A rational function is subtraction-free when it is the quotient of two nonzero polynomials
with natural coefficients. -/
def IsSubtractionFree (f : RationalFunctions σ) : Prop :=
  ∃ p q, p ≠ 0 ∧ q ≠ 0 ∧ f * ofNatPoly q = ofNatPoly p

/-- A sum of subtraction-free rational functions is subtraction-free. -/
theorem IsSubtractionFree.add {a b : RationalFunctions σ} (ha : IsSubtractionFree a)
    (hb : IsSubtractionFree b) : IsSubtractionFree (a + b) := by
  obtain ⟨p, q, hp, hq, h⟩ := ha
  obtain ⟨r, s, hr, hs, h'⟩ := hb
  refine ⟨p * s + r * q, q * s, natPoly_add_ne_zero (natPoly_mul_ne_zero hp hs),
    natPoly_mul_ne_zero hq hs, ?_⟩
  simp only [map_add, map_mul]
  linear_combination ofNatPoly s * h + ofNatPoly q * h'

/-- A product of subtraction-free rational functions is subtraction-free. -/
theorem IsSubtractionFree.mul {a b : RationalFunctions σ} (ha : IsSubtractionFree a)
    (hb : IsSubtractionFree b) : IsSubtractionFree (a * b) := by
  obtain ⟨p, q, hp, hq, h⟩ := ha
  obtain ⟨r, s, hr, hs, h'⟩ := hb
  refine ⟨p * r, q * s, natPoly_mul_ne_zero hp hr, natPoly_mul_ne_zero hq hs, ?_⟩
  simp only [map_mul]
  linear_combination ofNatPoly r * h + a * ofNatPoly q * h'

/-- A subtraction-free rational function is not zero. -/
theorem IsSubtractionFree.ne_zero {a : RationalFunctions σ} (ha : IsSubtractionFree a) : a ≠ 0 := by
  obtain ⟨p, q, hp, hq, h⟩ := ha
  rintro rfl
  rw [zero_mul] at h
  exact ofNatPoly_ne_zero hp h.symm

/-- The inverse of a subtraction-free rational function is subtraction-free. -/
theorem IsSubtractionFree.inv {a : RationalFunctions σ} (ha : IsSubtractionFree a) :
    IsSubtractionFree a⁻¹ := by
  have ha0 := ha.ne_zero
  obtain ⟨p, q, hp, hq, h⟩ := ha
  exact ⟨q, p, hq, hp, by rw [← h, inv_mul_cancel_left₀ ha0]⟩

/-- The indeterminate as a rational function. -/
noncomputable def sfX (i : σ) : RationalFunctions σ :=
  ofNatPoly (X i)

/-- An indeterminate is subtraction-free. -/
theorem sfX_isSubtractionFree (i : σ) : IsSubtractionFree (sfX i) :=
  ⟨X i, 1, X_ne_zero i, one_ne_zero, by simp [sfX]⟩

variable {K : Type*} [CommSemiring K]

open Classical in
/-- The extension to subtraction-free rational functions of a ring map on polynomials with
natural coefficients that sends nonzero ones to units. -/
noncomputable def sfEval (θ : MvPolynomial σ ℕ →+* K) (f : RationalFunctions σ) : K :=
  if h : IsSubtractionFree f then θ h.choose * Ring.inverse (θ h.choose_spec.choose) else 0

variable {θ : MvPolynomial σ ℕ →+* K} (hθ : ∀ p, p ≠ 0 → IsUnit (θ p))
include hθ

/-- The value at a quotient is the quotient of the values. -/
theorem sfEval_eq {f : RationalFunctions σ} {p q : MvPolynomial σ ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : f * ofNatPoly q = ofNatPoly p) : sfEval θ f = θ p * Ring.inverse (θ q) := by
  have hf : IsSubtractionFree f := ⟨p, q, hp, hq, h⟩
  rw [sfEval, dif_pos hf]
  obtain ⟨hr, hs, h'⟩ := hf.choose_spec.choose_spec
  set r := hf.choose
  set s := hf.choose_spec.choose
  have e : r * q = p * s := ofNatPoly_injective <| by
    rw [map_mul, map_mul, ← h, ← h']
    ring
  have e' : θ r * θ q = θ p * θ s := by rw [← map_mul, e, map_mul]
  obtain ⟨u, hu⟩ := hθ s hs
  obtain ⟨v, hv⟩ := hθ q hq
  rw [← hu, ← hv] at e' ⊢
  rw [Ring.inverse_unit, Ring.inverse_unit]
  calc θ r * ↑u⁻¹ = θ r * ↑v * (↑u⁻¹ * ↑v⁻¹) := by
        rw [mul_comm (↑u⁻¹ : K), ← mul_assoc, Units.mul_inv_cancel_right]
    _ = θ p * ↑u * (↑u⁻¹ * ↑v⁻¹) := by rw [e']
    _ = θ p * ↑v⁻¹ := by simp [mul_assoc]

/-- The value at an indeterminate. -/
theorem sfEval_sfX (i : σ) : sfEval θ (sfX i) = θ (X i) := by
  simpa using sfEval_eq hθ (X_ne_zero i) one_ne_zero
    (show sfX i * ofNatPoly 1 = ofNatPoly (X i) by simp [sfX])

/-- The value is multiplicative. -/
theorem sfEval_mul {a b : RationalFunctions σ} (ha : IsSubtractionFree a)
    (hb : IsSubtractionFree b) : sfEval θ (a * b) = sfEval θ a * sfEval θ b := by
  obtain ⟨p, q, hp, hq, h⟩ := ha
  obtain ⟨r, s, hr, hs, h'⟩ := hb
  rw [sfEval_eq hθ hp hq h, sfEval_eq hθ hr hs h', sfEval_eq hθ (natPoly_mul_ne_zero hp hr)
    (natPoly_mul_ne_zero hq hs) (by
      simp only [map_mul]; linear_combination ofNatPoly r * h + a * ofNatPoly q * h'),
    map_mul, map_mul]
  obtain ⟨u, hu⟩ := hθ s hs
  obtain ⟨v, hv⟩ := hθ q hq
  rw [← hu, ← hv, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit]
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- The value is additive. -/
theorem sfEval_add {a b : RationalFunctions σ} (ha : IsSubtractionFree a)
    (hb : IsSubtractionFree b) : sfEval θ (a + b) = sfEval θ a + sfEval θ b := by
  obtain ⟨p, q, hp, hq, h⟩ := ha
  obtain ⟨r, s, hr, hs, h'⟩ := hb
  rw [sfEval_eq hθ hp hq h, sfEval_eq hθ hr hs h',
    sfEval_eq hθ (natPoly_add_ne_zero (q := r * q) (natPoly_mul_ne_zero hp hs)) (natPoly_mul_ne_zero hq hs) (by
      simp only [map_mul, map_add]; linear_combination ofNatPoly s * h + ofNatPoly q * h'),
    map_add, map_mul, map_mul, map_mul]
  obtain ⟨u, hu⟩ := hθ s hs
  obtain ⟨v, hv⟩ := hθ q hq
  rw [← hu, ← hv, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit]
  simp only [add_mul, mul_inv_rev, Units.val_mul]
  congr 1
  · rw [mul_assoc, Units.mul_inv_cancel_left]
  · rw [mul_assoc, mul_comm (↑u⁻¹ : K), Units.mul_inv_cancel_left]

/-- The value at one. -/
theorem sfEval_one : sfEval θ (1 : RationalFunctions σ) = 1 := by
  simpa using sfEval_eq hθ (one_ne_zero (α := MvPolynomial σ ℕ)) one_ne_zero
    (show (1 : RationalFunctions σ) * ofNatPoly 1 = ofNatPoly 1 by simp)

/-- A value is a unit. -/
theorem isUnit_sfEval {a : RationalFunctions σ} (ha : IsSubtractionFree a) :
    IsUnit (sfEval θ a) := by
  obtain ⟨p, q, hp, hq, h⟩ := ha
  rw [sfEval_eq hθ hp hq h]
  obtain ⟨u, hu⟩ := hθ q hq
  rw [← hu, Ring.inverse_unit]
  exact (hθ p hp).mul u⁻¹.isUnit

omit hθ

/-- A ring map on polynomials with natural coefficients sends nonzero ones to nonzero elements
when a ring map to the integers sends the images of all indeterminates to one. -/
theorem eval₂Hom_natPoly_ne_zero {R : Type*} [CommSemiring R] (g : σ → R) (ε : R →+* ℤ)
    (hε : ∀ i, ε (g i) = 1) {p : MvPolynomial σ ℕ} (hp : p ≠ 0) :
    eval₂Hom (Nat.castRingHom R) g p ≠ 0 := by
  intro h
  have hcomp : ε.comp (eval₂Hom (Nat.castRingHom R) g) =
      (Nat.castRingHom ℤ).comp (eval₂Hom (RingHom.id ℕ) fun _ : σ => (1 : ℕ)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) fun i => by simp [hε]
  have hval := RingHom.congr_fun hcomp p
  rw [RingHom.comp_apply, h, map_zero, RingHom.comp_apply] at hval
  have h0 : eval₂Hom (RingHom.id ℕ) (fun _ : σ => (1 : ℕ)) p = 0 := by
    simpa using hval.symm
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hp
  rw [coe_eval₂Hom, eval₂_eq] at h0
  have := Finset.sum_eq_zero_iff.1 h0 m (mem_support_iff.2 hm)
  simp at this
  exact hm this

/-- The value at the point where every indeterminate is one. -/
noncomputable def onesHom : MvPolynomial σ ℕ →+* ℚ :=
  eval₂Hom (Nat.castRingHom ℚ) fun _ => 1

/-- A nonzero polynomial with natural coefficients has a positive value at the point of ones. -/
theorem onesHom_pos {p : MvPolynomial σ ℕ} (hp : p ≠ 0) : 0 < onesHom p := by
  have hcomp : onesHom (σ := σ) =
      (Nat.castRingHom ℚ).comp (eval₂Hom (RingHom.id ℕ) fun _ : σ => (1 : ℕ)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp [onesHom]) fun i => by simp [onesHom]
  rw [hcomp, RingHom.comp_apply, Nat.coe_castRingHom]
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => hp ?_)
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coe_eval₂Hom, eval₂_eq] at h0
  by_cases hm : m ∈ p.support
  · have := Finset.sum_eq_zero_iff.1 h0 m hm
    simpa using this
  · rw [coeff_zero]
    simpa using hm

/-- The positive cone of the subtraction-free rational functions, with the value at the point
where every indeterminate is one. -/
noncomputable def subtractionFree (σ : Type*) : PositiveCone (RationalFunctions σ) where
  carrier := {f | IsSubtractionFree f}
  one_mem := ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  zero_notMem := fun h => IsSubtractionFree.ne_zero h rfl
  add_mem := IsSubtractionFree.add
  mul_mem := IsSubtractionFree.mul
  inv_mem := IsSubtractionFree.inv
  value := sfEval onesHom
  value_pos := by
    rintro a ⟨p, q, hp, hq, h⟩
    rw [sfEval_eq (fun _ h => isUnit_iff_ne_zero.2 (onesHom_pos h).ne') hp hq h,
      Ring.inverse_eq_inv]
    exact mul_pos (onesHom_pos hp) (inv_pos.2 (onesHom_pos hq))
  value_add := fun ha hb => sfEval_add (fun _ h => isUnit_iff_ne_zero.2 (onesHom_pos h).ne') ha hb
  value_mul := fun ha hb => sfEval_mul (fun _ h => isUnit_iff_ne_zero.2 (onesHom_pos h).ne') ha hb

/-- An indeterminate is in the cone, with value one. -/
theorem sfX_mem (i : σ) : sfX i ∈ subtractionFree σ ∧ (subtractionFree σ).value (sfX i) = 1 := by
  refine ⟨sfX_isSubtractionFree i, ?_⟩
  show sfEval onesHom (sfX i) = 1
  rw [sfEval_sfX (fun _ h => isUnit_iff_ne_zero.2 (onesHom_pos h).ne')]
  simp [onesHom]

section Semifield

open ClusterAlgebra

/-- A coefficient semifield with a zero adjoined. -/
def AdjoinZero (P : Type*) : Type _ :=
  Option P

variable {P : Type*} [CoefficientSemifield P]

/-- The auxiliary addition of a semifield, extended to an adjoined zero. -/
def AdjoinZero.addAux : AdjoinZero P → AdjoinZero P → AdjoinZero P
  | none, b => b
  | some a, none => some a
  | some a, some b => some (a + b)

/-- The product of a semifield, extended to an adjoined zero. -/
def AdjoinZero.mulAux : AdjoinZero P → AdjoinZero P → AdjoinZero P
  | none, _ => none
  | some _, none => none
  | some a, some b => some (a * b)

/-- The adjoined zero. -/
instance : Zero (AdjoinZero P) := ⟨none⟩

/-- The one of the semifield. -/
instance : One (AdjoinZero P) := ⟨some 1⟩

/-- The auxiliary addition, extended. -/
instance : Add (AdjoinZero P) := ⟨AdjoinZero.addAux⟩

/-- The product, extended. -/
instance : Mul (AdjoinZero P) := ⟨AdjoinZero.mulAux⟩

/-- A coefficient semifield with a zero adjoined is a commutative semiring. -/
instance : CommSemiring (AdjoinZero P) where
  add_assoc := by
    rintro (_ | a) (_ | b) (_ | c) <;> first | rfl | exact congrArg some (add_assoc a b c)
  zero_add := by rintro (_ | a) <;> rfl
  add_zero := by rintro (_ | a) <;> rfl
  nsmul := nsmulRec
  add_comm := by
    rintro (_ | a) (_ | b) <;> first | rfl | exact congrArg some (add_comm a b)
  mul_assoc := by
    rintro (_ | a) (_ | b) (_ | c) <;> first | rfl | exact congrArg some (mul_assoc a b c)
  one_mul := by rintro (_ | a) <;> first | rfl | exact congrArg some (one_mul a)
  mul_one := by rintro (_ | a) <;> first | rfl | exact congrArg some (mul_one a)
  left_distrib := by
    rintro (_ | a) (_ | b) (_ | c) <;> first | rfl |
      exact congrArg some (by
        rw [mul_comm a, CoefficientSemifield.add_mul, mul_comm b, mul_comm c])
  right_distrib := by
    rintro (_ | a) (_ | b) (_ | c) <;> first | rfl |
      exact congrArg some (CoefficientSemifield.add_mul a b c)
  zero_mul := fun _ => rfl
  mul_zero := by rintro (_ | a) <;> rfl
  mul_comm := by
    rintro (_ | a) (_ | b) <;> first | rfl | exact congrArg some (mul_comm a b)

/-- An element of the semifield in the semiring. -/
def AdjoinZero.mk (a : P) : AdjoinZero P :=
  some a

/-- An element other than zero is a unit. -/
theorem AdjoinZero.isUnit_of_ne_zero {a : AdjoinZero P} (h : a ≠ 0) : IsUnit a := by
  cases a with
  | none => exact absurd rfl h
  | some a => exact IsUnit.of_mul_eq_one (AdjoinZero.mk a⁻¹) (congrArg some (mul_inv_cancel a))

instance : Nontrivial (AdjoinZero P) :=
  ⟨⟨none, some 1, fun h => nomatch h⟩⟩

/-- A product other than zero. -/
theorem AdjoinZero.mul_ne_zero {a b : AdjoinZero P} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  ((AdjoinZero.isUnit_of_ne_zero ha).mul (AdjoinZero.isUnit_of_ne_zero hb)).ne_zero

/-- The ring map that sends each indeterminate to an element of the semifield. -/
noncomputable def semifieldHom (g : σ → P) : MvPolynomial σ ℕ →+* AdjoinZero P :=
  eval₂Hom (Nat.castRingHom _) fun i => AdjoinZero.mk (g i)

/-- A nonzero polynomial with natural coefficients has a value in the semifield. -/
theorem isUnit_semifieldHom (g : σ → P) {p : MvPolynomial σ ℕ} (hp : p ≠ 0) :
    IsUnit (semifieldHom g p) := by
  have hsum : ∀ a b : AdjoinZero P, a ≠ 0 → a + b ≠ 0 := by
    rintro (_ | a) (_ | b) h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact fun h' => nomatch h'
    · exact fun h' => nomatch h'
  refine AdjoinZero.isUnit_of_ne_zero ?_
  induction p using MvPolynomial.monomial_add_induction_on with
  | C a =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun ha : a = 0 => hp (by simp [ha]))
    rw [semifieldHom, coe_eval₂Hom, eval₂_C, Nat.coe_castRingHom, Nat.cast_succ]
    rw [add_comm]
    exact hsum _ _ one_ne_zero
  | monomial_add m a p hm ha ih =>
    rw [map_add]
    refine hsum _ _ ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    rw [semifieldHom, coe_eval₂Hom, eval₂_monomial, Nat.coe_castRingHom]
    refine AdjoinZero.mul_ne_zero (by rw [Nat.cast_succ, add_comm]; exact hsum _ _ one_ne_zero) ?_
    refine Finset.prod_induction _ (fun a : AdjoinZero P => a ≠ 0)
      (fun _ _ => AdjoinZero.mul_ne_zero) one_ne_zero fun i _ => ?_
    exact ((AdjoinZero.isUnit_of_ne_zero
      (a := AdjoinZero.mk (g i)) fun h => nomatch h).pow _).ne_zero

/-- The value of a subtraction-free rational function in the semifield; one off the cone. -/
noncomputable def semifieldValue (g : σ → P) (f : RationalFunctions σ) : P :=
  (sfEval (semifieldHom g) f : AdjoinZero P).getD 1

variable (g : σ → P)

/-- The semifield value seen in the semiring. -/
theorem mk_semifieldValue {f : RationalFunctions σ} (hf : IsSubtractionFree f) :
    AdjoinZero.mk (semifieldValue g f) = sfEval (semifieldHom g) f := by
  have hu := isUnit_sfEval (θ := semifieldHom g) (fun _ hp => isUnit_semifieldHom g hp) hf
  rw [semifieldValue]
  cases he : sfEval (semifieldHom g) f with
  | none =>
    rw [he] at hu
    exact absurd hu (not_isUnit_zero (M₀ := AdjoinZero P))
  | some a => rfl

/-- The semifield value of an indeterminate. -/
theorem semifieldValue_sfX (i : σ) : semifieldValue g (sfX i) = g i := by
  rw [semifieldValue, sfEval_sfX (fun _ hp => isUnit_semifieldHom g hp), semifieldHom,
    eval₂Hom_X']
  rfl

/-- The semifield value is multiplicative. -/
theorem semifieldValue_mul {a b : RationalFunctions σ} (ha : IsSubtractionFree a)
    (hb : IsSubtractionFree b) :
    semifieldValue g (a * b) = semifieldValue g a * semifieldValue g b := by
  have : AdjoinZero.mk (semifieldValue g (a * b)) =
      AdjoinZero.mk (semifieldValue g a) * AdjoinZero.mk (semifieldValue g b) := by
    rw [mk_semifieldValue g ha, mk_semifieldValue g hb,
      mk_semifieldValue g (ha.mul hb),
      sfEval_mul (fun _ hp => isUnit_semifieldHom g hp) ha hb]
  exact Option.some_injective _ this

/-- The semifield value of a sum is the auxiliary sum of the values. -/
theorem semifieldValue_add {a b : RationalFunctions σ} (ha : IsSubtractionFree a)
    (hb : IsSubtractionFree b) :
    semifieldValue g (a + b) = semifieldValue g a + semifieldValue g b := by
  have : AdjoinZero.mk (semifieldValue g (a + b)) =
      AdjoinZero.mk (semifieldValue g a) + AdjoinZero.mk (semifieldValue g b) := by
    rw [mk_semifieldValue g ha, mk_semifieldValue g hb,
      mk_semifieldValue g (ha.add hb),
      sfEval_add (fun _ hp => isUnit_semifieldHom g hp) ha hb]
  exact Option.some_injective _ this

end Semifield

end Cluster.Farey
