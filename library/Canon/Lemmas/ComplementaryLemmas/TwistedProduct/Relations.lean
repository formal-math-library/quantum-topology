/-
The relations between the actions on a twisted product of D-modules on a group.
-/
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Two commuting D-module structures on a twisted product

Let `G` be an affine group scheme with functions `A`.  On the product of two copies of `G`, with
points `s` and `t`, there are the coordinates `s` and `s t`, and with them two commuting families of
operators: functions and translations of the first coordinate, and functions and translations of
the second one.  This file checks the relations for operators in any algebra `B` on which two
copies of the functions and of the translations act and commute.

## Main results

All names are in `ComplementaryLemmas.TwistedProduct`.

* `IsTranslationFrame`: what has to be known of the fields of left and right translations and of the
  coaction on the Lie algebra; `IsTranslationFrame.of_isCocomm` for commutative groups.
* `isAction_first`, `isAction_second`: the relations in each of the two families.
* `commute_leftFirst_both`, `commute_rightFirst_both`, `commute_leftFirst_twisted`,
  `commute_rightFirst_twisted`: the families commute.
* `isAction_dagger`: left translations of `s` may replace those of `s t` with `s` fixed.

Functions of `s t` act through the comultiplication alone, without the antipode.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.TwistedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A]
  {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The fields `L` of left and `R` of right translations on a group `G` with functions `A`, and
the coaction `coad` of `G` on a Lie algebra `g` over that of `G`, `x ↦ (s ↦ Ad s x)`. -/
structure IsTranslationFrame (L R : g →ₗ⁅k⁆ Derivation k A A) (coad : g →ₗ[k] A ⊗[k] g) :
    Prop where
  /-- Left translations commute with right ones. -/
  comul_left (x : g) (f : A) :
    comul (R := k) (L x f) = (L x : A →ₗ[k] A).rTensor A (comul f)
  /-- Right translations commute with left ones. -/
  comul_right (x : g) (f : A) :
    comul (R := k) (R x f) = (R x : A →ₗ[k] A).lTensor A (comul f)
  /-- The unit of `G` acts by the identity. -/
  counit_coad (x : g) : TensorProduct.lid k g ((counit : A →ₗ[k] k).rTensor g (coad x)) = x
  /-- `Ad (s t) x = Ad s (Ad t x)`. -/
  comul_coad (x : g) : (comul : A →ₗ[k] A ⊗[k] A).rTensor g (coad x) =
    (TensorProduct.comm k A A).toLinearMap.rTensor g
      ((TensorProduct.assoc k A A g).symm (coad.lTensor A (coad x)))
  /-- `G` acts by automorphisms of the Lie algebra. -/
  coad_lie (x y : g) : coad ⁅x, y⁆ = ⁅coad x, coad y⁆
  /-- A right translation is the left translation by a conjugate. -/
  right_eq (x : g) : R x = -(L : g →ₗ[k] Derivation k A A).liftBaseChange A (coad x)
  /-- The derivative of the coaction at the unit is the bracket. -/
  counit_left_coad (x y : g) :
    TensorProduct.lid k g (((counit : A →ₗ[k] k) ∘ₗ (L x : A →ₗ[k] A)).rTensor g (coad y)) =
      -⁅x, y⁆

namespace IsTranslationFrame

variable {L R : g →ₗ⁅k⁆ Derivation k A A} {coad : g →ₗ[k] A ⊗[k] g}
  (h : IsTranslationFrame L R coad) {B : Type*} [Ring B] [Algebra k B]

/-- The derivative at the unit along the left translations, as a form with values in `B`. -/
def form (L : g →ₗ⁅k⁆ Derivation k A A) (B : Type*) [Ring B] [Algebra k B] (x : g) :
    WithConv (A →ₗ[k] B) :=
  toConv (Algebra.linearMap k B ∘ₗ (counit : A →ₗ[k] k) ∘ₗ (L x : A →ₗ[k] A))

include h

/-- The two derivatives at the unit differ by a sign. -/
theorem counit_right (x : g) (f : A) : counit (R := k) (R x f) = -counit (R := k) (L x f) := by
  have key : ∀ t : A ⊗[k] g, counit (R := k)
      ((L : g →ₗ[k] Derivation k A A).liftBaseChange A t f) =
      counit (R := k) (L (TensorProduct.lid k g ((counit : A →ₗ[k] k).rTensor g t)) f) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, Derivation.add_apply, hs, ht]
    | tmul a y => simp
  rw [h.right_eq, Derivation.neg_apply, map_neg, key, h.counit_coad]

/-- A form composed with a left translation. -/
theorem comp_left (x : g) (F : A →ₗ[k] B) :
    toConv (F ∘ₗ (L x : A →ₗ[k] A)) = form L B x * toConv F := by
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  have e : L x f = TensorProduct.lid k A ((counit : A →ₗ[k] k).rTensor A (comul (L x f))) := by
    rw [rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul]
  change F (L x f) = (form L B x * toConv F) f
  rw [LinearMap.convMul_apply, e, h.comul_left]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b => simp [form, ← Algebra.smul_def]

/-- A form composed with a right translation. -/
theorem comp_right (x : g) (F : A →ₗ[k] B) :
    toConv (F ∘ₗ (R x : A →ₗ[k] A)) = -(toConv F * form L B x) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  have e : R x f = TensorProduct.rid k A ((counit : A →ₗ[k] k).lTensor A (comul (R x f))) := by
    rw [lTensor_counit_comul, _root_.TensorProduct.rid_tmul, one_smul]
  change F (R x f) = -(toConv F * form L B x) f
  rw [LinearMap.convMul_apply, e, h.comul_right]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, neg_add]
  | tmul a b =>
    simp [form, h.counit_right, ← Algebra.commutes (counit (R := k) (L x b)) (F a),
      ← Algebra.smul_def]

omit h in
/-- A derivation of a convolution product. -/
theorem derivation_comp_mul (D : Derivation k A A) (P Q : WithConv (A →ₗ[k] A)) :
    toConv ((D : A →ₗ[k] A) ∘ₗ (P * Q).ofConv) =
      toConv ((D : A →ₗ[k] A) ∘ₗ P.ofConv) * Q + P * toConv ((D : A →ₗ[k] A) ∘ₗ Q.ofConv) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  change D ((P * Q) f) = (toConv ((D : A →ₗ[k] A) ∘ₗ P.ofConv) * Q) f +
    (P * toConv ((D : A →ₗ[k] A) ∘ₗ Q.ofConv)) f
  simp only [LinearMap.convMul_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]; abel
  | tmul a b => simp [mul_comm, add_comm]

omit h in
/-- A derivation kills the unit of the convolution product. -/
theorem derivation_comp_one (D : Derivation k A A) :
    toConv ((D : A →ₗ[k] A) ∘ₗ (1 : WithConv (A →ₗ[k] A)).ofConv) = 0 :=
  WithConv.ofConv_injective (LinearMap.ext fun _ => D.map_algebraMap _)

/-- Inversion exchanges left and right translations. -/
theorem left_antipode (x : g) (f : A) : L x (antipode k f) = antipode k (R x f) := by
  have h1 := derivation_comp_mul (L x) (toConv LinearMap.id) (toConv (antipode k))
  rw [LinearMap.id_mul_antipode, derivation_comp_one, ofConv_toConv, LinearMap.comp_id,
    ← LinearMap.id_comp (L x : A →ₗ[k] A), h.comp_left, mul_assoc, LinearMap.id_mul_antipode,
    mul_one, LinearMap.id_comp] at h1
  have h2 := congrArg (toConv (antipode k (A := A)) * ·) h1
  simp only [mul_zero, mul_add, ← mul_assoc, LinearMap.antipode_mul_id, one_mul] at h2
  have h3 := h.comp_right x (antipode k (A := A))
  have h4 : toConv ((L x : A →ₗ[k] A) ∘ₗ antipode k) = toConv (antipode k ∘ₗ (R x : A →ₗ[k] A)) := by
    rw [h3]
    exact (neg_eq_of_add_eq_zero_right h2.symm).symm
  exact congrArg (fun F : WithConv (A →ₗ[k] A) => F f) h4

/-- Inversion exchanges right and left translations. -/
theorem right_antipode (x : g) (f : A) : R x (antipode k f) = antipode k (L x f) := by
  have h1 := derivation_comp_mul (R x) (toConv (antipode k)) (toConv LinearMap.id)
  rw [LinearMap.antipode_mul_id, derivation_comp_one, ofConv_toConv, ofConv_toConv,
    LinearMap.comp_id, ← LinearMap.id_comp (R x : A →ₗ[k] A), h.comp_right, mul_neg, ← mul_assoc,
    LinearMap.antipode_mul_id, one_mul, LinearMap.id_comp] at h1
  have h2 := congrArg (· * toConv (antipode k (A := A))) h1
  simp only [zero_mul, add_mul, neg_mul, mul_assoc, LinearMap.id_mul_antipode, mul_one] at h2
  have h3 := h.comp_left x (antipode k (A := A))
  have h4 : toConv ((R x : A →ₗ[k] A) ∘ₗ antipode k) = toConv (antipode k ∘ₗ (L x : A →ₗ[k] A)) := by
    rw [h3]
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h2.symm)
  exact congrArg (fun F : WithConv (A →ₗ[k] A) => F f) h4

/-- Coassociativity, evaluated: `∑ T (f'', f', x) = ∑ T (f, coad x)` over `coad x = ∑ f ⊗ x`. -/
theorem apply_comul_coad {V : Type*} [AddCommGroup V] [Module k V]
    (T : A →ₗ[k] A ⊗[k] g →ₗ[k] V) (x : g) :
    TensorProduct.lift T (TensorProduct.assoc k A A g
      ((TensorProduct.comm k A A).toLinearMap.rTensor g
        ((comul : A →ₗ[k] A ⊗[k] A).rTensor g (coad x)))) =
      TensorProduct.lift (T.compl₂ coad) (coad x) := by
  rw [h.comul_coad]
  induction coad x using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f y =>
    simp only [LinearMap.lTensor_tmul, lift.tmul, LinearMap.compl₂_apply]
    induction coad y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
    | tmul f' y' => simp

/-- A left translation through the comultiplication. -/
theorem left_eq_comul (x : g) (f : A) : L x f = TensorProduct.lid k A
    (((counit : A →ₗ[k] k) ∘ₗ (L x : A →ₗ[k] A)).rTensor A (comul f)) := by
  rw [LinearMap.rTensor_comp_apply, ← h.comul_left, rTensor_counit_comul,
    _root_.TensorProduct.lid_tmul, one_smul]

/-- A right translation through the comultiplication. -/
theorem right_eq_comul (x : g) (f : A) : R x f = -TensorProduct.rid k A
    (((counit : A →ₗ[k] k) ∘ₗ (L x : A →ₗ[k] A)).lTensor A (comul f)) := by
  have e : (counit : A →ₗ[k] k) ∘ₗ (L x : A →ₗ[k] A) =
      -((counit : A →ₗ[k] k) ∘ₗ (R x : A →ₗ[k] A)) :=
    LinearMap.ext fun f => by simp [h.counit_right]
  rw [e, LinearMap.lTensor_neg, LinearMap.neg_apply, map_neg, neg_neg,
    LinearMap.lTensor_comp_apply, ← h.comul_right, lTensor_counit_comul,
    _root_.TensorProduct.rid_tmul, one_smul]

/-- The derivative of the coaction along left translations: `L x (s ↦ Ad s y) = -[x, Ad s y]`. -/
theorem left_coad (x y : g) : (L x : A →ₗ[k] A).rTensor g (coad y) =
    -((LieAlgebra.ad k g x : g →ₗ[k] g).lTensor A (coad y)) := by
  have key := h.apply_comul_coad ((TensorProduct.mk k A g).compl₂ (TensorProduct.lid k g ∘ₗ
    ((counit : A →ₗ[k] k) ∘ₗ (L x : A →ₗ[k] A)).rTensor g)) y
  have e1 : ∀ t : A ⊗[k] g, TensorProduct.lift ((TensorProduct.mk k A g).compl₂
      (TensorProduct.lid k g ∘ₗ ((counit : A →ₗ[k] k) ∘ₗ (L x : A →ₗ[k] A)).rTensor g))
      (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
        ((comul : A →ₗ[k] A ⊗[k] A).rTensor g t))) = (L x : A →ₗ[k] A).rTensor g t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f z =>
      simp only [LinearMap.rTensor_tmul, Derivation.coeFn_coe]
      rw [h.left_eq_comul]
      induction comul (R := k) f using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, add_tmul, hs, ht]
      | tmul a b => simp [smul_tmul']
  have e2 : ∀ t : A ⊗[k] g, TensorProduct.lift (((TensorProduct.mk k A g).compl₂
      (TensorProduct.lid k g ∘ₗ ((counit : A →ₗ[k] k) ∘ₗ (L x : A →ₗ[k] A)).rTensor g)).compl₂
        coad) t = -((LieAlgebra.ad k g x : g →ₗ[k] g).lTensor A t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, neg_add]
    | tmul f z =>
      simp only [lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        h.counit_left_coad, mk_apply, tmul_neg, LinearMap.lTensor_tmul, LieAlgebra.ad_apply]
  rw [← e1, key, e2]

/-- The derivative of the coaction along right translations: `R x (s ↦ Ad s y) = Ad s [x, y]`. -/
theorem right_coad (x y : g) : (R x : A →ₗ[k] A).rTensor g (coad y) = coad ⁅x, y⁆ := by
  let ℓ : A →ₗ[k] k := (counit : A →ₗ[k] k) ∘ₗ (L x : A →ₗ[k] A)
  have key := h.apply_comul_coad (ℓ.smulRight (LinearMap.id : A ⊗[k] g →ₗ[k] A ⊗[k] g)) y
  have e1 : ∀ t : A ⊗[k] g, TensorProduct.lift (ℓ.smulRight LinearMap.id)
      (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
        ((comul : A →ₗ[k] A ⊗[k] A).rTensor g t))) = -(R x : A →ₗ[k] A).rTensor g t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, neg_add]
    | tmul f z =>
      simp only [LinearMap.rTensor_tmul, Derivation.coeFn_coe]
      rw [h.right_eq_comul, neg_tmul, neg_neg]
      induction comul (R := k) f using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, add_tmul, hs, ht]
      | tmul a b => simp [ℓ, smul_tmul']
  have e2 : ∀ t : A ⊗[k] g, TensorProduct.lift ((ℓ.smulRight LinearMap.id).compl₂ coad) t =
      coad (TensorProduct.lid k g (ℓ.rTensor g t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f z => simp
  rw [e1, e2, h.counit_left_coad, map_neg, neg_inj] at key
  exact key

/-- The left translation is, up to sign, the right translation by the inverse conjugate. -/
theorem left_eq (x : g) : L x = -(R : g →ₗ[k] Derivation k A A).liftBaseChange A
    ((antipode k (A := A)).rTensor g (coad x)) := by
  let T : A →ₗ[k] A ⊗[k] g →ₗ[k] Derivation k A A :=
    ((Algebra.lsmul k k (Derivation k A A)).toLinearMap ∘ₗ antipode k).compl₂
      (((L : g →ₗ[k] Derivation k A A).liftBaseChange A).restrictScalars k)
  have key := h.apply_comul_coad T x
  have e1 : ∀ t : A ⊗[k] g, TensorProduct.lift T
      (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
        ((comul : A →ₗ[k] A ⊗[k] A).rTensor g t))) =
      L (TensorProduct.lid k g ((counit : A →ₗ[k] k).rTensor g t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f z =>
      have e : ∀ c : A ⊗[k] A, TensorProduct.lift T
          (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
            (c ⊗ₜ[k] z))) = LinearMap.mul' k A ((antipode k).lTensor A c) • L z := by
        intro c
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [map_add, add_tmul, add_smul, hs, ht]
        | tmul a b => simp [T, smul_smul, mul_comm]
      rw [LinearMap.rTensor_tmul, e, mul_antipode_lTensor_comul_apply]
      simp
  have e2 : ∀ t : A ⊗[k] g, TensorProduct.lift (T.compl₂ coad) t =
      -(R : g →ₗ[k] Derivation k A A).liftBaseChange A ((antipode k (A := A)).rTensor g t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, neg_add]
    | tmul f z => simp [T, h.right_eq z]
  rw [← e2, ← key, e1, h.counit_coad]

end IsTranslationFrame

/-- The translations of a commutative group: left and right ones are opposite and the coaction is
trivial. -/
theorem IsTranslationFrame.of_isCocomm [IsCocomm k A] [IsLieAbelian g]
    {L R : g →ₗ⁅k⁆ Derivation k A A} {coad : g →ₗ[k] A ⊗[k] g} (hL : ∀ x, L x = -R x)
    (hR : ∀ x f, comul (R := k) (R x f) = (R x : A →ₗ[k] A).lTensor A (comul f))
    (hcoad : ∀ x, coad x = 1 ⊗ₜ x) : IsTranslationFrame L R coad where
  comul_left x f := by
    have e : ∀ c : A ⊗[k] A, (R x : A →ₗ[k] A).rTensor A (TensorProduct.comm k A A c) =
        TensorProduct.comm k A A ((R x : A →ₗ[k] A).lTensor A c) := fun c => by
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a b => simp
    rw [hL, Derivation.neg_apply, map_neg, Derivation.coe_neg_linearMap, LinearMap.rTensor_neg,
      LinearMap.neg_apply, neg_inj, ← comm_comul k (R x f), hR, ← e, comm_comul]
  comul_right := hR
  counit_coad x := by simp [hcoad]
  comul_coad x := by simp [hcoad, Algebra.TensorProduct.one_def]
  coad_lie x y := by simp [hcoad, trivial_lie_zero]
  right_eq x := by simp [hcoad, hL]
  counit_left_coad x y := by simp [hcoad, trivial_lie_zero]

section Action

variable (L R : g →ₗ⁅k⁆ Derivation k A A) (coad : g →ₗ[k] A ⊗[k] g) {B : Type*} [Ring B]
  [Algebra k B]

/-- The map `f ⊗ y ↦ m f · l y`. -/
def prodMap (m : A →ₗ[k] B) (l : g →ₗ[k] B) : A ⊗[k] g →ₗ[k] B :=
  LinearMap.mul' k B ∘ₗ TensorProduct.map m l

/-- The map `prodMap` on a pure tensor. -/
@[simp]
theorem prodMap_tmul (m : A →ₗ[k] B) (l : g →ₗ[k] B) (f : A) (y : g) :
    prodMap m l (f ⊗ₜ y) = m f * l y := rfl

/-- The relations of a D-module on a group, in an algebra `B`: functions act by `m`, left and right
translations by `l` and `r`. -/
structure IsAction (m : A →ₐ[k] B) (l r : g →ₗ⁅k⁆ B) : Prop where
  commute (x y : g) : Commute (l x) (r y)
  lie_left (x : g) (f : A) : ⁅l x, m f⁆ = m (L x f)
  lie_right (x : g) (f : A) : ⁅r x, m f⁆ = m (R x f)
  right_eq (x : g) : r x = -prodMap m.toLinearMap (l : g →ₗ[k] B) (coad x)

variable {L R coad}

/-- Commuting actions of functions and of a Lie algebra give an action of the Lie algebra of
functions with values in it. -/
theorem lie_prodMap {m : A →ₐ[k] B} {ρ : g →ₗ⁅k⁆ B}
    (hm : ∀ f y, Commute (m f) (ρ y)) (s t : A ⊗[k] g) :
    ⁅prodMap m.toLinearMap (ρ : g →ₗ[k] B) s, prodMap m.toLinearMap (ρ : g →ₗ[k] B) t⁆ =
      prodMap m.toLinearMap (ρ : g →ₗ[k] B) ⁅s, t⁆ := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, add_lie, hs, hs']
  | tmul a x =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, lie_add, ht, ht']
    | tmul b y =>
      simp only [prodMap_tmul, LieAlgebra.ExtendScalars.bracket_tmul, AlgHom.toLinearMap_apply,
        LieHom.coe_toLinearMap, LieHom.map_lie, Ring.lie_def, map_mul]
      rw [(hm b x).symm.mul_mul_mul_comm, (hm a y).symm.mul_mul_mul_comm, ← map_mul m b a,
        mul_comm b a, map_mul, mul_sub]

section Twisted

variable (h : IsTranslationFrame L R coad) {m : A →ₐ[k] B} {l r ρ : g →ₗ⁅k⁆ B}
  (hD : IsAction L R coad m l r) (hm : ∀ f y, Commute (m f) (ρ y))
  (hl : ∀ x y, Commute (l x) (ρ y)) (hr : ∀ x y, Commute (r x) (ρ y))

/-- Functions acting through the inverse of the group. -/
def inverse (m : A →ₐ[k] B) : A →ₐ[k] B := m.comp (antipodeAlgHom k A)

include h hD hl in
/-- Left translations and a twisted action. -/
theorem lie_left_prodMap (x : g) (t : A ⊗[k] g) :
    ⁅l x, prodMap (inverse m).toLinearMap (ρ : g →ₗ[k] B) t⁆ =
      prodMap (inverse m).toLinearMap (ρ : g →ₗ[k] B) ((R x : A →ₗ[k] A).rTensor g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, lie_add, hs, ht]
  | tmul f y =>
    have e := hD.lie_left x (antipode k f)
    rw [h.left_antipode, Ring.lie_def] at e
    change l x * (m (antipode k f) * ρ y) - m (antipode k f) * ρ y * l x =
      m (antipode k (R x f)) * ρ y
    rw [← e, sub_mul, mul_assoc, mul_assoc, mul_assoc, (hl x y).eq]

include h hD hr in
/-- Right translations and a twisted action. -/
theorem lie_right_prodMap (x : g) (t : A ⊗[k] g) :
    ⁅r x, prodMap (inverse m).toLinearMap (ρ : g →ₗ[k] B) t⁆ =
      prodMap (inverse m).toLinearMap (ρ : g →ₗ[k] B) ((L x : A →ₗ[k] A).rTensor g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, lie_add, hs, ht]
  | tmul f y =>
    have e := hD.lie_right x (antipode k f)
    rw [h.right_antipode, Ring.lie_def] at e
    change r x * (m (antipode k f) * ρ y) - m (antipode k f) * ρ y * r x =
      m (antipode k (L x f)) * ρ y
    rw [← e, sub_mul, mul_assoc, mul_assoc, mul_assoc, (hr x y).eq]

include hm in
/-- The second Lie algebra and a twisted action. -/
theorem lie_prodMap_ad (x : g) (t : A ⊗[k] g) :
    ⁅ρ x, prodMap (inverse m).toLinearMap (ρ : g →ₗ[k] B) t⁆ =
      prodMap (inverse m).toLinearMap (ρ : g →ₗ[k] B)
        ((LieAlgebra.ad k g x : g →ₗ[k] g).lTensor A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, lie_add, hs, ht]
  | tmul f y =>
    change ρ x * (m (antipode k f) * ρ y) - m (antipode k f) * ρ y * ρ x =
      m (antipode k f) * ρ ⁅x, y⁆
    rw [LieHom.map_lie, Ring.lie_def, mul_sub, ← mul_assoc, ← (hm _ x).eq, mul_assoc, mul_assoc]

include h hm in
/-- The twisted action: `g` acts by `x ↦ (s ↦ ρ (Ad s⁻¹ x))`. -/
def twisted : g →ₗ⁅k⁆ B where
  __ := prodMap (inverse m).toLinearMap (ρ : g →ₗ[k] B) ∘ₗ coad
  map_lie' {x y} := by
    change prodMap _ _ (coad ⁅x, y⁆) = ⁅prodMap _ _ (coad x), prodMap _ _ (coad y)⁆
    rw [lie_prodMap (m := inverse m) (fun f y => hm _ y), h.coad_lie]

/-- The twisted action through the coaction. -/
theorem twisted_apply (x : g) : twisted h hm x =
    prodMap (inverse m).toLinearMap (ρ : g →ₗ[k] B) (coad x) := rfl

include hD hl in
/-- Left translations and the twisted action. -/
theorem lie_left_twisted (x y : g) : ⁅l x, twisted h hm y⁆ = twisted h hm ⁅x, y⁆ := by
  rw [twisted_apply, lie_left_prodMap h hD hl, h.right_coad, twisted_apply]

include hD hr in
/-- The diagonal right translations commute with the twisted action. -/
theorem lie_right_twisted (x y : g) : ⁅r x + ρ x, twisted h hm y⁆ = 0 := by
  rw [twisted_apply, add_lie, lie_right_prodMap h hD hr, lie_prodMap_ad hm, h.left_coad, map_neg,
    neg_add_cancel]

/-- Functions commute with the twisted action. -/
theorem commute_twisted (f : A) (x : g) : Commute (m f) (twisted h hm x) := by
  rw [twisted_apply]
  induction coad x using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add]; exact hs.add_right ht
  | tmul a y => exact ((Commute.all f _).map m).mul_right (hm f y)

include h in
/-- The twisted action, untwisted. -/
theorem prodMap_twisted (x : g) :
    prodMap m.toLinearMap (twisted h hm : g →ₗ[k] B) (coad x) = ρ x := by
  let T : A →ₗ[k] A ⊗[k] g →ₗ[k] B := (LinearMap.mul k B ∘ₗ m.toLinearMap).compl₂
    (prodMap (inverse m).toLinearMap (ρ : g →ₗ[k] B))
  have key := h.apply_comul_coad T x
  have e1 : ∀ t : A ⊗[k] g, TensorProduct.lift T
      (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
        ((comul : A →ₗ[k] A ⊗[k] A).rTensor g t))) =
      ρ (TensorProduct.lid k g ((counit : A →ₗ[k] k).rTensor g t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f z =>
      have e : ∀ c : A ⊗[k] A, TensorProduct.lift T
          (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
            (c ⊗ₜ[k] z))) = m (LinearMap.mul' k A ((antipode k).rTensor A c)) * ρ z := by
        intro c
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [map_add, add_tmul, add_mul, hs, ht]
        | tmul a b =>
          change m b * (m (antipode k a) * ρ z) = m (antipode k a * b) * ρ z
          rw [← mul_assoc, ← map_mul, mul_comm b]
      rw [LinearMap.rTensor_tmul, e, mul_antipode_rTensor_comul_apply]
      simp [← Algebra.smul_def]
  have e2 : ∀ t : A ⊗[k] g, TensorProduct.lift (T.compl₂ coad) t =
      prodMap m.toLinearMap (twisted h hm : g →ₗ[k] B) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f z => rfl
  rw [← e2, ← key, e1, h.counit_coad]

include hD hl in
/-- Left translations on the first factor of a twisted product: they move the first point `s` and
keep the second one `s t` fixed. -/
def leftFirst : g →ₗ⁅k⁆ B where
  __ := (l : g →ₗ[k] B) - (twisted h hm : g →ₗ[k] B)
  map_lie' {x y} := by
    change l ⁅x, y⁆ - twisted h hm ⁅x, y⁆ =
      ⁅l x - twisted h hm x, l y - twisted h hm y⁆
    rw [lie_sub, sub_lie, sub_lie, ← LieHom.map_lie, ← LieHom.map_lie, lie_left_twisted h hD hm hl,
      ← lie_skew (twisted h hm x), lie_left_twisted h hD hm hl, ← lie_skew y x,
      map_neg (twisted h hm)]
    abel

/-- The diagonal right translations. -/
def rightFirst (hr : ∀ x y, Commute (r x) (ρ y)) : g →ₗ⁅k⁆ B where
  __ := (r : g →ₗ[k] B) + (ρ : g →ₗ[k] B)
  map_lie' {x y} := by
    change r ⁅x, y⁆ + ρ ⁅x, y⁆ = ⁅r x + ρ x, r y + ρ y⁆
    rw [lie_add, add_lie, add_lie, ← LieHom.map_lie, ← LieHom.map_lie, (hr x y).lie_eq,
      (hr y x).symm.lie_eq, add_zero, zero_add]

include hD hl hr in
/-- **The first factor**: functions of the first point and the two translations above satisfy the
relations of a D-module on the group. -/
theorem isAction_first : IsAction L R coad m (leftFirst h hD hm hl) (rightFirst hr) where
  commute x y := by
    have e : ⁅l x - twisted h hm x, r y + ρ y⁆ = 0 := by
      rw [sub_lie, ← lie_skew (twisted h hm x), lie_right_twisted h hD hm hr, lie_add,
        (hD.commute x y).lie_eq, (hl x y).lie_eq, add_zero, neg_zero, sub_zero]
    exact commute_iff_lie_eq.2 e
  lie_left x f := by
    change ⁅l x - twisted h hm x, m f⁆ = m (L x f)
    rw [sub_lie, hD.lie_left, (commute_twisted h hm f x).symm.lie_eq, sub_zero]
  lie_right x f := by
    change ⁅r x + ρ x, m f⁆ = m (R x f)
    rw [add_lie, hD.lie_right, (hm f x).symm.lie_eq, add_zero]
  right_eq x := by
    have e : prodMap m.toLinearMap (leftFirst h hD hm hl : g →ₗ[k] B) =
        prodMap m.toLinearMap (l : g →ₗ[k] B) -
          prodMap m.toLinearMap (twisted h hm : g →ₗ[k] B) :=
      TensorProduct.ext' fun f y => mul_sub (m f) (l y) (twisted h hm y)
    change r x + ρ x = _
    rw [e, LinearMap.sub_apply, prodMap_twisted, hD.right_eq, neg_sub, sub_eq_neg_add]

include hD hl in
/-- The twisted action commutes with the left translations of the first factor. -/
theorem commute_leftFirst_twisted (x y : g) :
    Commute (leftFirst h hD hm hl x) (twisted h hm y) := by
  have e : ⁅l x - twisted h hm x, twisted h hm y⁆ = 0 := by
    rw [sub_lie, lie_left_twisted h hD hm hl, ← LieHom.map_lie, sub_self]
  exact commute_iff_lie_eq.2 e

include hD hr in
/-- The twisted action commutes with the diagonal right translations. -/
theorem commute_rightFirst_twisted (x y : g) : Commute (rightFirst hr x) (twisted h hm y) :=
  commute_iff_lie_eq.2 (lie_right_twisted h hD hm hr x y)

end Twisted

section Product

variable (h : IsTranslationFrame L R coad) {m₁ m₂ : A →ₐ[k] B} {l₁ r₁ l₂ r₂ : g →ₗ⁅k⁆ B}
  (h₁ : IsAction L R coad m₁ l₁ r₁) (h₂ : IsAction L R coad m₂ l₂ r₂)
  (hm : ∀ f f', Commute (m₁ f) (m₂ f'))

/-- Functions of the product `s t` of two points: `f` acts by `∑ m₁ f' · m₂ f''`. -/
def both : A →ₐ[k] B :=
  (Algebra.TensorProduct.lift m₁ m₂ hm).comp (Bialgebra.comulAlgHom k A)

/-- Functions of the product are the convolution of the two actions. -/
theorem toConv_both : toConv (both hm).toLinearMap =
    toConv m₁.toLinearMap * toConv m₂.toLinearMap := by
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  change both hm f = (toConv m₁.toLinearMap * toConv m₂.toLinearMap) f
  rw [LinearMap.convMul_apply]
  change Algebra.TensorProduct.lift m₁ m₂ hm (comul f) = _
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b => simp

/-- A commutator with a convolution product. -/
theorem lie_convMul (b : B) (P Q P' Q' : WithConv (A →ₗ[k] B)) (hP : ∀ f, ⁅b, P f⁆ = P' f)
    (hQ : ∀ f, ⁅b, Q f⁆ = Q' f) (f : A) : ⁅b, (P * Q) f⁆ = (P' * Q) f + (P * Q') f := by
  simp only [LinearMap.convMul_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, lie_add, hs, ht]; abel
  | tmul a c =>
    change ⁅b, P a * Q c⁆ = P' a * Q c + P a * Q' c
    rw [← hP, ← hQ, Ring.lie_def, Ring.lie_def, Ring.lie_def, sub_mul, mul_sub]
    simp only [mul_assoc]
    abel

include h in
/-- Left translations of the first point are left translations of the product. -/
theorem lie_both_left {b : B} {x : g} (hb₁ : ∀ f, ⁅b, m₁ f⁆ = m₁ (L x f))
    (hb₂ : ∀ f, Commute b (m₂ f)) (f : A) : ⁅b, both hm f⁆ = both hm (L x f) := by
  have e := lie_convMul b (toConv m₁.toLinearMap) (toConv m₂.toLinearMap)
    (toConv (m₁.toLinearMap ∘ₗ (L x : A →ₗ[k] A))) 0 hb₁ (fun f => (hb₂ f).lie_eq) f
  rw [mul_zero, h.comp_left, mul_assoc, ← toConv_both hm, ← h.comp_left] at e
  exact e.trans (add_zero _)

include h in
/-- Right translations of the second point are right translations of the product. -/
theorem lie_both_right {b : B} {x : g} (hb₁ : ∀ f, Commute b (m₁ f))
    (hb₂ : ∀ f, ⁅b, m₂ f⁆ = m₂ (R x f)) (f : A) : ⁅b, both hm f⁆ = both hm (R x f) := by
  have e := lie_convMul b (toConv m₁.toLinearMap) (toConv m₂.toLinearMap) 0
    (toConv (m₂.toLinearMap ∘ₗ (R x : A →ₗ[k] A))) (fun f => (hb₁ f).lie_eq) hb₂ f
  rw [zero_mul, h.comp_right, mul_neg, ← mul_assoc, ← toConv_both hm, ← h.comp_right] at e
  exact e.trans (zero_add _)

include h in
/-- Left translations of the second point, on functions of the product. -/
theorem lie_both_middle_left {b : B} {x : g} (hb₁ : ∀ f, Commute b (m₁ f))
    (hb₂ : ∀ f, ⁅b, m₂ f⁆ = m₂ (L x f)) (f : A) : ⁅b, both hm f⁆ =
      (toConv m₁.toLinearMap * IsTranslationFrame.form L B x * toConv m₂.toLinearMap) f := by
  have e := lie_convMul b (toConv m₁.toLinearMap) (toConv m₂.toLinearMap) 0
    (toConv (m₂.toLinearMap ∘ₗ (L x : A →ₗ[k] A))) (fun f => (hb₁ f).lie_eq) hb₂ f
  rw [zero_mul, h.comp_left, ← mul_assoc, ← toConv_both hm] at e
  exact e.trans (zero_add _)

include h in
/-- Right translations of the first point, on functions of the product. -/
theorem lie_both_middle_right {b : B} {x : g} (hb₁ : ∀ f, ⁅b, m₁ f⁆ = m₁ (R x f))
    (hb₂ : ∀ f, Commute b (m₂ f)) (f : A) : ⁅b, both hm f⁆ =
      -(toConv m₁.toLinearMap * IsTranslationFrame.form L B x * toConv m₂.toLinearMap) f := by
  have e := lie_convMul b (toConv m₁.toLinearMap) (toConv m₂.toLinearMap)
    (toConv (m₁.toLinearMap ∘ₗ (R x : A →ₗ[k] A))) 0 hb₁ (fun f => (hb₂ f).lie_eq) f
  rw [mul_zero, h.comp_right, neg_mul, ← toConv_both hm] at e
  exact e.trans (add_zero _)

/-- Functions of the first point commute with functions of the product. -/
theorem commute_both_left (a f : A) : Commute (m₁ a) (both hm f) := by
  change Commute (m₁ a) (Algebra.TensorProduct.lift m₁ m₂ hm (comul f))
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add]; exact hs.add_right ht
  | tmul b c => simpa using ((Commute.all a b).map m₁).mul_right (hm a c)

/-- The inverse of the first point times the product is the second point. -/
theorem inverse_mul_both : toConv (inverse m₁).toLinearMap * toConv (both hm).toLinearMap =
    toConv m₂.toLinearMap := by
  have e : toConv (inverse m₁).toLinearMap * toConv m₁.toLinearMap = 1 := by
    have e := LinearMap.algHom_comp_convMul_distrib m₁ (toConv (antipode k (A := A)))
      (toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id] at e
    refine WithConv.ofConv_injective (e.symm.trans (LinearMap.ext fun f => ?_))
    exact m₁.commutes _
  rw [toConv_both, ← mul_assoc, e, one_mul]

section

variable (hml : ∀ f y, Commute (m₁ f) (l₂ y))

include h h₂ in
/-- The twisted action on functions of the product. -/
theorem lie_twisted_both (x : g) (f : A) : ⁅twisted h hml x, both hm f⁆ = both hm (L x f) := by
  let E : Derivation k A A → B := fun D =>
    (toConv (m₁.toLinearMap ∘ₗ (D : A →ₗ[k] A)) * toConv m₂.toLinearMap) f
  have hadd : ∀ D D' : Derivation k A A, E (D + D') = E D + E D' := fun D D' => by
    simp only [E, Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add, add_mul]
    rfl
  have hsmul : ∀ (a : A) (D : Derivation k A A), E (a • D) = m₁ a * E D := fun a D => by
    simp only [E, LinearMap.convMul_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, mul_add, hs, ht]
    | tmul b c => simp [mul_assoc]
  have key : ∀ t : A ⊗[k] g, ⁅prodMap (inverse m₁).toLinearMap (l₂ : g →ₗ[k] B) t, both hm f⁆ =
      -E ((R : g →ₗ[k] Derivation k A A).liftBaseChange A
        ((antipode k (A := A)).rTensor g t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      have h0 := hadd 0 0
      rw [add_zero, left_eq_add] at h0
      simp [h0]
    | add s t hs ht => rw [map_add, add_lie, hs, ht, map_add, map_add, hadd, neg_add]
    | tmul a z =>
      have e := lie_both_middle_left h hm (b := l₂ z) (x := z) (fun f => (hml f z).symm)
        (h₂.lie_left z) f
      have e' : toConv m₁.toLinearMap * IsTranslationFrame.form L B z =
          -toConv (m₁.toLinearMap ∘ₗ (R z : A →ₗ[k] A)) := by rw [h.comp_right, neg_neg]
      rw [e', neg_mul] at e
      have e2 : ⁅l₂ z, both hm f⁆ = -E (R z) := e
      rw [LinearMap.rTensor_tmul, LinearMap.liftBaseChange_tmul, hsmul]
      change ⁅m₁ (antipode k a) * l₂ z, both hm f⁆ = -(m₁ (antipode k a) * E (R z))
      rw [← mul_neg, ← e2, Ring.lie_def, Ring.lie_def, mul_sub, ← mul_assoc (both hm f),
        ← (commute_both_left hm _ f).eq, mul_assoc, mul_assoc]
  have e3 : both hm (L x f) = E (L x) := by
    have e := h.comp_left x (both hm).toLinearMap
    rw [toConv_both, ← mul_assoc, ← h.comp_left] at e
    exact congrArg (fun F : WithConv (A →ₗ[k] B) => F f) e
  rw [twisted_apply, key, e3, h.left_eq x]
  exact (map_neg (AddMonoidHom.mk' E hadd) _).symm

include h h₂ in
/-- The right translations of the second factor are determined by the twisted action. -/
theorem right_eq_twisted (x : g) : r₂ x = -prodMap (both hm).toLinearMap
    (twisted h hml : g →ₗ[k] B) (coad x) := by
  let T : A →ₗ[k] A ⊗[k] g →ₗ[k] B := (LinearMap.mul k B ∘ₗ (both hm).toLinearMap).compl₂
    (prodMap (inverse m₁).toLinearMap (l₂ : g →ₗ[k] B))
  have key := h.apply_comul_coad T x
  have e1 : ∀ t : A ⊗[k] g, TensorProduct.lift T
      (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
        ((comul : A →ₗ[k] A ⊗[k] A).rTensor g t))) =
      prodMap m₂.toLinearMap (l₂ : g →ₗ[k] B) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f z =>
      have e : ∀ c : A ⊗[k] A, TensorProduct.lift T
          (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
            (c ⊗ₜ[k] z))) = LinearMap.mul' k B (TensorProduct.map (inverse m₁).toLinearMap
              (both hm).toLinearMap c) * l₂ z := by
        intro c
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [map_add, add_tmul, add_mul, hs, ht]
        | tmul a b =>
          change both hm b * (m₁ (antipode k a) * l₂ z) = m₁ (antipode k a) * both hm b * l₂ z
          rw [← mul_assoc, (commute_both_left hm _ b).eq]
      rw [LinearMap.rTensor_tmul, e]
      exact congrArg (fun F : WithConv (A →ₗ[k] B) => F f * l₂ z) (inverse_mul_both hm)
  have e2 : ∀ t : A ⊗[k] g, TensorProduct.lift (T.compl₂ coad) t =
      prodMap (both hm).toLinearMap (twisted h hml : g →ₗ[k] B) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f z => rfl
  rw [← e2, ← key, e1, h₂.right_eq]

/-- An element that commutes with both actions commutes with `prodMap`. -/
theorem commute_prodMap {m : A →ₐ[k] B} {ρ : g →ₗ⁅k⁆ B} {b : B} (hb : ∀ f, Commute (m f) b)
    (hb' : ∀ y, Commute (ρ y) b) (t : A ⊗[k] g) :
    Commute (prodMap m.toLinearMap (ρ : g →ₗ[k] B) t) b := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add]; exact hs.add_left ht
  | tmul a y => exact (hb a).mul_left (hb' y)

include h h₂ in
/-- **The second factor**: functions of the product `s t`, the twisted action and the right
translations of the second point satisfy the relations of a D-module on the group. -/
theorem isAction_second (hmr : ∀ f y, Commute (m₁ f) (r₂ y)) :
    IsAction L R coad (both hm) (twisted h hml) r₂ where
  commute _ y := commute_prodMap (m := inverse m₁) (fun _ => hmr _ y) (fun z => h₂.commute z y) _
  lie_left := lie_twisted_both h h₂ hm hml
  lie_right x := lie_both_right h hm (fun f => (hmr f x).symm) (h₂.lie_right x)
  right_eq := right_eq_twisted h h₂ hm hml

include h h₁ h₂ in
/-- The left translations of the first factor commute with functions of the product. -/
theorem commute_leftFirst_both (hl : ∀ x y, Commute (l₁ x) (l₂ y))
    (hlm : ∀ x f, Commute (l₁ x) (m₂ f)) (x : g) (f : A) :
    Commute (leftFirst h h₁ hml hl x) (both hm f) := by
  have e : ⁅l₁ x - twisted h hml x, both hm f⁆ = 0 := by
    rw [sub_lie, lie_twisted_both h h₂, lie_both_left h hm (h₁.lie_left x) (hlm x), sub_self]
  exact commute_iff_lie_eq.2 e

include h h₁ h₂ hml in
/-- The diagonal right translations commute with functions of the product. -/
theorem commute_rightFirst_both (hr : ∀ x y, Commute (r₁ x) (l₂ y))
    (hrm : ∀ x f, Commute (r₁ x) (m₂ f)) (x : g) (f : A) :
    Commute (rightFirst hr x) (both hm f) := by
  have e : ⁅r₁ x + l₂ x, both hm f⁆ = 0 := by
    rw [add_lie, lie_both_middle_right h hm (h₁.lie_right x) (hrm x),
      lie_both_middle_left h hm (fun f => (hml f x).symm) (h₂.lie_left x), neg_add_cancel]
  exact commute_iff_lie_eq.2 e

end

section

variable (hrm : ∀ f x, Commute (m₂ f) (r₁ x))

include h in
/-- The right translations of the dagger product: `x` acts by `r₁ (Ad t x)` at the second
point `t`. -/
def daggerRight : g →ₗ⁅k⁆ B where
  __ := prodMap m₂.toLinearMap (r₁ : g →ₗ[k] B) ∘ₗ coad
  map_lie' {x y} := by
    change prodMap _ _ (coad ⁅x, y⁆) = ⁅prodMap _ _ (coad x), prodMap _ _ (coad y)⁆
    rw [lie_prodMap hrm, h.coad_lie]

/-- The dagger action through the coaction. -/
theorem daggerRight_apply (x : g) : daggerRight h hrm x =
    prodMap m₂.toLinearMap (r₁ : g →ₗ[k] B) (coad x) := rfl

include h h₁ in
/-- The dagger action on functions of the product. -/
theorem lie_daggerRight_both (x : g) (f : A) :
    ⁅daggerRight h hrm x, both hm f⁆ = both hm (R x f) := by
  let E : Derivation k A A → B := fun D =>
    (toConv m₁.toLinearMap * toConv (m₂.toLinearMap ∘ₗ (D : A →ₗ[k] A))) f
  have hadd : ∀ D D' : Derivation k A A, E (D + D') = E D + E D' := fun D D' => by
    simp only [E, Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add, mul_add]
    rfl
  have hsmul : ∀ (a : A) (D : Derivation k A A), E (a • D) = m₂ a * E D := fun a D => by
    simp only [E, LinearMap.convMul_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, mul_add, hs, ht]
    | tmul b c =>
      change m₁ b * m₂ (a * D c) = m₂ a * (m₁ b * m₂ (D c))
      rw [map_mul, ← mul_assoc, ← mul_assoc, (hm b a).eq]
  have hcomm : ∀ a : A, Commute (m₂ a) (both hm f) := fun a => by
    change Commute (m₂ a) (Algebra.TensorProduct.lift m₁ m₂ hm (comul f))
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add]; exact hs.add_right ht
    | tmul b c => simpa using (hm b a).symm.mul_right ((Commute.all a c).map m₂)
  have key : ∀ t : A ⊗[k] g, ⁅prodMap m₂.toLinearMap (r₁ : g →ₗ[k] B) t, both hm f⁆ =
      -E ((L : g →ₗ[k] Derivation k A A).liftBaseChange A t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      have h0 := hadd 0 0
      rw [add_zero, left_eq_add] at h0
      simp [h0]
    | add s t hs ht => rw [map_add, add_lie, hs, ht, map_add, hadd, neg_add]
    | tmul a z =>
      have e := lie_both_middle_right h hm (b := r₁ z) (x := z) (h₁.lie_right z)
        (fun f => (hrm f z).symm) f
      rw [mul_assoc, ← h.comp_left] at e
      have e2 : ⁅r₁ z, both hm f⁆ = -E (L z) := e
      rw [LinearMap.liftBaseChange_tmul, hsmul]
      change ⁅m₂ a * r₁ z, both hm f⁆ = -(m₂ a * E (L z))
      rw [← mul_neg, ← e2, Ring.lie_def, Ring.lie_def, mul_sub, ← mul_assoc (both hm f),
        ← (hcomm a).eq, mul_assoc, mul_assoc]
  have e3 : both hm (R x f) = E (R x) := by
    have e := h.comp_right x (both hm).toLinearMap
    rw [toConv_both, mul_assoc, ← mul_neg, ← h.comp_right] at e
    exact congrArg (fun F : WithConv (A →ₗ[k] B) => F f) e
  rw [daggerRight_apply, key, e3, h.right_eq x]
  exact (map_neg (AddMonoidHom.mk' E hadd) _).symm

include h h₁ in
/-- The dagger action is determined by the left translations of the first point. -/
theorem right_eq_dagger (x : g) : daggerRight h hrm x = -prodMap (both hm).toLinearMap
    (l₁ : g →ₗ[k] B) (coad x) := by
  let T : A →ₗ[k] A ⊗[k] g →ₗ[k] B := (LinearMap.mul k B ∘ₗ m₂.toLinearMap).compl₂
    (prodMap m₁.toLinearMap (l₁ : g →ₗ[k] B))
  have key := h.apply_comul_coad T x
  have e1 : ∀ t : A ⊗[k] g, TensorProduct.lift T
      (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
        ((comul : A →ₗ[k] A ⊗[k] A).rTensor g t))) =
      prodMap (both hm).toLinearMap (l₁ : g →ₗ[k] B) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f z =>
      have e : ∀ c : A ⊗[k] A, TensorProduct.lift T
          (TensorProduct.assoc k A A g ((TensorProduct.comm k A A).toLinearMap.rTensor g
            (c ⊗ₜ[k] z))) = Algebra.TensorProduct.lift m₁ m₂ hm c * l₁ z := by
        intro c
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [map_add, add_tmul, add_mul, hs, ht]
        | tmul a b =>
          rw [Algebra.TensorProduct.lift_tmul]
          change m₂ b * (m₁ a * l₁ z) = m₁ a * m₂ b * l₁ z
          rw [← mul_assoc, (hm a b).eq]
      rw [LinearMap.rTensor_tmul, e]
      rfl
  have e2 : ∀ t : A ⊗[k] g, TensorProduct.lift (T.compl₂ coad) t =
      -prodMap m₂.toLinearMap (r₁ : g →ₗ[k] B) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, neg_add]
    | tmul f z =>
      change m₂ f * prodMap m₁.toLinearMap (l₁ : g →ₗ[k] B) (coad z) = -(m₂ f * r₁ z)
      rw [h₁.right_eq, mul_neg, neg_neg]
  rw [daggerRight_apply, ← e1, key, e2, neg_neg]

include h h₁ in
/-- **The dagger product**: functions of the product `s t`, the left translations of the first point
and the dagger action satisfy the relations of a D-module on the group. -/
theorem isAction_dagger (hlm : ∀ f x, Commute (m₂ f) (l₁ x)) :
    IsAction L R coad (both hm) l₁ (daggerRight h hrm) where
  commute x _ := (commute_prodMap (fun f => hlm f x) (fun z => (h₁.commute x z).symm) _).symm
  lie_left x := lie_both_left h hm (h₁.lie_left x) (fun f => (hlm f x).symm)
  lie_right := lie_daggerRight_both h h₁ hm hrm
  right_eq := right_eq_dagger h h₁ hm hrm

include h h₂ in
/-- The diagonal right translations commute with the dagger action. -/
theorem commute_rightFirst_dagger (hr : ∀ x y, Commute (r₁ x) (l₂ y)) (x y : g) :
    Commute (rightFirst hr x) (daggerRight h hrm y) := by
  have key : ∀ t : A ⊗[k] g, ⁅r₁ x + l₂ x, prodMap m₂.toLinearMap (r₁ : g →ₗ[k] B) t⁆ =
      prodMap m₂.toLinearMap (r₁ : g →ₗ[k] B) ((LieAlgebra.ad k g x : g →ₗ[k] g).lTensor A t) +
        prodMap m₂.toLinearMap (r₁ : g →ₗ[k] B) ((L x : A →ₗ[k] A).rTensor g t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, lie_add, hs, ht]; abel
    | tmul a z =>
      change ⁅r₁ x + l₂ x, m₂ a * r₁ z⁆ = m₂ a * r₁ ⁅x, z⁆ + m₂ (L x a) * r₁ z
      rw [LieHom.map_lie, ← h₂.lie_left, Ring.lie_def, Ring.lie_def, Ring.lie_def, add_mul, mul_add,
        mul_sub, sub_mul, ← mul_assoc (r₁ x), ← (hrm a x).eq, mul_assoc (m₂ a) (r₁ z),
        mul_assoc (m₂ a) (r₁ z), (hr z x).eq]
      simp only [mul_assoc]
      abel
  have e : ⁅r₁ x + l₂ x, daggerRight h hrm y⁆ = 0 := by
    rw [daggerRight_apply, key, h.left_coad, map_neg, add_neg_cancel]
  exact commute_iff_lie_eq.2 e

end

end Product

end Action

end ComplementaryLemmas.TwistedProduct
