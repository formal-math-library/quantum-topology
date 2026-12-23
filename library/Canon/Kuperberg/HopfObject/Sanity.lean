import Canon.Kuperberg.HopfObject
import Canon.Lemmas.Hopf.FGObject
import Canon.Lemmas.Supplements.Kuperberg.IntegralTensor
import Canon.Lemmas.Kuperberg.ExteriorLine
import Canon.Lemmas.Kuperberg.Phase
import Canon.Kuperberg.FramedInvariant.Sanity
import Canon.Kuperberg.Contraction.Sanity
import Canon.Kuperberg.Phase.Sanity
import Canon.Lemmas.Kuperberg.ObjectContraction
import Canon.Lemmas.Kuperberg.TiltInverse
import Canon.Lemmas.Kuperberg.TypedBridge
import Canon.TensorCat.Pivotal.Sanity
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for Kuperberg's rule for Hopf objects

General facts, in any symmetric monoidal category:

* For a system of integrals the phase element has counit `1` and the dual phase element takes
  the value `1` at the unit. The twisted integral and cointegral of index `0` are the right
  integral and the right cointegral; those of index `1` are `x ↦ μ_R(x a)` and `e₁ α(e₂)`.
  The counit is a right integral only if `η ∘ ε` is the identity.
* Integer powers of endomorphisms: the powers `0` and `1`; the power `-1` of an isomorphism is
  its inverse, and that of an endomorphism which is not invertible is `0`.
* The crossing `𝒮⁰ ∘ T⁰` is the identity, `𝒮¹ ∘ T⁰` the antipode and `𝒮⁰ ∘ T¹` the tilt.
* The exchange of two neighbouring factors of a tensor power is an involution; examples of the
  lists of exchanges which rearrange one list into another.
* Values of the contraction: the empty code gives the identity; a lower and an upper circle
  which do not meet give the counit of the cointegral times the value of the integral at the
  unit; one crossing gives the cointegral, the crossing map and the integral in a row; two
  crossings met in the same order give the coproduct, the two crossing maps and the product; met
  in opposite orders, the symmetry stands between them; two lower circles may be listed in
  either order; a code whose lower and upper circles list different crossings gives `0`.

In a pivotal symmetric monoidal category, the source's setting, each normalisation says that
an endomorphism `e ∘ μ` of `H` has the trace `1`.

If `H` has a dual, the source's tensor `P_R` is `e_R ∘ μ_R` for every system of integrals, and a
factorisation of `P_R` with `μ_R(e_R) = 1` belongs to exactly one system. In super vector spaces
the exterior algebra of a plane has a system of integrals and that of a line has none.

For the Hopf object of a finite-dimensional Hopf algebra `A` over a field:

* the phase elements, their powers, the twisted integrals and cointegrals, the tilt and the
  maps of the crossings are those of `Canon.Kuperberg.Phase` for `A`;
* it has a system of integrals in the pivotal category of finite-dimensional vector spaces, for
  which `e_R ∘ μ_R` has the trace `1` as a linear map, and every system of integrals comes from a normalised pair of
  right integrals of `A`, the left integral and the left cointegral being the twisted ones of
  index `1`;
* the contraction of the codes with no crossing, with one crossing, with two crossings on one
  pair of circles, and with two lower circles is the scalar `Kuperberg.framedContraction` of the
  same code; and so is the contraction of every code in which every crossing stands once on the
  lower and once on the upper circles, for all integer exponents of the antipode and the tilt;
* on Sweedler's algebra: the phase element is `g`; the counit is not a right integral; the four
  integrals are multiples of the coordinates along `g x` and `x` and of `x - g x` and `x + g x`,
  and the left integral takes the value `q = -1` at the left cointegral; the code of one crossing
  with the square of the antipode has the value `-1`.
-/

namespace Kuperberg

universe w v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : C} [HopfObj H] (P : Integrals H)

/-- Property. The counit of the phase element is `1`: `ε(a) = ε(e₁) μ_R(e₂) = μ_R(e) = 1`. -/
theorem Integrals.phase_comp_counit : P.phase ≫ ε = 𝟙 (𝟙_ C) :=
  P.phase_counit

/-- Property. The dual phase element takes the value `1` at the unit:
`α(1) = μ_R(1 e) = 1`. -/
theorem Integrals.unit_dualPhase : η ≫ P.dualPhase = 𝟙 (𝟙_ C) := by
  have h := P.rightCointegral_rightIntegral
  simp only [Integrals.dualPhase]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, MonObj.one_mul_assoc]
  rw [leftUnitor_naturality_assoc, h, Category.comp_id, ← unitors_inv_equal, Iso.inv_hom_id]

/-- Value. The twisted integral of index `0`, the source's `μ_{-1/2}`, is the right
integral. -/
theorem Integrals.twistedIntegral_zero : P.twistedIntegral 0 = P.rightIntegral := by
  change (ρ_ H).inv ≫ H ◁ η ≫ μ ≫ P.rightIntegral = _
  rw [MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- Value. The twisted cointegral of index `0`, the source's `e_{-1/2}`, is the right
cointegral. -/
theorem Integrals.twistedCointegral_zero : P.twistedCointegral 0 = P.rightCointegral := by
  change P.rightCointegral ≫ Δ ≫ H ◁ ε ≫ (ρ_ H).hom = _
  rw [ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Value. The first power of a vector is the vector. -/
theorem elementPow_one (x : 𝟙_ C ⟶ H) : elementPow x 1 = x := by
  change (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ η) ≫ μ = x
  rw [tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality,
    unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- Value. The first convolution power of a form is the form. -/
theorem formPow_one (f : H ⟶ 𝟙_ C) : formPow f 1 = f := by
  change Δ ≫ (f ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom = f
  rw [tensorHom_def', ← Category.assoc, ← Category.assoc, ComonObj.comul_counit,
    Category.assoc, ← rightUnitor_inv_naturality_assoc, unitors_equal, Iso.inv_hom_id,
    Category.comp_id]

/-- Value. The twisted integral of index `1`, the source's `μ_{1/2}`, is the form
`x ↦ μ_R(x a)`. -/
theorem Integrals.twistedIntegral_one :
    P.twistedIntegral 1 = (ρ_ H).inv ≫ H ◁ P.phase ≫ μ ≫ P.rightIntegral := by
  change (ρ_ H).inv ≫ H ◁ elementPow P.phase 1 ≫ μ ≫ P.rightIntegral = _
  rw [elementPow_one]

/-- Value. The twisted cointegral of index `1`, the source's `e_{1/2}`, is the vector
`e₁ α(e₂)` for the right cointegral `e`. -/
theorem Integrals.twistedCointegral_one :
    P.twistedCointegral 1 = P.rightCointegral ≫ Δ ≫ H ◁ P.dualPhase ≫ (ρ_ H).hom := by
  change P.rightCointegral ≫ Δ ≫ H ◁ formPow P.dualPhase 1 ≫ (ρ_ H).hom = _
  rw [formPow_one]

/-- Value. The power `-1` of the phase element is its image under the antipode. -/
theorem Integrals.phasePow_neg_one : P.phasePow (-1) = P.phase ≫ 𝒮 :=
  elementPow_one _

/-- Value. The convolution power `-1` of the dual phase element is its composite with the
antipode. -/
theorem Integrals.dualPhasePow_neg_one : P.dualPhasePow (-1) = 𝒮 ≫ P.dualPhase :=
  formPow_one _

/-- Non-example. The counit is a right integral only when `η ∘ ε` is the identity of `H`: in
Sweedler notation, `ε(x₁) x₂ = x`, which is `ε(x) 1` only for multiples of the unit. -/
theorem Integrals.rightIntegral_ne_counit (h : ε[H] ≫ η[H] ≠ 𝟙 H) : P.rightIntegral ≠ ε := by
  intro h1
  apply h
  have h2 := P.comul_rightIntegral
  rw [h1, ComonObj.counit_comul_assoc, Iso.inv_hom_id] at h2
  exact h2.symm

end General

section Pivotal

open CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {H : C} [HopfObj H]

variable (P : Integrals H)

/-- Property. In a pivotal symmetric category, the source's setting, the endomorphism
`e_R ∘ μ_R` of `H` has the trace `1`, as the projection `P_R` of the source has. -/
theorem Integrals.leftTrace_rightIntegral_comp :
    leftTrace (P.rightIntegral ≫ P.rightCointegral) = 𝟙 (𝟙_ C) := by
  rw [PivotalSanity.leftTrace_comp_comm, P.rightCointegral_rightIntegral]
  exact PivotalSanity.dim_unit

/-- Property. In a pivotal symmetric category the endomorphism `e_L ∘ μ_R` of `H` has the
trace `1`. -/
theorem Integrals.leftTrace_rightIntegral_comp_leftCointegral :
    leftTrace (P.rightIntegral ≫ P.leftCointegral) = 𝟙 (𝟙_ C) := by
  rw [PivotalSanity.leftTrace_comp_comm, P.leftCointegral_rightIntegral]
  exact PivotalSanity.dim_unit

/-- Property. In a pivotal symmetric category the endomorphism `e_R ∘ μ_L` of `H` has the
trace `1`. -/
theorem Integrals.leftTrace_leftIntegral_comp :
    leftTrace (P.leftIntegral ≫ P.rightCointegral) = 𝟙 (𝟙_ C) := by
  rw [PivotalSanity.leftTrace_comp_comm, P.rightCointegral_leftIntegral]
  exact PivotalSanity.dim_unit

end Pivotal

section Tensor

open Supplements.TypedSystem (integralTensor)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : C} [HopfObj H] [HasLeftDual H]

/-- Property (the source's construction). From a Hopf object with a dual the source forms the
tensor `P_R`, the trace over `h` of `h ⊗ x ↦ 𝒮(𝒮(h₁) x) ⊗ h₂`. For every system of integrals it is
the right integral followed by the right cointegral. -/
theorem Integrals.integralTensor_eq (P : Integrals H) :
    integralTensor H = P.rightIntegral ≫ P.rightCointegral := by
  have h := Supplements.TypedSystem.integralTensor_eq_comp H P.typed (u := 𝟙 _)
    (by rw [id_whiskerRight, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id])
  rwa [Category.id_comp] at h

/-- Test (the source's construction gives the notion back). Let `H` be a Hopf object with a dual and
let idempotents split. A form `r` and a vector `e` with `r(e) = 1` are the right integral and the
right cointegral of exactly one system if and only if the source's tensor `P_R` is `e ∘ r`. -/
theorem existsUnique_integrals_iff [IsIdempotentComplete C] {r : H ⟶ 𝟙_ C} {e : 𝟙_ C ⟶ H}
    (he : e ≫ r = 𝟙 (𝟙_ C)) :
    (∃! P : Integrals H, P.rightIntegral = r ∧ P.rightCointegral = e) ↔
      integralTensor H = r ≫ e := by
  refine ⟨fun ⟨P, ⟨hr, hc⟩, _⟩ => hr ▸ hc ▸ P.integralTensor_eq, fun h => ?_⟩
  have := Supplements.TypedSystem.isIso_antipode_of_hasLeftDual H
  have hr : Δ ≫ r ▷ H = r ≫ (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η := by
    have h1 := Supplements.TypedSystem.comul_integralTensor H =≫ r ▷ H
    simp only [h, Category.assoc, ← comp_whiskerRight, he, Category.comp_id, whisker_exchange] at h1
    rw [h1, ← rightUnitor_inv_naturality_assoc, reassoc_of% he]
  have hc : e ▷ H ≫ μ = 𝟙_ C ◁ ε ≫ (ρ_ (𝟙_ C)).hom ≫ e := by
    have h1 := e ▷ H ≫= Supplements.TypedSystem.integralTensor_mul H
    rw [h, ← comp_whiskerRight_assoc, reassoc_of% he, ← whisker_exchange_assoc,
      rightUnitor_naturality_assoc, reassoc_of% he] at h1
    exact h1
  exact Integrals.typed_bijective.existsUnique_iff.1
    (Supplements.TypedSystem.existsUnique_system (λ_ (𝟙_ C)) hc hr he)

end Tensor

section Exterior

attribute [local instance] ExteriorPlane.symmetric ExteriorPlane.hopfObj ExteriorLine.hopfObj

/-- Example and non-example (the source's Hopf objects with signs, p. 18). In super vector spaces
the exterior algebra of a plane has a system of integrals. The exterior algebra of a line has none,
since its integrals and cointegrals are odd. -/
theorem exterior_integrals :
    Nonempty (Integrals ExteriorPlane.plane) ∧ IsEmpty (Integrals ExteriorLine.line) :=
  ⟨⟨ExteriorPlane.integrals⟩, ExteriorLine.isEmpty_integrals⟩

end Exterior

section Powers

variable {C : Type u} [Category.{v} C] [Preadditive C] {Y : C}

/-- Value. The power `0` of an endomorphism is the identity. -/
theorem endZPow_zero (f : End Y) : endZPow f 0 = 𝟙 Y :=
  pow_zero f

/-- Value. The power `1` of an endomorphism is the endomorphism. -/
theorem endZPow_one (f : End Y) : endZPow f 1 = f :=
  pow_one f

/-- Value. The power `n` of an endomorphism, for a natural number `n`, is its `n`-fold
composite. -/
theorem endZPow_natCast (f : End Y) (n : ℕ) : endZPow f n = f ^ n :=
  rfl

/-- Value. The power `-1` of an endomorphism is its inverse in the ring of endomorphisms. -/
theorem endZPow_neg_one (f : End Y) : endZPow f (-1) = Ring.inverse f :=
  pow_one (Ring.inverse f)

/-- Value. The power `-1` of an isomorphism is its inverse. -/
theorem endZPow_neg_one_of_isIso (f : End Y) [IsIso (show Y ⟶ Y from f)] :
    endZPow f (-1) = inv (show Y ⟶ Y from f) := by
  rw [endZPow_neg_one]
  have hu : IsUnit f := (isUnit_iff_isIso (show Y ⟶ Y from f)).2 inferInstance
  have h : Ring.inverse f * f = 1 := Ring.inverse_mul_cancel _ hu
  exact IsIso.eq_inv_of_hom_inv_id h

/-- Non-example. The power `-1` of an endomorphism which is not invertible is `0`. -/
theorem endZPow_neg_one_of_not_isIso (f : End Y) (hf : ¬ IsIso (show Y ⟶ Y from f)) :
    endZPow f (-1) = 0 := by
  rw [endZPow_neg_one, Ring.inverse_non_unit _ fun hu => hf ((isUnit_iff_isIso _).1 hu)]

/-- Value. The power `-2` of an isomorphism is the square of its inverse. -/
theorem endZPow_neg_two_of_isIso (f : End Y) [IsIso (show Y ⟶ Y from f)] :
    endZPow f (-2) = inv (show Y ⟶ Y from f) ≫ inv (show Y ⟶ Y from f) := by
  have h : endZPow f (-2) = Ring.inverse f * Ring.inverse f := pow_two (Ring.inverse f)
  rw [h, ← endZPow_neg_one, endZPow_neg_one_of_isIso]
  rfl

end Powers

section Preadditive

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H : C} [HopfObj H] (P : Integrals H)

/-- Value. The crossing with both exponents `0` carries the identity. -/
theorem Integrals.crossing_zero_zero : P.crossing 0 0 = 𝟙 H := by
  change (endZPow 𝒮 0 : End H) * endZPow P.tilt 0 = 1
  rw [endZPow_zero, endZPow_zero]
  exact one_mul _

/-- Value. The crossing with the exponents `1` and `0` carries the antipode. -/
theorem Integrals.crossing_one_zero : P.crossing 1 0 = 𝒮 := by
  change (endZPow 𝒮 1 : End H) * endZPow P.tilt 0 = 𝒮
  rw [endZPow_one, endZPow_zero]
  exact mul_one _

/-- Value. The crossing with the exponents `0` and `1` carries the tilt. -/
theorem Integrals.crossing_zero_one : P.crossing 0 1 = P.tilt := by
  change (endZPow 𝒮 0 : End H) * endZPow P.tilt 1 = P.tilt
  rw [endZPow_one, endZPow_zero]
  exact one_mul _

/-- Value. The crossing with the exponents `n` and `t` is the power `t` of the tilt followed by
the power `n` of the antipode. -/
theorem Integrals.crossing_eq_comp (n t : ℤ) :
    P.crossing n t = endZPow P.tilt t ≫ endZPow 𝒮 n :=
  rfl

end Preadditive

section Swap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (H : C)

/-- Value. On `H ⊗ (H ⊗ 𝟙)` the exchange at the place `0` is the symmetry of the two factors,
between associators. -/
theorem swap_two_zero :
    swap H 2 0 = (α_ H H (𝟙_ C)).inv ≫ (β_ H H).hom ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom :=
  rfl

/-- Value. An exchange at a place beyond the factors is the identity. -/
theorem swap_two_one : swap H 2 1 = 𝟙 (tensorPow H 2) := by
  change H ◁ 𝟙 (H ⊗ 𝟙_ C) = 𝟙 (H ⊗ (H ⊗ 𝟙_ C))
  rw [whiskerLeft_id]

/-- Property. The exchange of two neighbouring factors is an involution. -/
theorem swap_swap (n i : ℕ) : swap H n i ≫ swap H n i = 𝟙 (tensorPow H n) := by
  induction n generalizing i with
  | zero => exact Category.comp_id _
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => exact Category.comp_id _
      | succ n =>
        change ((α_ H H (tensorPow H n)).inv ≫ (β_ H H).hom ▷ tensorPow H n ≫
          (α_ H H (tensorPow H n)).hom) ≫ (α_ H H (tensorPow H n)).inv ≫
          (β_ H H).hom ▷ tensorPow H n ≫ (α_ H H (tensorPow H n)).hom = 𝟙 _
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
          Category.id_comp, Iso.inv_hom_id]
    | succ i =>
      have h : swap H (n + 1) (i + 1) = H ◁ swap H n i := by cases n <;> rfl
      rw [h]
      change (H ◁ swap H n i ≫ H ◁ swap H n i : H ⊗ tensorPow H n ⟶ H ⊗ tensorPow H n) = 𝟙 _
      rw [← whiskerLeft_comp, ih, whiskerLeft_id]

/-- Value. A list in the order of the target needs no exchange. -/
theorem sortWord_self : sortWord [(0 : Fin 3), 1, 2] [0, 1, 2] 0 = [] := by
  decide

/-- Value. Two entries in the opposite order need one exchange. -/
theorem sortWord_swap : sortWord [(0 : Fin 2), 1] [1, 0] 0 = [0] := by
  decide

/-- Value. To bring the last of three entries to the front, it is exchanged with the middle
entry and then with the first. -/
theorem sortWord_rotate : sortWord [(0 : Fin 3), 1, 2] [2, 0, 1] 0 = [1, 0] := by
  decide

/-- Value. To reverse three entries, the last is brought to the front and then the new last
entry is exchanged with the middle one. -/
theorem sortWord_reverse : sortWord [(0 : Fin 3), 1, 2] [2, 1, 0] 0 = [1, 0, 1] := by
  decide

end Swap

section Contraction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H : C} [HopfObj H] (P : Integrals H)

/-- Value. The empty code, without circles, gives the identity of the unit object. -/
theorem Integrals.contraction_nil {X : Type w} [DecidableEq X] (n t : X → ℤ) :
    Integrals.IsDiagramValue.contraction P ([] : List (ℤ × List X)) [] n t = 𝟙 (𝟙_ C) := by
  rw [Integrals.IsDiagramValue.contraction, dif_pos (List.Perm.refl _)]
  change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
  simp

/-- Value. One lower circle and one upper circle which do not meet: the counit of the twisted
cointegral, followed by the twisted integral of the unit. -/
theorem Integrals.contraction_no_crossing {X : Type w} [DecidableEq X] (m m' : ℤ) (n t : X → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m, ([] : List X))] [(m', [])] n t =
      (P.twistedCointegral m ≫ ε) ≫ η ≫ P.twistedIntegral m' := by
  have hp : (List.flatMap Prod.snd [(m, ([] : List X))]).Perm
      (List.flatMap Prod.snd [(m', ([] : List X))]) := List.Perm.refl []
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  change ((λ_ (𝟙_ C)).inv ≫ ((P.twistedCointegral m ≫ ε ≫ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ ≫ 𝟙 _ ≫
      ((λ_ (𝟙_ C)).inv ≫ ((η ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  simp [unitors_equal, unitors_inv_equal]

/-- Value. One lower circle and one upper circle with one crossing: the twisted cointegral of
the lower circle, the map of the crossing, and the twisted integral of the upper circle. -/
theorem Integrals.contraction_one_crossing {X : Type w} [DecidableEq X] (m m' : ℤ) (x : X)
    (n t : X → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m, [x])] [(m', [x])] n t =
      P.twistedCointegral m ≫ P.crossing (n x) (t x) ≫ P.twistedIntegral m' := by
  have hp : (List.flatMap Prod.snd [(m, [x])]).Perm (List.flatMap Prod.snd [(m', [x])]) :=
    List.Perm.refl [x]
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  have hw : sortWord ([(m, [x])].flatMap Prod.snd) ([(m', [x])].flatMap Prod.snd) 0 = [] := by
    simp [sortWord]
  rw [hw]
  change ((λ_ (𝟙_ C)).inv ≫ ((P.twistedCointegral m ≫ (Δ ≫ H ◁ ε) ≫
      (P.crossing (n x) (t x) ⊗ₘ 𝟙 (𝟙_ C))) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ ≫ 𝟙 _ ≫
      ((H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫
        (((H ◁ η ≫ μ) ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  rw [ComonObj.comul_counit, MonObj.mul_one]
  simp only [Category.id_comp, Category.assoc, tensorHom_id, Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  simp [unitors_equal, unitors_inv_equal]

/-- Value. One lower circle and one upper circle with two crossings, met in the same order by
both: the twisted cointegral, the coproduct, the maps of the two crossings side by side, the
product, and the twisted integral. -/
theorem Integrals.contraction_two_crossings (m m' : ℤ) (n t : Fin 2 → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m, [(0 : Fin 2), 1])] [(m', [0, 1])] n t =
      P.twistedCointegral m ≫ Δ ≫ (P.crossing (n 0) (t 0) ⊗ₘ P.crossing (n 1) (t 1)) ≫ μ ≫
        P.twistedIntegral m' := by
  have hp : (List.flatMap Prod.snd [(m, [(0 : Fin 2), 1])]).Perm
      (List.flatMap Prod.snd [(m', [(0 : Fin 2), 1])]) := List.Perm.refl [0, 1]
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  have hw : sortWord ([(m, [(0 : Fin 2), 1])].flatMap Prod.snd)
      ([(m', [(0 : Fin 2), 1])].flatMap Prod.snd) 0 = [] :=
    (by decide : sortWord [(0 : Fin 2), 1] [0, 1] 0 = [])
  rw [hw]
  change ((λ_ (𝟙_ C)).inv ≫ ((P.twistedCointegral m ≫ (Δ ≫ H ◁ (Δ ≫ H ◁ ε)) ≫
      (P.crossing (n 0) (t 0) ⊗ₘ (P.crossing (n 1) (t 1) ⊗ₘ 𝟙 (𝟙_ C)))) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ H ◁ ((α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom)) ≫
      𝟙 _ ≫ 𝟙 _ ≫
      ((H ◁ (H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫
          (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫
        (((H ◁ (H ◁ η ≫ μ) ≫ μ) ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  rw [ComonObj.comul_counit, MonObj.mul_one]
  obtain ⟨f0, hf0⟩ : ∃ f0 : H ⟶ H, P.crossing (n 0) (t 0) = f0 := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : H ⟶ H, P.crossing (n 1) (t 1) = f1 := ⟨_, rfl⟩
  rw [hf0, hf1]
  monoidal

/-- Value. One lower circle and one upper circle with two crossings, met in opposite orders:
the symmetry of the category exchanges the two factors between the coproduct and the
product. -/
theorem Integrals.contraction_two_crossings_swap (m m' : ℤ) (n t : Fin 2 → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m, [(0 : Fin 2), 1])] [(m', [1, 0])] n t =
      P.twistedCointegral m ≫ Δ ≫ (P.crossing (n 0) (t 0) ⊗ₘ P.crossing (n 1) (t 1)) ≫
        (β_ H H).hom ≫ μ ≫ P.twistedIntegral m' := by
  have hp : (List.flatMap Prod.snd [(m, [(0 : Fin 2), 1])]).Perm
      (List.flatMap Prod.snd [(m', [(1 : Fin 2), 0])]) := List.Perm.swap 1 0 []
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  have hw : sortWord ([(m, [(0 : Fin 2), 1])].flatMap Prod.snd)
      ([(m', [(1 : Fin 2), 0])].flatMap Prod.snd) 0 = [0] :=
    (by decide : sortWord [(0 : Fin 2), 1] [1, 0] 0 = [0])
  rw [hw]
  change ((λ_ (𝟙_ C)).inv ≫ ((P.twistedCointegral m ≫ (Δ ≫ H ◁ (Δ ≫ H ◁ ε)) ≫
      (P.crossing (n 0) (t 0) ⊗ₘ (P.crossing (n 1) (t 1) ⊗ₘ 𝟙 (𝟙_ C)))) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ H ◁ ((α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom)) ≫
      (((α_ H H (𝟙_ C)).inv ≫ (β_ H H).hom ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      ((H ◁ (H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫
          (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫
        (((H ◁ (H ◁ η ≫ μ) ≫ μ) ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  rw [ComonObj.comul_counit, MonObj.mul_one]
  obtain ⟨f0, hf0⟩ : ∃ f0 : H ⟶ H, P.crossing (n 0) (t 0) = f0 := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : H ⟶ H, P.crossing (n 1) (t 1) = f1 := ⟨_, rfl⟩
  rw [hf0, hf1]
  monoidal

/-- Value. Two lower circles with one crossing each, which one upper circle meets in the order
of the list of the lower circles: the two twisted cointegrals side by side, the maps of the
crossings, the product, and the twisted integral. -/
theorem Integrals.contraction_two_lower (m₀ m₁ m' : ℤ) (n t : Fin 2 → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m₀, [(0 : Fin 2)]), (m₁, [1])] [(m', [0, 1])] n t =
      (λ_ (𝟙_ C)).inv ≫ ((P.twistedCointegral m₀ ≫ P.crossing (n 0) (t 0)) ⊗ₘ
        (P.twistedCointegral m₁ ≫ P.crossing (n 1) (t 1))) ≫ μ ≫ P.twistedIntegral m' := by
  have hp : (List.flatMap Prod.snd [(m₀, [(0 : Fin 2)]), (m₁, [1])]).Perm
      (List.flatMap Prod.snd [(m', [(0 : Fin 2), 1])]) := List.Perm.refl [0, 1]
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  have hw : sortWord ([(m₀, [(0 : Fin 2)]), (m₁, [1])].flatMap Prod.snd)
      ([(m', [(0 : Fin 2), 1])].flatMap Prod.snd) 0 = [] :=
    (by decide : sortWord [(0 : Fin 2), 1] [0, 1] 0 = [])
  rw [hw]
  change ((λ_ (𝟙_ C)).inv ≫
      ((P.twistedCointegral m₀ ≫ (Δ ≫ H ◁ ε) ≫ (P.crossing (n 0) (t 0) ⊗ₘ 𝟙 (𝟙_ C))) ⊗ₘ
        ((λ_ (𝟙_ C)).inv ≫
          ((P.twistedCointegral m₁ ≫ (Δ ≫ H ◁ ε) ≫ (P.crossing (n 1) (t 1) ⊗ₘ 𝟙 (𝟙_ C))) ⊗ₘ
            𝟙 (𝟙_ C)) ≫
          (α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom)) ≫
      (α_ H (𝟙_ C) (H ⊗ 𝟙_ C)).hom ≫ H ◁ (λ_ (H ⊗ 𝟙_ C)).hom) ≫
    𝟙 _ ≫ 𝟙 _ ≫
    ((H ◁ (H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫ (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫
      (((H ◁ (H ◁ η ≫ μ) ≫ μ) ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  rw [ComonObj.comul_counit, MonObj.mul_one]
  obtain ⟨f0, hf0⟩ : ∃ f0 : H ⟶ H, P.crossing (n 0) (t 0) = f0 := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : H ⟶ H, P.crossing (n 1) (t 1) = f1 := ⟨_, rfl⟩
  rw [hf0, hf1]
  monoidal

/-- Property. The circles may be listed in any order: the two lower circles of the code above,
listed in the other order, give the same value. -/
theorem Integrals.contraction_two_lower_swap (m₀ m₁ m' : ℤ) (n t : Fin 2 → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m₁, [(1 : Fin 2)]), (m₀, [0])] [(m', [0, 1])] n t =
      Integrals.IsDiagramValue.contraction P [(m₀, [(0 : Fin 2)]), (m₁, [1])] [(m', [0, 1])] n t :=
          by
  rw [P.contraction_two_lower]
  have hp : (List.flatMap Prod.snd [(m₁, [(1 : Fin 2)]), (m₀, [0])]).Perm
      (List.flatMap Prod.snd [(m', [(0 : Fin 2), 1])]) := List.Perm.swap 0 1 []
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  have hw : sortWord ([(m₁, [(1 : Fin 2)]), (m₀, [0])].flatMap Prod.snd)
      ([(m', [(0 : Fin 2), 1])].flatMap Prod.snd) 0 = [0] :=
    (by decide : sortWord [(1 : Fin 2), 0] [0, 1] 0 = [0])
  rw [hw]
  change ((λ_ (𝟙_ C)).inv ≫
      ((P.twistedCointegral m₁ ≫ (Δ ≫ H ◁ ε) ≫ (P.crossing (n 1) (t 1) ⊗ₘ 𝟙 (𝟙_ C))) ⊗ₘ
        ((λ_ (𝟙_ C)).inv ≫
          ((P.twistedCointegral m₀ ≫ (Δ ≫ H ◁ ε) ≫ (P.crossing (n 0) (t 0) ⊗ₘ 𝟙 (𝟙_ C))) ⊗ₘ
            𝟙 (𝟙_ C)) ≫
          (α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom)) ≫
      (α_ H (𝟙_ C) (H ⊗ 𝟙_ C)).hom ≫ H ◁ (λ_ (H ⊗ 𝟙_ C)).hom) ≫
    (((α_ H H (𝟙_ C)).inv ≫ (β_ H H).hom ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom) ≫ 𝟙 _) ≫ 𝟙 _ ≫
    ((H ◁ (H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫ (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫
      (((H ◁ (H ◁ η ≫ μ) ≫ μ) ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  rw [ComonObj.comul_counit, MonObj.mul_one]
  obtain ⟨f0, hf0⟩ : ∃ f0 : H ⟶ H, P.crossing (n 0) (t 0) = f0 := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : H ⟶ H, P.crossing (n 1) (t 1) = f1 := ⟨_, rfl⟩
  rw [hf0, hf1]
  have h : ((P.twistedCointegral m₁ ≫ f1) ⊗ₘ (P.twistedCointegral m₀ ≫ f0)) ≫ (β_ H H).hom =
      (P.twistedCointegral m₀ ≫ f0) ⊗ₘ (P.twistedCointegral m₁ ≫ f1) := by
    rw [BraidedCategory.braiding_naturality, braiding_tensorUnit_left, unitors_equal,
      Iso.hom_inv_id, Category.id_comp]
  rw [← h]
  monoidal

/-- Value. A code whose lower and upper circles do not list the same crossings gives `0`. -/
theorem Integrals.contraction_eq_zero {X : Type w} [DecidableEq X]
    (lower upper : List (ℤ × List X)) (n t : X → ℤ)
    (h : ¬ (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)) :
    Integrals.IsDiagramValue.contraction P lower upper n t = 0 := by
  rw [Integrals.IsDiagramValue.contraction, dif_neg h]

end Contraction

section FG

open Hopf Coalgebra HopfAlgebra WithConv

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
variable {ι : Type*} [Fintype ι]

/-- Link. The integer powers of the antipode of the Hopf object of `A` are the endomorphisms of the
integer powers of the antipode of `A`, a linear automorphism by the theorem of Larson and
Sweedler. -/
theorem endZPow_antipode (n : ℤ) :
    endZPow (Y := (Hopf.fgObject k A).X) 𝒮[(Hopf.fgObject k A).X] n =
      fgEnd ((antipodeEquiv k A ^ n : A ≃ₗ[k] A).toLinearMap) := by
  cases n with
  | ofNat n =>
    change fgEnd (antipodeEquiv k A).toLinearMap ^ n = _
    rw [fgEnd_pow]
    congr 1
    exact (map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := A))
      (antipodeEquiv k A) n).symm
  | negSucc n =>
    change Ring.inverse (fgEnd (antipodeEquiv k A).toLinearMap) ^ (n + 1) = _
    rw [ringInverse_fgEnd, fgEnd_pow, zpow_negSucc, ← inv_pow]
    congr 1
    exact (map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := A))
      (antipodeEquiv k A)⁻¹ (n + 1)).symm

/-- Example. The system of integrals of the Hopf object of `A` attached to a normalised pair
`(μ, e)` of right integrals of `A`: the right integral `μ`, the left integral `x ↦ μ (x a)`, the
right cointegral `e` and the left cointegral `e₁ α(e₂)`. -/
noncomputable def IntegralPair.toIntegrals (P : IntegralPair k A) :
    Integrals (Hopf.fgObject k A).X where
  rightIntegral := fgForm P.integral
  leftIntegral := fgForm (twistedIntegral P 1)
  rightCointegral := fgVector P.cointegral
  leftCointegral := fgVector (twistedCointegral P 1)
  comul_rightIntegral := (comul_fgForm_whiskerRight_iff _).2 P.isRightIntegralOn
  comul_leftIntegral := (comul_whiskerLeft_fgForm_iff _).2 (isLeftIntegralOn_twistedIntegral_one P)
  rightCointegral_mul := (fgVector_whiskerRight_mul_iff _).2 P.isRightIntegral
  leftCointegral_mul := (whiskerLeft_fgVector_mul_iff _).2 (isLeftIntegral_twistedCointegral_one P)
  rightCointegral_rightIntegral := (fgVector_comp_fgForm_eq_id_iff _ _).2 P.integral_cointegral
  leftCointegral_rightIntegral :=
    (fgVector_comp_fgForm_eq_id_iff _ _).2 (integral_twistedCointegral_one P)
  rightCointegral_leftIntegral :=
    (fgVector_comp_fgForm_eq_id_iff _ _).2 (twistedIntegral_one_cointegral P)

/-- Link. The phase element of the system of integrals of a normalised pair is the vector of
the phase element of the pair. -/
theorem toIntegrals_phase (P : IntegralPair k A) :
    P.toIntegrals.phase = fgVector (phaseElement P) := by
  ext : 1
  refine LinearMap.ext_ring ?_
  change TensorProduct.rid k A (P.integral.lTensor A (Coalgebra.comul ((1 : k) • P.cointegral))) =
    (1 : k) • phaseElement P
  rw [one_smul, one_smul]
  rfl

/-- Link. The dual phase element of the system of integrals of a normalised pair is the form of the
dual phase element of the pair. -/
theorem toIntegrals_dualPhase (P : IntegralPair k A) :
    P.toIntegrals.dualPhase = fgForm (dualPhase P) := by
  ext : 1
  refine LinearMap.ext fun (x : A) => ?_
  change P.integral (x * ((1 : k) • P.cointegral)) = dualPhase P x
  rw [one_smul]
  rfl

/-- Link. The powers of the vector of `a` are the vectors of the powers of `a`. -/
theorem elementPow_fgVector (a : A) (n : ℕ) :
    elementPow (fgVector (k := k) a) n = fgVector (a ^ n) := by
  induction n with
  | zero =>
    ext : 1
    refine LinearMap.ext_ring ?_
    change algebraMap k A 1 = (1 : k) • a ^ 0
    simp
  | succ n ih =>
    change (λ_ (𝟙_ _)).inv ≫ (fgVector a ⊗ₘ elementPow (fgVector a) n) ≫ μ = _
    rw [ih]
    ext : 1
    refine LinearMap.ext_ring ?_
    change ((1 : k) • a) * ((1 : k) • a ^ n) = (1 : k) • a ^ (n + 1)
    simp [pow_succ']

/-- Property. On `k ⊗ k` the left unit isomorphism is the multiplication of `k`. -/
theorem lid_eq_mul' (t : TensorProduct k k k) : TensorProduct.lid k k t = LinearMap.mul' k k t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Link. The convolution powers of the form of `f` are the forms of the convolution powers of
`f`. -/
theorem formPow_fgForm (f : A →ₗ[k] k) (n : ℕ) :
    formPow (fgForm f) n = fgForm ((toConv f ^ n).ofConv) := by
  induction n with
  | zero =>
    ext : 1
    refine LinearMap.ext fun (x : A) => ?_
    change Coalgebra.counit x = ((1 : WithConv (A →ₗ[k] k))).ofConv x
    simp [LinearMap.convOne_def]
  | succ n ih =>
    change Δ ≫ (fgForm f ⊗ₘ formPow (fgForm f) n) ≫ (λ_ _).hom = _
    rw [ih, pow_succ']
    ext : 1
    refine LinearMap.ext fun (x : A) => ?_
    exact lid_eq_mul' _

/-- Link. The integer powers of the phase element of the system of integrals of a normalised
pair are the vectors of the integer powers of the phase element of the pair. -/
theorem toIntegrals_phasePow (P : IntegralPair k A) (m : ℤ) :
    P.toIntegrals.phasePow m = fgVector (phaseElementPow P m) := by
  cases m with
  | ofNat m =>
    change elementPow P.toIntegrals.phase m = _
    rw [toIntegrals_phase, elementPow_fgVector]
    rfl
  | negSucc m =>
    change elementPow (P.toIntegrals.phase ≫ fgEnd (antipode k)) (m + 1) = _
    rw [toIntegrals_phase, fgVector_comp_fgEnd, elementPow_fgVector]
    rfl

/-- Link. The integer convolution powers of the dual phase element of the system of integrals of a
normalised pair are the forms of the convolution powers of the dual phase element of the
pair. -/
theorem toIntegrals_dualPhasePow (P : IntegralPair k A) (m : ℤ) :
    P.toIntegrals.dualPhasePow m = fgForm (dualPhasePow P m) := by
  cases m with
  | ofNat m =>
    change formPow P.toIntegrals.dualPhase m = _
    rw [toIntegrals_dualPhase, formPow_fgForm]
    rfl
  | negSucc m =>
    change formPow (fgEnd (antipode k) ≫ P.toIntegrals.dualPhase) (m + 1) = _
    rw [toIntegrals_dualPhase, fgEnd_comp_fgForm, formPow_fgForm]
    rfl

/-- Link. The twisted integrals of the system of integrals of a normalised pair are the forms of the
twisted integrals `x ↦ μ (x * a ^ m)` of the pair. -/
theorem toIntegrals_twistedIntegral (P : IntegralPair k A) (m : ℤ) :
    P.toIntegrals.twistedIntegral m = fgForm (twistedIntegral P m) := by
  rw [Integrals.twistedIntegral, toIntegrals_phasePow]
  ext : 1
  refine LinearMap.ext fun (x : A) => ?_
  change P.integral (x * ((1 : k) • phaseElementPow P m)) = twistedIntegral P m x
  rw [one_smul]
  rfl

/-- Link. The twisted cointegrals of the system of integrals of a normalised pair are the vectors of
the twisted co-integrals `∑ e₁ α^m(e₂)` of the pair. -/
theorem toIntegrals_twistedCointegral (P : IntegralPair k A) (m : ℤ) :
    P.toIntegrals.twistedCointegral m = fgVector (twistedCointegral P m) := by
  rw [Integrals.twistedCointegral, toIntegrals_dualPhasePow]
  ext : 1
  refine LinearMap.ext_ring ?_
  change TensorProduct.rid k A ((dualPhasePow P m).lTensor A
    (Coalgebra.comul ((1 : k) • P.cointegral))) = (1 : k) • twistedCointegral P m
  rw [one_smul, one_smul]
  rfl

/-- Link. The endomorphism `x ↦ f(x₁) x₂ g(x₃)` of the Hopf object of `A` attached to two forms
is the endomorphism of the linear map `Kuperberg.coadjoint f g`. -/
theorem coadjointEnd_fgForm (f g : A →ₗ[k] k) :
    coadjointEnd (fgForm f) (fgForm g) = fgEnd (coadjoint f g) := rfl

/-- Link. The tilt of the system of integrals of a normalised pair is the endomorphism of the tilt
`S⁻² ∘ Ad*_α` of the pair. -/
theorem toIntegrals_tilt (P : IntegralPair k A) : P.toIntegrals.tilt = fgEnd (tilt P) := by
  rw [Integrals.tilt, endZPow_antipode, toIntegrals_dualPhase]
  change fgEnd _ *
    coadjointEnd (fgForm (dualPhase P)) (fgEnd (antipode k) ≫ fgForm (dualPhase P)) = _
  rw [fgEnd_comp_fgForm, coadjointEnd_fgForm, fgEnd_mul]
  congr 1

/-- Link. The endomorphism of a crossing with the exponents `n` and `t ≥ 0`, for the system of
integrals of a normalised pair, is the endomorphism of the linear map `S ^ n ∘ T ^ t`. -/
theorem toIntegrals_crossing (P : IntegralPair k A) (n : ℤ) (t : ℕ) :
    P.toIntegrals.crossing n t =
      fgEnd (((antipodeEquiv k A) ^ n).toLinearMap ∘ₗ tiltPow P t) := by
  rw [Integrals.crossing, endZPow_antipode, toIntegrals_tilt]
  change fgEnd _ * fgEnd (tilt P) ^ t = _
  rw [fgEnd_pow, fgEnd_mul]
  rfl

/-- Link (the inverse of the tilt). The integer powers of the tilt of the system of integrals of
a normalised pair, negative ones included, are the endomorphisms of the integer powers
`Kuperberg.tiltPow` of the tilt of the pair: the tilt is invertible, with inverse
`S² ∘ Ad*_{α⁻¹}` (`Kuperberg.tilt_comp_tiltInv`), so the default of the inverse is not taken. -/
theorem toIntegrals_endZPow_tilt (P₀ : IntegralPair k A) (t : ℤ) :
    endZPow P₀.toIntegrals.tilt t = fgEnd (tiltPow P₀ t) := by
  rw [toIntegrals_tilt]
  cases t with
  | ofNat m =>
    change fgEnd (tilt P₀) ^ m = _
    rw [fgEnd_pow]
    rfl
  | negSucc m =>
    change Ring.inverse (fgEnd (tilt P₀)) ^ (m + 1) = _
    have h := ringInverse_fgEnd (LinearEquiv.ofLinearMap (tilt P₀) (tiltInv P₀)
      (tilt_comp_tiltInv P₀) (tiltInv_comp_tilt P₀))
    change Ring.inverse (fgEnd (tilt P₀)) = fgEnd (tiltInv P₀) at h
    rw [h, fgEnd_pow]
    rfl

/-- Link. The endomorphism of a crossing with any integer exponents `n` and `t`, for the system
of integrals of a normalised pair, is the endomorphism of the linear map `S ^ n ∘ T ^ t` of
`Kuperberg.crossingMap`. -/
theorem toIntegrals_crossing_int (P₀ : IntegralPair k A) (n t : ℤ) :
    P₀.toIntegrals.crossing n t = fgEnd (crossingMap P₀ n t) := by
  rw [Integrals.crossing, endZPow_antipode, toIntegrals_endZPow_tilt, fgEnd_mul]
  rfl

/-- Example. The Hopf object of every finite-dimensional Hopf algebra over a field has a system
of integrals. -/
theorem nonempty_integrals_fgObject : Nonempty (Integrals (Hopf.fgObject k A).X) :=
  (nonempty_integralPair (k := k) (H := A)).map IntegralPair.toIntegrals

/-- Example. The category of finite-dimensional vector spaces, where the Hopf objects of the
source's main examples live, is pivotal, and there a finite-dimensional Hopf algebra has a
system of integrals whose `e_R ∘ μ_R` has the trace `1` as a linear map. -/
theorem exists_pivotal_integrals_fgObject :
    ∃ (_ : PivotalCategoryB (FGModuleCat.{u} k)) (Q : Integrals (Hopf.fgObject k A).X),
      LinearMap.trace k A (Q.rightIntegral ≫ Q.rightCointegral).hom.hom = 1 := by
  obtain ⟨p, -⟩ := PivotalSanity.exists_pivotalCategory_vec (K := k)
  obtain ⟨Q⟩ := nonempty_integrals_fgObject (k := k) (A := A)
  refine ⟨p, Q, ?_⟩
  let _ := p
  have h := Q.leftTrace_rightIntegral_comp
  rw [PivotalSanity.leftTrace_vec] at h
  exact smul_id_tensorUnit_bijective.1 (h.trans (one_smul k _).symm)

/-- Property. Every system of integrals of the Hopf object of a finite-dimensional Hopf algebra
comes from a normalised pair of right integrals: its left integral is the twisted integral of
index `1` and its left cointegral the twisted cointegral of index `1`, the source's
`μ_{1/2} = μ_L` and `e_{1/2} = e_L`. -/
theorem integrals_fgObject_eq (Q : Integrals (Hopf.fgObject k A).X) :
    ∃ P : IntegralPair k A, Q = P.toIntegrals := by
  obtain ⟨f, hf⟩ := exists_eq_fgForm Q.rightIntegral
  obtain ⟨e, he⟩ := exists_eq_fgVector Q.rightCointegral
  obtain ⟨fL, hfL⟩ := exists_eq_fgForm Q.leftIntegral
  obtain ⟨eL, heL⟩ := exists_eq_fgVector Q.leftCointegral
  have h1 : Hopf.IsRightIntegralOn k f :=
    (comul_fgForm_whiskerRight_iff f).1 (hf ▸ Q.comul_rightIntegral)
  have h2 : Hopf.IsRightIntegral k e :=
    (fgVector_whiskerRight_mul_iff e).1 (he ▸ Q.rightCointegral_mul)
  have h3 : f e = 1 :=
    (fgVector_comp_fgForm_eq_id_iff e f).1 (hf ▸ he ▸ Q.rightCointegral_rightIntegral)
  have h4 : Hopf.IsLeftIntegralOn k fL :=
    (comul_whiskerLeft_fgForm_iff fL).1 (hfL ▸ Q.comul_leftIntegral)
  have h5 : Hopf.IsLeftIntegral k eL :=
    (whiskerLeft_fgVector_mul_iff eL).1 (heL ▸ Q.leftCointegral_mul)
  have h6 : f eL = 1 :=
    (fgVector_comp_fgForm_eq_id_iff eL f).1 (hf ▸ heL ▸ Q.leftCointegral_rightIntegral)
  have h7 : fL e = 1 :=
    (fgVector_comp_fgForm_eq_id_iff e fL).1 (hfL ▸ he ▸ Q.rightCointegral_leftIntegral)
  let P : IntegralPair k A := IntegralPair.mk f e h1 h2 h3
  refine ⟨P, ?_⟩
  have h8 : fL = twistedIntegral P 1 := by
    have hne : twistedIntegral P 1 ≠ 0 := fun h0 => by
      have := twistedIntegral_one_cointegral P
      rw [h0] at this
      simp at this
    obtain ⟨c, hc⟩ := Hopf.leftIntegralOn_eq_smul hne (isLeftIntegralOn_twistedIntegral_one P) h4
    have hc1 : c = 1 := by
      have := congrArg (fun g => g e) hc
      change fL e = c • twistedIntegral P 1 P.cointegral at this
      rw [h7, twistedIntegral_one_cointegral, smul_eq_mul, mul_one] at this
      exact this.symm
    rw [hc, hc1, one_smul]
  have h9 : eL = twistedCointegral P 1 := by
    have hne : twistedCointegral P 1 ≠ 0 := fun h0 => by
      have := integral_twistedCointegral_one P
      rw [h0] at this
      simp at this
    obtain ⟨c, hc⟩ := Hopf.leftIntegral_eq_smul hne (isLeftIntegral_twistedCointegral_one P) h5
    have hc1 : c = 1 := by
      have := congrArg (fun a => f a) hc
      change f eL = f (c • twistedCointegral P 1) at this
      rw [h6, map_smul] at this
      have h10 : f (twistedCointegral P 1) = 1 := integral_twistedCointegral_one P
      rw [h10, smul_eq_mul, mul_one] at this
      exact this.symm
    rw [hc, hc1, one_smul]
  cases Q
  simp only [IntegralPair.toIntegrals, Integrals.mk.injEq] at *
  exact ⟨hf, by rw [hfL, h8], he, by rw [heL, h9]⟩

/-- Property. In every system of integrals of the Hopf object of a finite-dimensional Hopf
algebra the left integral is the twisted integral of index `1`: the source's `μ_{1/2} = μ_L`. -/
theorem Integrals.twistedIntegral_one_eq_leftIntegral (Q : Integrals (Hopf.fgObject k A).X) :
    Q.twistedIntegral 1 = Q.leftIntegral := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  exact toIntegrals_twistedIntegral P 1

/-- Property. In every system of integrals of the Hopf object of a finite-dimensional Hopf
algebra the left cointegral is the twisted cointegral of index `1`: the source's
`e_{1/2} = e_L`. -/
theorem Integrals.twistedCointegral_one_eq_leftCointegral
    (Q : Integrals (Hopf.fgObject k A).X) : Q.twistedCointegral 1 = Q.leftCointegral := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  exact toIntegrals_twistedCointegral P 1

/-- Link. On the Hopf object of a finite-dimensional Hopf algebra the contraction of the code
with one crossing is the scalar of `Kuperberg.framedContraction` for the same code. -/
theorem toIntegrals_contraction_one_crossing (b : Module.Basis ι k A) (P : IntegralPair k A)
    (m m' : ℤ) (n : Fin 1 → ℤ) (t : Fin 1 → ℕ) :
    Integrals.IsDiagramValue.contraction P.toIntegrals [(m, [(0 : Fin 1)])] [(m', [0])] n
        (fun x => t x) =
      framedContraction b P [(m, [(0 : Fin 1)])] [(m', [0])] n (fun x => t x) •
        𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  have h : framedContraction b P [(m, [(0 : Fin 1)])] [(m', [0])] n (fun x => t x) =
      twistedIntegral P m' (crossingMap P (n 0) (t 0) (twistedCointegral P m)) := by
    simp [framedContraction, contraction_one_crossing]
  rw [h, Integrals.contraction_one_crossing, toIntegrals_twistedCointegral,
    toIntegrals_twistedIntegral, toIntegrals_crossing]
  change fgVector _ ≫ fgEnd _ ≫ fgForm _ = _
  rw [fgEnd_comp_fgForm, fgVector_comp_fgForm]
  rfl

/-- Link. On the Hopf object of a finite-dimensional Hopf algebra the contraction of the code
of two circles which do not meet is the scalar of `Kuperberg.framedContraction` for the same
code. -/
theorem toIntegrals_contraction_no_crossing (b : Module.Basis ι k A) (P : IntegralPair k A)
    (m m' : ℤ) (n t : Fin 0 → ℤ) :
    Integrals.IsDiagramValue.contraction P.toIntegrals [(m, ([] : List (Fin 0)))] [(m', [])] n t =
      framedContraction b P [(m, ([] : List (Fin 0)))] [(m', [])] n t •
        𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  have h : framedContraction b P [(m, ([] : List (Fin 0)))] [(m', [])] n t =
      Coalgebra.counit (twistedCointegral P m) * twistedIntegral P m' 1 := by
    simp [framedContraction, contraction_no_crossing]
  rw [h, Integrals.contraction_no_crossing, toIntegrals_twistedCointegral,
    toIntegrals_twistedIntegral]
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change twistedIntegral P m' (algebraMap k A (Coalgebra.counit ((1 : k) • twistedCointegral P m)))
    = (Coalgebra.counit (twistedCointegral P m) * twistedIntegral P m' 1) • (1 : k)
  rw [one_smul, Algebra.algebraMap_eq_smul_one, map_smul]
  simp

/-- Link. On the Hopf object of a finite-dimensional Hopf algebra the contraction of the code
with two crossings, whose factors leave the coproduct of the lower circle in the order in which
the upper circle multiplies them, is the scalar of `Kuperberg.framedContraction` for the same
code. -/
theorem toIntegrals_contraction_two_crossings (b : Module.Basis ι k A) (P : IntegralPair k A)
    (m m' : ℤ) (n : Fin 2 → ℤ) (t : Fin 2 → ℕ) :
    Integrals.IsDiagramValue.contraction P.toIntegrals [(m, [(0 : Fin 2), 1])] [(m', [0, 1])] n
        (fun x => t x) =
      framedContraction b P [(m, [(0 : Fin 2), 1])] [(m', [0, 1])] n (fun x => t x) •
        𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  have h : framedContraction b P [(m, [(0 : Fin 2), 1])] [(m', [0, 1])] n (fun x => t x) =
      twistedIntegral P m' (LinearMap.mul' k A
        (TensorProduct.map (crossingMap P (n 0) (t 0)) (crossingMap P (n 1) (t 1))
          (Coalgebra.comul (twistedCointegral P m)))) := by
    simp [framedContraction, contraction_two_crossings]
  rw [h, Integrals.contraction_two_crossings, toIntegrals_twistedCointegral,
    toIntegrals_twistedIntegral, toIntegrals_crossing, toIntegrals_crossing]
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change twistedIntegral P m' (LinearMap.mul' k A
      (TensorProduct.map (crossingMap P (n 0) (t 0)) (crossingMap P (n 1) (t 1))
        (Coalgebra.comul ((1 : k) • twistedCointegral P m)))) =
    twistedIntegral P m' (LinearMap.mul' k A
      (TensorProduct.map (crossingMap P (n 0) (t 0)) (crossingMap P (n 1) (t 1))
        (Coalgebra.comul (twistedCointegral P m)))) • (1 : k)
  rw [one_smul, smul_eq_mul, mul_one]

/-- Link. On the Hopf object of a finite-dimensional Hopf algebra the contraction of the code
with two lower circles, which one upper circle meets one after the other, is the scalar of
`Kuperberg.framedContraction` for the same code. -/
theorem toIntegrals_contraction_two_lower (b : Module.Basis ι k A) (P : IntegralPair k A)
    (m₀ m₁ m' : ℤ) (n : Fin 2 → ℤ) (t : Fin 2 → ℕ) :
    Integrals.IsDiagramValue.contraction P.toIntegrals [(m₀, [(0 : Fin 2)]), (m₁, [1])]
        [(m', [0, 1])] n (fun x => t x) =
      framedContraction b P [(m₀, [(0 : Fin 2)]), (m₁, [1])] [(m', [0, 1])] n (fun x => t x) •
        𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  have h : framedContraction b P [(m₀, [(0 : Fin 2)]), (m₁, [1])] [(m', [0, 1])] n
      (fun x => t x) = twistedIntegral P m' (crossingMap P (n 0) (t 0) (twistedCointegral P m₀) *
        crossingMap P (n 1) (t 1) (twistedCointegral P m₁)) := by
    simp [framedContraction, contraction_two_lower_one_upper]
  rw [h, Integrals.contraction_two_lower, toIntegrals_twistedCointegral,
    toIntegrals_twistedCointegral, toIntegrals_twistedIntegral, toIntegrals_crossing,
    toIntegrals_crossing]
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change twistedIntegral P m' (crossingMap P (n 0) (t 0) ((1 : k) • twistedCointegral P m₀) *
      crossingMap P (n 1) (t 1) ((1 : k) • twistedCointegral P m₁)) =
    twistedIntegral P m' (crossingMap P (n 0) (t 0) (twistedCointegral P m₀) *
        crossingMap P (n 1) (t 1) (twistedCointegral P m₁)) • (1 : k)
  rw [one_smul, one_smul, smul_eq_mul, mul_one]

/-- Link (every code). On the Hopf object of a finite-dimensional Hopf algebra `A`, with the
system of integrals of a normalised pair, the contraction of every code in which every crossing
stands exactly once on the lower circles and exactly once on the upper circles is the scalar
`Kuperberg.framedContraction` of `A` for the same circles, crossings and integers, times the
identity of the unit object: in both the factors of the coproduct of a lower circle go to its
crossings in the order of its list. -/
theorem toIntegrals_contraction {X : Type*} [Fintype X] [DecidableEq X] (b : Module.Basis ι k A)
    (P : IntegralPair k A) (lower upper : List (ℤ × List X)) (n t : X → ℤ)
    (hl : ∀ x, (lower.flatMap Prod.snd).count x = 1)
    (hu : ∀ x, (upper.flatMap Prod.snd).count x = 1) :
    Integrals.IsDiagramValue.contraction P.toIntegrals lower upper n t =
      framedContraction b P lower upper n t • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [contraction_fg_eq_smul b P.toIntegrals (twistedCointegral P) (twistedIntegral P)
    (crossingMap P) (toIntegrals_twistedCointegral P) (toIntegrals_twistedIntegral P)
    (toIntegrals_crossing_int P) lower upper n t hl hu]
  rfl

/-- Property (the rule of connected sums). On the Hopf object of a finite-dimensional Hopf
algebra, take two codes, with crossings `X` and `Y`, in each of which every crossing stands
once on the lower and once on the upper circles. The contraction of their disjoint union, which
has the circles and the crossings of both, is the composite of the two contractions, their
product as endomorphisms of the unit object: a connected sum of two framed diagrams has the
product of their scalars. -/
theorem toIntegrals_contraction_sum {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (P : IntegralPair k A) (lower₁ upper₁ : List (ℤ × List X))
    (n₁ t₁ : X → ℤ) (lower₂ upper₂ : List (ℤ × List Y)) (n₂ t₂ : Y → ℤ)
    (hl₁ : ∀ x, (lower₁.flatMap Prod.snd).count x = 1)
    (hu₁ : ∀ x, (upper₁.flatMap Prod.snd).count x = 1)
    (hl₂ : ∀ y, (lower₂.flatMap Prod.snd).count y = 1)
    (hu₂ : ∀ y, (upper₂.flatMap Prod.snd).count y = 1) :
    Integrals.IsDiagramValue.contraction P.toIntegrals
        ((lower₁.map fun c => (c.1, c.2.map Sum.inl)) ++
          lower₂.map fun c => (c.1, c.2.map Sum.inr))
        ((upper₁.map fun c => (c.1, c.2.map Sum.inl)) ++
          upper₂.map fun c => (c.1, c.2.map Sum.inr))
        (Sum.elim n₁ n₂) (Sum.elim t₁ t₂) =
      Integrals.IsDiagramValue.contraction P.toIntegrals lower₁ upper₁ n₁ t₁ ≫
        Integrals.IsDiagramValue.contraction P.toIntegrals lower₂ upper₂ n₂ t₂ := by
  have b := Module.finBasis k A
  rw [toIntegrals_contraction b P lower₁ upper₁ n₁ t₁ hl₁ hu₁,
    toIntegrals_contraction b P lower₂ upper₂ n₂ t₂ hl₂ hu₂,
    toIntegrals_contraction b P _ _ _ _
      (fun z => by
        rw [count_flatMap_append]
        rcases z with x | y
        · rw [count_flatMap_map_of_injective Sum.inl_injective,
            count_flatMap_map_of_forall_ne (fun _ => Sum.inr_ne_inl), hl₁]
        · rw [count_flatMap_map_of_injective Sum.inr_injective,
            count_flatMap_map_of_forall_ne (fun _ => Sum.inl_ne_inr), hl₂])
      (fun z => by
        rw [count_flatMap_append]
        rcases z with x | y
        · rw [count_flatMap_map_of_injective Sum.inl_injective,
            count_flatMap_map_of_forall_ne (fun _ => Sum.inr_ne_inl), hu₁]
        · rw [count_flatMap_map_of_injective Sum.inr_injective,
            count_flatMap_map_of_forall_ne (fun _ => Sum.inl_ne_inr), hu₂]),
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  rw [framedContraction_sum b P lower₁ upper₁ n₁ t₁ lower₂ upper₂ n₂ t₂]

end FG

section Sweedler

open Hopf Hopf.Sweedler

variable (k : Type u) [Field k]

/-- Value. On Sweedler's algebra the phase element of every system of integrals from a
normalised pair is the vector of the group-like element `g`. -/
theorem toIntegrals_phase_sweedler (P : IntegralPair k (Sweedler k)) :
    P.toIntegrals.phase = fgVector g := by
  rw [toIntegrals_phase, phaseElement_sweedler]

/-- Non-example. On Sweedler's algebra the counit is not the right integral of a system of
integrals: `ε(g₁) g₂ = g` is not `ε(g) 1 = 1`. -/
theorem rightIntegral_ne_counit_sweedler (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    Q.rightIntegral ≠ ε := by
  refine Q.rightIntegral_ne_counit fun h => ?_
  have h2 := congrArg (fun f => f.hom.hom (g : Sweedler k)) h
  change algebraMap k (Sweedler k) (Coalgebra.counit (g : Sweedler k)) = g at h2
  have h3 : Coalgebra.counit (R := k) (g : Sweedler k) = 1 := isGroupLikeElem_g.counit_eq_one
  rw [h3, map_one] at h2
  exact one_ne_g one_ne_zero h2

/-- Value. On Sweedler's algebra the right integral of every system of integrals vanishes at
the unit: it is a multiple of the coordinate along `g x`. -/
theorem unit_rightIntegral_sweedler (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    η ≫ Q.rightIntegral = 0 := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  obtain ⟨c, -, hc, -⟩ := (sweedlerPair k).exists_smul P
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change P.integral (algebraMap k (Sweedler k) 1) = 0
  rw [hc]
  simp

/-- Value. On Sweedler's algebra the left integral of every system of integrals vanishes at the
unit: it is a multiple of the coordinate along `x`. -/
theorem unit_leftIntegral_sweedler (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    η ≫ Q.leftIntegral = 0 := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  obtain ⟨c, hc0, hc, he⟩ := (sweedlerPair k).exists_smul P
  have h : twistedIntegral P 1 = c • twistedIntegral (sweedlerPair k) 1 :=
    twistedIntegral_eq_smul (sweedlerPair k) P hc 1
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change twistedIntegral P 1 (algebraMap k (Sweedler k) 1) = 0
  rw [h, twistedIntegral_one_sweedler _ rfl]
  simp

/-- Value. On Sweedler's algebra the right integral of every system of integrals is a multiple
of the coordinate along `g x`. -/
theorem rightIntegral_sweedler (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    ∃ c : k, Q.rightIntegral = fgForm (c • coeffGXLin) := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  obtain ⟨c, -, hc, -⟩ := (sweedlerPair k).exists_smul P
  refine ⟨-c, ?_⟩
  change fgForm P.integral = _
  rw [hc, sweedlerPair_integral, smul_neg, ← neg_smul]

/-- Value. On Sweedler's algebra the left integral of every system of integrals is a multiple
of the coordinate along `x`. -/
theorem leftIntegral_sweedler (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    ∃ c : k, Q.leftIntegral = fgForm (c • coeffXLin) := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  obtain ⟨c, -, hc, -⟩ := (sweedlerPair k).exists_smul P
  refine ⟨c, ?_⟩
  change fgForm (twistedIntegral P 1) = _
  rw [twistedIntegral_eq_smul (sweedlerPair k) P hc 1, twistedIntegral_one_sweedler _ rfl]

/-- Value. On Sweedler's algebra the right cointegral of every system of integrals is a
multiple of `x - g x`. -/
theorem rightCointegral_sweedler (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    ∃ c : k, Q.rightCointegral = fgVector (c • (x - gx)) := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  obtain ⟨c, -, -, he⟩ := (sweedlerPair k).exists_smul P
  refine ⟨c⁻¹, ?_⟩
  change fgVector P.cointegral = _
  rw [he, sweedlerPair_cointegral]

/-- Value. On Sweedler's algebra the left cointegral of every system of integrals is a multiple
of `x + g x`. -/
theorem leftCointegral_sweedler (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    ∃ c : k, Q.leftCointegral = fgVector (c • (x + gx)) := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  obtain ⟨c, -, -, he⟩ := (sweedlerPair k).exists_smul P
  refine ⟨-c⁻¹, ?_⟩
  change fgVector (twistedCointegral P 1) = _
  rw [twistedCointegral_eq_smul (sweedlerPair k) P he 1,
    (twistedCointegral_one_sweedler _ rfl).1, smul_neg, ← neg_smul]

/-- Value. On Sweedler's algebra the left integral of every system of integrals takes the value
`q = -1` at the left cointegral, whereas the three other pairings are `1`. -/
theorem leftCointegral_leftIntegral_sweedler (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    Q.leftCointegral ≫ Q.leftIntegral = (-1 : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  change fgVector (twistedCointegral P 1) ≫ fgForm (twistedIntegral P 1) = _
  rw [fgVector_comp_fgForm, (isLeftIntegral_twistedCointegral_one_sweedler P).2]

/-- Value. On Sweedler's algebra the code with one crossing which carries the square of the
antipode, between circles with the right cointegral and the right integral, has the value
`-1`: the square of the antipode multiplies the right cointegral by `q = -1`. -/
theorem toIntegrals_contraction_sweedler_sq :
    Integrals.IsDiagramValue.contraction (sweedlerPair k).toIntegrals [(0, [(0 : Fin 1)])]
        [(0, [0])] (fun _ => 2)
      (fun _ => 0) = (-1 : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  have h := toIntegrals_contraction_one_crossing Sweedler.basis (sweedlerPair k) 0 0
    (fun _ => 2) (fun _ => 0)
  have h2 : framedContraction Sweedler.basis (sweedlerPair k) [(0, [(0 : Fin 1)])] [(0, [0])]
      (fun _ => 2) (fun _ => ((0 : ℕ) : ℤ)) = -1 := by
    simp [framedContraction, contraction_one_crossing, crossingMap, sq]
  rw [h2] at h
  exact h

end Sweedler

end Kuperberg
