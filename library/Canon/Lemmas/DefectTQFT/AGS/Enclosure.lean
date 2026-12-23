import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.DefectTQFT.AGS.CrossingOperators
import Canon.TensorCat.Modular

/-!
# Enclosed loops

A loop `χ` encloses a loop `φ` when, on two strands, the operators of `φ` on the outer strand
commute with the operators of `χ` on the inner strand followed by the crossing.  A loop encloses
itself, a product encloses what either of its factors encloses, and the commutator of two linked
loops, corrected by the square of the twist, is a loop that encloses both.

## Main definitions

* `DefectTQFT.IsEnclosed`: enclosed loops.
* `DefectTQFT.commutatorFamily`: the loop around two linked loops.

## Main results

* `DefectTQFT.isActionFamily_commutatorFamily`
* `DefectTQFT.isEnclosed_commutatorFamily_first`, `DefectTQFT.isEnclosed_commutatorFamily_second`
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory TensorCat AGS MulOpposite
open scoped commutatorElement

namespace DefectTQFT

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {W : C}

/-- The loop `χ` encloses the loop `φ`. -/
def IsEnclosed (χ φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) : Prop :=
  ∀ U V : C, conjLeft V (φ U) ≫ (α_ U V W).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫
      (α_ U V W).hom ≫ U ◁ χ V =
    (α_ U V W).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ (α_ U V W).hom ≫
      U ◁ χ V ≫ conjLeft V (φ U)

/-- A family of automorphisms natural in the strand. -/
def IsNaturalOperator (x : OperatorGroup W) : Prop :=
  ∀ {V V' : C} (f : V ⟶ V'), f ▷ W ≫ (x V').hom = (x V).hom ≫ f ▷ W

omit [BraidedCategory C] in
/-- Natural operators are closed under products. -/
theorem IsNaturalOperator.mul {x y : OperatorGroup W} (hx : IsNaturalOperator x)
    (hy : IsNaturalOperator y) : IsNaturalOperator (x * y) := fun f => by
  simp only [Pi.mul_apply, Aut.mul_hom, reassoc_of% hy f, hx f, Category.assoc]

omit [BraidedCategory C] in
/-- Natural operators are closed under inverses. -/
theorem IsNaturalOperator.inv {x : OperatorGroup W} (hx : IsNaturalOperator x) :
    IsNaturalOperator x⁻¹ := fun {V V'} f => by
  simp only [Pi.inv_apply, Aut.inv_hom]
  exact (Iso.eq_inv_comp (x V)).2 (by
    rw [← Category.assoc, ← hx f]
    exact (Category.assoc _ _ _).trans ((congrArg (f ▷ W ≫ ·) (x V').hom_inv_id).trans
      (Category.comp_id _)))

omit [BraidedCategory C] in
/-- The twist of the strand is natural. -/
theorem isNaturalOperator_strandTwist (θ : 𝟭 C ≅ 𝟭 C) :
    IsNaturalOperator (strandTwist θ W) := fun {V V'} f => by
  obtain ⟨t, ht⟩ : ∃ t : V ⟶ V, t = θ.hom.app V := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : V' ⟶ V', t' = θ.hom.app V' := ⟨_, rfl⟩
  have e : f ≫ t' = t ≫ f := by subst ht ht'; exact θ.hom.naturality f
  rw [show (strandTwist θ W V).hom = t ▷ W by subst ht; rfl,
    show (strandTwist θ W V').hom = t' ▷ W by subst ht'; rfl, ← comp_whiskerRight, e,
    comp_whiskerRight]

variable [RightRigidCategory C] {φ ψ χ χ' : ∀ V : C, V ⊗ W ⟶ V ⊗ W}

/-- An enclosed loop, read among the automorphisms of two strands. -/
theorem isEnclosed_iff (hχ : IsActionFamily χ) (hφ : IsActionFamily φ) :
    IsEnclosed χ φ ↔ ∀ U V : C, Commute (innerStrand U (familyAut hχ V) * crossing U V W)
      (outerStrand V (familyAut hφ U)) := by
  refine forall_congr' fun U => forall_congr' fun V => ⟨fun h => Iso.ext ?_, fun h => ?_⟩
  · simpa [Aut.mul_hom, familyAut_hom] using h
  · simpa [Aut.mul_hom, familyAut_hom] using congrArg Iso.hom h.eq

/-- A loop encloses itself. -/
theorem isEnclosed_self (hφ : IsActionFamily φ) : IsEnclosed φ φ :=
  (isEnclosed_iff hφ hφ).2 fun U V =>
    (swap_familyAut hφ U V).trans (mul_assoc _ _ _)

/-- A product encloses what its first factor encloses and its second factor leaves apart. -/
theorem IsEnclosed.productFamily_left (hφ : IsActionFamily φ) (hχ : IsActionFamily χ)
    (hχ' : IsActionFamily χ') (hap : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ χ')
    (h : IsEnclosed χ φ) (h' : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ χ') :
    IsEnclosed (productFamily χ χ') φ := by
  refine (isEnclosed_iff (isActionFamily_productFamily hχ hχ' hap) hφ).2 fun U V => ?_
  have hmul : familyAut (isActionFamily_productFamily hχ hχ' hap) V =
      familyAut hχ V * familyAut hχ' V := Iso.ext rfl
  have e := ((isEnclosed_iff hχ hφ).1 h U V).mul_left (commute_of_exchange' hφ hχ' h' U V)
  rw [hmul, map_mul]
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel_right] at e

/-- A product encloses what its second factor encloses and its first factor leaves apart. -/
theorem IsEnclosed.productFamily_right (hφ : IsActionFamily φ) (hχ : IsActionFamily χ)
    (hχ' : IsActionFamily χ') (hap : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ χ')
    (h : IsEnclosed χ' φ) (h' : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ φ) :
    IsEnclosed (productFamily χ χ') φ := by
  refine (isEnclosed_iff (isActionFamily_productFamily hχ hχ' hap) hφ).2 fun U V => ?_
  have hmul : familyAut (isActionFamily_productFamily hχ hχ' hap) V =
      familyAut hχ V * familyAut hχ' V := Iso.ext rfl
  rw [hmul, map_mul, mul_assoc]
  exact (commute_of_exchange hχ hφ h' U V).mul_left ((isEnclosed_iff hχ' hφ).1 h U V)

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- The operators of the loop around two linked loops. -/
noncomputable def commutatorOperator (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ) :
    OperatorGroup W :=
  (strandTwist θ W ^ 2)⁻¹ * ⁅familyAut hφ, (familyAut hψ)⁻¹⁆

/-- The loop around two linked loops. -/
noncomputable def commutatorFamily (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ) (V : C) :
    V ⊗ W ⟶ V ⊗ W :=
  (commutatorOperator θ hφ hψ V).hom

variable {θ}

/-- The commutator on the product of two strands. -/
theorem conjAut_commutator (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) (U V : C) :
    (α_ U V W).conjAut (⁅familyAut hφ, (familyAut hψ)⁻¹⁆ (U ⊗ V)) =
      crossing U V W * crossing U V W *
        (outerStrand V (⁅familyAut hφ, (familyAut hψ)⁻¹⁆ U) *
          innerStrand U (⁅familyAut hφ, (familyAut hψ)⁻¹⁆ V)) := by
  have e := congrArg unop (crossingRelations hφ hψ h U V).commutator_mul
  simp only [MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op] at e
  simp only [commutatorElement_def, inv_inv, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv,
    conjAut_familyAut]
  simpa only [mul_assoc] using e

/-- The commutator of two loops commutes with what the loop around them commutes with. -/
theorem commute_commutatorOperator (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ) {U V : C}
    {a : Aut (U ⊗ W)}
    (h : Commute (innerStrand U (⁅familyAut hφ, (familyAut hψ)⁻¹⁆ V) * crossing U V W)
      (outerStrand V a)) :
    Commute (innerStrand U (commutatorOperator θ hφ hψ V) * crossing U V W) (outerStrand V a) := by
  simp only [commutatorOperator, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_mul, map_inv,
    map_pow, mul_assoc]
  exact (((commute_innerStrand_strandTwist θ a).pow_left 2).inv_left).mul_left h

omit [RightRigidCategory C] in
/-- The twist on the product of two strands. -/
theorem conjAut_strandTwist (htw : IsTwist θ) (U V : C) :
    (α_ U V W).conjAut (strandTwist θ W (U ⊗ V)) = crossing U V W *
      (outerStrand V (strandTwist θ W U) * innerStrand U (strandTwist θ W V)) := by
  refine Iso.ext ?_
  obtain ⟨t, ht⟩ : ∃ t : U ⊗ V ⟶ U ⊗ V, t = θ.hom.app (U ⊗ V) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : U ⟶ U, u = θ.hom.app U := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : V ⟶ V, v = θ.hom.app V := ⟨_, rfl⟩
  have e : t = ((β_ U V).hom ≫ (β_ V U).hom) ≫ (u ⊗ₘ v) := by
    subst ht hu hv; exact (htw U V).trans (by simp)
  have hc : ((β_ U V).hom ≫ (β_ V U).hom) ≫ (u ⊗ₘ v) =
      (u ⊗ₘ v) ≫ ((β_ U V).hom ≫ (β_ V U).hom) := by
    rw [Category.assoc, ← BraidedCategory.braiding_naturality,
      ← BraidedCategory.braiding_naturality_assoc]
  show (α_ U V W).inv ≫ (strandTwist θ W (U ⊗ V)).hom ≫ (α_ U V W).hom = _
  rw [show (strandTwist θ W (U ⊗ V)).hom = t ▷ W by subst ht; rfl, e, hc, Aut.mul_hom,
    Aut.mul_hom, innerStrand_hom, outerStrand_hom,
    show (strandTwist θ W U).hom = u ▷ W by subst hu; rfl,
    show (strandTwist θ W V).hom = v ▷ W by subst hv; rfl, conjLeft_whiskerRight, crossing_hom]
  simp only [MonoidalCategory.tensorHom_def', comp_whiskerRight, Category.assoc]
  monoidal

/-- **The loop around two linked loops is multiplicative.** -/
theorem isActionFamily_commutatorFamily (htw : IsTwist θ) (hφ : IsActionFamily φ)
    (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) :
    IsActionFamily (commutatorFamily θ hφ hψ) where
  natural f := by
    have hn : ∀ {χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hχ : IsActionFamily χ),
        IsNaturalOperator (familyAut hχ) := fun hχ _ _ f => hχ.natural f
    refine IsNaturalOperator.mul ?_ ?_ f
    · rw [sq]
      exact IsNaturalOperator.inv
        (IsNaturalOperator.mul (isNaturalOperator_strandTwist θ) (isNaturalOperator_strandTwist θ))
    · rw [commutatorElement_def, inv_inv]
      exact IsNaturalOperator.mul (IsNaturalOperator.mul (IsNaturalOperator.mul (hn hφ)
        (IsNaturalOperator.inv (hn hψ))) (IsNaturalOperator.inv (hn hφ))) (hn hψ)
  tensor U V := by
    have e : (α_ U V W).conjAut (commutatorOperator θ hφ hψ (U ⊗ V)) =
        outerStrand V (commutatorOperator θ hφ hψ U) *
          innerStrand U (commutatorOperator θ hφ hψ V) := by
      simp only [commutatorOperator, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_mul, map_inv,
        map_pow, conjAut_strandTwist htw, conjAut_commutator hφ hψ h]
      have hu : Commute (outerStrand V (strandTwist θ W U))
          (innerStrand U (strandTwist θ W V)) :=
        (commute_innerStrand_strandTwist θ _).symm
      have hqv : Commute (crossing U V W) (innerStrand U (strandTwist θ W V)) :=
        (commute_innerStrand_strandTwist_crossing θ).symm
      have hqu : Commute (crossing U V W) (outerStrand V (strandTwist θ W U)) :=
        commute_crossing_outerStrand_strandTwist θ
      have hvc := commute_innerStrand_strandTwist (V := V) θ
        (⁅familyAut hφ, (familyAut hψ)⁻¹⁆ U)
      generalize crossing U V W = q at *
      generalize outerStrand V (strandTwist θ W U) = u at *
      generalize innerStrand U (strandTwist θ W V) = v at *
      generalize outerStrand V (⁅familyAut hφ, (familyAut hψ)⁻¹⁆ U) = cu at *
      generalize innerStrand U (⁅familyAut hφ, (familyAut hψ)⁻¹⁆ V) = cv at *
      rw [(hqu.mul_right hqv).mul_pow, hu.mul_pow, mul_inv_rev, mul_inv_rev,
        ← (hu.pow_pow 2 2).inv_inv.eq, ← sq q,
        mul_assoc ((u ^ 2)⁻¹ * (v ^ 2)⁻¹), inv_mul_cancel_left, mul_assoc, ← mul_assoc _ cu,
        (hvc.pow_left 2).inv_left.eq]
      simp only [mul_assoc]
    have e' := congrArg Iso.hom e
    rw [Aut.mul_hom, innerStrand_hom, outerStrand_hom, Iso.conjAut_hom, Iso.conj_apply] at e'
    simp only [commutatorFamily]
    rw [← e']
    simp
  unit := by
    have ht : θ.hom.app (𝟙_ C) = 𝟙 _ := BalancedCategory.twist_unit_of_tensor (fun X => θ.app X)
      (fun f => θ.hom.naturality f) (fun X Y => by simpa using htw X Y)
    have h₁ : ∀ {χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hχ : IsActionFamily χ),
        familyAut hχ (𝟙_ C) = 1 := fun hχ => Iso.ext hχ.unit
    have h₂ : strandTwist θ W (𝟙_ C) = 1 := Iso.ext (by
      show θ.hom.app (𝟙_ C) ▷ W = _
      rw [ht]
      exact id_whiskerRight _ _)
    simp [commutatorFamily, commutatorOperator, commutatorElement_def, h₁, h₂]
    rfl

/-- **The loop around two linked loops encloses the first.** -/
theorem isEnclosed_commutatorFamily_first (htw : IsTwist θ) (hφ : IsActionFamily φ)
    (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) :
    IsEnclosed (commutatorFamily θ hφ hψ) φ := by
  refine (isEnclosed_iff (isActionFamily_commutatorFamily htw hφ hψ h) hφ).2 fun U V => ?_
  have e := congrArg unop (crossingRelations hφ hψ h U V).enclosed_first
  simp only [MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op, ← mul_assoc] at e
  rw [show familyAut (isActionFamily_commutatorFamily htw hφ hψ h) V =
    commutatorOperator θ hφ hψ V from Iso.ext rfl]
  refine commute_commutatorOperator hφ hψ ?_
  simp only [commutatorElement_def, inv_inv, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv]
  simpa only [commute_iff_eq, ← mul_assoc] using e

/-- **The loop around two linked loops encloses the second.** -/
theorem isEnclosed_commutatorFamily_second (htw : IsTwist θ) (hφ : IsActionFamily φ)
    (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) :
    IsEnclosed (commutatorFamily θ hφ hψ) ψ := by
  refine (isEnclosed_iff (isActionFamily_commutatorFamily htw hφ hψ h) hψ).2 fun U V => ?_
  have e := congrArg unop (crossingRelations hφ hψ h U V).enclosed_second
  simp only [MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op, ← mul_assoc] at e
  rw [show familyAut (isActionFamily_commutatorFamily htw hφ hψ h) V =
    commutatorOperator θ hφ hψ V from Iso.ext rfl]
  refine commute_commutatorOperator hφ hψ ?_
  simp only [commutatorElement_def, inv_inv, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv]
  simpa only [commute_iff_eq, ← mul_assoc] using e

end DefectTQFT
