import Canon.Lemmas.DefectTQFT.AGS.CommutatorCrossing
import Canon.Lemmas.DefectTQFT.AGS.LoopOperators
import Mathlib.CategoryTheory.Conj

/-!
# The operators of loops on two strands

On two strands `U`, `V` beside `W` the operators of either strand and the double braiding of the
strands are automorphisms of `U ⊗ (V ⊗ W)`.  The laws of multiplicative families and of exchange
are relations between them in this group.

## Main definitions

* `DefectTQFT.innerStrand`, `DefectTQFT.outerStrand`: the operators of either strand.
* `DefectTQFT.crossing`: the double braiding of the strands.

## Main results

* `DefectTQFT.crossingRelations`: the relations of two linked loops.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory AGS MulOpposite

namespace DefectTQFT

variable {C : Type*} [Category C] [MonoidalCategory C] {W : C}

/-- The operators of the inner strand. -/
def innerStrand (U : C) {V : C} : Aut (V ⊗ W) →* Aut (U ⊗ (V ⊗ W)) :=
  Functor.mapAut (V ⊗ W) (tensorLeft U)

variable [BraidedCategory C]

/-- The two strands interchanged. -/
def strandSwap (U V W : C) : U ⊗ (V ⊗ W) ≅ V ⊗ (U ⊗ W) :=
  (α_ U V W).symm ≪≫ whiskerRightIso (β_ U V) W ≪≫ α_ V U W

/-- The operators of the outer strand, carried past the inner one. -/
def outerStrand {U : C} (V : C) : Aut (U ⊗ W) →* Aut (U ⊗ (V ⊗ W)) :=
  (strandSwap U V W).symm.conjAut.toMonoidHom.comp (innerStrand V)

/-- The double braiding of the strands. -/
def crossing (U V W : C) : Aut (U ⊗ (V ⊗ W)) :=
  strandSwap U V W ≪≫ strandSwap V U W

variable {U V : C}

omit [BraidedCategory C] in
@[simp]
theorem innerStrand_hom (a : Aut (V ⊗ W)) : (innerStrand U a).hom = U ◁ a.hom := rfl

@[simp]
theorem outerStrand_hom (a : Aut (U ⊗ W)) : (outerStrand V a).hom = conjLeft V a.hom := by
  simp [outerStrand, Iso.conjAut_hom, Iso.conj_apply, innerStrand, Functor.mapAut, strandSwap,
    conjLeft]
  rfl

@[simp]
theorem crossing_hom (U V W : C) : (crossing U V W).hom =
    (α_ U V W).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ (α_ U V W).hom := by
  simp [crossing, strandSwap]

/-- The twist of the inner strand commutes with the operators of the outer one. -/
theorem commute_innerStrand_strandTwist (θ : 𝟭 C ≅ 𝟭 C) (a : Aut (U ⊗ W)) :
    Commute (innerStrand U (strandTwist θ W V)) (outerStrand V a) :=
  Iso.ext (by
    show (outerStrand V a).hom ≫ (innerStrand U (strandTwist θ W V)).hom =
      (innerStrand U (strandTwist θ W V)).hom ≫ (outerStrand V a).hom
    rw [outerStrand_hom, innerStrand_hom]
    obtain ⟨t, ht⟩ : ∃ t : V ⟶ V, t = θ.hom.app V := ⟨_, rfl⟩
    rw [show (strandTwist θ W V).hom = t ▷ W by subst ht; rfl]
    exact (conjLeft_naturality (P := V) (P' := V) t a.hom).symm)

/-- The twist of the inner strand commutes with the crossing. -/
theorem commute_innerStrand_strandTwist_crossing (θ : 𝟭 C ≅ 𝟭 C) :
    Commute (innerStrand U (strandTwist θ W V)) (crossing U V W) :=
  Iso.ext (by
    show (crossing U V W).hom ≫ (innerStrand U (strandTwist θ W V)).hom =
      (innerStrand U (strandTwist θ W V)).hom ≫ (crossing U V W).hom
    rw [crossing_hom, innerStrand_hom]
    obtain ⟨t, ht⟩ : ∃ t : V ⟶ V, t = θ.hom.app V := ⟨_, rfl⟩
    rw [show (strandTwist θ W V).hom = t ▷ W by subst ht; rfl,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      braiding_naturality_right_assoc, braiding_naturality_left]
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle])

/-- The twist of the outer strand commutes with the operators of the inner one. -/
theorem commute_outerStrand_strandTwist (θ : 𝟭 C ≅ 𝟭 C) (a : Aut (V ⊗ W)) :
    Commute (innerStrand U a) (outerStrand V (strandTwist θ W U)) :=
  Iso.ext (by
    obtain ⟨t, ht⟩ : ∃ t : U ⟶ U, t = θ.hom.app U := ⟨_, rfl⟩
    rw [Aut.mul_hom, Aut.mul_hom, innerStrand_hom, outerStrand_hom,
      show (strandTwist θ W U).hom = t ▷ W by subst ht; rfl, conjLeft_whiskerRight]
    exact (whisker_exchange t a.hom).symm)

/-- The twist of the outer strand commutes with the crossing. -/
theorem commute_crossing_outerStrand_strandTwist (θ : 𝟭 C ≅ 𝟭 C) :
    Commute (crossing U V W) (outerStrand V (strandTwist θ W U)) :=
  Iso.ext (by
    obtain ⟨t, ht⟩ : ∃ t : U ⟶ U, t = θ.hom.app U := ⟨_, rfl⟩
    rw [Aut.mul_hom, Aut.mul_hom, crossing_hom, outerStrand_hom,
      show (strandTwist θ W U).hom = t ▷ W by subst ht; rfl, conjLeft_whiskerRight]
    simp only [Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      braiding_naturality_left_assoc, braiding_naturality_right]
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_left])

variable [RightRigidCategory C] {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}

/-- A multiplicative family at a product of strands. -/
theorem conjAut_familyAut (hφ : IsActionFamily φ) (U V : C) :
    (α_ U V W).conjAut (familyAut hφ (U ⊗ V)) =
      outerStrand V (familyAut hφ U) * innerStrand U (familyAut hφ V) :=
  Iso.ext (by
    show (α_ U V W).inv ≫ φ (U ⊗ V) ≫ (α_ U V W).hom =
      (innerStrand U (familyAut hφ V)).hom ≫ (outerStrand V (familyAut hφ U)).hom
    rw [outerStrand_hom, innerStrand_hom, hφ.tensor]
    simp [familyAut_hom])

/-- A multiplicative family of the product in the other order. -/
theorem swap_familyAut (hφ : IsActionFamily φ) (U V : C) :
    innerStrand U (familyAut hφ V) * crossing U V W * outerStrand V (familyAut hφ U) =
      outerStrand V (familyAut hφ U) * innerStrand U (familyAut hφ V) * crossing U V W := by
  refine Iso.ext ?_
  have e : (β_ V U).hom ▷ W ≫ φ (U ⊗ V) = φ (V ⊗ U) ≫ (β_ V U).hom ▷ W :=
    hφ.natural (β_ V U).hom
  rw [hφ.tensor U V, hφ.tensor V U] at e
  have e' := congrArg (fun m => (α_ V U W).inv ≫ m ≫ (α_ U V W).hom) e
  show (outerStrand V (familyAut hφ U)).hom ≫ (crossing U V W).hom ≫
      (innerStrand U (familyAut hφ V)).hom =
    (crossing U V W).hom ≫ (innerStrand U (familyAut hφ V)).hom ≫
      (outerStrand V (familyAut hφ U)).hom
  simp only [outerStrand_hom, innerStrand_hom, crossing_hom, familyAut_hom]
  have hb : conjLeft U (φ V) = (strandSwap V U W).hom ≫ U ◁ φ V ≫ (strandSwap V U W).inv := by
    simp [strandSwap, conjLeft]
  have hb' : conjLeft V (φ U) = (strandSwap U V W).hom ≫ V ◁ φ U ≫ (strandSwap U V W).inv := by
    simp [strandSwap, conjLeft]
  have hB : ∀ {Z : C} (f : U ⊗ (V ⊗ W) ⟶ Z), (α_ U V W).inv ≫
      ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ (α_ U V W).hom ≫ f =
        (strandSwap U V W).hom ≫ (strandSwap V U W).hom ≫ f := fun f => by simp [strandSwap]
  have hs : (α_ V U W).inv ≫ (β_ V U).hom ▷ W ≫ (α_ U V W).hom = (strandSwap V U W).hom := by
    simp [strandSwap]
  have h₂ : (strandSwap V U W).hom ≫ U ◁ φ V ≫ conjLeft V (φ U) =
      V ◁ φ U ≫ (strandSwap V U W).hom ≫ U ◁ φ V := by
    simpa [reassoc_of% hs, hs, hb] using e'
  simp only [Category.assoc, hB]
  rw [h₂, hb']
  simp

/-- The crossing commutes with a multiplicative family of both strands. -/
theorem commute_crossing_familyAut (hφ : IsActionFamily φ) (U V : C) :
    Commute (crossing U V W)
      (outerStrand V (familyAut hφ U) * innerStrand U (familyAut hφ V)) := by
  have e : ((β_ U V).hom ≫ (β_ V U).hom) ▷ W ≫ φ (U ⊗ V) =
      φ (U ⊗ V) ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ W := hφ.natural _
  refine Iso.ext ?_
  rw [← conjAut_familyAut hφ U V]
  show ((α_ U V W).inv ≫ φ (U ⊗ V) ≫ (α_ U V W).hom) ≫ (crossing U V W).hom =
    (crossing U V W).hom ≫ (α_ U V W).inv ≫ φ (U ⊗ V) ≫ (α_ U V W).hom
  simp only [crossing_hom, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% e]

/-- Two loops apart commute on two strands. -/
theorem commute_of_exchange (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ) (U V : C) :
    Commute (innerStrand U (familyAut hφ V)) (outerStrand V (familyAut hψ U)) :=
  Iso.ext (by
    show (outerStrand V (familyAut hψ U)).hom ≫ (innerStrand U (familyAut hφ V)).hom =
      (innerStrand U (familyAut hφ V)).hom ≫ (outerStrand V (familyAut hψ U)).hom
    simpa [familyAut_hom] using (h U V).symm)

/-- Operators that commute on two strands come from loops apart. -/
theorem exchange_of_commute (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : ∀ U V : C, Commute (innerStrand U (familyAut hφ V)) (outerStrand V (familyAut hψ U))) :
    OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ := fun U V => by
  have e : (outerStrand V (familyAut hψ U)).hom ≫ (innerStrand U (familyAut hφ V)).hom =
      (innerStrand U (familyAut hφ V)).hom ≫ (outerStrand V (familyAut hψ U)).hom :=
    congrArg Iso.hom (h U V).eq
  simpa [familyAut_hom] using e.symm

/-- Two loops apart commute on two strands in the other order, across the crossing. -/
theorem commute_of_exchange' (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ) (U V : C) :
    Commute ((crossing U V W)⁻¹ * innerStrand U (familyAut hψ V) * crossing U V W)
      (outerStrand V (familyAut hφ U)) := by
  have e := (commute_of_exchange hφ hψ h V U).map (strandSwap U V W).symm.conjAut.toMonoidHom
  have hc : (strandSwap U V W).symm.conjAut (outerStrand U (familyAut hψ V)) =
      (crossing U V W)⁻¹ * innerStrand U (familyAut hψ V) * crossing U V W := Iso.ext (by
    rw [Aut.mul_hom, Aut.mul_hom, Aut.inv_hom]
    simp [outerStrand, Iso.conjAut_hom, Iso.conj_apply, crossing])
  rw [← hc]
  exact e.symm

/-- **The relations of two linked loops.** -/
theorem crossingRelations (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) (U V : C) :
    CrossingRelations (op (innerStrand U (familyAut hφ V))) (op (outerStrand V (familyAut hφ U)))
      (op (innerStrand U (familyAut hψ V))) (op (outerStrand V (familyAut hψ U)))
      (op (crossing U V W)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [← op_mul, op_inj]
  · exact (commute_crossing_familyAut hφ U V).eq.symm
  · rw [← mul_assoc]; exact swap_familyAut hφ U V
  · exact (commute_crossing_familyAut hψ U V).eq.symm
  · rw [← mul_assoc]; exact swap_familyAut hψ U V
  · refine Iso.ext ?_
    simpa [Aut.mul_hom, familyAut_hom] using h U V
  · refine Iso.ext ?_
    have e := congrArg (fun m => (strandSwap U V W).hom ≫ m ≫ (strandSwap V U W).hom) (h V U)
    simpa [Aut.mul_hom, familyAut_hom, strandSwap, conjLeft] using e

end DefectTQFT
