import Canon.Lemmas.DefectTQFT.AGS.FramedImplementation
import Canon.Lemmas.DefectTQFT.AGS.InnerEndomorphism
import Canon.Lemmas.DefectTQFT.AGS.TwistInverse
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.CategoryTheory.Endomorphism

/-!
# The group of the operators of loops

The invertible operators `V ⊗ W ⟶ V ⊗ W`, one for every `V`, form a group; automorphisms of `W`
and the twists of the strands are two commuting families of its elements, and the operators of
loops give a representation of a free group.  The product of two loops that do not meet, the
earlier after the later, is again a loop.

## Main definitions

* `DefectTQFT.operatorLift`, `DefectTQFT.strandTwist`: the two commuting families.
* `DefectTQFT.loopHom`: the representation of the free group.
* `DefectTQFT.productFamily`: the product of two loops.

## Main results

* `DefectTQFT.commute_strandTwist_loopHom`: the twists are central among the operators of loops.
* `DefectTQFT.operatorExchange_productFamily_left`,
  `DefectTQFT.operatorExchange_productFamily_right`:
  the exchange with a product.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory AGS

namespace DefectTQFT

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The invertible operators on `W` of all strands. -/
abbrev OperatorGroup (W : C) := ∀ V : C, Aut (V ⊗ W)

/-- An automorphism of `W` as an operator of every strand. -/
def operatorLift (W : C) : Aut W →* OperatorGroup W where
  toFun K V := whiskerLeftIso V K
  map_one' := funext fun V => Iso.ext (MonoidalCategory.whiskerLeft_id V W)
  map_mul' K L := funext fun V => Iso.ext (MonoidalCategory.whiskerLeft_comp V L.hom K.hom)

/-- The twist of the strand. -/
def strandTwist (θ : 𝟭 C ≅ 𝟭 C) (W : C) : OperatorGroup W := fun V => whiskerRightIso (θ.app V) W

/-- The two families commute. -/
theorem commute_operatorLift_strandTwist (θ : 𝟭 C ≅ 𝟭 C) {W : C} (K : Aut W) :
    Commute (operatorLift W K) (strandTwist θ W) :=
  funext fun V => Iso.ext (whisker_exchange (θ.hom.app V) K.hom).symm

variable [BraidedCategory C] [RightRigidCategory C]

/-- The operators of a multiplicative family, as automorphisms. -/
noncomputable def familyAut {W : C} {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ) :
    OperatorGroup W := fun V =>
  have := hφ.isIso V
  asIso (φ V)

/-- The operator of the family at an object. -/
theorem familyAut_hom {W : C} {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ) (V : C) :
    (familyAut hφ V).hom = φ V := rfl

/-- The twist commutes with a multiplicative family. -/
theorem commute_strandTwist_familyAut (θ : 𝟭 C ≅ 𝟭 C) {W : C} {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : IsActionFamily φ) : Commute (strandTwist θ W) (familyAut hφ) :=
  funext fun V => Iso.ext (hφ.natural (θ.hom.app V)).symm

/-- The representation of the free group by the operators of the loops. -/
noncomputable def loopHom {ι : Type*} {W : C} {φ : ι → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : ∀ i, IsActionFamily (φ i)) : FreeGroup ι →* OperatorGroup W :=
  FreeGroup.lift fun i => familyAut (hφ i)

/-- The twist is central among the operators of loops. -/
theorem commute_strandTwist_loopHom (θ : 𝟭 C ≅ 𝟭 C) {ι : Type*} {W : C}
    {φ : ι → ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : ∀ i, IsActionFamily (φ i)) (w : FreeGroup ι) :
    Commute (strandTwist θ W) (loopHom hφ w) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [loopHom]
  | of i => simpa [loopHom] using commute_strandTwist_familyAut θ (hφ i)
  | inv_of i h => simpa [loopHom] using h.inv_right
  | mul u v hu hv => simpa [loopHom] using hu.mul_right hv

section product

variable {W : C} {φ ψ χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}

/-- The product of two families, the operators of the second first. -/
def productFamily (φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) (V : C) : V ⊗ W ⟶ V ⊗ W := ψ V ≫ φ V

omit [RightRigidCategory C] in
/-- The product of two loops that do not meet is a loop. -/
theorem isActionFamily_productFamily (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ ψ) :
    IsActionFamily (productFamily φ ψ) where
  natural f := by
    simp only [productFamily, reassoc_of% hψ.natural f, hφ.natural f, Category.assoc]
  tensor U V := by
    have h' : U ◁ φ V ≫ conjLeft V (ψ U) = conjLeft V (ψ U) ≫ U ◁ φ V := by simpa using h U V
    simp only [productFamily, hφ.tensor U V, hψ.tensor U V, MonoidalCategory.whiskerLeft_comp,
      conjLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h']
  unit := by simp [productFamily, hφ.unit, hψ.unit]

omit [RightRigidCategory C] in
/-- A loop linked with the first factor and apart from the second is linked with the product. -/
theorem operatorExchange_productFamily_left {q : ∀ U V : C, U ⊗ V ⟶ U ⊗ V}
    (h₁ : OperatorExchange q χ φ) (h₂ : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ ψ) :
    OperatorExchange q χ (productFamily φ ψ) := fun U V => by
  have h₂' : U ◁ χ V ≫ conjLeft V (ψ U) = conjLeft V (ψ U) ≫ U ◁ χ V := by simpa using h₂ U V
  simp only [productFamily, conjLeft_comp, Category.assoc, reassoc_of% h₂', h₁ U V]

omit [RightRigidCategory C] in
/-- A loop apart from the first factor and linked with the second is linked with the product. -/
theorem operatorExchange_productFamily_right {q : ∀ U V : C, U ⊗ V ⟶ U ⊗ V}
    (h₁ : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ χ) (h₂ : OperatorExchange q ψ χ) :
    OperatorExchange q (productFamily φ ψ) χ := fun U V => by
  have h₁' : U ◁ φ V ≫ conjLeft V (χ U) = conjLeft V (χ U) ≫ U ◁ φ V := by simpa using h₁ U V
  simp only [productFamily, MonoidalCategory.whiskerLeft_comp, Category.assoc, h₁',
    reassoc_of% h₂ U V]

end product

end DefectTQFT
