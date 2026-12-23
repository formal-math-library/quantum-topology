import Canon.CategoryTheory.Monoidal.Frobenius.Serre
import Mathlib.CategoryTheory.SingleObj

namespace CategoryTheory.Bicategory.MonoidalBicategory

namespace E1Object.NonStrictUnitWitness

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

/-- `Perm Bool` is commutative. -/
theorem swapGroup_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- The objects of the 2-group: the integers. -/
structure SwapTwoGroup where
  /-- The integer. -/
  n : ℤ

/-- One 1-cell between any two objects; 2-cells `Perm Bool` under multiplication; the
associators and unitors are identities. -/
instance swapBicategory : Bicategory.{0, 0} SwapTwoGroup where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact swapGroup_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(m, n) ↦ m + n` on objects, `(η, θ) ↦ ηθ` on 2-cells. -/
def swapTensor : SwapTwoGroup × SwapTwoGroup ⥤ᵖ SwapTwoGroup where
  obj p := ⟨p.1.n + p.2.n⟩
  map _ := SingleObj.star _
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (swapGroup_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells. -/
def swapTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ SwapTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `swapTrans`. -/
def swapEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ SwapTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := swapTrans F G h₂ hI hC)
    (g := swapTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of the 2-group. -/
def swapS : TensorAssociator SwapTwoGroup :=
  ⟨swapTensor, swapEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit `0` and unitors of the 2-group. -/
def swapU : TensorUnit swapS :=
  ⟨⟨0⟩, swapEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    swapEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The monoidal bicategory structure of the 2-group, identity structure cells. -/
def swapMB : MonoidalBicategory SwapTwoGroup where
  toTensorAssociator := swapS
  pentagonator := ⟨fun _ _ _ _ => Iso.refl _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := swapU
  twoUnitors := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl, fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => Iso.refl _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The swap as an invertible 2-cell between any two parallel 1-cells. -/
def swapCell {a b : SwapTwoGroup} (f g : a ⟶ b) : f ≅ g :=
  { hom := (Equiv.swap false true : Equiv.Perm Bool)
    inv := (Equiv.swap false true : Equiv.Perm Bool)
    hom_inv_id := Equiv.swap_mul_self false true
    inv_hom_id := Equiv.swap_mul_self false true }

/-- The E1 structure on `0` with associativity 2-cell `1` and both unit 2-cells the swap: the
pentagon holds (no unit cell enters it) and the triangle holds (`ρ ⊗ 1` against `1 ⊗ λ`, both
the swap). -/
def swapUnitE1 : swapMB.E1Object (⟨0⟩ : SwapTwoGroup) :=
  { unit := SingleObj.star _
    mul := SingleObj.star _
    assoc := Iso.refl _
    unitLeft := swapCell _ _
    unitRight := swapCell _ _
    pentagon := Equiv.ext fun x => by revert x; decide +kernel
    triangle := Equiv.ext fun x => by revert x; decide +kernel }

/-- The trivial E1 structure on `0`: all 2-cells `1` (the strict case). -/
def strictUnitE1 : swapMB.E1Object (⟨0⟩ : SwapTwoGroup) :=
  { unit := SingleObj.star _
    mul := SingleObj.star _
    assoc := Iso.refl _
    unitLeft := Iso.refl _
    unitRight := Iso.refl _
    pentagon := Equiv.ext fun x => by revert x; decide +kernel
    triangle := Equiv.ext fun x => by revert x; decide +kernel }

/-- Every 1-cell of the 2-group is a left adjoint (of the unique reverse 1-cell, unit and counit
the identity). -/
theorem isLeftAdjoint_swap {a b : SwapTwoGroup} (f : a ⟶ b) : IsLeftAdjoint f :=
  IsLeftAdjoint.mk
    { unit := (1 : Equiv.Perm Bool)
      counit := (1 : Equiv.Perm Bool)
      left_triangle := rfl
      right_triangle := rfl }

/-- The unit of `swapUnitE1` is a left adjoint. -/
instance : IsLeftAdjoint swapUnitE1.unit := isLeftAdjoint_swap _

/-- The multiplication of `swapUnitE1` is a left adjoint. -/
instance : IsLeftAdjoint swapUnitE1.mul := isLeftAdjoint_swap _

/-- The declaration at the instance: `swapUnitE1` is an `E1Object` with a left adjoint unit and
multiplication, so its counit `ε = η^R` and comultiplication `Δ = ∇^R` are defined, and its left
and right unit 2-cells are the swap. -/
theorem swapUnitE1_spec :
    swapUnitE1.unitLeft.hom = (Equiv.swap false true : Equiv.Perm Bool) ∧
      swapUnitE1.unitRight.hom = (Equiv.swap false true : Equiv.Perm Bool) ∧
      swapUnitE1.counit = SingleObj.star _ ∧ swapUnitE1.comul = SingleObj.star _ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The dropped assumption fails at the instance: the unit of `swapUnitE1` is not strict, i.e.
for no equation of 1-cells `(η ⊗ X) ≫ ∇ = l`, resp. `(X ⊗ η) ≫ ∇ = r`, is the left, resp. right,
unit 2-cell the identity `eqToIso` of that equation. -/
theorem swapUnitE1_not_strict :
    (∀ h : swapMB.tensorHom swapUnitE1.unit (𝟙 (⟨0⟩ : SwapTwoGroup)) ≫ swapUnitE1.mul =
        swapMB.tensorUnit.lApp (⟨0⟩ : SwapTwoGroup), swapUnitE1.unitLeft ≠ eqToIso h) ∧
      ∀ h : swapMB.tensorHom (𝟙 (⟨0⟩ : SwapTwoGroup)) swapUnitE1.unit ≫ swapUnitE1.mul =
        swapMB.tensorUnit.rApp (⟨0⟩ : SwapTwoGroup), swapUnitE1.unitRight ≠ eqToIso h := by
  refine ⟨fun h he => ?_, fun h he => ?_⟩
  · have h' : (Equiv.swap false true : Equiv.Perm Bool) = 1 := congrArg Iso.hom he
    exact absurd (Equiv.congr_fun h' false) (by decide)
  · have h' : (Equiv.swap false true : Equiv.Perm Bool) = 1 := congrArg Iso.hom he
    exact absurd (Equiv.congr_fun h' false) (by decide)

/-- The printed case back: the trivial structure `strictUnitE1` has a strict unit, both unit
2-cells being `eqToIso` of an equation of 1-cells. -/
theorem strictUnitE1_strict :
    (∃ h : swapMB.tensorHom strictUnitE1.unit (𝟙 (⟨0⟩ : SwapTwoGroup)) ≫ strictUnitE1.mul =
        swapMB.tensorUnit.lApp (⟨0⟩ : SwapTwoGroup), strictUnitE1.unitLeft = eqToIso h) ∧
      ∃ h : swapMB.tensorHom (𝟙 (⟨0⟩ : SwapTwoGroup)) strictUnitE1.unit ≫ strictUnitE1.mul =
        swapMB.tensorUnit.rApp (⟨0⟩ : SwapTwoGroup), strictUnitE1.unitRight = eqToIso h :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end E1Object.NonStrictUnitWitness

end CategoryTheory.Bicategory.MonoidalBicategory
