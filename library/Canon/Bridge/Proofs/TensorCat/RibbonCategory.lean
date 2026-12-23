import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Lemmas.TensorCat.PivotalTwistSpherical
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.TensorCat.Ribbon

/-!
# Ribbon categories in the two parts of the library

A ribbon structure, an automorphism `θ` of the identity functor, is a ribbon category in the
sense of `Canon.RibbonCategory`; its pivotal structure has the trace and the dimension of `θ`.
For the twist of a pivotal structure it is that pivotal structure.  Conversely, the twist of a
ribbon category is a ribbon structure.

## Main results

* `TensorCat.toOtherRibbonCategory`: the ribbon category of a ribbon structure.
* `TensorCat.pivotalCategory_toOtherRibbonCategory`: the pivotal structure that comes back.
* `TensorCat.otherTwist`, `TensorCat.isRibbon_otherTwist`: the twist of a ribbon category as an
  automorphism of the identity functor, and that it is a ribbon structure.
-/

universe v u

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The ribbon category, in the sense of `Canon.RibbonCategory`, of a ribbon structure. -/
@[reducible]
def toOtherRibbonCategory (θ : 𝟭 C ≅ 𝟭 C) (h : IsRibbon θ) : Canon.RibbonCategory C where
  twist X := θ.app X
  twist_naturality f := θ.hom.naturality f
  twist_tensor X Y := h.1 X Y
  twist_rightDual X := (h.2 X).symm

/-- The categorical dimension of the pivotal structure of a ribbon category is the ribbon
dimension of its twist. -/
theorem catDim_toOtherRibbonCategory (θ : 𝟭 C ≅ 𝟭 C) (h : IsRibbon θ) (X : C) :
    letI := toOtherRibbonCategory θ h
    Canon.catDim X = ribbonDim θ X := by
  show Canon.leftQuantumTrace (θ.hom.app X ≫ Canon.drinfeldMorphism X) = _
  rw [ribbonDim, ribbonTrace, Category.id_comp]
  rfl

/-- The pivotal structure of the ribbon category of the twist of a pivotal structure is that
pivotal structure. -/
theorem pivotalCategory_toOtherRibbonCategory [PivotalCategoryB C]
    (h : IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    @Canon.RibbonCategory.pivotalCategory C _ _ _ _
        (toOtherRibbonCategory (pivotalTwist C pivotalIso pivotalIso_naturality) h) =
      PivotalCategoryB.toOther C := by
  refine PivotalCategoryB.other_ext fun X => Iso.ext ?_
  show (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X ≫ drinfeldMorphism X = _
  simp [pivotalTwist]
  rfl

section Twist

variable (C) [Canon.RibbonCategory C]

/-- The twist of a ribbon category of the other part of the library, as an automorphism of the identity
functor. -/
def otherTwist : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents Canon.RibbonCategory.twist Canon.RibbonCategory.twist_naturality

/-- The twist of a ribbon category of the other part of the library is a ribbon structure. -/
theorem isRibbon_otherTwist : IsRibbon (otherTwist C) :=
  ⟨Canon.RibbonCategory.twist_tensor, fun X => (Canon.RibbonCategory.twist_rightDual X).symm⟩

end Twist

end TensorCat
