import Canon.CategoryTheory.Monoidal.Graphical.Pivotal


namespace CategoryTheory

open MonoidalCategory

universe v u

namespace PivotalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

@[instance_reducible]
def hasRightDual (A : C) : HasRightDual A :=
  { rightDual := ᘁA, exact := exactPairingCongrLeft (pivot A) }

@[instance_reducible]
def rightRigidCategory : RightRigidCategory C :=
  { rightDual := hasRightDual }

theorem hasRightDual_rightDual (A : C) : (hasRightDual A).rightDual = ᘁA :=
  rfl

theorem hasRightDual_evaluation (A : C) :
    @ExactPairing.evaluation C _ _ A (ᘁA : C) (hasRightDual A).exact =
      (ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) :=
  rfl

end PivotalCategory

end CategoryTheory
