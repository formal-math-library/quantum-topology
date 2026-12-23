import Canon.CategoryTheory.Monoidal.Spherical.Basic


namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

namespace PivotalCategory

theorem rightDim_eq_leftDim [IsSpherical C] (A : C) : rightDim A = leftDim A :=
  (IsSpherical.leftTrace_eq_rightTrace (𝟙 A)).symm

end PivotalCategory

end CategoryTheory
