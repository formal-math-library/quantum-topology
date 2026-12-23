import Canon.ClassicalLanglands.DModule.Linear

/-! # Tests of the linear structure on sheaves of D-modules -/

namespace ClassicalLanglands

universe u
open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- A constant multiple of the identity of `O_X` multiplies the functions by the constant. -/
theorem smul_id_structureModule (c : k) (U : X.left.Opens) (s : Γ(X.left, U)) :
    (c • 𝟙 (structureModule X) : structureModule X ⟶ structureModule X).val.app (op U) s =
      c • s :=
  rfl

/-- Constants multiply maps compatibly with composition. -/
theorem smul_comp_smul {M N P : SheafOfModules.{u} (differentialOperatorSheaf X)} (c d : k)
    (f : M ⟶ N) (g : N ⟶ P) : (c • f) ≫ (d • g) = (c * d) • (f ≫ g) := by
  simp [smul_smul, mul_comm]

end ClassicalLanglands
