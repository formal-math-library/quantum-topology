import Canon.DerivedGeometry.DModulePullback

/-!
# Vector fields and sections of D-modules

Vector fields are stable under restriction and under multiplication by functions, and restriction
of sections of a D-module composes and commutes with the action of operators.
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A vector field restricts to vector fields. -/
theorem IsVectorField.restrict {U V : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) (h : V ≤ U) : IsVectorField (restrictOperators X h v) :=
  fun W => hv ⟨W.1, W.2.trans h⟩

/-- A function times a vector field is a vector field. -/
theorem IsVectorField.mulOn_mul {U : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) (c : Γ(X.left, U)) : IsVectorField (mulOn X U c * v) := fun W a b => by
  change restrictSections X W.2 c * v.1 W (a * b) =
    a * (restrictSections X W.2 c * v.1 W b) + b * (restrictSections X W.2 c * v.1 W a)
  rw [hv W]
  ring

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Restriction of sections of a D-module composes. -/
theorem restrictDSection_restrictDSection {U V W : X.left.Opens} (h : V ≤ U) (h' : W ≤ V)
    (m : DSections M U) :
    restrictDSection M h' (restrictDSection M h m) = restrictDSection M (h'.trans h) m :=
  (ConcreteCategory.congr_hom (M.val.presheaf.map_comp (homOfLE h).op (homOfLE h').op) m).symm

/-- Restriction commutes with the action of operators. -/
theorem restrictDSection_operatorSMul {U V : X.left.Opens} (h : V ≤ U)
    (P : differentialOperatorsOn X U) (m : DSections M U) :
    restrictDSection M h (operatorSMul M P m) =
      operatorSMul M (restrictOperators X h P) (restrictDSection M h m) :=
  PresheafOfModules.map_smul M.val (homOfLE h).op P m

end DerivedGeometry
