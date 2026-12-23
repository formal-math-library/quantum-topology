import Canon.RingTheory.ReducedQuotient
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.CategoryTheory.Elements

/-!
# Quasi-coherent modules on a functor of points, and crystals

A quasi-coherent module on a functor `G` on commutative `k`-algebras is a module over `R` for each
point of `G` over `R`, compatible with base change.  For a functor `F` the de Rham functor is
`R ↦ F(R_red)`, and a crystal on `F` is a quasi-coherent module on it.

## Main definitions

* `StatementNotions.SatakeTorus.QuasicoherentModule`: quasi-coherent modules on a functor.
* `StatementNotions.SatakeTorus.Crystal`: crystals, the quasi-coherent modules on `R ↦ F(R_red)`.
-/

noncomputable section

universe u w

open CategoryTheory Opposite

namespace StatementNotions.SatakeTorus

variable {k : Type u} [CommRing k]

section Functor

variable (G : CommAlgCat.{u} k ⥤ Type w)

/-- The algebra of a point: on the pairs of an algebra `R` and a point of `G` over `R`, the map to
`R`. -/
def affineRing : ((G.Elements)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop _ ⋙ CategoryOfElements.π _ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u}

/-- Modules over the algebras of the points, compatibly with the maps between the points. -/
abbrev AffineModules := PresheafOfModules.{u} (affineRing G ⋙ forget₂ CommRingCat RingCat)

/-- A family of modules over the points is cartesian when each of its maps becomes an isomorphism
after extension of scalars. -/
def IsCartesianModule : ObjectProperty (AffineModules G) := fun A =>
  ∀ ⦃X Y : ((G.Elements)ᵒᵖ)ᵒᵖ⦄ (f : X ⟶ Y),
    IsIso (((ModuleCat.extendRestrictScalarsAdj ((affineRing G).map f).hom).homEquiv _ _).symm
      (A.map f))

/-- The category of **quasi-coherent modules** on a functor `G` on commutative `k`-algebras: for
each point of `G` over `R` a module over `R` and along each map of points a map of modules whose
base change is an isomorphism.

See more: goerss-quasi-coherent-sheaves p.45, goerss-quasi-coherent-sheaves p.44
Convention: the definition on the affines over a stack, read for any set-valued functor on commutative algebras over a ring k, with no condition of descent or algebraicity on it. -/
abbrev QuasicoherentModule := (IsCartesianModule G).FullSubcategory

end Functor

variable (F : CommAlgCat.{u} k ⥤ Type w)

/-- The points of the de Rham functor `R ↦ F(R_red)`: pairs of an algebra `R` and a point of `F`
with values in `R_red`. -/
abbrev DeRhamPoints : Type (max (u + 1) w) := (CommAlgCat.nilradicalReduction k ⋙ F).Elements

/-- The algebra of a de Rham point. -/
abbrev pointAlgebra : ((DeRhamPoints F)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u} :=
  affineRing (CommAlgCat.nilradicalReduction k ⋙ F)

/-- Modules over the algebras of the de Rham points, compatibly with the maps between the
points. -/
abbrev PointModules := AffineModules (CommAlgCat.nilradicalReduction k ⋙ F)

/-- A family of modules over the de Rham points is cartesian. -/
abbrev IsCartesian : ObjectProperty (PointModules F) :=
  IsCartesianModule (CommAlgCat.nilradicalReduction k ⋙ F)

/-- A crystal on a functor of points `F` (a left crystal, in degree zero): a quasi-coherent module
on the de Rham functor `R ↦ F(R_red)`. -/
abbrev Crystal := QuasicoherentModule (CommAlgCat.nilradicalReduction k ⋙ F)

variable {F}

/-- The value of a crystal at a point over `R_red`, a module over `R`. -/
def Crystal.value (A : Crystal F) (R : CommAlgCat.{u} k) (y : F.obj ((CommAlgCat.nilradicalReduction k).obj R)) :
    ModuleCat.{u} R :=
  A.obj.obj (op (op ⟨R, y⟩))

/-- The map between the values of a crystal at two points, along a map of algebras carrying the
one to the other. -/
def Crystal.transition (A : Crystal F) {R S : CommAlgCat.{u} k}
    {y : F.obj ((CommAlgCat.nilradicalReduction k).obj R)} {z : F.obj ((CommAlgCat.nilradicalReduction k).obj S)} (f : R ⟶ S)
    (h : F.map ((CommAlgCat.nilradicalReduction k).map f) y = z) :
    A.value R y →ₛₗ[f.hom.toRingHom] A.value S z :=
  A.obj.restrictₛₗ (X := op (op ⟨R, y⟩)) (Y := op (op ⟨S, z⟩))
    (Quiver.Hom.op (Quiver.Hom.op ⟨f, h⟩))

/-- The map on values of a map of crystals. -/
def Crystal.valueMap {A B : Crystal F} (φ : A ⟶ B) (R : CommAlgCat.{u} k)
    (y : F.obj ((CommAlgCat.nilradicalReduction k).obj R)) : A.value R y ⟶ B.value R y :=
  φ.hom.app _

end StatementNotions.SatakeTorus

end
