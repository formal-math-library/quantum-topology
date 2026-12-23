import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Connective ring spectra and modules

In a monoidal category with a shift, such as the homotopy category of spectra, the homotopy groups
of an object are the maps from the shifts of the unit. The file defines their product for a ring
object, and the connective and coconnective objects, ring objects and modules.
-/

universe w w' v u

open CategoryTheory MonoidalCategory Limits Simplicial MonoidalClosed CartesianMonoidalCategory

noncomputable section

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [HasShift C ℤ]

/-- The `n`-th homotopy group of `X`: the maps from the `n`-fold shift of the unit to `X`. -/
abbrev homotopyGroup (X : C) (n : ℤ) : Type v := (𝟙_ C)⟦n⟧ ⟶ X

/-- The tensor product of the shifts of the unit by `n` and by `m` is its shift by `n + m`. -/
def sphereTensorIso [∀ X : C, (tensorLeft X).CommShift ℤ] (n m : ℤ) :
    (𝟙_ C)⟦n⟧ ⊗ (𝟙_ C)⟦m⟧ ≅ (𝟙_ C)⟦n + m⟧ :=
  ((tensorLeft ((𝟙_ C)⟦n⟧)).commShiftIso m).app (𝟙_ C) ≪≫
    (shiftFunctor C m).mapIso (ρ_ _) ≪≫ ((shiftFunctorAdd C n m).app (𝟙_ C)).symm

/-- The product of elements of the homotopy groups of a ring object in the degrees `n` and `m`, an
element of degree `n + m`. -/
def homotopyMul [∀ X : C, (tensorLeft X).CommShift ℤ] {R : C} [MonObj R] {n m : ℤ}
    (f : (𝟙_ C)⟦n⟧ ⟶ R) (g : (𝟙_ C)⟦m⟧ ⟶ R) : (𝟙_ C)⟦n + m⟧ ⟶ R :=
  (sphereTensorIso n m).inv ≫ (f ⊗ₘ g) ≫ MonObj.mul

/-- The element of degree `0` given by the unit of a ring object. -/
def homotopyOne (R : C) [MonObj R] : homotopyGroup R 0 :=
  (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ MonObj.one

variable (C) in
/-- The objects whose homotopy groups of negative degree vanish. -/
def connective : ObjectProperty C := fun X => ∀ n : ℤ, n < 0 → Subsingleton (homotopyGroup X n)

variable (C) in
/-- The full subcategory of connective objects. -/
abbrev ConnectiveSpectra : Type u := (connective C).FullSubcategory

variable (C) in
/-- The objects whose homotopy groups of positive degree vanish. -/
def coconnective : ObjectProperty C := fun X => ∀ n : ℤ, 0 < n → Subsingleton (homotopyGroup X n)

variable {A : Type w} [Category.{w'} A]

/-- The objects of `A`, such as ring objects, whose image under `U` is connective. -/
def connectiveRings (U : A ⥤ C) : ObjectProperty A := (connective C).inverseImage U

/-- The full subcategory of `A` of the objects whose image under `U` is connective, for ring
objects. -/
abbrev ConnectiveRings (U : A ⥤ C) : Type w := (connectiveRings U).FullSubcategory

/-- The objects of `A`, such as modules, whose image under `U` is connective. -/
def connectiveModules (U : A ⥤ C) : ObjectProperty A := (connective C).inverseImage U

/-- The objects of `A`, such as modules, whose image under `U` is coconnective. -/
def coconnectiveModules (U : A ⥤ C) : ObjectProperty A := (coconnective C).inverseImage U

/-- The full subcategory of `A` of the objects whose image under `U` is connective, for modules. -/
abbrev LModConnective (U : A ⥤ C) : Type w := (connectiveModules U).FullSubcategory

/-- The full subcategory of `A` of the objects whose image under `U` is coconnective, for modules.
-/
abbrev LModCoconnective (U : A ⥤ C) : Type w := (coconnectiveModules U).FullSubcategory

end CategoryTheory.MonoidalCategory

namespace SSet

variable {D Ek RM : SSet.{u}}

/-- The fibre over the algebra `R` of the restriction from right module objects to algebras: the
right modules in `D` over the `E_k`-algebra `R`, viewed as an associative algebra along `i`. -/
abbrev rmodOverAlgebra (f : RM ⟶ Ek) (i : assNerve.{u} ⟶ RM) (q : D ⟶ Ek)
    (pEk : Ek ⟶ finPointedNerve.{u})
    (R : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber ((edgePreservingFunctors f q (IsInertOver (f ≫ pEk)) (IsInertOver (q ≫ pEk))).ι ≫
      pullback.fst ((ihom RM).map q) _ ≫ (pre i).app D)
    (yonedaEquiv (curry (fst assNerve.{u} Δ[0] ≫ i ≫ f ≫ relativeFunctorSpace.toHom R.1)))

end SSet
