import Canon.AlgebraicGeometry.DModule.Transfer
import Canon.RingTheory.WeylAlgebra.Basic
import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

noncomputable section

open CategoryTheory MulOpposite

universe u v w

namespace WeylAlgebra

variable (R : Type u) [CommRing R] (ι : Type v)

abbrev LeftModuleCat := ModuleCat.{w} (WeylAlgebra R ι)

abbrev RightModuleCat := ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ

def transposeRightToLeft :
    ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ ⥤ ModuleCat.{w} (WeylAlgebra R ι) :=
  ModuleCat.restrictScalars (transposeHom R ι).toRingHom

def transposeLeftToRight :
    ModuleCat.{w} (WeylAlgebra R ι) ⥤ ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ :=
  ModuleCat.restrictScalars (principalAntiautomorphism R ι).toAlgHom.toRingHom

def sideChange : ModuleCat.{w} (WeylAlgebra R ι) ⥤ ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ :=
  transposeLeftToRight R ι

def sideChangeInv : ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ ⥤ ModuleCat.{w} (WeylAlgebra R ι) :=
  transposeRightToLeft R ι

def canonicalBimodule : ModuleCat.{max u v} (WeylAlgebra R ι)ᵐᵒᵖ :=
  (sideChange R ι).obj (ModuleCat.of (WeylAlgebra R ι) (WeylAlgebra R ι))

def canonicalBimoduleMul (Q : WeylAlgebra R ι) :
    (sideChange R ι).obj (ModuleCat.of (WeylAlgebra R ι) (WeylAlgebra R ι)) ⟶
      (sideChange R ι).obj (ModuleCat.of (WeylAlgebra R ι) (WeylAlgebra R ι)) :=
  (sideChange R ι).map
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (WeylAlgebra R ι) (WeylAlgebra R ι) Q))

abbrev DeltaModule : Type (max u v) :=
  WeylAlgebra R ι ⧸ Submodule.span (WeylAlgebra R ι) (Set.range (X : ι → WeylAlgebra R ι))

def delta : DeltaModule R ι := Submodule.Quotient.mk 1

def eulerOperator [Fintype ι] : WeylAlgebra R ι := ∑ i, X i * D i

end WeylAlgebra

namespace Algebra

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

abbrev RightDModuleCat := ModuleCat.{w} (diffOp k A)ᵐᵒᵖ

end Algebra

namespace LieAlgebra.IsKilling

open LieModule Module

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

abbrev CentralQuotient (l : Dual K H) : Type _ :=
  RingQuot fun x y : UniversalEnvelopingAlgebra K L =>
    ∃ z ∈ infinitesimalCharacterKernel H b l, x = (z : UniversalEnvelopingAlgebra K L) ∧ y = 0

def CentralQuotient.derivedBoundedFG (l : Dual K H)
    [HasDerivedCategory (ModuleCat.{w} (CentralQuotient H b l))] :
    ObjectProperty (DerivedCategory (ModuleCat.{w} (CentralQuotient H b l))) :=
  fun X => DerivedCategory.TStructure.t.bounded X ∧
    ∀ i : ℤ, Module.Finite (CentralQuotient H b l)
      ((DerivedCategory.homologyFunctor (ModuleCat.{w} (CentralQuotient H b l)) i).obj X)

end LieAlgebra.IsKilling
