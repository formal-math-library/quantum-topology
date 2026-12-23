import Canon.AlgebraicGeometry.DModule.CharacteristicVariety
import Canon.AlgebraicGeometry.DModule.DirectImage
import Canon.AlgebraicGeometry.DModule.Holonomic.Derived
import Canon.AlgebraicGeometry.DModule.RegularSingularity
import Mathlib.RingTheory.Support

noncomputable section

open CategoryTheory TopologicalSpace

universe u v w w'

namespace DModule

open Algebra

section Affine

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

def support (F : ModuleCat.{v} (diffOp k A)) : Set (PrimeSpectrum A) :=
  letI : Module A F := Module.compHom F (mulDiffOp k A).toRingHom
  Module.support A F

def supportRight (N : ModuleCat.{v} (diffOp k A)ᵐᵒᵖ) : Set (PrimeSpectrum A) :=
  letI : Module A N := Module.compHom N ((mulDiffOp k A).toOpposite fun x y => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]).toRingHom
  Module.support A N

def supportedOn (Z : Closeds (PrimeSpectrum A)) : ObjectProperty (ModuleCat.{v} (diffOp k A)) :=
  fun F => support k A F ⊆ Z

def finiteSupportedOn (Y : Closeds (PrimeSpectrum A)) :
    ObjectProperty (ModuleCat.{v} (diffOp k A)) :=
  fun F => supportedOn k A Y F ∧ Module.Finite (diffOp k A) F

def onClosedSubscheme (I : Ideal A) : ObjectProperty (ModuleCat.{v} (diffOp k A)) :=
  supportedOn k A ⟨PrimeSpectrum.zeroLocus (I : Set A), PrimeSpectrum.isClosed_zeroLocus _⟩

def rightSupportedOn (Y : Closeds (PrimeSpectrum A)) :
    ObjectProperty (ModuleCat.{v} (diffOp k A)ᵐᵒᵖ) :=
  fun N => supportRight k A N ⊆ Y

def rightFiniteSupportedOn (Y : Closeds (PrimeSpectrum A)) :
    ObjectProperty (ModuleCat.{v} (diffOp k A)ᵐᵒᵖ) :=
  fun N => rightSupportedOn k A Y N ∧ Module.Finite (diffOp k A)ᵐᵒᵖ N

variable {k A} in
/-- The passage from right to left D-modules on a smooth affine scheme with a volume form: the left
module of `N` is `Hom(Ω, N)`, where `Ω` is the module of forms of top degree. The volume form generates
`Ω`, so that this is `N` itself, and an operator acts on it through its formal adjoint. -/
def sideChangeToLeft (s : SideChange k A) (N : ModuleCat.{v} (diffOp k A)ᵐᵒᵖ) :
    ModuleCat.{v} (diffOp k A) :=
  letI : Module (diffOp k A) N := Module.compHom N s.adjoint.symm.toRingHom
  ModuleCat.of (diffOp k A) N

end Affine

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

def holonomic : ObjectProperty (ModuleCat.{v} (diffOp k (MvPolynomial (Fin n) k))) :=
  fun F => Module.Finite (diffOp k (MvPolynomial (Fin n) k)) F ∧
    topologicalKrullDim (singularSupport k n F) ≤ n

abbrev Hol : Type _ := (holonomic.{u, v} k n).FullSubcategory

def holonomicSupportedOn (Y : Closeds (PrimeSpectrum (MvPolynomial (Fin n) k))) :
    ObjectProperty (ModuleCat.{v} (diffOp k (MvPolynomial (Fin n) k))) :=
  fun F => supportedOn k _ Y F ∧ holonomic k n F

variable {k n} in
def rightHolonomicSupportedOn (s : SideChange k (MvPolynomial (Fin n) k))
    (Y : Closeds (PrimeSpectrum (MvPolynomial (Fin n) k))) :
    ObjectProperty (ModuleCat.{v} (diffOp k (MvPolynomial (Fin n) k))ᵐᵒᵖ) :=
  fun N => rightSupportedOn k _ Y N ∧ holonomic k n (sideChangeToLeft s N)

variable {D : Type u} [Ring D] {X : Type w} [HasDerivedCategory.{w'} (ModuleCat.{v} D)]

end DModule
