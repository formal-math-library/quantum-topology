import Canon.AlgebraicGeometry.DModule.Holonomic.Regular
import Canon.AlgebraicGeometry.DModule.RiemannHilbert
import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.Topology.Sheaves.LocalSystem

/-!
# Regular D-modules with given solutions

## Main definitions

* `DModule.SolutionData.DeligneExtension`: a regular complex of D-modules whose solutions are a
  given local system off a closed subset, and zero on it.
* `DModule.SolutionData.DeligneExtensionFunctor`: such complexes as a functor of their solutions.
* `DModule.InverseRiemannHilbert`: an inverse of the Riemann–Hilbert functor
  `SheafOfModules.riemannHilbert`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe w w' v u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {R : Type u} [Ring R]

/-- The sheaf `F` is a local system on the complement of `Y`, extended by zero. -/
def IsLocalSystemExtendedByZero (F : X.Sheaf (ModuleCat.{u} R)) (Y : Set X) : Prop :=
  F.IsLocalSystemOn Yᶜ ∧ IsZero (F.restrictSubset Y)

end TopCat.Sheaf

namespace DModule

variable {X : TopCat.{u}} (k : Type u) [Field k]
  [HasDerivedCategory.{w'} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))]

/-- The bounded complexes whose cohomology sheaves are local systems on the complement of `Y`,
extended by zero. -/
def deligneExtensionDomain (Y : Closeds X) :
    ObjectProperty (DerivedCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))) :=
  fun K => DerivedCategory.TStructure.t.bounded K ∧ ∀ n : ℤ,
    TopCat.Sheaf.IsLocalSystemExtendedByZero
      ((DerivedCategory.homologyFunctor (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))
        n).obj K) Y

namespace SolutionData

variable {𝒟 : Type v} [Category.{w} 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟] {k}
  (S : SolutionData 𝒟 X k) (rh : ObjectProperty 𝒟)

/-- A Deligne extension of the local system `L` on the complement of `Y`: a complex of the class
`rh` whose solutions vanish on `Y`, and on the complement are `L` in degree zero. -/
structure DeligneExtension (Y : Closeds X) (L : TopCat.LocalSystem k (TopCat.of ↥((Y : Set X)ᶜ)))
    where
  /-- The complex of D-modules. -/
  obj : 𝒟
  regular : rh obj
  isZero_restrict_closed (i : ℤ) :
    IsZero (TopCat.Sheaf.restrictSubset (S.solutionCohomology obj i) (Y : Set X))
  isZero_restrict_open (i : ℤ) (hi : i ≠ 0) :
    IsZero (TopCat.Sheaf.restrictSubset (S.solutionCohomology obj i) (Y : Set X)ᶜ)
  /-- Off `Y` the solutions are `L`. -/
  iso : TopCat.Sheaf.restrictSubset (S.solutionCohomology obj 0) (Y : Set X)ᶜ ≅ L.sheaf

/-- The Deligne extension as a functor: it makes from a complex of the class
`DModule.deligneExtensionDomain` a complex of the class `rh` with these solutions. -/
structure DeligneExtensionFunctor (Y : Closeds X) where
  /-- The complex of D-modules with given solutions. -/
  functor : (deligneExtensionDomain k Y).FullSubcategoryᵒᵖ ⥤ 𝒟
  regular (K : (deligneExtensionDomain k Y).FullSubcategoryᵒᵖ) : rh (functor.obj K)
  /-- Its solutions are the given ones. -/
  solutionIso : functor.rightOp ⋙ S.solution ≅ (deligneExtensionDomain k Y).ι

/-- The solution functor on the complexes of the class `rh`. -/
def regularSolution :
    rh.FullSubcategoryᵒᵖ ⥤
      DerivedCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)) :=
  rh.ι.op ⋙ S.solution

end SolutionData

end DModule

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {𝒟 : Sheaf J RingCat.{u}}
  {k : Type u} [CommRing k] (κ : (Functor.const Cᵒᵖ).obj (RingCat.of k) ⟶ 𝒟.obj)
  (hκ : ∀ (U : Cᵒᵖ) (c : k) (r : 𝒟.obj.obj U), (κ.app U).hom c * r = r * (κ.app U).hom c)

/-- The complex of solutions of the modules of the class `hol`, without the shift of
`SheafOfModules.riemannHilbert`. -/
def SheafOfModules.holonomicSolution [HasDerivedCategory.{w'} (Sheaf J (ModuleCat.{u} k))]
    (I : CochainComplex (SheafOfModules.{u} 𝒟) ℤ) [I.IsKInjective]
    (hol : ObjectProperty (SheafOfModules.{u} 𝒟)) :
    hol.FullSubcategoryᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u} k)) :=
  hol.ι.op ⋙ solutionFunctor κ hκ I

/-- An inverse of the Riemann–Hilbert functor `SheafOfModules.riemannHilbert`, which sends a
`𝒟`-module `M` of the class `rh` to its shifted complex of solutions `RHom_𝒟(M, 𝒪)[n]`: a
contravariant equivalence of the complexes of a class `c` with these modules that rebuilds a module
from its solutions.  For the differential operators on a complex manifold of dimension `n`, the
class `rh` consists of the regular holonomic modules and `c` of the perverse sheaves.

Kashiwara makes the inverse from tempered distributions.  His formula is not part of the structure,
since an inverse is unique up to isomorphism.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, main theorem. -/
structure DModule.InverseRiemannHilbert [HasDerivedCategory.{w'} (Sheaf J (ModuleCat.{u} k))]
    (I : CochainComplex (SheafOfModules.{u} 𝒟) ℤ) [I.IsKInjective]
    (rh : ObjectProperty (SheafOfModules.{u} 𝒟)) (n : ℤ)
    (c : ObjectProperty (DerivedCategory (Sheaf J (ModuleCat.{u} k)))) where
  /-- The module with given solutions. -/
  functor : c.FullSubcategoryᵒᵖ ⥤ rh.FullSubcategory
  /-- All modules of the class and all their maps come from solutions. -/
  isEquivalence : functor.IsEquivalence
  /-- The solutions of the module made from a complex are that complex. -/
  solutionIso : functor.rightOp ⋙ SheafOfModules.riemannHilbert κ hκ I rh n ≅ c.ι
