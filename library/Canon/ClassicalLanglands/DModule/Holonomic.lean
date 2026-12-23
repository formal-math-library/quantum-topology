import Canon.ClassicalLanglands.DModule.CharacteristicVariety
import Canon.ClassicalLanglands.DModule.Dimension
import Canon.DerivedGeometry.DModules
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.Topology.KrullDimension

/-!
# Coherent and holonomic D-modules

A coherent D-module is holonomic when, over each part of `X` of pure dimension `n`, it is zero or
its characteristic variety has dimension `n`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A left `D_X`-module is coherent if it is quasi-coherent over `O_X` and locally finitely
generated over `D_X`: every point has an affine open neighbourhood `U` with `M(U)` finitely
generated over `D_X(U)`. For `X` smooth over a field of characteristic zero these are the coherent
left modules over the sheaf of rings `D_X`
(`ClassicalLanglands.isCoherentDModule_iff_isCoherentSheaf`).

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Definition 3.1; Schnell, Algebraic D-modules, Definition
10.9

Convention: the usual criterion for coherence over the sheaf of rings `D_X` is taken as the definition. -/
def IsCoherentDModule : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  fun M => isQuasicoherentDModule X M ∧ ∀ x : X.left, ∃ U : X.left.Opens,
    x ∈ U ∧ IsAffineOpen U ∧ Module.Finite (differentialOperatorsOn X U) (dSections M U)

/-- The restriction of a sheaf of left `D_X`-modules to an open subset is zero. -/
def IsZeroOn (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (W : X.left.Opens) : Prop :=
  ∀ V ≤ W, Subsingleton (dSections M V)

/-- The part of the characteristic variety lying over an open subset of `X`. -/
def characteristicVarietyOver (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (W : X.left.Opens) : Set (cotangentBundle X) :=
  characteristicVariety M ∩ cotangentProjection X ⁻¹' (W : Set X.left)

/-- A coherent left `D_X`-module on a smooth scheme is holonomic if, for every `n`, on the part of
`X` of dimension `n` it is zero or its characteristic variety there has dimension `n`. On a smooth
scheme of pure dimension `n` this is the usual condition: the module is zero or its
characteristic variety has dimension `n`
(`ClassicalLanglands.isHolonomicDModule_iff_of_pureDimension`).

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Definition 3.39; Schnell, Algebraic D-modules,
Definition 3.7

Convention: for smooth `X` not of pure dimension the usual condition is imposed on each part of pure dimension; where `X` is not smooth, outside the usual setting, the definition asks only for coherence. -/
def IsHolonomicDModule : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  fun M => IsCoherentDModule M ∧ ∀ n : ℕ, IsZeroOn M (dimensionLocus X n) ∨
    topologicalKrullDim (characteristicVarietyOver M (dimensionLocus X n)) = n

/-- A `D_X`-module is simple if it is a simple object of the category of `O_X`-quasi-coherent
left `D_X`-modules.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Miličić, Lectures on Algebraic Theory of D-Modules, Chapter III, Section 2 (before Lemma 2.5);
Stacks Project, Tag 0FCE -/
def IsSimpleDModule : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  fun M => ∃ h : isQuasicoherentDModule X M, Simple (⟨M, h⟩ : DModule X)

/-- A `D_X`-module has finite length if, in the category of `O_X`-quasi-coherent left
`D_X`-modules, both ascending and descending chains of subobjects of it are stationary.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Proposition 6.37;
Stacks Project, Tag 0FCF; Miličić, Lectures on Algebraic Theory of D-Modules -/
def HasFiniteLengthDModule : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  fun M => ∃ h : isQuasicoherentDModule X M,
    IsNoetherianObject (⟨M, h⟩ : DModule X) ∧ IsArtinianObject (⟨M, h⟩ : DModule X)

end ClassicalLanglands
