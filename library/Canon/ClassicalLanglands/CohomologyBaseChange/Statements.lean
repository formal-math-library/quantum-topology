import Canon.ClassicalLanglands.CohomologyBaseChange
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.KrullDimension

/-!
# Finiteness and base change for coherent cohomology

The cohomology of a flat family of finitely presented sheaves on a proper flat scheme over an
affine base is computed by a bounded complex of finite projective modules and commutes with
derived base change.
-/

universe w₁ w₂ u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

/-- For a proper, flat, finitely presented morphism `f : X ⟶ Spec A` with fibres of dimension at
most `d` and a finitely presented quasi-coherent `O_X`-module `F` that is flat over `A`:
`RΓ(X, F)` is quasi-isomorphic to a complex of finite projective `A`-modules in degrees `0` to
`d`, its formation commutes with every derived base change `A ⟶ A'`, and over a Noetherian ring
every `Hⁱ(X, F)` is a finite module.
Catalogue: qt-thm-w-gl-coherent-cohomology-of-proper-flat-families
First proved or stated (we believe): Grothendieck–Dieudonné (1961–1963), Éléments de géométrie algébrique III.
See more: Grothendieck–Dieudonné, EGA III, 3.2.1 and 7.7 -/
theorem coherentCohomology_of_proper_flat {A : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (d : ℕ)
    (hd : ∀ s : Spec A, topologicalKrullDim (f.fiber s) ≤ d)
    (F : X.Modules) [SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf) F] (hF : IsFlatOverSpec f F)
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)] :
    (∃ P : CochainComplex (ModuleCat.{u} A) ℤ, P.IsStrictlyGE 0 ∧ P.IsStrictlyLE d ∧
        (∀ n, Module.Finite A (P.X n) ∧ Module.Projective A (P.X n)) ∧
        Nonempty (DerivedCategory.Q.obj P ≅ derivedSectionsObj f F)) ∧
      (∀ (A' : CommRingCat.{u}) (φ : A ⟶ A')
        [HasDerivedCategory.{w₁} (Limits.pullback f (Spec.map φ)).Modules]
        [HasDerivedCategory.{w₂} (ModuleCat.{u} A')],
        IsIso (derivedBaseChangeMap f (Limits.pullback.snd f (Spec.map φ))
          (Limits.pullback.fst f (Spec.map φ)) Limits.pullback.condition F)) ∧
      (IsNoetherianRing A → ∀ i : ℤ, Module.Finite A (cohomologyModule f F i)) := sorry

end AlgebraicGeometry.Scheme.Modules
