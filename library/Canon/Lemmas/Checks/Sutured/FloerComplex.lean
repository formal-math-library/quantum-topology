/-
The sutured Floer groups as the homology of a chain complex.
-/
import Canon.Sutured.Floer.Coefficients
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The sutured Floer groups as the homology of a chain complex

For an admissible diagram and a generic path the differential of the sutured Floer complex squares
to zero.  Then the cycles modulo the boundaries that are cycles are Mathlib's homology of the
complex, over the integers and over any commutative ring.

## Main results

* `FarFloer.nonempty_cyclesModBoundaries_iso_homology`: an endomorphism whose square is zero.
* `Sutured.SurfaceFloerData.nonempty_homology_iso`: the integral group of a set of generators.
* `FurtherNotions.nonempty_suturedFloerHomology_iso`: the group with coefficients in a ring.
-/

open scoped Manifold ContDiff
open CategoryTheory Sutured

universe u

/-- The homology of an endomorphism whose square is zero is Mathlib's. -/
theorem FarFloer.nonempty_cyclesModBoundaries_iso_homology {R V : Type u} [CommRing R]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] V) (h : δ ∘ₗ δ = 0) :
    Nonempty (ModuleCat.of R (FarFloer.CyclesModBoundaries δ) ≅
      (ShortComplex.moduleCatMk δ δ h).homology) := by
  refine ⟨LinearEquiv.toModuleIso (Submodule.quotEquivOfEq _ _ ?_) ≪≫
    (ShortComplex.moduleCatHomologyIso (ShortComplex.moduleCatMk δ δ h)).symm⟩
  ext c
  exact ⟨fun ⟨e, he⟩ => ⟨e, Subtype.ext he⟩, fun ⟨e, he⟩ => ⟨e, congrArg Subtype.val he⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)}

/-- Where the signed differential squares to zero, the integral group is the homology of the
complex of the generators. -/
theorem Sutured.SurfaceFloerData.nonempty_homology_iso (J : T.Path) (or : T.Orientations)
    (G : Set D.Generator)
    (h : or.signedDifferential J.1 D.IsCounted G ∘ₗ or.signedDifferential J.1 D.IsCounted G = 0) :
    Nonempty (T.homology J or G ≅ (ShortComplex.moduleCatMk _ _ h).homology) :=
  FarFloer.nonempty_cyclesModBoundaries_iso_homology _ h

/-- Where the differential with coefficients in the ring squares to zero, the group with these
coefficients is the homology of the complex of all generators. -/
theorem FurtherNotions.nonempty_suturedFloerHomology_iso (R : Type) [CommRing R] (J : T.Path)
    (or : T.Orientations) {δ : (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R)}
    (hδ : ∀ x, δ (Finsupp.single x 1) = ∑ᶠ y : D.Generator,
      Finsupp.single y ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R)) (h : δ ∘ₗ δ = 0) :
    Nonempty (FurtherNotions.suturedFloerHomology R J or ≅
      (ShortComplex.moduleCatMk δ δ h).homology) := by
  have e : δ = Finsupp.linearCombination R fun x : D.Generator => ∑ᶠ y : D.Generator,
      Finsupp.single y ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R) :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [hδ])
  subst e
  exact FarFloer.nonempty_cyclesModBoundaries_iso_homology _ h
