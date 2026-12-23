import Canon.Bordism.Higher.CobordismCategory
import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.InfinityCat.GammaDiagonal

/-!
# The diagonal simplicial set of the bordisms of surfaces

The surfaces cut along one direction form a functor on Segal's category `Γ` with values in
simplicial spaces.  Their diagonal mapping simplex lies over the nerve of pointed finite sets:
an `n`-simplex is a chain of pointed sets `a₀ → ⋯ → aₙ` with a bordism at `a₀` of `n` cuts and
`n` parameters.

## Main definitions

* `DerivedGeometry.SurfaceTFT.diagonalBordisms E`, with its chains `diagonalBordisms.base E`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bundle

namespace DerivedGeometry.SurfaceTFT

variable {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The surfaces cut along one direction, in the universe of the target of their field theory. -/
noncomputable abbrev bordisms : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u + 2} (0 + 1) :=
  CobordismLurie.liftGamma.{u + 2}
    (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1) (0 + 1))

/-- The diagonal simplicial set of the bordisms of surfaces, over pointed finite sets. -/
noncomputable abbrev diagonalBordisms : SSet.{u + 2} :=
  gammaDiagonal (bordisms.{u} E)

/-- The chain of pointed sets of a simplex. -/
noncomputable abbrev diagonalBordisms.base : diagonalBordisms.{u} E ⟶ NFin.{u + 2} :=
  gammaDiagonal.base (bordisms.{u} E)

end DerivedGeometry.SurfaceTFT
