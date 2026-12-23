import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.CospanProjection
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.LatticeHoms
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.SpacesProduct
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ZeroMaps
import Canon.Lemmas.ComplementaryLemmas.Spectral.AbelianPoints
import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassicalStacks
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.DerivedGeometry.Cotangent.StrictDerivation
import Canon.Lemmas.FurtherNotions.YonedaRigid.ValueUniversal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Topology.KrullDimension

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace ComplementaryLemmas

/-- The homomorphisms `Λ ⟶ G` from the lattices `Λ` to a simplicial abelian group `G`, as Kan
complexes. -/
def latticeHoms (G : SimplicialObject AddCommGrpCat.{u}) : AbLattice.{u}ᵒᵖ ⥤ InfinityCat.Kan.{u} :=
  ObjectProperty.lift _ ((ObjectProperty.ι _).op ⋙ preadditiveCoyoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj G ⋙
      (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat))
    fun _ => DerivedGeometry.kanComplex_simplicialAddCommGrp _

/-- The simplicial abelian group `K(ℤ, 2)`, with homotopy `ℤ` in degree two. -/
def integersTwo : SimplicialObject AddCommGrpCat.{u} :=
  AlgebraicTopology.DoldKan.Γ₀.obj ((HomologicalComplex.single _ _ 2).obj
    (AddCommGrpCat.of (ULift.{u} ℤ)))

/-- `Σ²ℤ` in `Mod^cn_ℤ = Ab(S)`: the functor `Λ ↦ Hom(Λ, K(ℤ, 2))` from lattices to spaces. -/
def suspTwoIntegers : abelianGroups.{u} _⦋0⦌ :=
  ⟨SSet.diagramVertex (nerveMap (latticeHoms integersTwo) ≫ DerivedGeometry.kanToSpaces), by
    have : PreservesFiniteProducts (latticeHoms.{u} integersTwo ⋙ ObjectProperty.ι _) :=
      preservesFiniteProducts_latticeHoms _
    refine (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).2 ?_
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact preservesFiniteProducts_nerveMap_kanToSpaces _⟩

end ComplementaryLemmas

end
