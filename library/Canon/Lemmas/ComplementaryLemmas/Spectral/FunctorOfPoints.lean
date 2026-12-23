import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.FunctorOfPoints

/-!
# Maps and abelian group objects

See more: Lurie, *Elliptic cohomology I*, Remarks 1.4.5 and 1.5.4.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
noncomputable section

namespace ComplementaryLemmas.Spectral

/-- A functor that preserves finite products carries abelian group objects to abelian group
objects. -/
theorem map_mem_abelianGroupObjects {X Y : SSet.{u + 1}} {F : X ⟶ Y}
    (hF : SSet.PreservesFiniteProducts F) {n : SimplexCategoryᵒᵖ}
    {σ : ((ihom (nerve AbLattice.{u}ᵒᵖ)).obj X).obj n} (hσ : σ ∈ (abelianGroupObjects X).obj n) :
    ((ihom (nerve AbLattice.{u}ᵒᵖ)).map F).app n σ ∈ (abelianGroupObjects Y).obj n := by
  intro f
  rw [← NatTrans.naturality_apply, homOfVertex, ← yonedaEquiv_symm_comp,
    MonoidalClosed.uncurry_natural_right, ← Category.assoc]
  exact ((⟨_, hσ f⟩ : AbelianGroupObject X).map F hF).isProduct

end ComplementaryLemmas.Spectral

end
