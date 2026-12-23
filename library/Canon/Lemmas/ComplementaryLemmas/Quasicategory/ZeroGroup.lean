import Canon.Lemmas.ComplementaryLemmas.Quasicategory.AbelianGroupsSmall
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ZeroFunctors
import Canon.Lemmas.ComplementaryLemmas.Spectral.FunctorStacks

/-!
# The zero group in spaces

The abelian group in spaces with one point is an initial object.

## Main result

* `ComplementaryLemmas.isStronglyInitial_abelianGroups`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat ComplementaryLemmas.Spectral

noncomputable section

namespace ComplementaryLemmas

/-- The constant functor at a one-point set preserves finite products. -/
instance preservesFiniteProducts_const_punit (C : Type*) [Category* C] (D : Type*) [Category* D] :
    PreservesFiniteProducts ((Functor.const C).obj ((Functor.const D).obj PUnit.{u + 1})) where
  preserves n := ⟨⟨fun _ ↦ ⟨{
    lift s := { app _ := ↾fun _ ↦ ⟨⟩ }
    fac _ _ := rfl
    uniq _ _ _ := rfl }⟩⟩⟩

/-- **The zero group is initial**: so is every abelian group in spaces with constant values. -/
theorem isStronglyInitial_abelianGroups {z : abelianGroups.{u} _⦋0⦌}
    {a : infinityCategoryOfSpaces.{u} _⦋0⦌} (hz : homOfVertex z.1 = SSet.const a) :
    IsStronglyInitial z := by
  have := quasicategory_abelianGroups.{u}
  have ha := isHomTerminal_app_zeroLattice ((vertex_mem_fullSubcomplex_iff_pred _ _).1 z.2)
  rw [hz] at ha
  exact isStronglyInitial_of_isHomInitial
    (isZeroVertex_abelianGroups ((congrArg _ (SSet.const_app_vertex a _)).mp ha) hz).1

end ComplementaryLemmas

end
