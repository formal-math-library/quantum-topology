import Canon.Bridge.Proofs.HigherCat.Duals.SegalConverse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DeloopFibrant

/-!
# Deloopings: morphisms at the base point

The delooping of a symmetric monoidal complete `n`-fold Segal space is an `(n + 1)`-fold Segal
space. If all spaces with first index `0` are points, as in the delooping of a pointed diagram,
the morphisms from an object to itself are the whole space with first index `1`.

## Main definitions and results

* `CobordismGeneral.DualPart.isNFoldSegalSpace_deloop`
* `CobordismGeneral.DualPart.deloopHom`: the delooping of a map of diagrams.
* `CobordismGeneral.DualPart.toHom`: the map to the morphisms of an object to itself.
-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open Canon Canon.MultiSimplicialSpace

namespace CobordismGeneral.DualPart

variable {n : ℕ}

/-- The delooping of a symmetric monoidal complete `n`-fold Segal space is an `(n + 1)`-fold
Segal space. -/
theorem isNFoldSegalSpace_deloop {P : Canon.GammaSpace.{0} n}
    (hP : P.IsSymmetricMonoidalCompleteNFoldSegalSpace) : P.deloop.IsNFoldSegalSpace :=
  canon_isNFoldSegalSpace
    (((isSymmetricMonoidalComplete_ofGammaSpace hP).1.isNFoldSegal_deloopingSpace
      fun m _ ↦ (hP.isNFold m).isKan _).of_iso (deloopIso P).symm)
    fun _ ↦ (hP.isNFold _).isKan _

/-- The map of deloopings which is at every index a value of a map of diagrams. -/
def deloopHom {A B : Canon.GammaSpace.{0} n} (F : A ⟶ B) : A.deloop ⟶ B.deloop where
  app _ := F.app _
  naturality _ _ f := F.naturality _

variable {X : MultiSimplicialSpace.{0} (n + 1)} (s : X.Object)
  (h : ∀ (k : MultiSimplex n) (l : SimplexCategoryᵒᵖ),
    Subsingleton ((X.obj (op ((MultiSimplex.cons n).obj (⦋0⦌, k)))).obj l))

/-- With one point at every index whose first entry is `0`, everything with first index `1` is a
morphism from an object to itself. -/
def toHom : X.slice.obj (op ⦋1⦌) ⟶ Hom s s where
  app k := SSet.Subcomplex.lift (B := homSubcomplex s s k.unop) (𝟙 _) (by
    rintro l _ ⟨σ, rfl⟩
    have key : ∀ (F : X.slice.obj (op ⦋1⦌) ⟶ X.slice.obj (op ⦋0⦌)),
        (F.app (op k.unop)).app l σ ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex s k.unop)).obj l := fun F ↦
      (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const l.unop ⦋0⦌ 0, (h k.unop l).elim _ _⟩
    exact ⟨key _, key _⟩)
  naturality _ _ _ := rfl

/-- The map to the morphisms of an object to itself undoes their inclusion. -/
theorem toHom_ι : toHom s h ≫ homι s s = 𝟙 _ :=
  rfl

end CobordismGeneral.DualPart
