/-
The components of an arrow out of a sum.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.ArrowSplitting
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.FixedComposition
import Canon.Lemmas.HigherFusion.GappedBoundary.InductionAction

/-!
# Components of arrows out of a split object

When an object is split into copies of another, and composition with arrows out of it keeps
coproducts, arrows out of it are isomorphic as soon as their components are.

* `HigherFusion.ArrowSplitting.nonempty_iso_of_components`: the statement.
* `HigherFusion.ArrowSplitting.homMk_eq_of_components`: the same on classes.
-/

universe v

open CategoryTheory CategoryTheory.Limits HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading

noncomputable section

namespace HigherFusion.ArrowSplitting

variable {m : ℕ} {X : NUpleSimplicialSpace.{v} (m + 2)} {hX : IsCompleteNFoldSegal X}
  {o q : X.Obj} {κ : Type} (A : ArrowSplitting hX o q κ) {c : X.Obj}

include A in
/-- Arrows out of a split object with isomorphic components are isomorphic. -/
theorem nonempty_iso_of_components {x x' : hoCat (X.homSpace q c)}
    [(compRight hX q x).IsLeftAdjoint] [(compRight hX q x').IsLeftAdjoint]
    (h : ∀ j, Nonempty ((compFunctor hX o q c).obj (A.s j, x) ≅
      (compFunctor hX o q c).obj (A.s j, x'))) :
    Nonempty (x ≅ x') := by
  obtain ⟨lu⟩ := nonempty_compFunctor_leftUnit hX (a := q) (b := c)
  let G := fun y : hoCat (X.homSpace q c) => compRight hX q y
  have e : ∀ j, Nonempty ((G x).obj ((compFunctor hX q o q).obj (A.p j, A.s j)) ≅
      (G x').obj ((compFunctor hX q o q).obj (A.p j, A.s j))) := fun j => by
    obtain ⟨α⟩ := nonempty_compFunctor_assoc hX (a := q) (b := o) (c := q) (d := c)
    exact ⟨(α.app (A.p j, A.s j, x)).symm ≪≫
      (compFunctor hX q o c).mapIso ((Iso.refl (A.p j)).prod (h j).some) ≪≫
      α.app (A.p j, A.s j, x')⟩
  exact ⟨(lu.app x).symm ≪≫
    (isColimitCofanMkObjOfIsColimit (G x) _ _ A.isColimit).coconePointsIsoOfNatIso
      (isColimitCofanMkObjOfIsColimit (G x') _ _ A.isColimit)
      (Discrete.natIso fun j => (e j.as).some) ≪≫ lu.app x'⟩

include A in
/-- Classes of arrows out of a split object with the same components are equal. -/
theorem homMk_eq_of_components
    (hadj : ∀ x : hoCat (X.homSpace q c), (compRight hX q x).IsLeftAdjoint)
    {φ ψ : hoCat.mk q ⟶ hoCat.mk c}
    (h : ∀ j, hoCat.homMk (A.s j).as ≫ φ = hoCat.homMk (A.s j).as ≫ ψ) : φ = ψ := by
  obtain ⟨x, rfl⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice φ
  obtain ⟨x', rfl⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice ψ
  have := hadj (hoCat.mk x)
  have := hadj (hoCat.mk x')
  obtain ⟨i⟩ := A.nonempty_iso_of_components (x := hoCat.mk x) (x' := hoCat.mk x') fun j =>
    nonempty_iso_of_homMk_eq hX ((homMk_compFunctor_obj hX (A.s j) (hoCat.mk x)).trans
      ((h j).trans (homMk_compFunctor_obj hX (A.s j) (hoCat.mk x')).symm))
  exact homMk_eq_of_iso hX i

end HigherFusion.ArrowSplitting

end
