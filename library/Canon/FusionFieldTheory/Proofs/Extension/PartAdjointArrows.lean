/-
Right adjoint arrows between 1-morphisms of a part.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LevelTwo
import Canon.FusionFieldTheory.Proofs.Boundary.PartAdjointArrows

/-!
# Right adjoint arrows of a part

Every 1-morphism between two points of the space of 1-morphisms of a part is that of an arrow, so
every arrow between 1-morphisms of the part has a right adjoint arrow.

## Main results

* `FusionFieldTheory.Extension.exists_adjunction_arr_part`: **right adjoint arrows in a part.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Extension

/-- A 1-morphism with a right adjoint has one which is that of an arrow. -/
theorem exists_adjunction_arr_of_adjunction {X : NUpleSimplicialSpace.{0} 2}
    (hX : IsCompleteNFoldSegal X) {u v : X.Obj} (d : (X.homSpace u v).Obj)
    {g : pt (n := 0) hX v ⟶ pt (n := 0) hX u}
    (adj : Bicategory.Adjunction (arr (n := 0) hX d) g) :
    ∃ e, Nonempty (Bicategory.Adjunction (arr (n := 0) hX d) (arr (n := 0) hX e)) := by
  obtain ⟨e, he⟩ := exists_arrFunctor_obj_eq (n := 0) hX v u g
  exact ⟨e, ⟨adj.ofIsoRight (eqToIso he.symm)⟩⟩

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D) {F : Set (EdgeClasses A)}
  (hF : F ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  {x y : (D.obj (1 : ℕ)).Obj}

include P hD hF hι in
/-- **Right adjoint arrows in a part.** Every arrow between 1-morphisms of the part has a right
adjoint arrow. -/
theorem exists_adjunction_arr_part {X : NUpleSimplicialSpace.{0} 2}
    (hXD : (D.obj (1 : ℕ)).homSpace x y = X) (hX : IsCompleteNFoldSegal X) {u v : X.Obj}
    (d : (X.homSpace u v).Obj) :
    ∃ e, Nonempty (Bicategory.Adjunction (arr (n := 0) hX d) (arr (n := 0) hX e)) := by
  have h : ∀ f : pt (n := 0) hX u ⟶ pt (n := 0) hX v,
      ∃ g, Nonempty (Bicategory.Adjunction f g) := by
    subst hXD
    with_reducible exact fun f => Boundary.exists_rightAdjoint_part P hD hF hι hX f
  obtain ⟨g, ⟨adj⟩⟩ := h (arr (n := 0) hX d)
  exact exists_adjunction_arr_of_adjunction hX d adj

end FusionFieldTheory.Extension
