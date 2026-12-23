/-
The hexagonators of a braided monoidal bicategory at its unit as loops.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.OverSyllepsis
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Values

/-!
# The hexagonators at the unit

The hexagonators of a braided monoidal bicategory at three copies of the unit correspond to loops at
the unit, and so does a syllepsis.
-/

universe w v u

open CategoryTheory Bicategory DiscDeloop StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}
  (Br' : BraidedMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
    M.tensorUnit M.twoUnitors)

/-- The cells of the homomorphism of loops at the unit of a braided monoidal bicategory. -/
def loopBraidedData (p s : Loops M.tensorUnit.unit) :
    BraidedMonoidalHomomorphismData (pointBraided p s) Br' where
  toMonoidalHomomorphismData := loopData M
  u _ _ := (nonempty_braidCell Br').some
  u_naturality := by
    intro _ _ _ _ f g
    have h := braidCell_comparisonSquare Br'.braiding (Iso.refl (𝟙 M.tensorUnit.unit))
      (Iso.refl (𝟙 M.tensorUnit.unit)) (Iso.refl (𝟙 M.tensorUnit.unit))
      (Iso.refl (𝟙 M.tensorUnit.unit)) (nonempty_braidCell Br').some
    rw [← mapSquare_loopFunctor ((braiding PUnit.{1} (Loops M.tensorUnit.unit)).bNat f g) rfl] at h
    exact h

/-- The first hexagonator at the unit gives a value for which (BHA1) holds. -/
theorem exists_bha1 (p : Loops M.tensorUnit.unit) : ∃ s : Loops M.tensorUnit.unit,
    (loopBraidedData Br' p s).BHA1 := by
  let H := loopBraidedData Br' p 0
  let o : DiscDeloop PUnit.{1} (Loops M.tensorUnit.unit) := ⟨⟨⟩⟩
  obtain ⟨t, ht⟩ := exists_legsComm
    (MonoidalHomomorphismData.isEquivalence_tensorEnd (H := H.toMonoidalHomomorphismData) (B := o)
      (MonoidalHomomorphismData.isEquivalence_χApp o o) (Bicategory.IsEquivalence.id _))
    (sqVPaste (H.ωSquare o o o) (sqVPaste (H.braidOuter o o o) (H.ωSquare o o o)))
    (sqVPaste (H.braidLeft o o o) (sqVPaste (H.ωSquare o o o) (H.braidRight o o o)))
    (Br'.hexagonators.hexR (H.obj o) (H.obj o) (H.obj o))
  let r : Loops M.tensorUnit.unit :=
    (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o) ≪≫ t ≪≫ (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o)).symm :)
  have hr : r = 2 • p + (r - 2 • p) := by abel
  rw [eq_conj t (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o)) (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o))] at ht
  refine ⟨r - 2 • p, (BraidedMonoidalHomomorphismData.bha1_iff _).2 fun _ _ _ => ?_⟩
  change LegsComm _ _ _ (_ ≫ Iso.hom r ≫ _) at ht
  rw [hr] at ht
  exact ht

/-- The second hexagonator at the unit gives a value for which (BHA2) holds. -/
theorem exists_bha2 (p : Loops M.tensorUnit.unit) : ∃ s : Loops M.tensorUnit.unit,
    (loopBraidedData Br' p s).BHA2 := by
  let H := loopBraidedData Br' p 0
  let o : DiscDeloop PUnit.{1} (Loops M.tensorUnit.unit) := ⟨⟨⟩⟩
  obtain ⟨t, ht⟩ := exists_legsComm
    (MonoidalHomomorphismData.isEquivalence_tensorEnd (H := H.toMonoidalHomomorphismData) (A := o)
      (Bicategory.IsEquivalence.id _) (MonoidalHomomorphismData.isEquivalence_χApp o o))
    (sqVPaste (H.ωStarSquare o o o) (sqVPaste (H.braidOuterLeft o o o) (H.ωStarSquare o o o)))
    (sqVPaste (H.braidRight o o o) (sqVPaste (H.ωStarSquare o o o) (H.braidLeft o o o)))
    (Br'.hexagonators.hexS (H.obj o) (H.obj o) (H.obj o))
  let s : Loops M.tensorUnit.unit :=
    (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o) ≪≫ t ≪≫ (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o)).symm :)
  rw [eq_conj t (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o)) (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o))] at ht
  exact ⟨s, (BraidedMonoidalHomomorphismData.bha2_iff _).2 fun _ _ _ => ht⟩

end ComplementaryLemmas.UnitHomomorphism
