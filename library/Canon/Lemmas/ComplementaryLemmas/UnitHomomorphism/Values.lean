/-
The structure cells of a monoidal bicategory at its unit as loops.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Braid
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Source
import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.Bicategory.PentagonSquares
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Cancellation

/-!
# The structure cells at the unit

The pentagonator of a monoidal bicategory at four copies of the unit corresponds to a loop at the
unit.
-/

universe w v u

open CategoryTheory Bicategory DiscDeloop StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

/-- An isomorphism is the conjugate of a conjugate. -/
theorem eq_conj {C : Type*} [Category* C] {X Y X' Y' : C} (t : Y ≅ Y') (f : X ≅ Y) (g : X' ≅ Y') :
    t = f.symm ≪≫ (f ≪≫ t ≪≫ g.symm) ≪≫ g :=
  Iso.ext (by simp)

section Squares

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 2-cell on one side of two squares gives one on the other side, if the squares lie along
equivalences. -/
theorem exists_legsComm {a a' b b' : B} {x : a ⟶ b} {x' : a' ⟶ b'} (hx : IsEquivalence x)
    {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} (n : u ≫ x' ≅ x ≫ v) (m : u₂ ≫ x' ≅ x ≫ v₂) (s : u ≅ u₂) :
    ∃ t : v ≅ v₂, LegsComm n m s.hom t.hom := by
  obtain ⟨t, h⟩ := Supplements.UnitCentre.exists_whiskerLeftIso hx
    (n.symm ≪≫ whiskerRightIso s x' ≪≫ m)
  refine ⟨t, ?_⟩
  have h' : x ◁ t.hom = n.inv ≫ s.hom ▷ x' ≫ m.hom := congrArg Iso.hom h
  rw [LegsComm, h', Iso.hom_inv_id_assoc]

end Squares

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The pentagonator at the unit gives a value for which the cells are those of a monoidal
homomorphism. -/
theorem exists_hta1 : ∃ p : Loops M.tensorUnit.unit, (loopData M).HTA1 (pointMonoidal p) M := by
  let H := loopData M
  let o : DiscDeloop PUnit.{1} (Loops M.tensorUnit.unit) := ⟨⟨⟩⟩
  have hid : IsEquivalence (𝟙 (H.obj o)) := Bicategory.IsEquivalence.id _
  obtain ⟨t, ht⟩ := exists_legsComm
    (MonoidalHomomorphismData.isEquivalence_tensorEnd (H := H) (A := o) (B := o)
      (MonoidalHomomorphismData.isEquivalence_tensorEnd (H := H)
        (MonoidalHomomorphismData.isEquivalence_χApp o o) hid) hid)
    (sqVPaste (H.pentagonFirst o o o o)
      (sqVPaste (H.pentagonMiddle o o o o) (H.pentagonLast o o o o)))
    (sqVPaste (H.pentagonSecond o o o o) (H.pentagonFourth o o o o))
    (M.pentagonator.app (H.obj o) (H.obj o) (H.obj o) (H.obj o))
  let p : Loops M.tensorUnit.unit :=
    (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o) ≪≫ t ≪≫ (H.mapComp (𝟙 o) (𝟙 o)).symm :)
  rw [eq_conj t (H.mapComp₃ (𝟙 o) (𝟙 o) (𝟙 o)) (H.mapComp (𝟙 o) (𝟙 o))] at ht
  exact ⟨p, (MonoidalHomomorphismData.hta1_iff (MB := pointMonoidal p) (MB' := M) H).2
    fun _ _ _ _ => ht⟩

end ComplementaryLemmas.UnitHomomorphism
