/-
The syllepsis of a symmetric monoidal bicategory at its unit as a loop.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Shuffle

/-!
# The syllepsis at the unit

A syllepsis at two copies of the unit corresponds to a loop at the unit, and the hexagonators
determine this loop.
-/

universe w v u

open CategoryTheory Bicategory DiscDeloop StatementNotions Supplements
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

section Braided

variable {Br' : BraidedMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
    M.tensorUnit M.twoUnitors}

/-- A syllepsis lies over its value at the unit. -/
theorem exists_twistOver (σ : Syllepsis Br'.braiding) (p s : Loops M.tensorUnit.unit) :
    ∃ x : Loops M.tensorUnit.unit,
      TwistOver (loopBraidedData Br' p s) (syllepsis fun _ _ => x) σ := by
  let H := loopBraidedData Br' p s
  let o : DiscDeloop PUnit.{1} (Loops M.tensorUnit.unit) := ⟨⟨⟩⟩
  obtain ⟨t, ht⟩ := exists_legsComm (MonoidalHomomorphismData.isEquivalence_χApp o o)
    (H.toPseudofunctor.compOver (H.u o o) (H.u o o)) (H.toPseudofunctor.idOver (H.χApp o o))
    (σ.fullTwistIso (H.obj o) (H.obj o))
  let x : Loops M.tensorUnit.unit := t
  refine ⟨x, fun X Y => ?_⟩
  have h : t.hom = (loopFunctor M.tensorUnit.unit).map₂
    ((syllepsis fun _ _ => x).fullTwistIso X Y).hom :=
    congrArg Iso.hom (DiscDeloopLaws.val_fullTwistIso (syllepsis fun _ _ => x) X Y).symm
  rw [h] at ht
  exact ht

/-- The hexagonators determine the value of the syllepsis. -/
theorem twist_eq {σ : Syllepsis Br'.braiding} (hc : σ.CompatR Br'.hexagonators)
    {p s x : Loops M.tensorUnit.unit}
    (h₁ : (loopBraidedData Br' p s).BHA1) (h₂ : (loopBraidedData Br' p s).BHA2)
    (hσ : TwistOver (loopBraidedData Br' p s) (syllepsis fun _ _ => x) σ) :
    x = -(2 • p + 2 • s) := by
  let h := DiscDeloopLaws.hexagonators (G := PUnit.{1}) (A := Loops M.tensorUnit.unit)
    (fun _ _ _ => 2 • p + s) fun _ _ _ => s
  let o : DiscDeloop PUnit.{1} (Loops M.tensorUnit.unit) := ⟨⟨⟩⟩
  have hid : IsEquivalence (𝟙 M.tensorUnit.unit) := Bicategory.IsEquivalence.id _
  have he {P Q : B} {e : P ⟶ M.tensorUnit.unit} {f : Q ⟶ M.tensorUnit.unit}
      (h₁ : IsEquivalence e) (h₂ : IsEquivalence f) :
      IsEquivalence ((loopData M).tensorEnd (A := o) (B := o) e f) :=
    MonoidalHomomorphismData.isEquivalence_tensorEnd h₁ h₂
  have hb := overCell_compatRSide hσ (A := o) (B := o) (C := o) (𝟙 M.tensorUnit.unit)
    (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit) (hexSOver h₂ (2 • p + s))
  rw [← hc M.tensorUnit.unit M.tensorUnit.unit M.tensorUnit.unit] at hb
  have hab := congrArg (val (Loops M.tensorUnit.unit)) (eq_of_overCell (he (he hid hid) hid)
    (@hexROver _ _ _ _ _ _ h₁ s M.tensorUnit.unit M.tensorUnit.unit M.tensorUnit.unit o o o
      (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit)) hb)
  have key : 2 • p + s = x + (-s + (-x + -x)) :=
    hab.trans (DiscDeloopLaws.val_compatRSide h (syllepsis fun _ _ => x) ⟨⟩ ⟨⟩ ⟨⟩)
  rw [← sub_eq_zero] at key ⊢
  rw [← key]
  abel

end Braided

end ComplementaryLemmas.UnitHomomorphism
