/-
The relation between the hexagonators at the unit of a braided monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.BraidedValues

/-!
# The relation between the hexagonators at the unit

The shuffle polytope of two objects past two relates the values of the pentagonator and of the
hexagonators at the unit, and a syllepsis has a value that they determine.
-/

universe w v u

open CategoryTheory Bicategory DiscDeloop StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

section Unique

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two loops that lie under the same 2-cell are equal. -/
theorem eq_of_overCell {a z z' : B} {X Y : DiscDeloop PUnit.{1} (Loops a)}
    {e : z ⟶ (loopFunctor a).obj X} {e' : z' ⟶ (loopFunctor a).obj Y} (he : IsEquivalence e)
    {u u' : z ⟶ z'} {f g : X ⟶ Y} {n : u ≫ e' ≅ e ≫ (loopFunctor a).map f}
    {n' : u' ≫ e' ≅ e ≫ (loopFunctor a).map g} {t : u ⟶ u'} {s s' : f ⟶ g}
    (h : (loopFunctor a).OverCell n n' t s) (h' : (loopFunctor a).OverCell n n' t s') : s = s' :=
  Iso.ext (SymBicatGeneral.whiskerLeft_injective_of_isEquivalence he _ _
    ((cancel_epi n.hom).1 (h.symm.trans h')))

end Unique

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}
  {Br' : BraidedMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
    M.tensorUnit M.twoUnitors}

/-- The first hexagonator lies over its value at the unit. -/
theorem hexROver {p r : Loops M.tensorUnit.unit} (h : (loopBraidedData Br' p r).BHA1)
    (s : Loops M.tensorUnit.unit) :
    HexROver (loopBraidedData Br' p s)
      (Supplements.DiscDeloopLaws.hexagonators (fun _ _ _ => 2 • p + r) fun _ _ _ => s) :=
  fun e₁ e₂ e₃ => (loopBraidedData Br' p r).overCell_hexR e₁ e₂ e₃ h

/-- The second hexagonator lies over its value at the unit. -/
theorem hexSOver {p s : Loops M.tensorUnit.unit} (h : (loopBraidedData Br' p s).BHA2)
    (r : Loops M.tensorUnit.unit) :
    HexSOver (loopBraidedData Br' p s)
      (Supplements.DiscDeloopLaws.hexagonators (fun _ _ _ => r) fun _ _ _ => s) :=
  fun e₁ e₂ e₃ => (loopBraidedData Br' p s).overCell_hexS e₁ e₂ e₃ h

/-- The two values of the hexagonators determine each other. -/
theorem value_eq {p r s : Loops M.tensorUnit.unit} (hp : (loopData M).HTA1 (pointMonoidal p) M)
    (h₁ : (loopBraidedData Br' p r).BHA1) (h₂ : (loopBraidedData Br' p s).BHA2) : r = s := by
  let h := Supplements.DiscDeloopLaws.hexagonators (G := PUnit.{1}) (A := Loops M.tensorUnit.unit)
    (fun _ _ _ => 2 • p + r) fun _ _ _ => s
  let o : DiscDeloop PUnit.{1} (Loops M.tensorUnit.unit) := ⟨⟨⟩⟩
  have hid : IsEquivalence (𝟙 M.tensorUnit.unit) := Bicategory.IsEquivalence.id _
  have ha := overCell_shuffleTwoTwoA (H := loopBraidedData Br' p s) (h := h) hp (hexROver h₁ s)
    (hexSOver h₂ _) (A := o) (B := o) (C := o) (D := o) (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit)
    (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit)
  have hb := overCell_shuffleTwoTwoB (H := loopBraidedData Br' p s) (h := h) hp (hexROver h₁ s)
    (hexSOver h₂ _) (A := o) (B := o) (C := o) (D := o) (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit)
    (𝟙 M.tensorUnit.unit) (𝟙 M.tensorUnit.unit)
  rw [← Br'.shuffleTwoTwo M.tensorUnit.unit M.tensorUnit.unit M.tensorUnit.unit M.tensorUnit.unit]
    at hb
  have he {P Q : B} {e : P ⟶ M.tensorUnit.unit} {f : Q ⟶ M.tensorUnit.unit}
      (h₁ : IsEquivalence e) (h₂ : IsEquivalence f) :
      IsEquivalence ((loopData M).tensorEnd (A := o) (B := o) e f) :=
    MonoidalHomomorphismData.isEquivalence_tensorEnd h₁ h₂
  have hab := congrArg (val (Loops M.tensorUnit.unit))
    (eq_of_overCell (he (he hid (he hid hid)) hid) ha hb)
  have key := (Supplements.DiscDeloopLaws.val_shuffleTwoTwoA h (fun _ _ _ _ => p)
    ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩).symm.trans (hab.trans (Supplements.DiscDeloopLaws.val_shuffleTwoTwoB h
      (fun _ _ _ _ => p) ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩))
  simp only [h, Supplements.DiscDeloopLaws.valR_hexagonators,
    Supplements.DiscDeloopLaws.valS_hexagonators] at key
  rw [← sub_eq_zero] at key ⊢
  rw [← key]
  abel

end ComplementaryLemmas.UnitHomomorphism
