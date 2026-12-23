import Canon.DGGPR.StateSpace.Proofs.GraphValue.Words
import Canon.Lemmas.DGGPR.Bichrome.Labels

/-!
# Words with a colour for every cycle as words of families

A word with a colour for every red cycle is a word in the category of families of objects indexed
by the labels of the cycles.

## Main definitions

* `DGGPR.cycleFamily`, `DGGPR.familyBox`: its colours and its coupons as families.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle

universe v u

noncomputable section

namespace DGGPR

open LabelColour

variable {C : Type u} [Category.{v} C] {n : ℕ}

variable (C n) in
/-- The colours of a word with one for every cycle, as families of the labels. -/
abbrev cycleFamily : C ⊕ Fin n → LabelColour (Fin n) C :=
  Sum.elim blue (red C)

/-- The colours are determined by their families. -/
theorem cycleFamily_injective [Nontrivial C] : Function.Injective (cycleFamily C n) := by
  classical
  have hne : ∀ (V : C) (j : Fin n), blue V ≠ red C j := fun V j h => by
    obtain ⟨X, hX⟩ := exists_ne V
    exact hX (congrArg (fun c : LabelColour (Fin n) C => c.obj ⟨fun _ => X⟩) h).symm
  obtain ⟨X, Y, hXY⟩ := exists_pair_ne C
  rintro (V | j) (V' | j') h
  · exact congrArg Sum.inl (congrArg (fun c : LabelColour (Fin n) C => c.obj ⟨fun _ => X⟩) h)
  · exact (hne _ _ h).elim
  · exact (hne _ _ h.symm).elim
  · have h : (if j = j then X else Y) = if j' = j then X else Y :=
      congrArg (fun c : LabelColour (Fin n) C => c.obj ⟨fun a => if a = j then X else Y⟩) h
    by_contra hj
    rw [if_pos rfl, if_neg fun e => hj (congrArg Sum.inr e.symm)] at h
    exact hXY h

variable [MonoidalCategory C] [RigidCategory C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

theorem obj_endObject (x : Discrete (Fin n → C)) (a : TangleEnd (C ⊕ Fin n)) :
    (endObject _root_.id (Prod.map (cycleFamily C n) _root_.id a)).obj x =
      endObject _root_.id (Prod.map (Sum.elim _root_.id x.as) _root_.id a) := by
  obtain ⟨_ | _, _ | _⟩ := a <;> rfl

theorem obj_endsObject (x : Discrete (Fin n → C)) : ∀ s : List (TangleEnd (C ⊕ Fin n)),
    (endsObject _root_.id (s.map (Prod.map (cycleFamily C n) _root_.id))).obj x =
      endsObject _root_.id (s.map (Prod.map (Sum.elim _root_.id x.as) _root_.id))
  | [] => rfl
  | a :: s => congrArg₂ (· ⊗ ·) (obj_endObject x a) (obj_endsObject x s)

/-- The coupons of a word with a colour for every cycle, as families of morphisms. -/
def familyBox {s t : List (TangleEnd (C ⊕ Fin n))} (f : CycleBox F n s t) :
    CouponColour (LabelColour (Fin n) C) (s.map (Prod.map (cycleFamily C n) _root_.id))
      (t.map (Prod.map (cycleFamily C n) _root_.id)) :=
  Discrete.natTrans fun x => eqToHom (obj_endsObject x s) ≫
    (fillBox i x.as f : endsObject _root_.id _ ⟶ endsObject _root_.id _) ≫
      eqToHom (obj_endsObject x t).symm

end DGGPR

end
