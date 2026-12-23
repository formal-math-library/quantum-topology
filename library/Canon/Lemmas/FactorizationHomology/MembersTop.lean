/-
The members of a family of opens that are the whole space.
-/
import Canon.FactorizationHomology.OpenFamilies
import Mathlib.Data.Fintype.Card

/-!
# The members that are the whole space

The members of a family of opens that are the whole space form a pointed finite set, naturally in
the family: what contains the whole space is the whole space.  So all members form one in which a
member goes on only to one of its own kind, and there the whole space can be forgotten naturally.

## Main definitions

* `FactorizationHomology.membersTop X`: the functor to pointed finite sets.
* `FactorizationHomology.membersApart X`, `FactorizationHomology.forgetTop X`: the members in two
  kinds, and the transformation that forgets the whole space.
-/

universe u

open CategoryTheory TopologicalSpace InfinityCat

namespace FactorizationHomology

open scoped Classical

variable {X : Type u} [TopologicalSpace X]

/-- The members that are the whole space, numbered. -/
noncomputable def membersTopEquiv (U : OpenFam X) :
    {a : Fin U.card // U.mem a = ⊤} ≃ Fin (Fintype.card {a : Fin U.card // U.mem a = ⊤}) :=
  Fintype.equivFin _

variable (X) in
/-- Forgetting the members that are not the whole space. -/
noncomputable def membersTop : OpenFam X ⥤ FinPtd.{u} where
  obj U := FinPtd.of (Fintype.card {a : Fin U.card // U.mem a = ⊤})
  map {U V} f := fun k => (f.1 ((membersTopEquiv U).symm k).1).bind fun b =>
    if h : V.mem b = ⊤ then some (membersTopEquiv V ⟨b, h⟩) else none
  map_id U := by
    funext k
    exact (dif_pos ((membersTopEquiv U).symm k).2).trans
      (congrArg some ((membersTopEquiv U).apply_symm_apply k))
  map_comp {U V W} f g := by
    funext k
    change ((f.1 _).bind g.1).bind _ = ((f.1 _).bind _).bind _
    rw [Option.bind_assoc, Option.bind_assoc]
    refine Option.bind_congr fun b hb => ?_
    rw [dif_pos (top_le_iff.1 (((membersTopEquiv U).symm k).2.ge.trans (f.2.1 _ b hb))),
      Option.bind_some, Equiv.symm_apply_apply]

variable (X) in
/-- The members of a family in two kinds: the whole space goes on only to the whole space, a
smaller open only to a smaller one. -/
noncomputable def membersApart : OpenFam X ⥤ FinPtd.{u} where
  obj U := FinPtd.of U.card
  map {U V} f := fun a => (f.1 a).bind fun b =>
    if U.mem a = ⊤ ↔ V.mem b = ⊤ then some b else none
  map_id U := funext fun a => if_pos Iff.rfl
  map_comp {U V W} f g := by
    funext a
    change ((f.1 a).bind g.1).bind _ = ((f.1 a).bind _).bind _
    rw [Option.bind_assoc, Option.bind_assoc]
    refine Option.bind_congr fun b hb => ?_
    have hab : U.mem a = ⊤ → V.mem b = ⊤ := fun h => top_le_iff.1 (h.ge.trans (f.2.1 a b hb))
    by_cases h : U.mem a = ⊤ ↔ V.mem b = ⊤
    · simp only [h, if_true, Option.bind_some]
    · rw [if_neg h, Option.bind_none]
      refine Option.bind_eq_none_iff.2 fun c hc => if_neg fun h' => h ⟨hab, fun hb' => ?_⟩
      exact h'.2 (top_le_iff.1 (hb'.ge.trans (g.2.1 b c hc)))

variable (X) in
/-- Forgetting the members that are the whole space. -/
noncomputable def forgetTop : membersApart X ⟶ membersApart X where
  app U := fun a => if U.mem a = ⊤ then none else some a
  naturality U V f := by
    refine funext fun a : Fin U.card => ?_
    change ((f.1 a).bind fun b => _).bind (fun b : Fin V.card => if V.mem b = ⊤ then none else some b) =
      (if U.mem a = ⊤ then none else some a).bind fun a : Fin U.card => (f.1 a).bind fun b =>
        if U.mem a = ⊤ ↔ V.mem b = ⊤ then some b else none
    rw [Option.bind_assoc]
    by_cases h : U.mem a = ⊤
    · rw [if_pos h, Option.bind_none]
      refine Option.bind_eq_none_iff.2 fun b hb => ?_
      have hb' : V.mem b = ⊤ := top_le_iff.1 (h.ge.trans (f.2.1 a b hb))
      simp [h, hb']
    · rw [if_neg h, Option.bind_some]
      refine Option.bind_congr fun b hb => ?_
      by_cases hb' : V.mem b = ⊤ <;> simp [h, hb']

end FactorizationHomology
