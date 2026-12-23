import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Suspension

/-!
# The point and the walking equivalence

The point is the terminal strict ω-category, and strict ω-functors from it are objects. The walking
equivalence `{0 ≃ 1}` has two objects and exactly one morphism between any two of them.

## Main definitions

* `ComplementaryLemmas.OmegaCat.pt`, `ComplementaryLemmas.OmegaCat.ptTo`: the point, and the functor from it to an
  object.
* `ComplementaryLemmas.OmegaCat.walkEq`: the walking equivalence.
* `ComplementaryLemmas.OmegaCat.isIso_suspLift_id`: the morphisms of a suspension `S(A)` from its first
  pole to the second are `A`.
-/

universe u

open CategoryTheory

namespace ComplementaryLemmas.OmegaCat

/-- The discrete strict ω-category on a type: every cell is an object. -/
def discrete (C : Type u) : OmegaCat.{u} :=
  ⟨C, .of
      (src := fun _ a => a)
      (tgt := fun _ a => a)
      (comp := fun _ a _ => a)
      (exists_dim := fun _ => ⟨0, rfl⟩)
      (bdry_low := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)
      (bdry_high := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)
      (bdry_comp := fun _ _ _ h => ⟨rfl, h⟩)
      (bdry_comp_high := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩)
      (id_comp := fun _ _ => rfl)
      (comp_id := fun _ _ => rfl)
      (assoc := fun _ _ _ _ _ _ => rfl)
      (interchange := fun _ _ _ _ _ _ _ _ _ _ => rfl)⟩

/-- The point: one object and no other cells. -/
def pt : OmegaCat.{u} := discrete PUnit

/-- The object of the point. -/
def ptObj : pt.{u}.Obj := ⟨PUnit.unit, rfl⟩

variable {X Y : OmegaCat.{u}}

/-- The strict ω-functor to the point. -/
def toPt (X : OmegaCat.{u}) : X ⟶ pt :=
  ⟨fun _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- There is only one strict ω-functor to the point. -/
theorem hom_pt_ext (F G : X ⟶ pt) : F = G := hom_ext fun _ => rfl

/-- There is only one strict ω-functor to a strict ω-category isomorphic to the point. -/
theorem hom_ext_of_isIso_of_pt (e : pt ⟶ Y) [IsIso e] (F G : X ⟶ Y) : F = G := by
  rw [← Category.comp_id F, ← Category.comp_id G, ← IsIso.inv_hom_id e, ← Category.assoc,
    ← Category.assoc, hom_pt_ext (F ≫ inv e) (G ≫ inv e)]

/-- The strict ω-functor from the point to an object. -/
def ptTo (x : X.Obj) : pt ⟶ X :=
  Hom.of
    (toFun := fun _ => x.1)
    (map_src := fun j _ => (src_obj x j).symm)
    (map_tgt := fun j _ => (tgt_obj x j).symm)
    (map_comp := fun j _ _ _ => (comp_obj x j).symm)

/-- The functor from the point to `x` has the value `x`. -/
theorem mapObj_ptTo (x : X.Obj) (p : pt.Obj) : mapObj (ptTo x) p = x := rfl

/-- A strict ω-functor from the point is given by an object. -/
theorem eq_ptTo (F : pt ⟶ X) : F = ptTo (mapObj F ptObj) := hom_ext fun _ => rfl

/-- A composite functor on objects. -/
theorem mapObj_comp {Z : OmegaCat.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) (x : X.Obj) :
    mapObj (F ≫ G) x = mapObj G (mapObj F x) := rfl

/-- The walking equivalence `{0 ≃ 1}`: two objects and exactly one morphism between any two. A cell
is given by its source and its target. -/
def walkEq : OmegaCat.{u} :=
  ⟨ULift.{u} Bool × ULift.{u} Bool, .of
      (src := fun j a => match j with
        | 0 => (a.1, a.1)
        | _ + 1 => a)
      (tgt := fun j a => match j with
        | 0 => (a.2, a.2)
        | _ + 1 => a)
      (comp := fun j a b => match j with
        | 0 => (a.1, b.2)
        | _ + 1 => a)
      (exists_dim := fun _ => ⟨1, rfl⟩)
      (bdry_low := fun i j a h => by
        cases j with
        | zero => exact absurd h (Nat.not_lt_zero i)
        | succ j => exact ⟨rfl, rfl, rfl, rfl⟩)
      (bdry_high := fun i j a h => by
        cases j with
        | zero => obtain rfl : i = 0 := Nat.le_zero.1 h; exact ⟨rfl, rfl, rfl, rfl⟩
        | succ j => exact ⟨rfl, rfl, rfl, rfl⟩)
      (bdry_comp := fun j a b h => by
        cases j with
        | zero => exact ⟨rfl, rfl⟩
        | succ j => exact ⟨rfl, h⟩)
      (bdry_comp_high := fun i j a b hij h => by
        cases i with
        | zero => exact absurd hij (Nat.not_lt_zero j)
        | succ i => exact ⟨rfl, rfl⟩)
      (id_comp := fun j a => by cases j <;> rfl)
      (comp_id := fun j a => by cases j <;> rfl)
      (assoc := fun j a b c _ _ => by cases j <;> rfl)
      (interchange := fun i j a b c d hij h h' _ => by
        cases j with
        | zero => exact absurd hij (Nat.not_lt_zero i)
        | succ j => cases i <;> rfl)⟩

/-- The objects of `{0 ≃ 1}`. -/
def walkEqObj (i : Bool) : walkEq.{u}.Obj := ⟨(⟨i⟩, ⟨i⟩), rfl⟩

/-- The walking equivalence has the objects `0` and `1` only. -/
theorem eq_walkEqObj (x : walkEq.{u}.Obj) : x = walkEqObj false ∨ x = walkEqObj true := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, h⟩ := x
  have hab : (⟨a⟩ : ULift.{u} Bool) = ⟨b⟩ := congrArg Prod.snd h
  cases hab
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The objects `0` and `1` of the walking equivalence differ. -/
theorem walkEqObj_injective : Function.Injective walkEqObj.{u} := fun _ _ h =>
  congrArg (fun x : walkEq.{u}.Obj => x.1.1.down) h

/-- All morphism ω-categories of `{0 ≃ 1}` are points. -/
theorem isIso_toPt_mor_walkEq (x y : walkEq.{u}.Obj) : IsIso (toPt (mor x y)) := by
  refine isIso_of_bijective _
    ⟨fun a b _ => Subtype.ext ?_, fun _ => ⟨⟨(x.1.1, y.1.1), ?_, ?_⟩, rfl⟩⟩
  · have ha : ((a.1.1, a.1.1) : ULift.{u} Bool × ULift.{u} Bool) = (b.1.1, b.1.1) :=
      a.2.1.trans b.2.1.symm
    have hb : ((a.1.2, a.1.2) : ULift.{u} Bool × ULift.{u} Bool) = (b.1.2, b.1.2) :=
      a.2.2.trans b.2.2.symm
    exact Prod.ext (Prod.mk.inj ha).1 (Prod.mk.inj hb).1
  · exact x.2
  · exact y.2

section Morphisms

variable {x y : X.Obj} {x' y' : Y.Obj}

/-- An isomorphism of strict ω-categories is an isomorphism on morphism ω-categories. -/
theorem isIso_morMap (F : X ⟶ Y) [IsIso F] (hx : mapObj F x = x') (hy : mapObj F y = y') :
    IsIso (morMap F hx hy) := by
  refine isIso_of_bijective _ ⟨fun a b h => Subtype.ext ((bijective_of_isIso F).1
    (congrArg Subtype.val h)), fun b => ?_⟩
  obtain ⟨a, ha⟩ := (bijective_of_isIso F).2 b.1
  refine ⟨⟨a, (bijective_of_isIso F).1 ?_, (bijective_of_isIso F).1 ?_⟩, Subtype.ext ha⟩
  · rw [F.map_src, ha, b.2.1, ← hx]; rfl
  · rw [F.map_tgt, ha, b.2.2, ← hy]; rfl

/-- The functor on morphisms of an identity functor is an identity functor. -/
theorem morMap_heq_id {x y x' y' : X.Obj} (F : X ⟶ X) (hF : F = 𝟙 X) (hx : mapObj F x = x')
    (hy : mapObj F y = y') : HEq (morMap F hx hy) (𝟙 (mor x y)) := by
  subst hF
  obtain rfl : x = x' := hx
  obtain rfl : y = y' := hy
  rfl

/-- The correspondence of suspensions and morphisms is natural in the target. -/
theorem suspDesc_comp {A : OmegaCat.{u}} (h : A ⟶ mor x y) (F : X ⟶ Y) (hx : mapObj F x = x')
    (hy : mapObj F y = y') : suspDesc (h ≫ morMap F hx hy) = suspDesc h ≫ F := by
  subst hx hy
  refine hom_ext fun a => ?_
  obtain (_ | _) | a := a <;> rfl

/-- The suspension `S(A)` has `A` as morphisms from the first pole to the second. -/
theorem isIso_suspLift_id (A : OmegaCat.{u}) {x y : (susp A).Obj}
    (hx : mapObj (𝟙 (susp A)) (pole A false) = x) (hy : mapObj (𝟙 (susp A)) (pole A true) = y) :
    IsIso (suspLift (𝟙 (susp A)) hx hy) := by
  subst hx hy
  refine isIso_of_bijective _ ⟨fun a b h => Sum.inr.inj (congrArg Subtype.val h), fun c => ?_⟩
  obtain ⟨c, h₁, h₂⟩ := c
  obtain i | a := c
  · exact absurd ((Sum.inl.inj h₁).symm.trans (Sum.inl.inj h₂)) Bool.false_ne_true
  · exact ⟨a, rfl⟩

/-- There are no morphisms from the second pole of a suspension to the first. -/
theorem isEmpty_mor_pole (A : OmegaCat.{u}) :
    IsEmpty (mor (pole A true) (pole A false)).carrier := by
  refine ⟨fun ⟨c, h₁, h₂⟩ => ?_⟩
  obtain i | a := c
  · exact Bool.false_ne_true ((Sum.inl.inj h₂).symm.trans (Sum.inl.inj h₁))
  · exact Bool.false_ne_true (Sum.inl.inj h₁)

end Morphisms

end ComplementaryLemmas.OmegaCat
