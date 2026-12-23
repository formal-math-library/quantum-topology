/-
Shapes of the diagrams that make up an action of an object on the module colour.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallSkeleton
import Mathlib.Order.WithBot

/-!
# Shapes of actions

An action on the module colour is a pair of colours under the module colour with two arrows back
to it, the projection and the action; the action factors through the pushforward of the pair
along the fold of the two indices.  These diagrams are indexed by finite partial orders, mapped
to pointed finite sets and, for the part without the pushforward, to the standard small families,
where the part with the algebra colour and the empty family is added.

## Main definitions

* `FieldTheoryResults.DefectTriple.ActionNode` with `ActionNode.index`.
* `FieldTheoryResults.DefectTriple.orderNerveMap`: the map of nerves of a functor from a preorder.
* `FieldTheoryResults.DefectTriple.TransportNode` with `TransportNode.toStandard` and
  `TransportNode.ofAction`.
-/

universe u

open CategoryTheory InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The map of nerves of a functor from a preorder to a category with small homs. -/
def orderNerveMap {X D : Type u} [Preorder X] [Category.{0} D] (F : X ⥤ D) :
    nerve X ⟶ nerve D where
  app _ := ↾fun s => s ⋙ F
  naturality _ _ _ := rfl

/-- The places of an action over the module colour. -/
inductive ActionSlot : Type u
  /-- The pair. -/
  | pair
  /-- The end of the projection. -/
  | projected
  /-- The pushforward of the pair along the fold. -/
  | pushed
  /-- The end of the action. -/
  | acted
  deriving DecidableEq

namespace ActionSlot

instance : Fintype ActionSlot.{u} :=
  ⟨{pair, projected, pushed, acted}, fun s => by cases s <;> decide⟩

instance : LE ActionSlot.{u} :=
  ⟨fun s t => s = t ∨ s = pair ∨ (s = pushed ∧ t = acted)⟩

instance : DecidableLE ActionSlot.{u} :=
  fun s t => inferInstanceAs (Decidable (s = t ∨ s = pair ∨ (s = pushed ∧ t = acted)))

instance : PartialOrder ActionSlot.{u} where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

end ActionSlot

/-- The diagram of an action: its places over the module colour as the first one. -/
abbrev ActionNode : Type u :=
  WithBot ActionSlot.{u}

namespace ActionNode

instance : Fintype ActionNode.{u} :=
  inferInstanceAs (Fintype (Option ActionSlot))

/-- The number of members at a place. -/
def arity : ActionNode.{u} → ℕ
  | some .pair => 2
  | _ => 1

/-- There is a member at every place. -/
theorem arity_pos : ∀ a, 0 < arity a := by
  decide

/-- The maps of the members: the module member is the last one, the projection forgets the first
and the others keep all. -/
def shift : ∀ a b : ActionNode.{u}, Fin (arity a) → Option (Fin (arity b))
  | some .pair, some .pair => some
  | some .pair, some .projected => fun i => if (i : ℕ) = 0 then none else some (0 : Fin 1)
  | _, some .pair => fun _ => some (1 : Fin 2)
  | _, b => fun _ => some ⟨0, arity_pos b⟩

/-- The maps of the members compose. -/
theorem shift_comp : ∀ a b c : ActionNode.{u}, a ≤ b → b ≤ c → ∀ i,
    (shift a b i).bind (shift b c) = shift a c i := by
  decide

/-- The maps of the members at one place are the identities. -/
theorem shift_self : ∀ a i, shift a a i = some i := by
  decide

/-- The pointed sets of members of an action. -/
def index : ActionNode.{u} ⥤ FinPtd.{u} where
  obj a := FinPtd.of (arity a)
  map {a b} _ := shift a b
  map_id a := funext (shift_self a)
  map_comp {a b c} f g := (funext fun i => shift_comp a b c (leOfHom f) (leOfHom g) i).symm

/-- The places of an action other than the pushforward. -/
abbrev Part : Type u :=
  {a : ActionNode.{u} // a ≠ some ActionSlot.pushed}

end ActionNode

/-- The places of an action together with the algebra colour and the empty family. -/
inductive TransportSlot : Type u
  /-- The pair. -/
  | pair
  /-- The end of the projection. -/
  | projected
  /-- The end of the action. -/
  | acted
  /-- The algebra colour. -/
  | algebra
  /-- The empty family. -/
  | empty
  deriving DecidableEq

namespace TransportSlot

instance : Fintype TransportSlot.{u} :=
  ⟨{pair, projected, acted, algebra, empty}, fun s => by cases s <;> decide⟩

instance : LE TransportSlot.{u} :=
  ⟨fun s t => s = t ∨ (s = pair ∧ t ≠ empty) ∨ (s = empty ∧ t = algebra)⟩

instance : DecidableLE TransportSlot.{u} :=
  fun s t =>
    inferInstanceAs (Decidable (s = t ∨ (s = pair ∧ t ≠ empty) ∨ (s = empty ∧ t = algebra)))

instance : PartialOrder TransportSlot.{u} where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

/-- The standard family at a place. -/
def family : TransportSlot.{u} → StandardFamily.{u}
  | pair => StandardFamily.pair
  | projected | acted => StandardFamily.module
  | algebra => StandardFamily.algebra
  | empty => StandardFamily.empty

/-- The morphism out of the module colour to a place. -/
def fromModule : ∀ s : TransportSlot.{u}, StandardFamily.module.{u} ⟶ family s
  | pair => ObjectProperty.homMk SmallFamily.insertUnit
  | projected | acted => 𝟙 _
  | algebra => ObjectProperty.homMk (SmallFamily.toEmpty _ ≫ SmallFamily.unit)
  | empty => ObjectProperty.homMk (SmallFamily.toEmpty _)

/-- The morphism of standard families between two places. -/
def hom : ∀ s t : TransportSlot.{u}, s ≤ t → (family.{u} s ⟶ family t)
  | pair, pair, _ => 𝟙 _
  | pair, projected, _ => ObjectProperty.homMk SmallFamily.projection
  | pair, acted, _ => ObjectProperty.homMk SmallFamily.action
  | pair, algebra, _ => ObjectProperty.homMk SmallFamily.toAlgebra
  | projected, projected, _ => 𝟙 _
  | acted, acted, _ => 𝟙 _
  | algebra, algebra, _ => 𝟙 _
  | empty, algebra, _ => ObjectProperty.homMk SmallFamily.unit
  | empty, empty, _ => 𝟙 _
  | pair, empty, h | projected, pair, h | projected, acted, h | projected, algebra, h
  | projected, empty, h | acted, pair, h | acted, projected, h | acted, algebra, h
  | acted, empty, h | algebra, pair, h | algebra, projected, h | algebra, acted, h
  | algebra, empty, h | empty, pair, h | empty, projected, h | empty, acted, h =>
    absurd h (by decide)

/-- The morphism at a place is the identity. -/
theorem hom_self (s : TransportSlot.{u}) (h : s ≤ s) : hom.{u} s s h = 𝟙 _ := by
  cases s <;> rfl

/-- The morphisms between places compose. -/
theorem hom_comp {r s t : TransportSlot.{u}} (h : r ≤ s) (h' : s ≤ t) :
    hom.{u} r s h ≫ hom s t h' = hom r t (h.trans h') := by
  by_cases e : r = s
  · subst e
    rw [hom_self, Category.id_comp]
  · by_cases e' : s = t
    · subst e'
      rw [hom_self, Category.comp_id]
    · cases r <;> cases s <;> cases t <;>
        first
          | exact absurd rfl e
          | exact absurd rfl e'
          | exact absurd h (by decide)
          | exact absurd h' (by decide)

end TransportSlot

/-- The places of an action with the algebra colour and the empty family, over the module
colour as the first one. -/
abbrev TransportNode : Type u :=
  WithBot TransportSlot.{u}

namespace TransportNode

instance : Fintype TransportNode.{u} :=
  inferInstanceAs (Fintype (Option TransportSlot))

/-- The standard family at a place. -/
def family : TransportNode.{u} → StandardFamily.{u}
  | some s => s.family
  | none => StandardFamily.module

/-- The morphism of standard families between two places. -/
def hom : ∀ a b : TransportNode.{u}, a ≤ b → (family.{u} a ⟶ family b)
  | none, none, _ => 𝟙 _
  | none, some t, _ => TransportSlot.fromModule t
  | some s, some t, h => TransportSlot.hom s t (WithBot.coe_le_coe.1 h)
  | some s, none, h => absurd h (WithBot.not_coe_le_bot s)

/-- The diagram of standard families. -/
def toStandard : TransportNode.{u} ⥤ StandardFamily.{u} where
  obj := family
  map {a b} f := hom a b (leOfHom f)
  map_id a := by
    cases a with
    | none => rfl
    | some s => exact TransportSlot.hom_self s _
  map_comp {a b c} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    cases a with
    | none =>
      exact StandardFamily.hom_ext_of_isWithoutAlgebra
        StandardFamily.isWithoutAlgebra_module _ _
    | some r => cases b with
      | none => exact absurd hf (WithBot.not_coe_le_bot r)
      | some s => cases c with
        | none => exact absurd hg (WithBot.not_coe_le_bot s)
        | some t =>
          exact (TransportSlot.hom_comp (WithBot.coe_le_coe.1 hf) (WithBot.coe_le_coe.1 hg)).symm

/-- A place of an action other than the pushforward, among those with the algebra colour. -/
def ofSlot : ActionNode.{u} → TransportNode.{u}
  | none => none
  | some .pair => some .pair
  | some .projected => some .projected
  | some .pushed => some .acted
  | some .acted => some .acted

/-- The places of an action among those with the algebra colour. -/
def ofAction : ActionNode.Part →o TransportNode.{u} where
  toFun a := ofSlot a.1
  monotone' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact (by decide : ∀ a b : ActionNode.{u}, a ≤ b → ofSlot a ≤ ofSlot b) a b h

/-- The diagram of standard families on the places of an action lies over that of pointed
sets. -/
theorem ofAction_toStandard :
    ofAction.monotone.functor ⋙ toStandard.{u} ⋙ standardInclusion ⋙ isSmall.ι ⋙
      splitInclusion ⋙ ModuleFamily.indexFunctor =
        (Subtype.mono_coe _).functor ⋙ ActionNode.index.{u} := by
  refine CategoryTheory.Functor.ext (fun ⟨a, ha⟩ => ?_) fun ⟨a, ha⟩ ⟨b, hb⟩ f => ?_
  · revert ha
    rcases a with _ | s
    · exact fun _ => rfl
    · cases s <;> intro ha <;> rfl
  · have h : a ≤ b := leOfHom f
    revert ha hb f h
    rcases a with _ | s <;> rcases b with _ | t
    all_goals (try cases s) <;> (try cases t) <;> intro ha hb f h
    all_goals
      first
        | exact absurd rfl ha
        | exact absurd rfl hb
        | exact absurd h (WithBot.not_coe_le_bot _)
        | exact absurd (WithBot.coe_le_coe.1 h) (by decide)
        | (funext ⟨i, hi⟩
           rcases i with _ | _ | i <;>
            first
              | rfl
              | exact absurd hi (Nat.not_lt.2 (Nat.le_add_left 1 _))
              | exact absurd hi (Nat.not_lt.2 (Nat.le_add_left 2 _)))

end TransportNode

end FieldTheoryResults.DefectTriple

end
