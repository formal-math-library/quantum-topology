/-
Transport of actions to the algebra colour and the empty family, as a cylinder.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.TransportChains
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ActionSections
import Mathlib.Order.WithBot

/-!
# The shape of an action as part of a cylinder

The places of an action other than the pushforward have a cylinder in the standard families: the
pair moves to the algebra colour and the others to the empty family, which receives one morphism
from every family.  The shape of an action with the algebra colour and the empty family is a part
of this cylinder.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.standardCylinder`.
* `FieldTheoryResults.DefectTriple.toCylinder_standardCylinder`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

namespace StandardFamily

/-- Into the empty family there is at most one morphism. -/
theorem hom_ext_to_empty {X : StandardFamily.{u}} (f g : X ⟶ empty) : f = g := by
  refine ObjectProperty.hom_ext _ (SmallFamily.hom_ext_of_algebra fun i _ => ?_)
  rcases (SmallFamily.onPoints f.hom).map i with _ | (j : Fin 0)
  · rcases (SmallFamily.onPoints g.hom).map i with _ | (j : Fin 0)
    · rfl
    · exact j.elim0
  · exact j.elim0

end StandardFamily

/-- The places of an action with the algebra colour, the empty family and a last place, over the
empty family. -/
abbrev ToppedNode : Type u :=
  WithTop TransportNode.{u}

namespace ToppedNode

/-- The family at a place. -/
def family : ToppedNode.{u} → StandardFamily.{u} := fun x => match x with
  | some a => TransportNode.family a
  | none => StandardFamily.empty

/-- The morphism between two places. -/
def hom : ∀ a b : ToppedNode.{u}, a ≤ b → (family a ⟶ family b) := fun a b h => match a, b, h with
  | some a, some b, h => TransportNode.hom a b (WithTop.coe_le_coe.1 h)
  | a, none, _ => ObjectProperty.homMk (SmallFamily.toEmpty (family a).obj)
  | none, some b, h => absurd h (WithTop.not_top_le_coe b)

/-- The diagram of standard families, with the empty family at the last place. -/
def toStandard : ToppedNode.{u} ⥤ StandardFamily.{u} where
  obj := family
  map {a b} f := hom a b (leOfHom f)
  map_id a := by
    cases a with
    | none => exact StandardFamily.hom_ext_to_empty _ _
    | some a => exact TransportNode.toStandard.map_id a
  map_comp {a b c} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    cases c with
    | none => exact StandardFamily.hom_ext_to_empty _ _
    | some c => cases b with
      | none => exact absurd hg (WithTop.not_top_le_coe c)
      | some b => cases a with
        | none => exact absurd hf (WithTop.not_top_le_coe b)
        | some a =>
          exact TransportNode.toStandard.map_comp (homOfLE (WithTop.coe_le_coe.1 hf))
            (homOfLE (WithTop.coe_le_coe.1 hg))

end ToppedNode

namespace ActionNode.Part

instance : Fintype ActionNode.Part.{u} :=
  ⟨{colour, pair, projected, ⟨some ActionSlot.acted, nofun⟩}, by
    rintro ⟨_ | s, h⟩
    · simp [colour, pair, projected]
    · cases s <;>
        first
          | (exact absurd rfl h)
          | simp [colour, pair, projected]⟩

end ActionNode.Part

/-- The places of an action with a level, ordered componentwise. -/
def CylinderPlace : Type u :=
  ActionNode.Part.{u} × Fin 2

namespace CylinderPlace

instance : PartialOrder CylinderPlace.{u} :=
  inferInstanceAs (PartialOrder (ActionNode.Part.{u} × Fin 2))

instance : DecidableLE CylinderPlace.{u} := fun p p' =>
  inferInstanceAs (Decidable (p.1 ≤ p'.1 ∧ p.2 ≤ p'.2))

instance : Fintype CylinderPlace.{u} :=
  inferInstanceAs (Fintype (ActionNode.Part.{u} × Fin 2))

/-- The moved place: the pair to the algebra colour, the others to the empty family. -/
def moved (p : CylinderPlace.{u}) : ToppedNode.{u} :=
  if p.2 = 0 then some (TransportNode.ofSlot p.1.1)
  else match p.1.1 with
    | none => some (some TransportSlot.empty)
    | some .pair => some (some TransportSlot.algebra)
    | _ => none

/-- Moving is monotone. -/
theorem moved_mono : ∀ p p' : CylinderPlace.{u}, p ≤ p' → moved p ≤ moved p' := by
  decide

/-- The cylinder on the places, into the topped places. -/
def cylinder : CylinderPlace.{u} →o ToppedNode.{u} where
  toFun := moved
  monotone' _ _ h := moved_mono _ _ h

/-- A place with the algebra colour and the empty family, as one of the cylinder. -/
def splitPlace : TransportNode.{u} → CylinderPlace.{u} := fun a => match a with
  | none => (⟨none, nofun⟩, 0)
  | some .pair => (⟨some ActionSlot.pair, nofun⟩, 0)
  | some .projected => (⟨some ActionSlot.projected, nofun⟩, 0)
  | some .acted => (⟨some ActionSlot.acted, nofun⟩, 0)
  | some .algebra => (⟨some ActionSlot.pair, nofun⟩, 1)
  | some .empty => (⟨none, nofun⟩, 1)

/-- Splitting is monotone. -/
theorem splitPlace_mono : ∀ a b : TransportNode.{u}, a ≤ b → splitPlace a ≤ splitPlace b := by
  decide

/-- The places among those of the cylinder. -/
def split : TransportNode.{u} →o CylinderPlace.{u} where
  toFun := splitPlace
  monotone' _ _ h := splitPlace_mono _ _ h

/-- A place moves to itself. -/
theorem moved_split : ∀ a : TransportNode.{u}, moved (splitPlace a) =
    (WithTop.some a : ToppedNode.{u}) := by
  rintro (_ | s)
  · rfl
  · cases s <;> rfl

/-- A place of an action is at the start of the cylinder. -/
theorem splitPlace_ofAction : ∀ p : ActionNode.Part.{u},
    splitPlace (TransportNode.ofAction p) = (p, 0) := by
  rintro ⟨_ | s, h⟩
  · rfl
  · cases s <;> first | rfl | exact absurd rfl h

end CylinderPlace

/-- The levels of the chains in the cylinder. -/
def cylinderLevel : nerve CylinderPlace.{u} ⟶ (Δ[1] : SSet.{u}) where
  app _ := ↾fun s => stdSimplex.objMk ⟨fun i => (s.obj i).2,
    fun _ _ h => (leOfHom (s.map (homOfLE h))).2⟩
  naturality _ _ _ := rfl

/-- The chains of places and levels as chains of pairs. -/
def cylinderChains :
    nerve ActionNode.Part.{u} ⊗ Δ[1] ⟶ nerve CylinderPlace.{u} where
  app d := ↾fun x => Monotone.functor
    (f := fun i : Fin (d.unop.len + 1) =>
      ((x.1.obj i, stdSimplex.asOrderHom x.2 i) : CylinderPlace.{u}))
    fun _ _ h => ⟨leOfHom (x.1.map (homOfLE h)), (stdSimplex.asOrderHom x.2).monotone h⟩
  naturality _ _ _ := rfl

/-- **The cylinder of an action in the standard families.** -/
def standardCylinder : nerve ActionNode.Part.{u} ⊗ Δ[1] ⟶ nerve StandardFamily.{u} :=
  cylinderChains ≫ nerveMap CylinderPlace.cylinder.monotone.functor ≫
    orderNerveMap ToppedNode.toStandard

/-- The shape with the algebra colour and the empty family, in the cylinder. -/
def toCylinder : nerve TransportNode.{u} ⟶ nerve ActionNode.Part.{u} ⊗ Δ[1] :=
  nerveMap CylinderPlace.split.monotone.functor ≫
    lift (nerveMap (Monotone.functor (f := fun p : CylinderPlace.{u} => p.1) fun _ _ h => h.1))
      cylinderLevel

/-- Chains in a partial order are equal when their places are. -/
theorem orderChain_ext {X : Type u} [PartialOrder X] {d : SimplexCategoryᵒᵖ}
    {s s' : (nerve X).obj d} (h : ∀ i, s.obj i = s'.obj i) : s = s' :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The shape of an action goes to itself in the standard families. -/
theorem toCylinder_standardCylinder :
    toCylinder.{u} ≫ standardCylinder = transportNerve := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  have e : (nerveMap CylinderPlace.cylinder.{u}.monotone.functor).app d
      (cylinderChains.app d (toCylinder.app d s)) =
        (nerveMap (Monotone.functor
            (f := fun a : TransportNode.{u} => (WithTop.some a : ToppedNode.{u}))
          fun _ _ h => WithTop.coe_le_coe.2 h)).app d s :=
    orderChain_ext fun i => CylinderPlace.moved_split _
  exact congrArg (fun z => (orderNerveMap ToppedNode.toStandard).app d z) e

/-- The chains of places of an action other than the pushforward, as chains of standard
families. -/
abbrev partInclusion : nerve ActionNode.Part.{u} ⟶ nerve StandardFamily.{u} :=
  nerveMap TransportNode.ofAction.monotone.functor ≫ transportNerve

/-- The shape of an action starts the cylinder. -/
theorem ofAction_toCylinder :
    nerveMap TransportNode.ofAction.{u}.monotone.functor ≫ toCylinder = ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  all_goals refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  · exact orderChain_ext fun i => congrArg Prod.fst (CylinderPlace.splitPlace_ofAction _)
  · exact SSet.stdSimplex.ext _ _ fun i => congrArg Prod.snd (CylinderPlace.splitPlace_ofAction _)

/-- **The cylinder starts at the places of an action.** -/
theorem ι₀_standardCylinder : ι₀ ≫ standardCylinder.{u} = partInclusion := by
  rw [← ofAction_toCylinder, Category.assoc, toCylinder_standardCylinder]

end FieldTheoryResults.DefectTriple

end
