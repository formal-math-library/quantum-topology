/-
Simplicial and cosimplicial objects that split.
-/
import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Canon.InfinityCat.NDelta

/-!
# Split simplicial objects

Write `Δ₋∞` for the category whose objects are finite linear orders with a least element and whose
morphisms are the monotone maps preserving it; here it is called `BotDelta`.  The category `Δ` sits
inside it by adding a new least element to each order.  To split a simplicial object is to extend
it along this inclusion.

## Main definitions

* `InfinityCat.SimplicialObjectIn K` and `InfinityCat.CosimplicialObjectIn K`: simplicial and
  cosimplicial objects in `K`.
* `InfinityCat.BotDelta`: the category `Δ₋∞`; the functor `InfinityCat.BotDelta.addBot` maps `Δ`
  into it.
* `InfinityCat.IsSplitSimplicialObject S`: the property that `S` is split.
* `InfinityCat.IsGSplit p S`: the property that `p` carries `S` to a split simplicial object.
* `InfinityCat.IsSplitCosimplicialObject S` and `InfinityCat.IsFSplit p S`: the same two notions
  for cosimplicial objects.
-/

universe u

open CategoryTheory SSet
open Simplicial Opposite

namespace InfinityCat

/-- Objects of `Δ₋∞`.  There is one for every `n ≥ -1`, namely `[n]` together with a new least
element `-∞`.  We record it as `[n + 1]`, with vertex `0` in the role of `-∞`.  Morphisms are
monotone maps sending least element to least element.

See more: lurie-ha p.677
Convention: the order `[n]` with `-∞` adjoined is stored as `[n + 1]`, and the objects are lifted to the universe u, which replaces the category by an isomorphic one. -/
def BotDelta : Type u :=
  ULift.{u} (Fin 1 → SimplexCategory)

namespace BotDelta

/-- Forget that the least element is distinguished, giving an object of `Δ¹`. -/
def toDeltaN (X : BotDelta.{u}) : DeltaN.{u} 1 := DeltaN.of X.down

/-- The category structure on `BotDelta`: morphisms are the monotone maps fixing the vertex `0`. -/
instance category :
    Category.{0, u} BotDelta.{u} where
  Hom A B := { φ : A.toDeltaN ⟶ B.toDeltaN // (φ 0).toOrderHom 0 = 0 }
  id A := ⟨𝟙 _, rfl⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, by
    have h : (ψ.1 0).toOrderHom ((φ.1 0).toOrderHom 0) = 0 := by
      rw [φ.2]
      exact ψ.2
    exact h⟩
  id_comp _ := by
    refine Subtype.ext ?_
    exact Category.id_comp _
  comp_id _ := by
    refine Subtype.ext ?_
    exact Category.comp_id _
  assoc _ _ _ := by
    refine Subtype.ext ?_
    exact Category.assoc _ _ _

/-- The functor embedding `Δ` in `Δ₋∞`.  On objects it adds a new least element, and on morphisms
it sends the new least element to the new least element.

See more: lurie-ha p.677 -/
def addBot :
    DeltaN.{u} 1 ⥤ BotDelta.{u} where
  obj A := ULift.up fun i => SimplexCategory.addBottom.obj (A.shape i)
  map φ := ⟨fun i => SimplexCategory.addBottom.map (φ i), rfl⟩
  map_id _ := by
    refine Subtype.ext (funext fun _ => ?_)
    exact SimplexCategory.addBottom.map_id _
  map_comp _ _ := by
    refine Subtype.ext (funext fun _ => ?_)
    exact SimplexCategory.addBottom.map_comp _ _

end BotDelta

/-- Maps `N(Δᵒᵖ) ⟶ X`, that is, the *simplicial objects* of the infinity-category `X`.

See more: lurie-htt p.554
Convention: an ∞-category is a quasicategory of Mathlib; as the definition uses no horn filler, it is stated for any simplicial set `X`. -/
abbrev SimplicialObjectIn (X : SSet.{u}) : Type u :=
  NDelta.{u} 1 ⟶ X

/-- Maps `N(Δ) ⟶ X`, that is, the *cosimplicial objects* of the infinity-category `X`.

See more: lurie-htt p.554
Convention: the dual of the source's simplicial objects; stated for any simplicial set, the ∞-categories being the quasicategories. -/
abbrev CosimplicialObjectIn (X : SSet.{u}) : Type u :=
  nerve (DeltaN.{u} 1) ⟶ X

variable {X : SSet.{u}} {Y : SSet.{u}}

/-- The simplicial object `U : N(Δᵒᵖ) ⟶ X` is *split* when some map `N(Δ₋∞ᵒᵖ) ⟶ X` restricts
to it.  Restricting such a map to the augmented simplex category instead gives a split augmented
simplicial object whose underlying simplicial object is `U`.

See more: lurie-ha p.677
Convention: extensions are strict, as simplicial maps; an ∞-category is a quasicategory of Mathlib, and as the definition uses no horn filler, it is stated for any simplicial set `X`. -/
def IsSplitSimplicialObject (U : SimplicialObjectIn X) : Prop :=
  ∃ E : nerve BotDelta.{u}ᵒᵖ ⟶ X, nerveMap BotDelta.addBot.{u}.op ≫ E = U

/-- Given a functor `G : X ⟶ Y`, a simplicial object `V` of `X` is *`G`-split* when the simplicial
object `V ≫ G` of `Y` is split.

See more: lurie-ha p.677
Convention: stated for any simplicial sets, the ∞-categories being the quasicategories. -/
def IsGSplit (G : X ⟶ Y) (V : SimplicialObjectIn X) : Prop :=
  IsSplitSimplicialObject (V ≫ G)

/-- The cosimplicial object `U : N(Δ) ⟶ X` is *split* when some map `N(Δ₋∞) ⟶ X` restricts to it.
Equivalently, `U` is split as a simplicial object of the opposite of `X`.

See more: lurie-ha p.677
Convention: the dual of the source's definition; stated for any simplicial set, the ∞-categories being the quasicategories. -/
def IsSplitCosimplicialObject (U : CosimplicialObjectIn X) : Prop :=
  ∃ E : nerve BotDelta.{u} ⟶ X, nerveMap BotDelta.addBot.{u} ≫ E = U

/-- Given a functor `F : X ⟶ Y`, a cosimplicial object `V` of `X` is *`F`-split* when the
cosimplicial object `V ≫ F` of `Y` is split.

See more: lurie-ha p.677
Convention: the dual of the source's definition; stated for any simplicial sets, the ∞-categories being the quasicategories. -/
def IsFSplit (F : X ⟶ Y) (V : CosimplicialObjectIn X) : Prop :=
  IsSplitCosimplicialObject (V ≫ F)

end InfinityCat
