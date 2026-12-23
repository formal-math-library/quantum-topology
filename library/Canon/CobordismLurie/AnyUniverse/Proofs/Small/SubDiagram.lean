import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Countable
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Closed

/-!
# Small subdiagrams of a diagram of simplicial sets

A diagram of simplicial sets on a small category is one functor to types on pairs of an index and
a simplicial degree.  Its subfunctors there are its subdiagrams.  For a countable index category a
small subdiagram lies in a small one onto which all countable diagrams over the diagram retract.

## Main definitions

* `CobordismLurie.AnyUniverse.SubDiagram X`, with `SubDiagram.diagram` and `SubDiagram.incl`.
* `CobordismLurie.AnyUniverse.SubDiagram.range f`: the image of a map.
* `CobordismLurie.AnyUniverse.IsCountableDiagram W`: the simplices at each level form countable
  sets.

## Main results

* `CobordismLurie.AnyUniverse.exists_small_retractsCountable`
* `CobordismLurie.AnyUniverse.RetractsCountable.exists_retraction`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {D : Type} [SmallCategory D]

/-- A diagram of simplicial sets as one functor to types. -/
abbrev total (X : D ⥤ SSet.{u}) : D × SimplexCategoryᵒᵖ ⥤ Type u :=
  Functor.uncurry.obj X

/-- A subdiagram: simplices at every level, closed under all structure maps. -/
abbrev SubDiagram (X : D ⥤ SSet.{u}) := Subfunctor (total X)

/-- A diagram with countably many simplices in each dimension of each level. -/
def IsCountableDiagram (W : (D ⥤ SSet.{u})) : Prop :=
  ∀ K m, Countable ((W.obj K).obj m)

variable {X W : (D ⥤ SSet.{u})}

/-- A subdiagram as a diagram. -/
def SubDiagram.diagram (Y : SubDiagram X) : (D ⥤ SSet.{u}) :=
  Functor.curry.obj Y.toFunctor

/-- The inclusion of a subdiagram. -/
def SubDiagram.incl (Y : SubDiagram X) : Y.diagram ⟶ X :=
  Functor.curry.map Y.ι ≫ (Functor.currying.unitIso.app X).inv

/-- The inclusion is injective. -/
theorem SubDiagram.incl_injective (Y : SubDiagram X) (K : D)
    (m : SimplexCategoryᵒᵖ) : Function.Injective ((Y.incl.app K).app m) :=
  fun _ _ h ↦ Subtype.ext h

/-- The inclusion is a monomorphism. -/
theorem SubDiagram.incl_cancel (Y : SubDiagram X) {V : (D ⥤ SSet.{u})}
    {p q : V ⟶ Y.diagram} (h : p ≫ Y.incl = q ≫ Y.incl) : p = q :=
  NatTrans.ext (funext fun K ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Y.incl_injective K m (congrArg (fun g : V ⟶ X ↦ (g.app K).app m x) h))

/-- A natural map of subdiagrams as functors, as a map of diagrams. -/
def SubDiagram.mapOfHom {Y Z : SubDiagram X} (r : Y.toFunctor ⟶ Z.toFunctor) :
    Y.diagram ⟶ Z.diagram :=
  Functor.curry.map r

/-- The image of a map. -/
def SubDiagram.range (f : W ⟶ X) : SubDiagram X := Subfunctor.range (Functor.uncurry.map f)

/-- A map as a map onto its image. -/
def SubDiagram.toRange (f : W ⟶ X) : W ⟶ (SubDiagram.range f).diagram :=
  (Functor.currying.unitIso.app W).hom ≫
    Functor.curry.map (Subfunctor.toRange (Functor.uncurry.map f))

/-- A map is the map onto its image followed by the inclusion. -/
@[simp]
theorem SubDiagram.toRange_incl (f : W ⟶ X) :
    SubDiagram.toRange f ≫ (SubDiagram.range f).incl = f :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The image of a countable diagram is countable. -/
theorem countable_range_obj (f : W ⟶ X) (hW : IsCountableDiagram W)
    (c : D × SimplexCategoryᵒᵖ) :
    ((SubDiagram.range f).obj c).Countable :=
  have : Countable ((total W).obj c) := hW c.1 c.2
  Set.countable_range _

/-- The image of a countable diagram is a countable diagram. -/
theorem isCountableDiagram_range (f : W ⟶ X) (hW : IsCountableDiagram W) :
    IsCountableDiagram (SubDiagram.range f).diagram :=
  fun K m ↦ Set.countable_coe_iff.2 (countable_range_obj f hW (K, m))

/-- A subdiagram with small sets of simplices. -/
def SubDiagram.IsSmall (Y : SubDiagram X) : Prop :=
  ∀ c, Small.{0} (Y.obj c)

/-- **A small subdiagram lies in a small one onto which countable diagrams retract.** -/
theorem exists_small_retractsCountable [CountableCategory D] (T : SubDiagram X) (hT : T.IsSmall) :
    ∃ Y : SubDiagram X, T ≤ Y ∧ Y.IsSmall ∧ RetractsCountable Y :=
  exists_retractsCountable T hT

/-- **Retraction**: a map to the space from a countable diagram which on part of it factors
through `Y` gives a map to `Y` with the same restriction there. -/
theorem RetractsCountable.exists_retraction {Y : SubDiagram X} (hY : RetractsCountable Y)
    {V : (D ⥤ SSet.{u})} (hW : IsCountableDiagram W) (i : V ⟶ W) (g : W ⟶ X)
    (p : V ⟶ Y.diagram) (h : i ≫ g = p ≫ Y.incl) : ∃ r : W ⟶ Y.diagram, i ≫ r = p := by
  obtain ⟨r, hr⟩ := hY (SubDiagram.range g) (countable_range_obj g hW)
  refine ⟨SubDiagram.toRange g ≫ SubDiagram.mapOfHom r, Y.incl_cancel ?_⟩
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  have hx : (g.app K).app m ((i.app K).app m x) = ((p.app K).app m x).1 :=
    congrArg (fun e : V ⟶ X ↦ (e.app K).app m x) h
  refine Eq.trans (hr (K, m) ((SubDiagram.toRange g).app K |>.app m ((i.app K).app m x)) ?_) hx
  show (g.app K).app m ((i.app K).app m x) ∈ Y.obj (K, m)
  rw [hx]
  exact ((p.app K).app m x).2

end CobordismLurie.AnyUniverse
