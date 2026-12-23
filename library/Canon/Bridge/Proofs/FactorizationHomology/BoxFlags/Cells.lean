import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Forest

/-!
# Cells of tuples of boxes with affine maps

For a forest, a chain of tuples of boxes, with no condition between them, and a simplex of
assignments of positive diagonal affine maps under each of which every child box of every member
of the chain goes into the box of its parent, siblings apart, form a cell.  Flags are the cells of
the identity maps.

## Main definitions

* `FactorizationHomology.BoxForest.Carries z A`: the assignment `A` carries the tuple `z` into
  itself along the forest.
* `FactorizationHomology.BoxForest.cells`: the simplicial set of cells.
* `FactorizationHomology.BoxForest.ofFlags`: flags as cells.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set
open CartesianMonoidalCategory (fst snd lift)
open Canon (singularIn)

noncomputable section

namespace FactorizationHomology.BoxForest

/-- The tuples of boxes indexed by `ι`, to be ordered box by box. -/
def Tuples (n : ℕ) (ι : Type) : Type :=
  ι → RnBox n

variable {n : ℕ} {ι : Type} (T : BoxForest ι)

/-- Tuples of boxes are ordered box by box. -/
instance : PartialOrder (Tuples n ι) :=
  inferInstanceAs (PartialOrder (ι → RnBox n))

/-- An assignment of maps carries a tuple of boxes: each child box goes into the box of its
parent, and siblings go to disjoint boxes. -/
structure Carries (z : ι → RnBox n) (A : ι → BoxMap n) : Prop where
  /-- Children go into their parents. -/
  le : ∀ a b, T.parent a = some b → (A a).onBox (z a) ≤ z b
  /-- Siblings go apart. -/
  disjoint : ∀ a a', T.Sibling a a' → a ≠ a' →
    Disjoint ((A a).onBox (z a)).set ((A a').onBox (z a')).set

variable (n ι) in
/-- The space of assignments of maps. -/
abbrev maps : TopCat.{0} :=
  TopCat.of (ι → BoxMap n)

/-- The assignments that carry a tuple. -/
def carriers (z : Tuples n ι) : Set (maps n ι) :=
  {A | T.Carries z A}

/-- The simplicial set of cells: a chain of tuples and a simplex of assignments that carry every
member of the chain. -/
abbrev cells (T : BoxForest ι) (n : ℕ) :
    (nerve (Tuples n ι) ⊗ TopCat.toSSet.obj (maps n ι) : SSet.{0}).Subcomplex :=
  SSet.mappingSimplex (singularIn.family (T.carriers (n := n)))

/-- A tuple is a flag exactly when the identities carry it. -/
theorem carries_one_iff (z : ι → RnBox n) : T.Carries z 1 ↔ (T.freeShape n).IsFlag z := by
  refine ⟨fun h => ⟨fun a b hab => ?_, fun a a' hs hne => ?_, fun _ => subset_univ _⟩,
    fun h => ⟨fun a b hab => ?_, fun a a' hs hne => ?_⟩⟩
  · simpa using h.le a b hab
  · simpa using h.disjoint a a' hs hne
  · simpa using h.le a b hab
  · simpa using h.disjoint a a' hs hne

/-- A flag as a tuple. -/
def flagTuple (z : (T.freeShape n).Flag) : Tuples n ι :=
  z.1

/-- Flags are ordered as tuples. -/
theorem monotone_flagTuple : Monotone (T.flagTuple (n := n)) :=
  fun _ _ h => h

/-- The constant simplices at the identities. -/
def oneSimplices (X : SSet.{0}) : X ⟶ TopCat.toSSet.obj (maps n ι) where
  app l := ↾fun _ => ((maps n ι).toSSetObjEquiv l).symm (ContinuousMap.const _ 1)
  naturality l l' θ := ConcreteCategory.hom_ext _ _ fun _ => by
    refine ((maps n ι).toSSetObjEquiv l').injective (ContinuousMap.ext fun t => ?_)
    exact (congrArg (fun f => f t) (Equiv.apply_symm_apply ((maps n ι).toSSetObjEquiv l')
      (ContinuousMap.const _ 1))).trans
      ((Canon.toSSetObjEquiv_map_apply θ _ t).trans
        (congrArg (fun f => f (Canon.TopologicalSimplex.map θ.unop t))
          (Equiv.apply_symm_apply ((maps n ι).toSSetObjEquiv l)
            (ContinuousMap.const _ 1)))).symm

theorem oneSimplices_apply {X : SSet.{0}} {l : SimplexCategoryᵒᵖ} (x : X.obj l) (t) :
    (maps n ι).toSSetObjEquiv l ((oneSimplices (n := n) (ι := ι) X).app l x) t = 1 :=
  congrArg (fun f => f t) (Equiv.apply_symm_apply ((maps n ι).toSSetObjEquiv l)
    (ContinuousMap.const _ 1))

variable (n) in
/-- Flags as cells of the identities. -/
def ofFlags : nerve (T.freeShape n).Flag ⟶ (T.cells n : SSet.{0}) :=
  SSet.Subcomplex.lift (lift (nerveMap T.monotone_flagTuple.functor) (oneSimplices _)) (by
    rintro m - ⟨x, rfl⟩ i t
    show T.Carries _ ((maps n ι).toSSetObjEquiv m ((oneSimplices (n := n) (ι := ι) _).app m x) t)
    rw [oneSimplices_apply]
    exact (T.carries_one_iff _).2 (x.obj i).2)

end FactorizationHomology.BoxForest
