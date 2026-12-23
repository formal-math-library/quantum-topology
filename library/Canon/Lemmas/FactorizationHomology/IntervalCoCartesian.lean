/-
The coCartesian edges of the simplicial set of families of disc-like open subsets of an
interval.
-/
import Canon.FactorizationHomology.IntervalOperad
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.FactorizationHomology.Interval
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Disjoint unions of disc-like open subsets as coCartesian edges

An edge of the simplicial set of finite families of disc-like open subsets of an interval `J`
is coCartesian over the nerve of pointed finite sets exactly when it exhibits every member of
its target as the union of the members of its source that are sent to it.  The union of the
members of a family over a point is again disc-like when they are pairwise disjoint, and this
gives the coCartesian lifts that exist.

## Main results

* `FactorizationHomology.IntervalOp.Fam.push`, `FactorizationHomology.IntervalOp.Fam.toPush`:
  the family of the unions along a map of index sets, and the morphism to it.
* `FactorizationHomology.IntervalOp.Fam.isCoCartesianEdge_mk₁_iff`: the coCartesian edges.
-/

open CategoryTheory Simplicial Set InfinityCat

namespace FactorizationHomology

namespace IntervalOp

variable {J : Set ℝ}

/-- In the universe `0`, the structure map of the simplicial set of families of disc-like open
subsets is the nerve of the functor to pointed finite sets. -/
theorem proj_eq_nerveMap (J : Set ℝ) : IntervalOp.proj.{0} J = nerveMap (Fam.index J) :=
  rfl

namespace Fam

universe u

/-- The map of index sets of a composite is the composite of the maps of index sets. -/
theorem comp_down_val {X Y Z : Fam.{u} J} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.card) :
    (f ≫ g).down.1 i = (f.down.1 i).bind g.down.1 :=
  rfl

/-- The union of the members of a family that a map of index sets sends to `j`. -/
def pushMem (X : Fam.{u} J) {l : ℕ} (α : Fin X.card → Option (Fin l)) (j : Fin l) : Set ℝ :=
  ⋃ i, ⋃ (_ : α i = some j), X.mem i

/-- A member of a family lies in the union of the members sent to the same point. -/
theorem subset_pushMem (X : Fam.{u} J) {l : ℕ} (α : Fin X.card → Option (Fin l)) {i : Fin X.card}
    {j : Fin l} (h : α i = some j) : X.mem i ⊆ pushMem X α j :=
  subset_iUnion₂ (s := fun i (_ : α i = some j) => X.mem i) i h

/-- The union of the members of a family sent to one point, as a union over all members. -/
theorem pushMem_eq_iUnion_ite (X : Fam.{u} J) {l : ℕ} (α : Fin X.card → Option (Fin l))
    (j : Fin l) : pushMem X α j = ⋃ i, if α i = some j then X.mem i else ∅ := by
  ext x
  simp only [pushMem, mem_iUnion]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, by rwa [if_pos hi]⟩
  · rintro ⟨i, hx⟩
    by_cases hi : α i = some j
    · exact ⟨i, hi, by rwa [if_pos hi] at hx⟩
    · rw [if_neg hi] at hx
      exact absurd hx (notMem_empty x)

/-- The union of the members of a family sent to one point is disc-like when they are pairwise
disjoint. -/
theorem isDiscLike_pushMem (X : Fam.{u} J) {l : ℕ} (α : Fin X.card → Option (Fin l))
    (hα : ∀ i i' j, α i = some j → α i' = some j → i ≠ i' → Disjoint (X.mem i) (X.mem i'))
    (j : Fin l) : IsDiscLike J (pushMem X α j) := by
  rw [pushMem_eq_iUnion_ite]
  refine IsDiscLike.iUnion (fun i => ?_) fun i i' hii => ?_
  · by_cases hi : α i = some j
    · rw [if_pos hi]
      exact (X.down.2 i).2
    · rw [if_neg hi]
      exact isDiscLike_empty J
  · change Disjoint (if α i = some j then X.mem i else ∅) (if α i' = some j then X.mem i' else ∅)
    by_cases hi : α i = some j
    · by_cases hi' : α i' = some j
      · rw [if_pos hi, if_pos hi']
        exact hα i i' j hi hi' hii
      · rw [if_neg hi']
        exact disjoint_bot_right
    · rw [if_neg hi]
      exact disjoint_bot_left

/-- The family of the unions of the members of a family along a map of index sets under which
the members sent to one point are pairwise disjoint. -/
def push (X : Fam.{u} J) {l : ℕ} (α : Fin X.card → Option (Fin l))
    (hα : ∀ i i' j, α i = some j → α i' = some j → i ≠ i' → Disjoint (X.mem i) (X.mem i')) :
    Fam.{u} J :=
  Fam.of fun j => ⟨pushMem X α j, isDiscLike_pushMem X α hα j⟩

/-- The morphism from a family to the family of its unions along a map of index sets. -/
def toPush (X : Fam.{u} J) {l : ℕ} (α : Fin X.card → Option (Fin l))
    (hα : ∀ i i' j, α i = some j → α i' = some j → i ≠ i' → Disjoint (X.mem i) (X.mem i')) :
    X ⟶ push X α hα :=
  homMk (Y := push X α hα) α ⟨hα, fun _ _ h => subset_pushMem X α h⟩

/-- A morphism of families of disc-like open subsets whose target consists of the unions of
the members of its source is coCartesian over pointed finite sets in the sense of ordinary
category theory. -/
theorem existsUnique_of_mem_eq {X Y : Fam.{u} J} (f : X ⟶ Y)
    (hf : ∀ j, Y.mem j = pushMem X f.down.1 j) ⦃Z : Fam.{u} J⦄ (g : X ⟶ Z)
    (w : (index J).obj Y ⟶ (index J).obj Z) (hw : (index J).map f ≫ w = (index J).map g) :
    ∃! h : Y ⟶ Z, (index J).map h = w ∧ f ≫ h = g := by
  have hwi : ∀ i, (f.down.1 i).bind w = g.down.1 i := fun i => congrFun hw i
  refine ⟨homMk w ⟨fun j j' l hj hj' hjj => ?_, fun j l hj => ?_⟩, ⟨rfl, hom_ext hw⟩, ?_⟩
  · rw [hf j, hf j', Set.disjoint_left]
    intro x hx hx'
    simp only [pushMem, mem_iUnion] at hx hx'
    obtain ⟨i, hi, hxi⟩ := hx
    obtain ⟨i', hi', hxi'⟩ := hx'
    refine Set.disjoint_left.1 (g.down.2.1 i i' l ?_ ?_ ?_) hxi hxi'
    · rw [← hwi i, hi]
      exact hj
    · rw [← hwi i', hi']
      exact hj'
    · rintro rfl
      exact hjj (Option.some.inj (hi.symm.trans hi'))
  · rw [hf j]
    refine iUnion₂_subset fun i hi => g.down.2.2 i l ?_
    rw [← hwi i, hi]
    exact hj
  · rintro h ⟨hh, -⟩
    exact hom_ext hh

/-- The edge of a morphism of families of disc-like open subsets of `J` is coCartesian over
the nerve of pointed finite sets exactly when every member of its target is the union of the
members of its source that are sent to it: the coCartesian edges are the disjoint unions. -/
theorem isCoCartesianEdge_mk₁_iff {X Y : Fam.{0} J} (f : X ⟶ Y) :
    IsCoCartesianEdge (IntervalOp.proj.{0} J) (ComposableArrows.mk₁ f) ↔
      ∀ j, Y.mem j = ⋃ i, ⋃ (_ : f.down.1 i = some j), X.mem i := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (index J) f).trans ⟨fun h j => ?_, fun hf => ?_⟩
  · obtain ⟨k, ⟨hk, -⟩, -⟩ := h (toPush X f.down.1 f.down.2.1) (𝟙 _) (Category.comp_id _)
    refine subset_antisymm (k.down.2.2 j j (congrFun hk j)) ?_
    exact iUnion₂_subset fun i hi => f.down.2.2 i j hi
  · exact existsUnique_of_mem_eq f hf

end Fam

end IntervalOp

end FactorizationHomology
