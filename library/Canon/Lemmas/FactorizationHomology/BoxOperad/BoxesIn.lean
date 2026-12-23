/-
Finite families of pairwise disjoint boxes in a set of boxes in Euclidean space.
-/
import Canon.Lemmas.FactorizationHomology.BoxOperad.BoxTuple

/-!
# Disjoint boxes in a set of boxes

The finite families of pairwise disjoint boxes in a set `L` of boxes in `ℝⁿ` are preordered by
refinement: each box of the smaller family lies in a box of the larger one, which is then unique. So
they form a category over families of boxes; its least element is the empty family. When `L`
consists of boxes inside an open set, it indexes the boxes that take part in the value at this set
of an algebra on families of boxes.

## Main definitions

* `FactorizationHomology.boxesInside L U`: the boxes of `L` inside `U`.
* `FactorizationHomology.BoxTuple.allIn L`: the families of boxes of `L`.
* `FactorizationHomology.BoxesIn L`, with `BoxesIn.index`.
* `FactorizationHomology.BoxesIn.toBoxTuple`: its functor to families of boxes.
* `FactorizationHomology.BoxesIn.reindexing`: the refinements that are bijective on indices.
* `FactorizationHomology.BoxesIn.map`: enlarging the set.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The boxes of `L` inside `U`. -/
def boxesInside (L : Set (RnBox n)) (U : Set (Fin n → ℝ)) : Set (RnBox n) :=
  {b ∈ L | b.set ⊆ U}

theorem boxesInside_mono (L : Set (RnBox n)) {U V : Set (Fin n → ℝ)} (h : U ⊆ V) :
    boxesInside L U ⊆ boxesInside L V :=
  fun _ hb => ⟨hb.1, hb.2.trans h⟩

/-- The families of boxes of `L`. -/
def BoxTuple.allIn (L : Set (RnBox n)) : ObjectProperty (BoxTuple n) :=
  fun s => ∀ a, s.box a ∈ L

/-- A finite family of pairwise disjoint boxes of `L`. -/
@[ext]
structure BoxesIn (L : Set (RnBox n)) : Type where
  /-- The boxes. -/
  tuple : BoxTuple n
  /-- They belong to the set. -/
  mem : BoxTuple.allIn L tuple
  /-- They are pairwise disjoint. -/
  disjoint : Pairwise fun a a' => Disjoint (tuple.box a).set (tuple.box a').set

namespace BoxesIn

variable {L L' : Set (RnBox n)}

/-- Families are preordered by refinement. -/
instance : Preorder (BoxesIn L) where
  le s t := ∀ a, ∃ b, s.tuple.box a ≤ t.tuple.box b
  le_refl _ a := ⟨a, le_rfl⟩
  le_trans _ _ _ h h' a :=
    have ⟨b, hb⟩ := h a
    have ⟨c, hc⟩ := h' b
    ⟨c, hb.trans hc⟩

/-- Refinement in terms of boxes. -/
theorem le_iff {s t : BoxesIn L} :
    s ≤ t ↔ ∀ a, ∃ b, s.tuple.box a ≤ t.tuple.box b :=
  Iff.rfl

/-- A box that lies in two boxes of one family shows them to be one. -/
theorem eq_of_le (t : BoxesIn L) {c : RnBox n} {b b' : Fin t.tuple.card}
    (h : c ≤ t.tuple.box b) (h' : c ≤ t.tuple.box b') : b = b' := by
  by_contra hne
  exact (t.disjoint hne).le_bot
    ⟨RnBox.set_mono h c.center_mem, RnBox.set_mono h' c.center_mem⟩

/-- The index of the box containing a box of a refinement. -/
def index {s t : BoxesIn L} (h : s ≤ t) (a : Fin s.tuple.card) : Fin t.tuple.card :=
  (h a).choose

/-- A box lies in the box of its index. -/
theorem le_index {s t : BoxesIn L} (h : s ≤ t) (a : Fin s.tuple.card) :
    s.tuple.box a ≤ t.tuple.box (index h a) :=
  (h a).choose_spec

/-- The index is the only box containing the given one. -/
theorem index_eq {s t : BoxesIn L} (h : s ≤ t) {a : Fin s.tuple.card} {b : Fin t.tuple.card}
    (hb : s.tuple.box a ≤ t.tuple.box b) : index h a = b :=
  t.eq_of_le (le_index h a) hb

/-- The map of indices of a refinement is one of families of boxes. -/
theorem isHom_index {s t : BoxesIn L} (h : s ≤ t) :
    BoxTuple.IsHom s.tuple t.tuple fun a => some (index h a) :=
  ⟨fun a b e => by obtain rfl := Option.some_injective _ e; exact le_index h a,
    fun _ _ _ _ _ hne => s.disjoint hne⟩

/-- The disjoint boxes of a set as families of boxes. -/
def toBoxTuple (L : Set (RnBox n)) : BoxesIn L ⥤ BoxTuple n where
  obj s := s.tuple
  map h := ⟨fun a => some (index (leOfHom h) a), isHom_index (leOfHom h)⟩
  map_id _ := BoxTuple.hom_ext (funext fun _ => congrArg some (index_eq _ le_rfl))
  map_comp h h' := BoxTuple.hom_ext (funext fun a =>
    congrArg some (index_eq _ ((le_index (leOfHom h) a).trans
      (le_index (leOfHom h') _))))

/-- The refinements that are bijective on indices. -/
def reindexing (L : Set (RnBox n)) : MorphismProperty (BoxesIn L) :=
  BoxTuple.reindexing.inverseImage (toBoxTuple L)

/-- A refinement renumbers exactly when its map of indices is a bijection. -/
theorem reindexing_iff {s t : BoxesIn L} (h : s ⟶ t) :
    reindexing L h ↔ Function.Bijective (index (leOfHom h)) := by
  refine ⟨fun ⟨e, he⟩ => ?_, fun hb => ⟨Equiv.ofBijective _ hb, fun _ => rfl⟩⟩
  have e' : index (leOfHom h) = e := funext fun a => Option.some_injective _ (he a)
  exact e' ▸ e.bijective

/-- The empty family is the least one. -/
instance : OrderBot (BoxesIn L) where
  bot := ⟨⟨0, fun a => a.elim0⟩, fun a => a.elim0, fun a => a.elim0⟩
  bot_le _ a := a.elim0

/-- Enlarging the set. -/
def map (h : L ⊆ L') : BoxesIn L ⥤ BoxesIn L' :=
  Monotone.functor (f := fun s => ⟨s.tuple, fun a => h (s.mem a), s.disjoint⟩) fun _ _ h => h

end BoxesIn

end FactorizationHomology

end
