import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.List.FinRange

/-!
# Finite families of finite sets of components

An object is a finite family of finite sets, to be thought of as the sets of components of the
members of a family of disjoint unions of disks.  A morphism has a map of indices to indices with
a base point and, for every index that is kept, a map of the sets of components.

* `FactorizationHomology.Bridge.CompFam`: the category;
* `CompFam.Hom.fibreList`: the indices sent to a given one, in increasing order.
-/

universe w

open CategoryTheory

namespace FactorizationHomology.Bridge

/-- A finite family of finite sets. -/
structure CompFam : Type (w + 2) where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  comp : Fin card → Type w
  /-- The members are finite. -/
  finite : ∀ i, Finite (comp i)

namespace CompFam

/-- A map of indices with a base point and maps of the members that are kept. -/
structure Hom (X Y : CompFam.{w}) : Type w where
  /-- The map of indices. -/
  index : Fin X.card → Option (Fin Y.card)
  /-- The map of a member that is kept. -/
  map : ∀ i j, index i = some j → X.comp i → Y.comp j

namespace Hom

variable {X Y Z : CompFam.{w}}

theorem ext {f g : Hom X Y} (h : f.index = g.index)
    (h' : ∀ i j (hf : f.index i = some j) (hg : g.index i = some j) (x : X.comp i),
      f.map i j hf x = g.map i j hg x) : f = g := by
  obtain ⟨a, m⟩ := f
  obtain ⟨a', m'⟩ := g
  obtain rfl : a = a' := h
  congr
  funext i j hij x
  exact h' i j hij hij x

theorem exists_of_bind_eq_some {a : Fin X.card → Option (Fin Y.card)}
    {b : Fin Y.card → Option (Fin Z.card)} {i : Fin X.card} {l : Fin Z.card}
    (h : (a i).bind b = some l) : ∃ j, a i = some j ∧ b j = some l := by
  cases e : a i with
  | none => rw [e] at h; cases h
  | some j => exact ⟨j, rfl, by rw [e] at h; exact h⟩

/-- The middle index of a composite. -/
def middle {a : Fin X.card → Option (Fin Y.card)} {b : Fin Y.card → Option (Fin Z.card)}
    {i : Fin X.card} {l : Fin Z.card} (h : (a i).bind b = some l) : Fin Y.card :=
  (a i).get (by
    obtain ⟨j, hj, -⟩ := exists_of_bind_eq_some h
    rw [hj]
    rfl)

theorem index_middle {a : Fin X.card → Option (Fin Y.card)} {b : Fin Y.card → Option (Fin Z.card)}
    {i : Fin X.card} {l : Fin Z.card} (h : (a i).bind b = some l) : a i = some (middle h) :=
  (Option.some_get _).symm

theorem middle_index {a : Fin X.card → Option (Fin Y.card)} {b : Fin Y.card → Option (Fin Z.card)}
    {i : Fin X.card} {l : Fin Z.card} (h : (a i).bind b = some l) : b (middle h) = some l := by
  obtain ⟨j, hj, hj'⟩ := exists_of_bind_eq_some h
  obtain rfl : middle h = j := Option.some_injective _ ((index_middle h).symm.trans hj)
  exact hj'

end Hom

/-- Composition of morphisms of families of sets of components. -/
def Hom.comp {X Y Z : CompFam.{w}} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  index i := (f.index i).bind g.index
  map i l h x := g.map (Hom.middle h) l (Hom.middle_index h)
    (f.map i (Hom.middle h) (Hom.index_middle h) x)

/-- A composite at a member, read through any middle index. -/
theorem Hom.comp_map {X Y Z : CompFam.{w}} (f : Hom X Y) (g : Hom Y Z) {i : Fin X.card}
    {j : Fin Y.card} {l : Fin Z.card} (h : (f.comp g).index i = some l) (hf : f.index i = some j)
    (hg : g.index j = some l) (x : X.comp i) :
    (f.comp g).map i l h x = g.map j l hg (f.map i j hf x) := by
  change g.map (Hom.middle h) l (Hom.middle_index h) _ = _
  obtain rfl : j = Hom.middle h := Option.some_injective _ (hf.symm.trans (Hom.index_middle h))
  rfl

/-- The identity of a family of sets of components. -/
def Hom.id (X : CompFam.{w}) : Hom X X where
  index := some
  map _ _ h x := Option.some_injective _ h ▸ x

instance : Category.{w} CompFam.{w} where
  Hom := Hom
  id := Hom.id
  comp f g := f.comp g
  id_comp f := Hom.ext rfl fun i j hf hg x => Hom.comp_map _ f hf (j := i) rfl hg x
  comp_id f := Hom.ext (funext fun i => Option.bind_fun_some (f.index i)) fun i j hf hg x =>
    Hom.comp_map f _ hf (j := j) hg rfl x
  assoc {W X Y Z} f g h := Hom.ext (funext fun i => Option.bind_assoc (f.index i) g.index h.index)
    fun i l hl hr x => by
      obtain ⟨j, hj, hj'⟩ := Hom.exists_of_bind_eq_some (X := W) (Y := X) hr
      obtain ⟨m, hm, hm'⟩ := Hom.exists_of_bind_eq_some (X := X) (Y := Y) hj'
      have hfg : (f.comp g).index i = some m := by
        change (f.index i).bind g.index = some m
        rw [hj]
        exact hm
      rw [Hom.comp_map (f.comp g) h hl hfg hm', Hom.comp_map f g hfg hj hm,
        Hom.comp_map f (g.comp h) hr hj hj', Hom.comp_map g h hj' hm hm']

variable {X Y Z : CompFam.{w}}

/-- The indices sent to a given index, in increasing order. -/
def fibreList (f : X ⟶ Y) (j : Fin Y.card) : List {i // f.index i = some j} :=
  (List.finRange X.card).filterMap fun i => if h : f.index i = some j then some ⟨i, h⟩ else none

theorem mem_fibreList (f : X ⟶ Y) (j : Fin Y.card) (i : {i // f.index i = some j}) :
    i ∈ fibreList f j :=
  List.mem_filterMap.2 ⟨i.1, List.mem_finRange _, dif_pos i.2⟩

theorem nodup_fibreList (f : X ⟶ Y) (j : Fin Y.card) : (fibreList f j).Nodup :=
  (List.nodup_finRange _).filterMap fun a a' b hb hb' => by
    simp only [Option.mem_def] at hb hb'
    split_ifs at hb hb'
    exact (congrArg Subtype.val (Option.some_injective _ hb)).trans
      (congrArg Subtype.val (Option.some_injective _ hb')).symm

/-- An index sent to a middle one that goes on to `l` is sent to `l` by the composite. -/
def fibreComp (f : X ⟶ Y) (g : Y ⟶ Z) {l : Fin Z.card} (j : {j // g.index j = some l})
    (i : {i // f.index i = some j.1}) : {i // (f ≫ g).index i = some l} :=
  ⟨i.1, by
    change (f.index i.1).bind g.index = some l
    rw [i.2]
    exact j.2⟩

/-- The fibres over the middle indices, concatenated, are the fibre of the composite up to
order. -/
theorem perm_flatMap_fibreList (f : X ⟶ Y) (g : Y ⟶ Z) (l : Fin Z.card) :
    ((fibreList g l).flatMap fun j => (fibreList f j.1).map (fibreComp f g j)).Perm
      (fibreList (f ≫ g) l) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_flatMap.2
    ⟨fun j _ => List.Nodup.map (f := fibreComp f g j) (fun a b h =>
      Subtype.ext (congrArg (fun z : {i // (f ≫ g).index i = some l} => z.1) h))
      (nodup_fibreList f j.1),
      (nodup_fibreList g l).imp fun {j j'} hne => List.disjoint_left.2 fun a ha ha' => ?_⟩)
    (nodup_fibreList _ _)).2 fun a => ⟨fun _ => mem_fibreList _ _ a, fun _ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i', -, hi'⟩ := List.mem_map.1 ha'
    have h : i'.1 = i.1 := congrArg (fun z : {i // (f ≫ g).index i = some l} => z.1) hi'
    exact hne (Subtype.ext (Option.some_injective _ (i.2.symm.trans (h ▸ i'.2))))
  · obtain ⟨j, hj, hj'⟩ := Hom.exists_of_bind_eq_some (X := X) (Y := Y) a.2
    exact List.mem_flatMap.2 ⟨⟨j, hj'⟩, mem_fibreList _ _ _,
      List.mem_map.2 ⟨⟨a.1, hj⟩, mem_fibreList _ _ _, rfl⟩⟩

end CompFam

end FactorizationHomology.Bridge
