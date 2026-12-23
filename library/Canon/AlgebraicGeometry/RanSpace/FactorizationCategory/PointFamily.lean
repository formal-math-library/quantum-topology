import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.Data.Finset.Disjoint

/-!
# Finite families of finite sets of points

The finite subsets of a set `P` are the points of its (discrete) Ran space, with the empty set
added.  A factorization structure has an operation for each union of pairwise disjoint sets, and a
unital one also for each inclusion.  These operations are the morphisms of a category over the
pointed finite sets: its objects are the finite families of finite subsets, and a morphism joins
disjoint members, adds points to them and forgets members.

## Main definitions

* `ComplementaryLemmas.PointFamily P`: the category of finite families of finite subsets of `P`.
* `ComplementaryLemmas.PointFamily.Hom.IsUnion f`: every member of the target is the union of the members
  sent to it, so that `f` adds no points.
* `ComplementaryLemmas.PointFamily.toNFin` and `ComplementaryLemmas.PointFamily.ofNFin`: the underlying pointed
  set of a family, and the families of empty sets.
-/

universe u

open CategoryTheory InfinityCat Simplicial

namespace ComplementaryLemmas

/-- A finite family of finite subsets of `P`. -/
structure PointFamily (P : Type u) : Type u where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  set : Fin card → Finset P

namespace PointFamily

variable {P : Type u}

/-- A morphism from the family `S` to the family `T` is a map of pointed finite sets, which sends
a member of `S` to a member of `T` or forgets it, such that a member is contained in its image and
members with the same image are disjoint. -/
@[ext]
structure Hom (S T : PointFamily P) where
  /-- The map of the indices; a member sent to `none` is forgotten. -/
  map : Fin S.card → Option (Fin T.card)
  subset {i : Fin S.card} {j : Fin T.card} : map i = some j → S.set i ⊆ T.set j
  disjoint {i i' : Fin S.card} {j : Fin T.card} :
    map i = some j → map i' = some j → i ≠ i' → Disjoint (S.set i) (S.set i')

instance : Category.{0} (PointFamily P) where
  Hom := Hom
  id S :=
    { map := some
      subset := fun h => (Option.some.inj h) ▸ Finset.Subset.refl _
      disjoint := fun h h' hne => absurd (Option.some.inj (h.trans h'.symm)) hne }
  comp {S T U} f g :=
    { map := fun i => (f.map i).bind g.map
      subset := fun h => by
        obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 h
        exact (f.subset hj).trans (g.subset hk)
      disjoint := fun h h' hne => by
        obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨j', hj', hk'⟩ := Option.bind_eq_some_iff.1 h'
        by_cases e : j = j'
        · subst e
          exact f.disjoint hj hj' hne
        · exact Finset.disjoint_of_subset_left (f.subset hj)
            (Finset.disjoint_of_subset_right (f.subset hj') (g.disjoint hk hk' e)) }
  id_comp _ := rfl
  comp_id f := Hom.ext (funext fun i => Option.bind_fun_some (f.map i))
  assoc f g h := Hom.ext (funext fun i => Option.bind_assoc (f.map i) g.map h.map)

/-- A morphism `f : S ⟶ T` of families *joins disjoint sets* if every member of `T` is the union of
the members of `S` that are sent to it: `f` adds no points. -/
def Hom.IsUnion {S T : PointFamily P} (f : S ⟶ T) : Prop :=
  ∀ j, ∀ p ∈ T.set j, ∃ i, f.map i = some j ∧ p ∈ S.set i

theorem Hom.IsUnion.comp {S T U : PointFamily P} {f : S ⟶ T} {g : T ⟶ U} (hf : Hom.IsUnion f)
    (hg : Hom.IsUnion g) : Hom.IsUnion (f ≫ g) := fun k p hp =>
  let ⟨j, hj, hpj⟩ := hg k p hp
  let ⟨i, hi, hpi⟩ := hf j p hpj
  ⟨i, Option.bind_eq_some_iff.2 ⟨j, hi, hj⟩, hpi⟩

/-! ### Families with at most two members -/

/-- The family without members. -/
def nil (P : Type u) : PointFamily P :=
  ⟨0, Fin.elim0⟩

/-- The family with the single member `S`. -/
def single (S : Finset P) : PointFamily P :=
  ⟨1, fun _ => S⟩

/-- The family with the members `S` and `T`. -/
def pair (S T : Finset P) : PointFamily P :=
  ⟨2, ![S, T]⟩

/-- The morphism that forgets all members but the `i`-th. -/
def member (S : PointFamily P) (i : Fin S.card) : S ⟶ single (S.set i) where
  map j := if j = i then some (0 : Fin 1) else none
  subset {j k} h := by
    obtain rfl : j = i := by by_contra hj; simp [hj] at h
    exact Finset.Subset.refl _
  disjoint {j j' k} h h' hne := by
    obtain rfl : j = i := by by_contra hj; simp [hj] at h
    obtain rfl : j' = j := by by_contra hj; simp [hj] at h'
    exact absurd rfl hne

theorem isUnion_member (S : PointFamily P) (i : Fin S.card) : (S.member i).IsUnion :=
  fun j _ hp => ⟨i, by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact if_pos rfl, hp⟩

/-- The morphism from the family without members to a set. -/
def create (S : Finset P) : nil P ⟶ single S where
  map := Fin.elim0
  subset {i _} := Fin.elim0 i
  disjoint {i _ _} := Fin.elim0 i

/-- The morphism that adds points to a set. -/
def inclusion {S T : Finset P} (h : S ⊆ T) : single S ⟶ single T where
  map := some
  subset _ := h
  disjoint {i i' _} _ _ hne := absurd (Subsingleton.elim (α := Fin 1) i i') hne

variable [DecidableEq P] in
/-- The morphism that joins two disjoint sets. -/
def union {S T : Finset P} (h : Disjoint S T) : pair S T ⟶ single (S ∪ T) where
  map _ := some (0 : Fin 1)
  subset {i _} _ := (Fin.forall_fin_two.2 ⟨Finset.subset_union_left, Finset.subset_union_right⟩ :
    ∀ i : Fin 2, ![S, T] i ⊆ S ∪ T) i
  disjoint {i i' _} _ _ := (Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun hne => absurd rfl hne, fun _ => h⟩,
      Fin.forall_fin_two.2 ⟨fun _ => h.symm, fun hne => absurd rfl hne⟩⟩ :
    ∀ i i' : Fin 2, i ≠ i' → Disjoint (![S, T] i) (![S, T] i')) i i'

variable [DecidableEq P] in
theorem isUnion_union {S T : Finset P} (h : Disjoint S T) : (union h).IsUnion := fun j p hp => by
  rcases Finset.mem_union.1 hp with hp | hp
  · exact ⟨(0 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 j), hp⟩
  · exact ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 j), hp⟩

/-! ### The nerve -/

/-- A family as a vertex of the nerve. -/
def pt (S : PointFamily P) : (nerve (PointFamily P)) _⦋0⦌ :=
  nerveEquiv.symm S

/-- A morphism of families as an edge of the nerve. -/
def edge {S T : PointFamily P} (f : S ⟶ T) : SSet.Edge (pt S) (pt T) :=
  nerve.edgeMk f

/-- The pointed finite set of the indices of a family. -/
def index (P : Type u) : PointFamily P ⥤ FinPtd.{u} where
  obj S := FinPtd.of S.card
  map f := f.map

/-- The families of empty sets. -/
def empty (P : Type u) : FinPtd.{u} ⥤ PointFamily P where
  obj n := ⟨n.card, fun _ => ∅⟩
  map f := ⟨f, fun _ => Finset.Subset.refl _, fun _ _ _ => Finset.disjoint_empty_left _⟩

/-- The map of nerves that takes a family to the pointed set of its indices. -/
def toNFin (P : Type u) : nerve (PointFamily P) ⟶ NFin.{u} :=
  nerveMap (index P)

/-- The map of nerves that takes a pointed set to the family of empty sets that it indexes. -/
def ofNFin (P : Type u) : NFin.{u} ⟶ nerve (PointFamily P) :=
  nerveMap (empty P)

theorem toNFin_member (S : PointFamily P) (i : Fin S.card) :
    (toNFin P).app _ (edge (S.member i)).edge = (NFin.rho S.card i).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- An edge of the nerve of families *joins disjoint sets* if its morphism does. -/
def IsUnionEdge (e : (nerve (PointFamily P)) _⦋1⦌) : Prop :=
  Hom.IsUnion (ComposableArrows.hom e)

theorem isUnionEdge_ofNFin (e : NFin.{u} _⦋1⦌) : IsUnionEdge ((ofNFin P).app _ e) :=
  fun _ _ hp => absurd hp (Finset.notMem_empty _)

theorem IsUnionEdge.comp (t : (nerve (PointFamily P)) _⦋2⦌)
    (h₂ : IsUnionEdge ((nerve (PointFamily P)).δ 2 t))
    (h₀ : IsUnionEdge ((nerve (PointFamily P)).δ 0 t)) :
    IsUnionEdge ((nerve (PointFamily P)).δ 1 t) :=
  (congrArg Hom.IsUnion (Functor.map_comp (C := Fin 3) t (homOfLE (Fin.zero_le (1 : Fin 3)))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).mpr (Hom.IsUnion.comp h₂ h₀)

end PointFamily

end ComplementaryLemmas
