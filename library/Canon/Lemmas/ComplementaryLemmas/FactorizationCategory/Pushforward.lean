import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.PointFamily
import Canon.InfinityCat.SemiInert
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram

/-!
# Families of finite sets along semi-inert maps

A semi-inert map out of the indices of a family of finite sets forgets some members and adds new
indices, to which it gives the empty set.

## Main definitions

* `ComplementaryLemmas.PointFamily.push`: a diagram of families, carried along semi-inert maps out of its
  indices.
-/

universe u v

open CategoryTheory InfinityCat

namespace ComplementaryLemmas.PointFamily

variable {P : Type u}

open Classical in
/-- The sets carried along a map of their indices: a new index gets the empty set. -/
noncomputable def pushSet {A B : FinPtd.{v}} (S : Fin A.card → Finset P) (a : A ⟶ B)
    (j : Fin B.card) : Finset P :=
  if h : ∃ i, a i = some j then S h.choose else ∅

/-- The points of the sets carried along a semi-inert map. -/
theorem mem_pushSet {A B : FinPtd.{v}} {S : Fin A.card → Finset P} {a : A ⟶ B}
    (ha : FinPtd.IsSemiInert a) {j : Fin B.card} {p : P} :
    p ∈ pushSet S a j ↔ ∃ i, a i = some j ∧ p ∈ S i := by
  unfold pushSet
  split_ifs with h
  · refine ⟨fun hp => ⟨_, h.choose_spec, hp⟩, fun ⟨i, hi, hp⟩ => ?_⟩
    rwa [ha _ i (h.choose_spec.trans hi.symm) (h.choose_spec.trans_ne (Option.some_ne_none j))]
  · exact ⟨fun hp => absurd hp (Finset.notMem_empty p), fun ⟨i, hi, _⟩ => absurd ⟨i, hi⟩ h⟩

variable {J : Type*} [Category* J]

/-- The indices of a diagram of families, in another universe. -/
abbrev indices (x : J ⥤ PointFamily P) : J ⥤ FinPtd.{v} :=
  (x ⋙ index P) ⋙ FinPtd.changeUniverse

/-- A diagram of families, carried along semi-inert maps out of its indices. -/
noncomputable def push (x : J ⥤ PointFamily P) {B : J ⥤ FinPtd.{v}} (α : indices x ⟶ B)
    (hα : ∀ i, FinPtd.IsSemiInert (α.app i)) : J ⥤ PointFamily P where
  obj i := ⟨(B.obj i).card, pushSet (A := (indices x).obj i) (x.obj i).set (α.app i)⟩
  map {i j} f :=
    have key {a b b'} (ha : α.app i a = some b) (hb : B.map f b = some b') :
        ∃ a', (x.map f).map a = some a' ∧ α.app j a' = some b' :=
      Option.bind_eq_some_iff.1 ((congrFun (α.naturality f) a).trans
        (Option.bind_eq_some_iff.2 ⟨b, ha, hb⟩))
    { map := B.map f
      subset := fun {b b'} hb p hp => by
        obtain ⟨a, ha, hp⟩ := (mem_pushSet (hα i)).1 hp
        obtain ⟨a', ha', hb'⟩ := key ha hb
        exact (mem_pushSet (hα j)).2 ⟨a', hb', (x.map f).subset ha' hp⟩
      disjoint := fun {b c b'} hb hc hne => Finset.disjoint_left.2 fun p hp hp' => by
        obtain ⟨a, ha, hp⟩ := (mem_pushSet (hα i)).1 hp
        obtain ⟨d, hd, hp'⟩ := (mem_pushSet (hα i)).1 hp'
        obtain ⟨a', ha', hab⟩ := key ha hb
        obtain ⟨d', hd', hdb⟩ := key hd hc
        obtain rfl := hα j a' d' (hab.trans hdb.symm) (hab.trans_ne (Option.some_ne_none b'))
        refine Finset.disjoint_left.1 ((x.map f).disjoint ha' hd' fun h => hne ?_) hp hp'
        subst h
        exact Option.some.inj (ha.symm.trans hd) }
  map_id i := Hom.ext (B.map_id i)
  map_comp f g := Hom.ext (B.map_comp f g)

/-- Diagrams of families are equal if their members and maps of indices are. -/
theorem functor_ext {x y : J ⥤ PointFamily P} (h : ∀ i, x.obj i = y.obj i)
    (h' : ∀ {i j : J} (f : i ⟶ j), HEq (x.map f).map (y.map f).map) : x = y := by
  have key : ∀ {S T S' T' : PointFamily P} (f : S ⟶ T) (g : S' ⟶ T'), S = S' → T = T' →
      HEq f.map g.map → HEq f g := by
    rintro S T _ _ f g rfl rfl h
    exact heq_of_eq (Hom.ext (eq_of_heq h))
  exact CategoryTheory.Functor.hext h fun i j f => key _ _ (h i) (h j) (h' f)

/-- If the members that are kept are empty, the families carried along consist of empty sets. -/
theorem push_eq_empty (x : J ⥤ PointFamily P) {B : J ⥤ FinPtd.{v}} (α : indices x ⟶ B)
    (hα : ∀ i, FinPtd.IsSemiInert (α.app i))
    (h : ∀ i a b, α.app i a = some b → (x.obj i).set a = ∅) :
    push x α hα = (B ⋙ FinPtd.changeUniverse) ⋙ empty P := by
  refine functor_ext (fun i => congrArg (PointFamily.mk _) (funext fun b => ?_)) fun f => HEq.rfl
  refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨a, ha, hp⟩ := (mem_pushSet (hα i)).1 hp
  rw [h i a b ha] at hp
  exact Finset.notMem_empty p hp

/-- Along identities every family is carried to itself. -/
theorem push_id (x : J ⥤ PointFamily P) :
    push x (𝟙 (indices.{u, v} x)) (fun i => FinPtd.isSemiInert_id ((indices.{u, v} x).obj i)) =
      x := by
  refine functor_ext (fun i => congrArg (PointFamily.mk _) (funext fun b => ?_)) fun f => HEq.rfl
  refine Finset.ext fun p => (mem_pushSet (FinPtd.isSemiInert_id ((indices.{u, v} x).obj i))).trans
    ⟨fun ⟨a, ha, hp⟩ => ?_, fun hp => ⟨b, rfl, hp⟩⟩
  obtain rfl : a = b := Option.some.inj ha
  exact hp

/-- Morphisms that add no points are carried to such morphisms. -/
theorem isUnion_push_map (x : J ⥤ PointFamily P) {B : J ⥤ FinPtd.{v}} (α : indices x ⟶ B)
    (hα : ∀ i, FinPtd.IsSemiInert (α.app i)) {i j : J} (f : i ⟶ j) (hf : Hom.IsUnion (x.map f)) :
    Hom.IsUnion ((push x α hα).map f) := fun b' p hp => by
  obtain ⟨a', ha', hp⟩ := (mem_pushSet (hα j)).1 hp
  obtain ⟨a, ha, hp⟩ := hf a' p hp
  obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 ((congrFun (α.naturality f) a).symm.trans
    (Option.bind_eq_some_iff.2 ⟨a', ha, ha'⟩))
  exact ⟨b, hb', (mem_pushSet (hα i)).2 ⟨a, hb, hp⟩⟩

end ComplementaryLemmas.PointFamily
