import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily

/-!
# Labelled elements of pointed finite sets

Let the elements of the values of a functor `F` to pointed finite sets carry labels, which are kept
along the maps: an element may have several labels or none.  The labelled elements form a functor to
pointed finite sets with a map to `F`.

## Main definitions

* `ComplementaryLemmas.Labels F L`: labels in `L` on the values of `F`.
* `ComplementaryLemmas.Labels.toFinPtd` and `toIndex`: the labelled elements.
* `ComplementaryLemmas.Labels.toMarked`: the labelled elements, one of them marked.

## Main results

* `ComplementaryLemmas.Labels.isInert_map`: when a morphism goes to an inert map.
-/

universe v w u

open CategoryTheory InfinityCat

namespace ComplementaryLemmas

variable {K : Type w} [Category.{v} K]

/-- Labels in `L` on the elements of the values of `F`. -/
@[ext]
structure Labels (F : K ⥤ FinPtd.{u}) (L : Type u) where
  /-- The element `i` has the label `r`. -/
  Has (k : K) (i : Fin (F.obj k).card) (r : L) : Prop
  finite (k : K) (i : Fin (F.obj k).card) : Finite {r // Has k i r}
  has_map {k l : K} (f : k ⟶ l) {i : Fin (F.obj k).card} {j : Fin (F.obj l).card} {r : L} :
    F.map f i = some j → Has k i r → Has l j r

namespace Labels

variable {F : K ⥤ FinPtd.{u}} {L : Type u} (A : Labels F L)

/-- The labelled elements. -/
abbrev Elem (k : K) : Type u :=
  Σ i : Fin (F.obj k).card, {r // A.Has k i r}

instance (k : K) : Finite (A.Elem k) :=
  have := A.finite k
  inferInstance

/-- A labelled element goes to the image of the element, with the same label. -/
def push {k l : K} (f : k ⟶ l) (x : A.Elem k) : Option (A.Elem l) :=
  (F.map f x.1).pmap (fun j h => ⟨j, x.2.1, h⟩) fun _ h => A.has_map f h x.2.2

theorem push_eq_some {k l : K} {f : k ⟶ l} {x : A.Elem k} {y : A.Elem l} :
    A.push f x = some y ↔ F.map f x.1 = some y.1 ∧ x.2.1 = y.2.1 := by
  refine Option.pmap_eq_some_iff.trans ⟨?_, ?_⟩
  · rintro ⟨j, h, hj, rfl⟩
    exact ⟨hj, rfl⟩
  · obtain ⟨j, r, hr⟩ := y
    rintro ⟨hj, rfl⟩
    exact ⟨j, hr, hj, rfl⟩

/-- The number of a labelled element. -/
noncomputable def num (k : K) : A.Elem k ≃ Fin (FinPtd.of.{u} (Nat.card (A.Elem k))).card :=
  Finite.equivFin (A.Elem k)

theorem push_num_eq_some {k l : K} {f : k ⟶ l} {i : Fin (FinPtd.of.{u} (Nat.card (A.Elem k))).card}
    {j : Fin (FinPtd.of.{u} (Nat.card (A.Elem l))).card} :
    (A.push f ((A.num k).symm i)).map (A.num l) = some j ↔
      F.map f ((A.num k).symm i).1 = some ((A.num l).symm j).1 ∧
        ((A.num k).symm i).2.1 = ((A.num l).symm j).2.1 := by
  refine Option.map_eq_some_iff.trans (Iff.trans ⟨?_, fun h => ?_⟩ A.push_eq_some)
  · rintro ⟨y, hy, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · exact ⟨_, h, Equiv.apply_symm_apply _ j⟩

/-- The labelled elements as pointed finite sets. -/
noncomputable def toFinPtd : K ⥤ FinPtd.{u} where
  obj k := FinPtd.of (Nat.card (A.Elem k))
  map {k l} f := fun i => (A.push f ((A.num k).symm i)).map (A.num l)
  map_id k := funext fun i => A.push_num_eq_some.2 ⟨congrFun (F.map_id k) _, rfl⟩
  map_comp {k l m} f g := funext fun i => Option.ext fun j => by
    refine A.push_num_eq_some.trans (Iff.trans ?_ Option.bind_eq_some_iff.symm)
    rw [F.map_comp]
    constructor
    · rintro ⟨h, e⟩
      obtain ⟨i', hf, hg⟩ := Option.bind_eq_some_iff.1 h
      refine ⟨A.num l ⟨i', _, A.has_map f hf ((A.num k).symm i).2.2⟩, A.push_num_eq_some.2 ?_,
        A.push_num_eq_some.2 ?_⟩ <;> rw [Equiv.symm_apply_apply]
      exacts [⟨hf, rfl⟩, ⟨hg, e⟩]
    · rintro ⟨i', hf, hg⟩
      obtain ⟨hf, e⟩ := A.push_num_eq_some.1 hf
      obtain ⟨hg, e'⟩ := A.push_num_eq_some.1 hg
      exact ⟨Option.bind_eq_some_iff.2 ⟨_, hf, hg⟩, e.trans e'⟩

/-- A labelled element goes to the element. -/
noncomputable def toIndex : A.toFinPtd ⟶ F where
  app k := fun i => some ((A.num k).symm i).1
  naturality {k l} f := funext fun i => Option.ext fun j => by
    refine Option.bind_eq_some_iff.trans ⟨?_, fun h => ?_⟩
    · rintro ⟨i', hf, hj⟩
      obtain rfl := Option.some.inj hj
      exact (A.push_num_eq_some.1 hf).1
    · refine ⟨A.num l ⟨j, _, A.has_map f h ((A.num k).symm i).2.2⟩, A.push_num_eq_some.2 ?_, ?_⟩ <;>
        rw [Equiv.symm_apply_apply]
      exact ⟨h, rfl⟩

/-- A morphism goes to an inert map if every labelled element of the target has exactly one
preimage. -/
theorem isInert_map {k l : K} {f : k ⟶ l}
    (h : ∀ j r, A.Has l j r → ∃ i, A.Has k i r ∧ F.map f i = some j ∧
      ∀ i', A.Has k i' r → F.map f i' = some j → i' = i) :
    FinPtd.IsInert (A.toFinPtd.map f) := by
  intro y
  obtain ⟨i, hi, hij, hu⟩ := h _ _ ((A.num l).symm y).2.2
  refine ⟨A.num k ⟨i, _, hi⟩, A.push_num_eq_some.2 ?_, fun x hx => ?_⟩
  · rw [Equiv.symm_apply_apply]
    exact ⟨hij, rfl⟩
  · obtain ⟨⟨i', r, hr⟩, rfl⟩ := (A.num k).surjective x
    obtain ⟨hx, e⟩ := A.push_num_eq_some.1 hx
    rw [Equiv.symm_apply_apply] at hx e
    obtain rfl := e
    obtain rfl := hu i' hr hx
    rfl

/-- The labels on a restricted functor. -/
def comp {J : Type*} [Category* J] (j : J ⥤ K) : Labels (j ⋙ F) L where
  Has k := A.Has (j.obj k)
  finite k := A.finite (j.obj k)
  has_map f := A.has_map (j.map f)

/-- The labelled elements, with a marked one, or none, that is kept along the maps. -/
noncomputable def toMarked (m : ∀ k, Option (A.Elem k))
    (hm : ∀ {k l : K} (f : k ⟶ l), (m k).bind (A.push f) = m l) : K ⥤ MarkedPointed.{u} :=
  A.toFinPtd.toUnder (FinPtd.of 1) (fun k => fun _ => (m k).map (A.num k)) fun {k l} f =>
    funext fun _ => by
      rw [← hm f]
      change ((m k).map (A.num k)).bind _ = _
      cases m k with
      | none => rfl
      | some x => exact congrArg (fun y => (A.push f y).map (A.num l)) (Equiv.symm_apply_apply _ x)

end Labels

end ComplementaryLemmas
