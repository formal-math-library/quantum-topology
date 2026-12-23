import Mathlib.CategoryTheory.Category.Basic

/-!
# Partial families of elements

The tensor product of two sets `A` and `B` that is the disjoint union of `A`, `B` and `A × B`
consists of the nonempty partial families of elements: those that choose an element of `A`, or
of `B`, or both.  This file gives the category of operators of this tensor product on the finite
sets and relations.  Its objects are the finite families of finite sets.  A morphism from
`(X_i)_{i < m}` to `(Y_j)_{j < k}` is a map of pointed finite sets `α` from `⟨m⟩` to `⟨k⟩` together
with, for every `j`, a relation between the nonempty partial families of elements of the `X_i` with
`α i = j` and the elements of `Y_j`.

## Main definitions and results

* `ComplementaryLemmas.PartialFamilies.Family`: finite families of finite sets.
* `ComplementaryLemmas.PartialFamilies.Family.Part`: partial families of elements.
* `ComplementaryLemmas.PartialFamilies.Family.Hom`: the morphisms, with their category.
* `ComplementaryLemmas.PartialFamilies.Family.Hom.Total`: the relation between partial families of elements
  of the source and of the target that a morphism gives.
-/

open CategoryTheory

namespace ComplementaryLemmas.PartialFamilies

/-- A finite family of finite sets, each given by the number of its elements. -/
structure Family : Type where
  /-- The number of members. -/
  card : ℕ
  /-- The numbers of elements of the members. -/
  mem : Fin card → ℕ

namespace Family

/-- A partial family of elements of a family of sets: elements of some of its members. -/
abbrev Part (X : Family) : Type := ∀ i, Option (Fin (X.mem i))

variable {X Y Z : Family}

/-- The part of a partial family that lies over a point of a pointed map. -/
def restrict {n : ℕ} (α : Fin X.card → Option (Fin n)) (j : Fin n) (x : X.Part) : X.Part :=
  fun i => if α i = some j then x i else none

/-- The partial family that consists of one element. -/
def single (i : Fin X.card) (a : Fin (X.mem i)) : X.Part :=
  Function.update (fun _ => none) i (some a)

@[simp] theorem single_self (i : Fin X.card) (a : Fin (X.mem i)) : single i a i = some a :=
  Function.update_self ..

theorem single_self_ne_none (i : Fin X.card) (a : Fin (X.mem i)) : single i a i ≠ none := by
  simp

theorem single_of_ne {i j : Fin X.card} (h : j ≠ i) (a : Fin (X.mem i)) : single i a j = none :=
  Function.update_of_ne h ..

/-- Partial families with one element are equal only if the elements are. -/
theorem single_injective (i : Fin X.card) : Function.Injective (single (X := X) i) := fun a b h =>
  Option.some.inj ((single_self i a).symm.trans ((congrFun h i).trans (single_self i b)))

/-- A partial family all of whose elements lie in one member, and which has some, has one
element. -/
theorem exists_eq_single {i : Fin X.card} {x : X.Part} (h : ∀ j, x j ≠ none → j = i)
    (hx : ∃ j, x j ≠ none) : ∃ a, x = single i a := by
  obtain ⟨j, hj⟩ := hx
  obtain rfl := h j hj
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hj
  refine ⟨a, funext fun k => ?_⟩
  by_cases hk : k = j
  · subst hk
    rw [ha, single_self]
  · rw [single_of_ne hk]
    by_contra h'
    exact hk (h k h')

/-- A morphism of finite families of finite sets: a pointed map of the index sets, in which `none`
is the base point, and for every member of the target a relation between the nonempty partial
families of elements over it and its elements. -/
structure Hom (X Y : Family) : Type where
  /-- The map of index sets. -/
  index : Fin X.card → Option (Fin Y.card)
  /-- The relations. -/
  rel : ∀ j, X.Part → Fin (Y.mem j) → Prop
  /-- Only partial families over a member are related to its elements. -/
  index_eq : ∀ {j x b}, rel j x b → ∀ i, x i ≠ none → index i = some j
  /-- Only nonempty partial families are related to elements. -/
  exists_ne : ∀ {j x b}, rel j x b → ∃ i, x i ≠ none

/-- A morphism relates a partial family of elements of the source to one of the target if the part
over every point of the index set of the target is related to the element there, or empty if there
is none. -/
structure Hom.Total (f : Hom X Y) (x : X.Part) (y : Y.Part) : Prop where
  /-- There are no elements over the base point. -/
  none_left : ∀ i, f.index i = none → x i = none
  /-- There are no elements where the target has none. -/
  none_right : ∀ j, y j = none → ∀ i, f.index i = some j → x i = none
  /-- The parts are related to the elements of the target. -/
  rel : ∀ j b, y j = some b → f.rel j (restrict f.index j x) b

theorem restrict_eq_self {f : Hom X Y} {j : Fin Y.card} {x : X.Part} {b : Fin (Y.mem j)}
    (h : f.rel j x b) : restrict f.index j x = x := by
  funext i
  by_cases hi : f.index i = some j
  · exact if_pos hi
  · rw [restrict, if_neg hi]
    by_contra hx
    exact hi (f.index_eq h i (Ne.symm hx))

theorem Hom.ext_of_iff {f g : Hom X Y} (h : f.index = g.index)
    (h' : ∀ j x b, f.rel j x b ↔ g.rel j x b) : f = g := by
  obtain ⟨α, r, _, _⟩ := f
  obtain ⟨β, s, _, _⟩ := g
  obtain rfl : α = β := h
  obtain rfl : r = s := funext fun j => funext fun x => funext fun b => propext (h' j x b)
  rfl

/-- The identity relates the partial families with one element to this element. -/
def Hom.id (X : Family) : Hom X X where
  index := some
  rel j x b := x = single j b
  index_eq := by
    rintro j _ b rfl i hi
    by_contra h
    exact hi (single_of_ne (fun h' => h (congrArg some h')) _)
  exists_ne := by
    rintro j _ b rfl
    exact ⟨j, single_self_ne_none j b⟩

/-- The composite of two morphisms relates a partial family to an element if it breaks into parts
related to the elements of a partial family that is related to this element. -/
def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  index i := (f.index i).bind g.index
  rel k x c := ∃ y, f.Total x y ∧ g.rel k y c
  index_eq := by
    rintro k x c ⟨y, h, hg⟩ i hi
    cases hj : f.index i with
    | none => exact absurd (h.none_left i hj) hi
    | some j => exact g.index_eq hg j fun hy => hi (h.none_right j hy i hj)
  exists_ne := by
    rintro k x c ⟨y, h, hg⟩
    obtain ⟨j, hj⟩ := g.exists_ne hg
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hj
    obtain ⟨i, hi⟩ := f.exists_ne (h.rel j b hb)
    refine ⟨i, fun h' => hi ?_⟩
    rw [restrict, h', ite_self]

theorem restrict_some_eq_single {j : Fin X.card} {x : X.Part} {b : Fin (X.mem j)}
    (h : x j = some b) : restrict some j x = single j b := by
  funext i
  by_cases hi : i = j
  · subst hi
    rw [restrict, if_pos rfl, h, single_self]
  · rw [restrict, if_neg fun h' => hi (Option.some.inj h'), single_of_ne hi]

/-- The identity relates every partial family to itself alone. -/
theorem total_id_iff {x y : X.Part} : (Hom.id X).Total x y ↔ x = y := by
  refine ⟨fun h => funext fun j => ?_, ?_⟩
  · cases hy : y j with
    | none => exact h.none_right j hy j rfl
    | some b =>
      have := congrFun (h.rel j b hy) j
      rwa [restrict, if_pos (by rfl), single_self] at this
  · rintro rfl
    refine ⟨fun i hi => absurd hi (Option.some_ne_none i), fun j hj i hi => ?_,
      fun j b hb => restrict_some_eq_single hb⟩
    obtain rfl := Option.some.inj hi
    exact hj

theorem restrict_comp_index (f : Hom X Y) (g : Hom Y Z) {j : Fin Y.card} {k : Fin Z.card}
    (h : g.index j = some k) (x : X.Part) :
    restrict f.index j (restrict (f.comp g).index k x) = restrict f.index j x := by
  funext i
  by_cases hi : f.index i = some j
  · have hk : (f.comp g).index i = some k := by
      rw [← h, ← Option.bind_some j g.index, ← hi]
      rfl
    rw [restrict, if_pos hi, restrict, if_pos hk, restrict, if_pos hi]
  · rw [restrict, if_neg hi, restrict, if_neg hi]

/-- The relation between partial families that a composite gives is the composite of the
relations. -/
theorem total_comp_iff {f : Hom X Y} {g : Hom Y Z} {x : X.Part} {z : Z.Part} :
    (f.comp g).Total x z ↔ ∃ y, f.Total x y ∧ g.Total y z := by
  have hfg : ∀ {i j}, f.index i = some j → (f.comp g).index i = g.index j := fun {i j} hi => by
    rw [← Option.bind_some j g.index, ← hi]
    rfl
  have hfg' : ∀ {i}, f.index i = none → (f.comp g).index i = none := fun {i} hi => by
    rw [← Option.bind_none g.index, ← hi]
    rfl
  constructor
  · intro h
    choose w hw hw' using fun k c (hc : z k = some c) => h.rel k c hc
    have h2 : ∀ j, ∃ b : Option (Fin (Y.mem j)), (g.index j = none → b = none) ∧
        ∀ k, g.index j = some k → (z k = none → b = none) ∧ ∀ c h, b = w k c h j := by
      intro j
      cases hj : g.index j with
      | none => exact ⟨none, by simp⟩
      | some k =>
        cases hk : z k with
        | none => exact ⟨none, by simp [hk]⟩
        | some c => exact ⟨w k c hk j, by simp, by
            rintro _ ⟨⟩
            exact ⟨fun h' => absurd (h'.symm.trans hk) (by simp), fun c' h' => by
              obtain rfl : c' = c := Option.some.inj (h'.symm.trans hk)
              rfl⟩⟩
    choose y hy hy' using h2
    refine ⟨y, ⟨fun i hi => h.none_left i (hfg' hi), fun j hj i hi => ?_, fun j b hb => ?_⟩,
      hy, fun k hk j hj => (hy' j k hj).1 hk, fun k c hc => ?_⟩
    · cases hk : g.index j with
      | none => exact h.none_left i ((hfg hi).trans hk)
      | some k =>
        cases hc : z k with
        | none => exact h.none_right k hc i ((hfg hi).trans hk)
        | some c =>
          have := (hw k c hc).none_right j (((hy' j k hk).2 c hc).symm.trans hj) i hi
          rwa [restrict, if_pos ((hfg hi).trans hk)] at this
    · cases hk : g.index j with
      | none => exact absurd ((hy j hk).symm.trans hb) (by simp)
      | some k =>
        cases hc : z k with
        | none => exact absurd (((hy' j k hk).1 hc).symm.trans hb) (by simp)
        | some c =>
          have := (hw k c hc).rel j b (((hy' j k hk).2 c hc).symm.trans hb)
          rwa [restrict_comp_index f g hk] at this
    · have : restrict g.index k y = w k c hc := by
        rw [← restrict_eq_self (hw' k c hc)]
        funext j
        by_cases hj : g.index j = some k
        · rw [restrict, if_pos hj, restrict, if_pos hj, (hy' j k hj).2 c hc]
        · rw [restrict, if_neg hj, restrict, if_neg hj]
      exact this ▸ hw' k c hc
  · rintro ⟨y, hf, hg⟩
    have h0 : ∀ i, (∀ j, f.index i = some j → y j = none) → x i = none := fun i h => by
      cases hi : f.index i with
      | none => exact hf.none_left i hi
      | some j => exact hf.none_right j (h j hi) i hi
    refine ⟨fun i hi => h0 i fun j hj => hg.none_left j ((hfg hj).symm.trans hi),
      fun k hk i hi => h0 i fun j hj => hg.none_right k hk j ((hfg hj).symm.trans hi),
      fun k c hc => ⟨restrict g.index k y, ⟨fun i hi => ?_, fun j hj i hi => ?_,
        fun j b hb => ?_⟩, hg.rel k c hc⟩⟩
    · rw [restrict, hf.none_left i hi, ite_self]
    · by_cases hk : g.index j = some k
      · rw [restrict, if_pos hk] at hj
        rw [restrict, hf.none_right j hj i hi, ite_self]
      · exact if_neg (by rwa [hfg hi])
    · by_cases hk : g.index j = some k
      · rw [restrict, if_pos hk] at hb
        rw [restrict_comp_index f g hk]
        exact hf.rel j b hb
      · exact absurd ((if_neg hk).symm.trans hb) (by simp)

/-- A morphism relates a partial family to the one with one element when it relates it to this
element. -/
theorem total_single_iff {f : Hom X Y} {x : X.Part} {j : Fin Y.card} {b : Fin (Y.mem j)} :
    f.Total x (single j b) ↔ f.rel j x b := by
  refine ⟨fun h => ?_, fun h => ⟨fun i hi => ?_, fun j' hj' i hi => ?_, fun j' b' hb' => ?_⟩⟩
  · have h1 := h.rel j b (single_self j b)
    suffices h2 : restrict f.index j x = x by rwa [h2] at h1
    funext i
    by_cases hi : f.index i = some j
    · exact if_pos hi
    · refine (if_neg hi).trans (Eq.symm ?_)
      cases hj : f.index i with
      | none => exact h.none_left i hj
      | some j' => exact h.none_right j' (single_of_ne (fun h' : j' = j => hi (h' ▸ hj)) _) i hj
  · by_contra hx
    exact absurd (hi.symm.trans (f.index_eq h i hx)) (by simp)
  · by_contra hx
    obtain rfl := Option.some.inj (hi.symm.trans (f.index_eq h i hx))
    simp at hj'
  · by_cases hj : j' = j
    · subst hj
      obtain rfl := Option.some.inj ((single_self j' b).symm.trans hb')
      rwa [restrict_eq_self h]
    · exact absurd ((single_of_ne hj b).symm.trans hb') (by simp)

/-- The finite families of finite sets form a category. -/
instance category : Category.{0} Family where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext_of_iff rfl fun j x b => by
    change (∃ y, (Hom.id _).Total x y ∧ f.rel j y b) ↔ _
    simp only [total_id_iff, exists_eq_left']
  comp_id f := Hom.ext_of_iff (funext fun i => Option.bind_fun_some _) fun j x b => by
    change (∃ y, f.Total x y ∧ y = single j b) ↔ _
    rw [exists_eq_right, total_single_iff]
  assoc f g h := Hom.ext_of_iff (funext fun i => Option.bind_assoc _ _ _) fun j x b => by
    change (∃ z, (Hom.comp f g).Total x z ∧ h.rel j z b) ↔
      ∃ y, f.Total x y ∧ ∃ z, g.Total y z ∧ h.rel j z b
    simp only [total_comp_iff]
    exact ⟨fun ⟨z, ⟨y, h1, h2⟩, h3⟩ => ⟨y, h1, z, h2, h3⟩,
      fun ⟨y, h1, z, h2, h3⟩ => ⟨z, ⟨y, h1, h2⟩, h3⟩⟩

/-- Morphisms of families with the same map of index sets and the same relations are equal. -/
theorem hom_ext {f g : X ⟶ Y} (h : f.index = g.index) (h' : ∀ j x b, f.rel j x b ↔ g.rel j x b) :
    f = g :=
  Hom.ext_of_iff h h'

end Family

end ComplementaryLemmas.PartialFamilies
