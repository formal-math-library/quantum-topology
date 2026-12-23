/-
The complex of functions on a set of which one value changes at a time.
-/
import Canon.FurtherTheory.LocalChange
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Mathlib.Data.Fintype.Basic

/-!
# Functions of which one value changes at a time

The functions `ι → β` are structures on the set `ι` of places, and two of them agree outside a set
of places when they have the same values there.  Changing one value at a time gives a complex of
local changes: its cells are the squares of changes at two places and the loops at one place.  It
is simply connected when `ι` is finite, since every function may be made constant place by place.

## Main results

* `FurtherTheory.LocalChangeSanity.placeGraph`, `FurtherTheory.LocalChangeSanity.placeCells`
* `FurtherTheory.LocalChangeSanity.placeGraph_adj_iff`
* `FurtherTheory.LocalChangeSanity.isSimplyConnectedWith_placeCells`
-/

open Set SimpleGraph

namespace FurtherTheory.LocalChangeSanity

/-- A complex is simply connected if walks to one vertex may be chosen so that every edge carries
one to another. -/
theorem isSimplyConnectedWith_of_cone {V : Type*} {G : SimpleGraph V}
    {F : ∀ u, Set (G.Walk u u)} {b : V} (C : ∀ v, G.Walk v b)
    (hC : ∀ u v (h : G.Adj u v), WalkHomotopic F (C u) (.cons h (C v))) :
    G.IsSimplyConnectedWith F := by
  have key : ∀ {u v} (p : G.Walk u v), WalkHomotopic F (C u) (p.append (C v)) := by
    intro u v p
    induction p with
    | nil => exact .refl _
    | cons h p ih => exact (hC _ _ h).trans (ih.cons h)
  refine ⟨connected_iff_exists_forall_reachable _ |>.2 ⟨b, fun v => ⟨(C v).reverse⟩⟩,
    fun u p => ?_⟩
  have h := (key p).append_right (C u).reverse
  rw [← Walk.append_assoc] at h
  have h1 := WalkHomotopic.append_reverse_nil (F := F) (C u)
  have h2 := (h.symm.trans h1)
  have h3 := WalkHomotopic.append_left p h1
  rw [Walk.append_nil] at h3
  exact h3.symm.trans h2

/-- A closed walk with at most one step is trivial. -/
theorem eq_nil_of_length_le {V : Type*} {G : SimpleGraph V} {a : V} (p : G.Walk a a)
    (hp : p.length ≤ 1) : p = .nil := by
  rcases p with _ | ⟨h, _ | ⟨h', p⟩⟩
  · rfl
  · exact (G.irrefl h).elim
  · simp at hp

/-- Two walks with at most one step are equal. -/
theorem eq_of_length_le {V : Type*} {G : SimpleGraph V} {a b : V} (p q : G.Walk a b)
    (hp : p.length ≤ 1) (hq : q.length ≤ 1) : p = q := by
  rcases p with _ | ⟨h, _ | ⟨h', p⟩⟩
  · exact (eq_nil_of_length_le q hq).symm
  · rcases q with _ | ⟨h₁, _ | ⟨h', q⟩⟩
    · exact (G.irrefl h).elim
    · rfl
    · simp at hq
  · simp at hp

/-- A walk with at most one step passes through its ends only. -/
theorem mem_of_length_le {V : Type*} {G : SimpleGraph V} {a b c : V} {p : G.Walk a b}
    (hp : p.length ≤ 1) (hc : c ∈ p.support) : c = a ∨ c = b := by
  rcases p with _ | ⟨h, _ | ⟨h', p⟩⟩
  · simp at hc
    exact .inl hc
  · simpa using hc
  · simp at hp

/-- A walk with at most one step between different vertices is an edge. -/
theorem exists_eq_cons {V : Type*} {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.length ≤ 1) (hab : a ≠ b) : ∃ h : G.Adj a b, p = .cons h .nil := by
  rcases p with _ | ⟨h, _ | ⟨h', p⟩⟩
  · exact (hab rfl).elim
  · exact ⟨h, rfl⟩
  · simp at hp

variable {ι β : Type*}

variable (ι β) in
/-- The functions on `ι`, joined when they differ at one place. -/
abbrev placeGraph : SimpleGraph (Quotient (⊥ : Setoid (ι → β))) :=
  localChangeGraph ⊥ (fun U f g => EqOn f g Uᶜ) (range singleton)

variable (ι β) in
/-- The squares of changes at two places and the loops at one place. -/
abbrev placeCells (a : Quotient (⊥ : Setoid (ι → β))) : Set ((placeGraph ι β).Walk a a) :=
  localChangeCells ⊥ (fun U f g => EqOn f g Uᶜ) (range singleton) (range singleton) a

/-- Two functions are neighbours when they differ at exactly one place. -/
theorem placeGraph_adj_iff {f g : ι → β} :
    (placeGraph ι β).Adj ⟦f⟧ ⟦g⟧ ↔
      ∃! i, f i ≠ g i := by
  have e : ∀ {x y : ι → β}, (⟦x⟧ : Quotient (⊥ : Setoid (ι → β))) = ⟦y⟧ ↔ x = y := Quotient.eq
  simp only [placeGraph, localChangeGraph, fromRel_adj, ne_eq, exists_range_iff, e]
  constructor
  · rintro ⟨hne, h⟩
    have : ∃ i, EqOn f g {i}ᶜ := by
      rcases h with ⟨i, x, y, rfl, rfl, h⟩ | ⟨i, x, y, rfl, rfl, h⟩
      exacts [⟨i, h⟩, ⟨i, h.symm⟩]
    obtain ⟨i, h⟩ := this
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have hi : ∀ j, f j ≠ g j → j = i := fun j hj => by
      by_contra h'
      exact hj (h h')
    exact ⟨j, hj, fun k hk => (hi k hk).trans (hi j hj).symm⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨fun e => hi (congrFun e i), .inl ⟨i, f, g, rfl, rfl, fun j hj => by
      by_contra h'
      exact hj (h j h')⟩⟩

variable {x y x' y' : ι → β} {i j : ι}

/-- Four functions of which the neighbours differ at the places `i` and `j` in turn bound a null
walk. -/
theorem square (hxy : EqOn x y {i}ᶜ) (hxy' : EqOn x' y' {i}ᶜ) (hx : EqOn x x' {j}ᶜ)
    (hy : EqOn y y' {j}ᶜ)
    {l : (placeGraph ι β).Walk ⟦x⟧ ⟦y⟧} {l' : (placeGraph ι β).Walk ⟦x'⟧ ⟦y'⟧}
    {q : (placeGraph ι β).Walk ⟦x⟧ ⟦x'⟧} {q' : (placeGraph ι β).Walk ⟦y⟧ ⟦y'⟧}
    (hl : l.length ≤ 1) (hl' : l'.length ≤ 1) (hq : q.length ≤ 1) (hq' : q'.length ≤ 1) :
    WalkHomotopic (placeCells ι β) (l.append q') (q.append l') := by
  have e : ∀ {x y : ι → β}, (⟦x⟧ : Quotient (⊥ : Setoid (ι → β))) = ⟦y⟧ ↔ x = y := Quotient.eq
  by_cases hij : i = j
  · subst hij
    refine .of_append_reverse_nil (.of_mem (.inr ⟨{i}, ⟨i, rfl⟩,
      ((l.append q').append (q.append l').reverse).support.map Quotient.out, ?_, ?_⟩))
    · have h : ∀ a ∈ ((l.append q').append (q.append l').reverse).support,
          EqOn x a.out {i}ᶜ := by
        intro a ha
        simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at ha
        have : a = ⟦x⟧ ∨ a = ⟦y⟧ ∨ a = ⟦x'⟧ ∨ a = ⟦y'⟧ := by
          rcases ha with (ha | ha) | ha | ha
          · have := mem_of_length_le hl ha; tauto
          · have := mem_of_length_le hq' ha; tauto
          · have := mem_of_length_le hq ha; tauto
          · have := mem_of_length_le hl' ha; tauto
        have out : ∀ z : ι → β, (⟦z⟧ : Quotient (⊥ : Setoid (ι → β))).out = z := fun z =>
          e.1 (Quotient.out_eq _)
        rcases this with rfl | rfl | rfl | rfl <;> rw [out]
        exacts [fun _ _ => rfl, hxy, hx, hx.trans hxy']
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (h a ha).symm.trans (h b hb)
    · rw [List.map_map]
      exact (List.map_id'' (fun a => Quotient.out_eq a) _).symm
  have off : ∀ {x y x' y' : ι → β} {i j : ι}, i ≠ j → EqOn x y {i}ᶜ → EqOn x' y' {i}ᶜ →
      EqOn x x' {j}ᶜ → EqOn y y' {j}ᶜ → x = y → x' = y' := by
    rintro x y x' y' i j hij - hxy' hx hy rfl
    funext k
    by_cases hk : k = i
    · rw [hk, ← hx hij, hy hij]
    · exact hxy' hk
  by_cases h₁ : x = y
  · obtain rfl := off hij hxy hxy' hx hy h₁
    subst h₁
    rw [eq_nil_of_length_le l hl, eq_nil_of_length_le l' hl', eq_of_length_le q q' hq hq']
    simp only [Walk.append_nil, Walk.nil_append]
    exact .refl _
  by_cases h₂ : x = x'
  · obtain rfl := off (Ne.symm hij) hx hy hxy hxy' h₂
    subst h₂
    rw [eq_nil_of_length_le q hq, eq_nil_of_length_le q' hq', eq_of_length_le l l' hl hl']
    simp only [Walk.append_nil, Walk.nil_append]
    exact .refl _
  have h₁' : x' ≠ y' := fun h => h₁ (off hij hxy' hxy hx.symm hy.symm h)
  have h₂' : y ≠ y' := fun h => h₂ (off (Ne.symm hij) hy hx hxy.symm hxy'.symm h)
  obtain ⟨a, rfl⟩ := exists_eq_cons hl (e.not.2 h₁)
  obtain ⟨a', rfl⟩ := exists_eq_cons hl' (e.not.2 h₁')
  obtain ⟨b, rfl⟩ := exists_eq_cons hq (e.not.2 h₂)
  obtain ⟨b', rfl⟩ := exists_eq_cons hq' (e.not.2 h₂')
  exact .of_append_reverse_nil (.of_mem (.inl ⟨x, y, y', x', {i}, {j}, ⟨i, rfl⟩, ⟨j, rfl⟩,
    disjoint_singleton.2 hij, hxy, hxy', hx, hy, by simp⟩))

/-- Property. When one value of a function on a finite set changes at a time, the complex with the
loops at one place as larger cells is simply connected. -/
theorem isSimplyConnectedWith_placeCells [Finite ι] [Nonempty β] :
    IsSimplyConnectedWith (placeCells ι β) := by
  classical
  have e : ∀ {x y : ι → β}, (⟦x⟧ : Quotient (⊥ : Setoid (ι → β))) = ⟦y⟧ ↔ x = y := Quotient.eq
  have := Fintype.ofFinite ι
  let o : β := Classical.arbitrary β
  have edge : ∀ (x y : ι → β) (i : ι), EqOn x y {i}ᶜ →
      ∃ p : (placeGraph ι β).Walk ⟦x⟧ ⟦y⟧, p.length ≤ 1 := by
    intro x y i h
    by_cases hxy : x = y
    · subst hxy
      exact ⟨.nil, by simp⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
      have hi : ∀ k, x k ≠ y k → k = i := fun k hk => by
        by_contra h'
        exact hk (h h')
      exact ⟨.cons (placeGraph_adj_iff.2
        ⟨j, hj, fun k hk => (hi k hk).trans (hi j hj).symm⟩) .nil, by simp⟩
  -- make the values at the places of `s` equal to `o`, one after the other
  have key : ∀ s : Finset ι, ∃ (r : (ι → β) → ι → β)
      (C : ∀ x : ι → β, (placeGraph ι β).Walk ⟦x⟧ ⟦r x⟧),
      (∀ x, ∀ i ∈ s, r x i = o) ∧ (∀ x y j, EqOn x y {j}ᶜ → EqOn (r x) (r y) {j}ᶜ) ∧
      ∀ (x y : ι → β) (j : ι), EqOn x y {j}ᶜ → ∀ (p : (placeGraph ι β).Walk ⟦x⟧ ⟦y⟧)
        (q : (placeGraph ι β).Walk ⟦r x⟧ ⟦r y⟧), p.length ≤ 1 → q.length ≤ 1 →
        WalkHomotopic (placeCells ι β) ((C x).append q) (p.append (C y)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨id, fun x => .nil, by simp, fun x y j h => h, fun x y j h p q hp hq => ?_⟩
      rw [eq_of_length_le p q hp hq, Walk.append_nil, Walk.nil_append]
      exact .refl _
    | insert i s hi ih =>
      obtain ⟨r, C, h₁, h₂, h₃⟩ := ih
      have hu : ∀ x : ι → β, EqOn x (Function.update x i o) {i}ᶜ := fun x k hk =>
        (Function.update_of_ne hk _ _).symm
      choose l hl using fun x => edge (r x) (Function.update (r x) i o) i (hu _)
      refine ⟨fun x => Function.update (r x) i o, fun x => (C x).append (l x), ?_, ?_, ?_⟩
      · intro x k hk
        by_cases h : k = i
        · simp [h]
        · refine (Function.update_of_ne h _ _).trans ?_
          exact h₁ x k ((Finset.mem_insert.1 hk).resolve_left h)
      · intro x y j h k hk
        by_cases h' : k = i
        · simp [h']
        · simp only [Function.update_of_ne h']
          exact h₂ x y j h hk
      · intro x y j h p q hp hq
        obtain ⟨q', hq'⟩ := edge (r x) (r y) j (h₂ x y j h)
        have a := h₃ x y j h p q' hp hq'
        have b := square (i := i) (hu (r x)) (hu (r y)) (h₂ x y j h) (fun k hk => by
          by_cases h' : k = i
          · simp [h']
          · simp only [Function.update_of_ne h']
            exact h₂ x y j h hk) (hl x) (hl y) hq' hq
        have b' := b.append_left (C x)
        have a' := a.append_right (l y)
        simp only [← Walk.append_assoc] at a' b' ⊢
        exact b'.trans a'
  obtain ⟨r, C, h₁, h₂, h₃⟩ := key Finset.univ
  have hr : ∀ x, r x = fun _ => o := fun x => funext fun i => h₁ x i (Finset.mem_univ i)
  obtain rfl : r = fun _ _ => o := funext hr
  refine isSimplyConnectedWith_of_cone (b := ⟦fun _ => o⟧)
    (fun a => (C a.out).copy (Quotient.out_eq a) rfl) ?_
  intro u v h
  induction u, v using Quotient.ind₂ with | _ x y
  have hC : ∀ z : ι → β, (C (⟦z⟧ : Quotient (⊥ : Setoid (ι → β))).out).copy (Quotient.out_eq _) rfl
      = C z := by
    have : ∀ z w : ι → β, w = z → ∀ h, (C w).copy h rfl = C z := by
      rintro z _ rfl h
      rfl
    exact fun z => this _ _ (e.1 (Quotient.out_eq _)) _
  rw [hC, hC]
  obtain ⟨j, -, hj⟩ := placeGraph_adj_iff.1 h
  have := h₃ x y j (fun k hk => by_contra fun h' => hk (hj k h')) (.cons h .nil) .nil (by simp)
    (by simp)
  simpa using this

end FurtherTheory.LocalChangeSanity
