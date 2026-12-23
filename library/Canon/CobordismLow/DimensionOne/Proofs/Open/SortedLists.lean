import Canon.CobordismLow.DimensionOne.Proofs.Lists.Family
import Mathlib.Data.List.Sort

/-!
# Families of lists from a precedence of crossings

The crossings of an open bordism come with the relation of coming earlier on the same component.
Its classes, sorted, are lists, and together they form a family.  When labels and levels change, the
new precedence is the lexicographic one, cut where it meets an outer slab, and the family of the
new precedence is the image of the family.

## Main definitions

* `Lists.IsPrecedence`: the axioms of the precedence of crossings.
* `Lists.IsPrecedence.family`: the family of a precedence.
* `Lists.LexBefore`: the lexicographic relation of new crossings over old ones.

## Main results

* `Lists.IsPrecedence.family_eq_pull`: the family of a new precedence is the image of the family.
-/

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {m m' k k' : ℕ}

/-! ### Cut lists -/

/-- A part of a cut list is a segment of the list. -/
theorem exists_append_of_mem_cutAfter {P : α → Bool} {l c : List α} (h : c ∈ cutAfter P l) :
    ∃ u w, l = u ++ c ++ w := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem h
  refine ⟨s.flatten, t.flatten, ?_⟩
  have := flatten_cutAfter P l
  rw [hst] at this
  simp [← this]

/-- A list whose only marked entry is its last is not cut. -/
theorem cutAfter_eq_singleton {P : α → Bool} {u : List α} {x : α}
    (h : ∀ y ∈ u, P y = false) (hx : P x = true) : cutAfter P (u ++ [x]) = [u ++ [x]] := by
  induction u with
  | nil => simp [cutAfter, hx]
  | cons y u ih =>
    simp only [List.cons_append, cutAfter, h y (List.mem_cons_self ..), Bool.false_eq_true,
      if_false, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]

/-- Only the last crossing of a component leads to an outer slab. -/
theorem IsList.exists_last {l : List (Crossing k α)} (h : IsList l) :
    ∃ u e, l = u ++ [e] ∧ IsEnd k e.1.out ∧ ∀ x ∈ u, ¬ IsEnd k x.1.out := by
  have hne := h.ne_nil
  obtain ⟨⟨a, b, -, hb, hw⟩, hs⟩ := h
  obtain ⟨u, e, rfl⟩ : ∃ u e, l = u ++ [e] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have he : e.1.out = b := by simpa using hw.out_getLast (by simp)
  refine ⟨u, e, rfl, he ▸ hb, fun x hx hxe => ?_⟩
  obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hx
  simp only [split] at hs
  rw [show u₁ ++ x :: u₂ ++ [e] = u₁ ++ [x] ++ (u₂ ++ [e]) by simp,
    cutAfter_append (by simpa using hxe)] at hs
  have hlen := congrArg List.length hs
  simp only [List.length_append, List.length_singleton] at hlen
  have h₁ : cutAfter (fun p : Crossing k α => decide (IsEnd k p.1.out)) (u₁ ++ [x]) ≠ [] :=
    fun e' => by
      have := flatten_cutAfter (fun p : Crossing k α => decide (IsEnd k p.1.out)) (u₁ ++ [x])
      simp [e'] at this
  have h₂ : cutAfter (fun p : Crossing k α => decide (IsEnd k p.1.out)) (u₂ ++ [e]) ≠ [] :=
    fun e' => by
      have := flatten_cutAfter (fun p : Crossing k α => decide (IsEnd k p.1.out)) (u₂ ++ [e])
      simp [e'] at this
  have := List.length_pos_iff.2 h₁
  have := List.length_pos_iff.2 h₂
  omega

/-- The first crossing of a component comes from an outer slab. -/
theorem IsList.isEnd_inn_head {p : Crossing k α} {l : List (Crossing k α)}
    (h : IsList (p :: l)) : IsEnd k p.1.inn := by
  obtain ⟨⟨a, b, ha, -, hw⟩, -⟩ := h
  exact (walk_cons.1 hw).1 ▸ ha

/-! ### The family of a precedence -/

/-- The precedence of the crossings of an open bordism: a strict order of finitely many crossings
of distinct sites, linear on each component, each of whose steps keeps the slab and whose ends
are the crossings at the outer slabs. -/
structure IsPrecedence (P : Finset (Pt k)) (lab : Pt k → Option (Fin m))
    (r : Pt k → Pt k → Prop) : Prop where
  /-- Only points of the set are related. -/
  mem : ∀ {p q}, r p q → p ∈ P ∧ q ∈ P
  /-- The sites of the points are distinct. -/
  injOn_site : Set.InjOn site (P : Set (Pt k))
  /-- Each point has a label. -/
  isSome_label : ∀ p ∈ P, (lab p).isSome
  /-- No point precedes itself. -/
  irrefl : ∀ p, ¬ r p p
  /-- Precedence is transitive. -/
  trans : ∀ {p q s}, r p q → r q s → r p s
  /-- Related points have the same label. -/
  label_eq : ∀ {p q}, r p q → lab p = lab q
  /-- The points after a given one are linearly ordered. -/
  linear_after : ∀ {p q s}, r p q → r p s → q = s ∨ r q s ∨ r s q
  /-- The points before a given one are linearly ordered. -/
  linear_before : ∀ {p q s}, r q p → r s p → q = s ∨ r q s ∨ r s q
  /-- Successive points match: one comes in where the other goes out. -/
  step : ∀ {p q}, r p q → (∀ x, ¬ (r p x ∧ r x q)) → q.1.inn = p.1.out
  /-- A point has a successor unless it goes out at an end. -/
  exists_after_iff : ∀ p ∈ P, (∃ q, r p q) ↔ ¬ IsEnd k p.1.out
  /-- A point has a predecessor unless it comes in at an end. -/
  exists_before_iff : ∀ p ∈ P, (∃ q, r q p) ↔ ¬ IsEnd k p.1.inn

variable {P : Finset (Pt k)} {lab : Pt k → Option (Fin m)} {r : Pt k → Pt k → Prop}

/-- A sorted class of comparable crossings. -/
def IsClass (P : Finset (Pt k)) (r : Pt k → Pt k → Prop) (l : List (Pt k)) : Prop :=
  l ≠ [] ∧ (∀ p ∈ l, p ∈ P) ∧ l.Pairwise r ∧ ∀ p ∈ l, ∀ q, r p q ∨ r q p → q ∈ l

namespace IsPrecedence

variable (h : IsPrecedence P lab r)

include h

/-- The precedence is asymmetric. -/
theorem asymm {p q : Pt k} (hpq : r p q) : ¬ r q p := fun hqp => h.irrefl p (h.trans hpq hqp)

omit h in
/-- Crossings of one class are equal or comparable. -/
theorem comparable {l : List (Pt k)} (hl : IsClass P r l) {p q : Pt k} (hp : p ∈ l) (hq : q ∈ l) :
    p = q ∨ r p q ∨ r q p := by
  by_cases e : p = q
  · exact Or.inl e
  have : Std.Symm fun a b => r a b ∨ r b a := ⟨fun _ _ hab => hab.symm⟩
  exact Or.inr <| List.Pairwise.forall (R := fun a b => r a b ∨ r b a)
    (hl.2.2.1.imp fun hab => Or.inl hab) hp hq e

/-- Classes with a common crossing are equal. -/
theorem isClass_unique {l l' : List (Pt k)} (hl : IsClass P r l) (hl' : IsClass P r l')
    {p : Pt k} (hp : p ∈ l) (hp' : p ∈ l') : l = l' := by
  have hnd : ∀ {c : List (Pt k)}, IsClass P r c → c.Nodup := fun hc =>
    hc.2.2.1.imp fun {a b} (hab : r a b) (e : a = b) => h.irrefl b (e ▸ hab)
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hba (h.asymm hab)) hl.2.2.1
    hl'.2.2.1 ((List.perm_ext_iff_of_nodup (hnd hl) (hnd hl')).2 fun q =>
        ⟨fun hq => ?_, fun hq => ?_⟩)
  · rcases IsPrecedence.comparable hl hp hq with rfl | hr
    · exact hp'
    · exact hl'.2.2.2 p hp' q hr
  · rcases IsPrecedence.comparable hl' hp' hq with rfl | hr
    · exact hp
    · exact hl.2.2.2 p hp q hr

/-- Each crossing lies in a class. -/
theorem exists_isClass {p : Pt k} (hp : p ∈ P) : ∃ l, IsClass P r l ∧ p ∈ l := by
  classical
  let S := P.filter fun q => q = p ∨ r p q ∨ r q p
  let rk : Pt k → ℕ := fun q => (P.filter fun x => r x q).card
  have hrk : ∀ {x y}, r x y → rk x < rk y := fun {x y} hxy =>
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun z hz => by
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, h.trans hz.2 hxy⟩).2
      ⟨x, by simp [(h.mem hxy).1, hxy], by simp [h.irrefl x]⟩
  have hclosed : ∀ x ∈ S, ∀ q, r x q ∨ r q x → q ∈ S := by
    intro x hx q hq
    simp only [S, Finset.mem_filter] at hx ⊢
    refine ⟨hq.elim (fun e => (h.mem e).2) fun e => (h.mem e).1, ?_⟩
    rcases hx.2 with rfl | hx | hx <;> rcases hq with hq | hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr hq)
    · exact Or.inr (Or.inl (h.trans hx hq))
    · rcases h.linear_before hx hq with e | e | e
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    · rcases h.linear_after hx hq with e | e | e
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inr (h.trans hq hx))
  have hcomp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x y ∨ r y x := by
    intro x hx y hy hne
    simp only [S, Finset.mem_filter] at hx hy
    rcases hx.2 with rfl | hx | hx <;> rcases hy.2 with rfl | hy | hy
    · exact absurd rfl hne
    · exact Or.inl hy
    · exact Or.inr hy
    · exact Or.inr hx
    · exact (h.linear_after hx hy).resolve_left hne
    · exact Or.inr (h.trans hy hx)
    · exact Or.inl hx
    · exact Or.inl (h.trans hx hy)
    · exact (h.linear_before hx hy).resolve_left hne
  let l := S.toList.mergeSort fun x y => decide (rk x ≤ rk y)
  have hmem : ∀ {x}, x ∈ l ↔ x ∈ S := fun {x} => by
    rw [List.mem_mergeSort, Finset.mem_toList]
  have hsorted : l.Pairwise fun x y => decide (rk x ≤ rk y) = true :=
    List.pairwise_mergeSort (fun a b c => by simp only [decide_eq_true_eq]; exact le_trans)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
  have hpS : p ∈ S := by simp [S, hp]
  refine ⟨l, ⟨List.ne_nil_of_mem (hmem.2 hpS),
    fun x hx => (Finset.mem_filter.1 (hmem.1 hx)).1, ?_,
    fun x hx q hq => hmem.2 (hclosed x (hmem.1 hx) q hq)⟩, hmem.2 hpS⟩
  have hnd : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 S.nodup_toList
  refine (hsorted.and hnd).imp_of_mem fun {x y} hx hy hxy => ?_
  exact (hcomp x (hmem.1 hx) y (hmem.1 hy) hxy.2).resolve_right fun hyx =>
    (hrk hyx).not_ge (of_decide_eq_true hxy.1)

/-- A class is a component. -/
theorem isList {l : List (Pt k)} (hl : IsClass P r l) : IsList l := by
  have walk : ∀ (w : List (Pt k)) (u : List (Pt k)) (x : Pt k), l = u ++ x :: w →
      Walk x.1.inn (x :: w) ((x :: w).getLast (by simp)).1.out := by
    intro w
    induction w with
    | nil => intro u x _; simp
    | cons y w ih =>
      intro u x e
      have hxy : y.1.inn = x.1.out := by
        have hpw := hl.2.2.1
        rw [e, List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hpw
        obtain ⟨-, ⟨hx', hy', -⟩, hu⟩ := hpw
        refine h.step (hx' y (List.mem_cons_self ..)) fun z ⟨hxz, hzy⟩ => ?_
        have hz : z ∈ l := hl.2.2.2 x (by simp [e]) z (Or.inl hxz)
        rw [e] at hz
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | rfl | hz
        · exact h.asymm hxz (hu z hz x (List.mem_cons_self ..))
        · exact h.irrefl _ hxz
        · exact h.irrefl _ hzy
        · exact h.asymm hzy (hy' z hz)
      refine ⟨rfl, ?_⟩
      rw [List.getLast_cons (by simp)]
      have := ih (u ++ [x]) y (by simp [e])
      rwa [hxy] at this
  obtain ⟨x, w, rfl⟩ : ∃ x w, l = x :: w := by
    cases l with
    | nil => exact absurd rfl hl.1
    | cons x w => exact ⟨x, w, rfl⟩
  have hhead : IsEnd k x.1.inn := by
    by_contra hne
    obtain ⟨q, hq⟩ := (h.exists_before_iff x (hl.2.1 _ (List.mem_cons_self ..))).2 hne
    rcases List.mem_cons.1 (hl.2.2.2 x (List.mem_cons_self ..) q (Or.inr hq)) with rfl | hqw
    · exact h.irrefl _ hq
    · exact h.asymm hq ((List.pairwise_cons.1 hl.2.2.1).1 q hqw)
  obtain ⟨u, e, he⟩ : ∃ u e, x :: w = u ++ [e] :=
    ⟨_, _, (List.dropLast_append_getLast (by simp)).symm⟩
  have hlast : IsEnd k e.1.out := by
    by_contra hne
    obtain ⟨q, hq⟩ := (h.exists_after_iff e (hl.2.1 _ (by simp [he]))).2 hne
    have hq' := hl.2.2.2 e (by simp [he]) q (Or.inl hq)
    have hpw := hl.2.2.1
    rw [he, List.pairwise_append] at hpw
    rw [he, List.mem_append, List.mem_singleton] at hq'
    rcases hq' with hq' | rfl
    · exact h.asymm hq (hpw.2.2 q hq' e (List.mem_singleton_self e))
    · exact h.irrefl _ hq
  refine ⟨⟨x.1.inn, e.1.out, hhead, hlast, ?_⟩, ?_⟩
  · have := walk w [] x rfl
    simp only [he, List.getLast_append_of_ne_nil, List.getLast_singleton, ne_eq,
      List.cons_ne_self, not_false_eq_true] at this ⊢
    simpa [List.getLast_append] using this
  · rw [he]
    refine cutAfter_eq_singleton (fun y hy => ?_) (decide_eq_true hlast)
    have hpw := hl.2.2.1
    rw [he, List.pairwise_append] at hpw
    exact decide_eq_false ((h.exists_after_iff y (hl.2.1 _ (by simp [he, hy]))).1
      ⟨e, hpw.2.2 y hy e (List.mem_singleton_self e)⟩)

open scoped Classical in
/-- The family of a precedence: its sorted classes. -/
noncomputable def family : Family m k where
  lists β := (P.filter fun p => lab p = some β).attach.image fun p =>
    (h.exists_isClass (Finset.mem_filter.1 p.2).1).choose
  isList β l hl := by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hl
    exact h.isList (h.exists_isClass (Finset.mem_filter.1 p.2).1).choose_spec.1
  nodup β l hl := by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hl
    have hc := (h.exists_isClass (Finset.mem_filter.1 p.2).1).choose_spec.1
    exact List.Nodup.map_on (fun x hx y hy e => h.injOn_site (hc.2.1 x hx) (hc.2.1 y hy) e)
      (hc.2.2.1.imp fun {a b} (hab : r a b) (e : a = b) => h.irrefl b (e ▸ hab))
  eq_of_site β β' l hl l' hl' p hp q hq e := by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl'
    have hc := (h.exists_isClass (Finset.mem_filter.1 a.2).1).choose_spec
    have hc' := (h.exists_isClass (Finset.mem_filter.1 b.2).1).choose_spec
    obtain rfl := h.injOn_site (hc.1.2.1 p hp) (hc'.1.2.1 q hq) e
    have hll := h.isClass_unique hc.1 hc'.1 hp hq
    refine ⟨Option.some.inj ?_, hll⟩
    rw [← (Finset.mem_filter.1 a.2).2, ← (Finset.mem_filter.1 b.2).2]
    rcases IsPrecedence.comparable hc'.1 (hll ▸ hc.2) hc'.2 with e | e | e
    · rw [e]
    · exact h.label_eq e
    · exact (h.label_eq e).symm

/-- The components of the family are the classes, with the label of their crossings. -/
theorem mem_lists_family {β : Fin m} {l : List (Pt k)} :
    l ∈ h.family.lists β ↔ IsClass P r l ∧ ∀ p ∈ l, lab p = some β := by
  classical
  simp only [family, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hc, hpl⟩ := (h.exists_isClass hp.1).choose_spec
    refine ⟨hc, fun q hq => ?_⟩
    rcases IsPrecedence.comparable hc hpl hq with e | e | e
    · exact e ▸ hp.2
    · exact (h.label_eq e).symm.trans hp.2
    · exact (h.label_eq e).trans hp.2
  · rintro ⟨hc, hl⟩
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hc.1
    refine ⟨p, ⟨hc.2.1 p hp, hl p hp⟩, ?_⟩
    obtain ⟨hc', hp'⟩ := (h.exists_isClass (hc.2.1 p hp)).choose_spec
    exact h.isClass_unique hc' hc hp' hp

/-- The crossings of the family are all crossings of the precedence. -/
theorem mem_points_family {p : Pt k} : p ∈ h.family.points ↔ p ∈ P := by
  constructor
  · rintro ⟨β, l, hl, hp⟩
    exact (h.mem_lists_family.1 hl).1.2.1 p hp
  · intro hp
    obtain ⟨l, hl, hpl⟩ := h.exists_isClass hp
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 (h.isSome_label p hp)
    refine ⟨β, l, h.mem_lists_family.2 ⟨hl, fun q hq => ?_⟩, hpl⟩
    rcases IsPrecedence.comparable hl hpl hq with e | e | e
    · exact e ▸ hβ
    · exact (h.label_eq e).symm.trans hβ
    · exact (h.label_eq e).trans hβ

/-- Each crossing is the first of its class or follows the first. -/
theorem exists_first {p : Pt k} (hp : p ∈ P) :
    ∃ f ∈ P, (∀ q, ¬ r q f) ∧ (f = p ∨ r f p) := by
  obtain ⟨l, hl, hpl⟩ := h.exists_isClass hp
  obtain ⟨f, w, rfl⟩ : ∃ f w, l = f :: w := by
    cases l with
    | nil => exact absurd rfl hl.1
    | cons f w => exact ⟨f, w, rfl⟩
  refine ⟨f, hl.2.1 f (List.mem_cons_self ..), fun q hq => ?_, ?_⟩
  · rcases List.mem_cons.1 (hl.2.2.2 f (List.mem_cons_self ..) q (Or.inr hq)) with rfl | hqw
    · exact h.irrefl _ hq
    · exact h.asymm hq ((List.pairwise_cons.1 hl.2.2.1).1 q hqw)
  · rcases List.mem_cons.1 hpl with rfl | hpw
    · exact Or.inl rfl
    · exact Or.inr ((List.pairwise_cons.1 hl.2.2.1).1 p hpw)

/-- A precedence contained in another on the same crossings is equal to it: two crossings of one
class of the larger start from the same first crossing, as no class has two. -/
theorem eq_of_le {lab' : Pt k → Option (Fin m)} {r' : Pt k → Pt k → Prop}
    (h' : IsPrecedence P lab' r') (hle : ∀ p q, r p q → r' p q) {p q : Pt k} :
    r p q ↔ r' p q := by
  refine ⟨hle p q, fun hpq => ?_⟩
  obtain ⟨f, hf, hf₀, hfp⟩ := h.exists_first (h'.mem hpq).1
  obtain ⟨f', hf', hf₀', hfq⟩ := h.exists_first (h'.mem hpq).2
  have hstart : ∀ {x}, x ∈ P → (∀ y, ¬ r y x) → ∀ y, ¬ r' y x := fun {x} hx hx₀ y hy =>
    (h'.exists_before_iff x hx).1 ⟨y, hy⟩ (not_not.1 fun hne =>
      (h.exists_before_iff x hx).2 hne |>.elim fun z hz => hx₀ z hz)
  have hne : p ≠ q := fun e => h'.irrefl p (e ▸ hpq)
  have hfq₁ : r' f q := hfp.elim (fun e => e ▸ hpq) fun e => h'.trans (hle _ _ e) hpq
  obtain rfl : f = f' := by
    rcases hfq with rfl | hfq
    · exact absurd hfq₁ (hstart hf' hf₀' f)
    · rcases h'.linear_before hfq₁ (hle _ _ hfq) with e | e | e
      · exact e
      · exact absurd e (hstart hf' hf₀' f)
      · exact absurd e (hstart hf hf₀ f')
  rcases hfp with rfl | hfp
  · exact hfq.resolve_left hne
  rcases hfq with rfl | hfq
  · exact absurd hfq₁ (h'.irrefl f)
  rcases h.linear_after hfp hfq with e | e | e
  · exact absurd e hne
  · exact e
  · exact absurd (hle _ _ e) (h'.asymm hpq)

/-- A precedence carried back along a bijection of crossings keeping levels, signs and labels. -/
theorem comap {P' : Finset (Pt k)} {lab' : Pt k → Option (Fin m)} {e e' : Pt k → Pt k}
    (hinj : Set.InjOn site (P' : Set (Pt k))) (he : ∀ p ∈ P', e p ∈ P)
    (he' : ∀ p ∈ P, e' p ∈ P') (hl : ∀ p ∈ P', e' (e p) = p) (hr : ∀ p ∈ P, e (e' p) = p)
    (hmark : ∀ p ∈ P', (e p).1 = p.1) (hlab : ∀ p ∈ P', lab (e p) = lab' p) :
    IsPrecedence P' lab' fun p q => p ∈ P' ∧ q ∈ P' ∧ r (e p) (e q) where
  mem hpq := ⟨hpq.1, hpq.2.1⟩
  injOn_site := hinj
  isSome_label p hp := hlab p hp ▸ h.isSome_label _ (he p hp)
  irrefl p hp := h.irrefl _ hp.2.2
  trans h₁ h₂ := ⟨h₁.1, h₂.2.1, h.trans h₁.2.2 h₂.2.2⟩
  label_eq {p q} hpq := by rw [← hlab p hpq.1, ← hlab q hpq.2.1]; exact h.label_eq hpq.2.2
  linear_after {p q s} h₁ h₂ := by
    rcases h.linear_after h₁.2.2 h₂.2.2 with e₀ | e₀ | e₀
    · exact Or.inl (by rw [← hl q h₁.2.1, e₀, hl s h₂.2.1])
    · exact Or.inr (Or.inl ⟨h₁.2.1, h₂.2.1, e₀⟩)
    · exact Or.inr (Or.inr ⟨h₂.2.1, h₁.2.1, e₀⟩)
  linear_before {p q s} h₁ h₂ := by
    rcases h.linear_before h₁.2.2 h₂.2.2 with e₀ | e₀ | e₀
    · exact Or.inl (by rw [← hl q h₁.1, e₀, hl s h₂.1])
    · exact Or.inr (Or.inl ⟨h₁.1, h₂.1, e₀⟩)
    · exact Or.inr (Or.inr ⟨h₂.1, h₁.1, e₀⟩)
  step {p q} hpq hno := by
    rw [← hmark p hpq.1, ← hmark q hpq.2.1]
    refine h.step hpq.2.2 fun x hx => hno (e' x) ?_
    have hx' := (h.mem hx.1).2
    exact ⟨⟨hpq.1, he' x hx', by rw [hr x hx']; exact hx.1⟩,
      he' x hx', hpq.2.1, by rw [hr x hx']; exact hx.2⟩
  exists_after_iff p hp := by
    rw [← hmark p hp, ← h.exists_after_iff _ (he p hp)]
    exact ⟨fun ⟨q, hq⟩ => ⟨e q, hq.2.2⟩, fun ⟨q, hq⟩ =>
      ⟨e' q, hp, he' q (h.mem hq).2, by rw [hr q (h.mem hq).2]; exact hq⟩⟩
  exists_before_iff p hp := by
    rw [← hmark p hp, ← h.exists_before_iff _ (he p hp)]
    exact ⟨fun ⟨q, hq⟩ => ⟨e q, hq.2.2⟩, fun ⟨q, hq⟩ =>
      ⟨e' q, he' q (h.mem hq).1, hp, by rw [hr q (h.mem hq).1]; exact hq⟩⟩

end IsPrecedence

/-! ### Changing labels and levels -/

variable (θ : Fin (k' + 1) →o Fin (k + 1))

/-- The old crossing under a new one. -/
def oldCrossing (p : Pt k') : Pt k := ((θ p.1.1, p.1.2), p.2)

/-- A new crossing comes earlier than another: its old crossing does, or both lie over one and
the levels change in the direction of the sign. -/
def LexBefore (r : Pt k → Pt k → Prop) (p q : Pt k') : Prop :=
  r (oldCrossing θ p) (oldCrossing θ q) ∨
    (oldCrossing θ p = oldCrossing θ q ∧ if p.1.2 then p.1.1 < q.1.1 else q.1.1 < p.1.1)

variable {θ}

/-- A straight walk goes through all the levels between its ends in its direction. -/
theorem mem_straight_of_between {u v : ℕ} {j : Mark k}
    (h : if j.2 then u ≤ j.1 ∧ (j.1 : ℕ) < v else v ≤ j.1 ∧ (j.1 : ℕ) < u) :
    j ∈ straight k u v := by
  obtain ⟨i, b⟩ := j
  cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at h <;> rw [straight]
  · rw [if_neg (by omega), List.mem_reverse, List.mem_map]
    exact ⟨i, List.mem_range'_1.2 (by omega),
      Prod.ext (Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt i.2])) rfl⟩
  · rw [if_pos (by omega), List.mem_map]
    exact ⟨i, List.mem_range'_1.2 (by omega),
      Prod.ext (Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt i.2])) rfl⟩

/-- A straight walk is ordered in its direction. -/
theorem pairwise_straight {u v : ℕ} (hu : u ≤ k + 1) (hv : v ≤ k + 1) :
    (straight k u v).Pairwise fun i j => if i.2 then i.1 < j.1 else j.1 < i.1 := by
  rw [straight]
  split_ifs with huv
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range' (step := 1) (pos := Nat.one_pos)).imp_of_mem fun {i j} hi
        hj hij => ?_
    rw [List.mem_range'_1] at hi hj
    simp [Fin.lt_def, Fin.ofNat, Nat.mod_eq_of_lt (show i < k + 1 by omega),
      Nat.mod_eq_of_lt (show j < k + 1 by omega), hij]
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine (List.pairwise_lt_range' (step := 1) (pos := Nat.one_pos)).imp_of_mem fun {i j} hi
        hj hij => ?_
    rw [List.mem_range'_1] at hi hj
    simp [Fin.lt_def, Fin.ofNat, Nat.mod_eq_of_lt (show i < k + 1 by omega),
      Nat.mod_eq_of_lt (show j < k + 1 by omega), hij]

/-- The crossings seen by new levels are those over crossings of the list. -/
theorem mem_pullSeq_iff {l : List (Pt k)} {q : Pt k'} :
    q ∈ pullSeq θ l ↔ oldCrossing θ q ∈ l := by
  refine ⟨exists_of_mem_pullSeq, fun h => List.mem_flatMap.2 ⟨_, h, List.mem_map.2 ⟨q.1, ?_, rfl⟩⟩⟩
  refine mem_straight_of_between ?_
  obtain ⟨⟨i, b⟩, x⟩ := q
  cases b <;>
    simp [oldCrossing, Mark.inn, Mark.out, ← not_lt, lt_slabMap_iff]

/-- The crossings seen by new levels come in the lexicographic order. -/
theorem pairwise_pullSeq {r : Pt k → Pt k → Prop} {l : List (Pt k)} (hl : l.Pairwise r) :
    (pullSeq θ l).Pairwise (LexBefore θ r) := by
  have hold : ∀ {p : Pt k} {x : Pt k'}, x ∈ runCrossing θ p → oldCrossing θ x = p :=
      fun {p x} hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h₁, h₂⟩ := mem_run hi
    exact Prod.ext (Prod.ext h₁ h₂) rfl
  rw [pullSeq, List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, hl.imp fun {p p'} hpp x hx y hy => Or.inl ?_⟩
  · rw [runCrossing, List.pairwise_map]
    refine (pairwise_straight (slabMap_le θ _) (slabMap_le θ _)).imp_of_mem fun {i j} hi hj hij =>
      Or.inr ⟨?_, hij⟩
    rw [hold (List.mem_map.2 ⟨i, hi, rfl⟩), hold (List.mem_map.2 ⟨j, hj, rfl⟩)]
  · rwa [hold hx, hold hy]

namespace IsPrecedence

variable (h : IsPrecedence P lab r)

include h

/-- The lexicographic relation is asymmetric. -/
theorem lexBefore_asymm {p q : Pt k'} (hpq : LexBefore θ r p q) : ¬ LexBefore θ r q p := by
  rintro hqp
  rcases hpq with hpq | ⟨e, hpq⟩ <;> rcases hqp with hqp | ⟨e', hqp⟩
  · exact h.asymm hpq hqp
  · exact h.irrefl _ (e' ▸ hpq)
  · exact h.irrefl _ (e ▸ hqp)
  · have hs : p.1.2 = q.1.2 := congrArg (fun x => x.1.2) e
    rw [← hs] at hqp
    cases hb : p.1.2 <;> simp only [hb, if_true, Bool.false_eq_true, if_false] at hpq hqp <;>
      exact lt_asymm hpq hqp

omit h in
/-- Crossings comparable to those seen from a component are seen from it. -/
theorem mem_pullSeq_of_lexBefore {l : List (Pt k)} (hl : IsClass P r l) {p x : Pt k'}
    (hp : p ∈ pullSeq θ l) (hx : LexBefore θ r p x ∨ LexBefore θ r x p) : x ∈ pullSeq θ l := by
  refine mem_pullSeq_iff.2 ?_
  have hp' := mem_pullSeq_iff.1 hp
  rcases hx with (hx | hx) | (hx | hx)
  · exact hl.2.2.2 _ hp' _ (Or.inl hx)
  · exact hx.1 ▸ hp'
  · exact hl.2.2.2 _ hp' _ (Or.inr hx)
  · exact hx.1.symm ▸ hp'

/-- The pieces of a component are components of the new precedence. -/
theorem mem_lists_family_of_mem_pieces {φ : Fin m → Option (Fin m')} {P' : Finset (Pt k')}
    {lab' : Pt k' → Option (Fin m')} {r' : Pt k' → Pt k' → Prop} (h' : IsPrecedence P' lab' r')
    (hP : ∀ p, p ∈ P' ↔ oldCrossing θ p ∈ P ∧ ((lab (oldCrossing θ p)).bind φ).isSome)
    (hlab : ∀ p ∈ P', lab' p = (lab (oldCrossing θ p)).bind φ)
    (hr : ∀ p ∈ P', ∀ q ∈ P', r' p q ↔ LexBefore θ r p q ∧
      ∀ x ∈ P', x = p ∨ LexBefore θ r p x → LexBefore θ r x q → ¬ IsEnd k' x.1.out)
    {β : Fin m} {β' : Fin m'} (hβ : φ β = some β') {l : List (Pt k)} (hl : l ∈ h.family.lists β)
    {c : List (Pt k')} (hc : c ∈ pieces θ l) : c ∈ h'.family.lists β' := by
  obtain ⟨hl, hlβ⟩ := h.mem_lists_family.1 hl
  have hL : ∀ {x}, x ∈ pullSeq θ l → x ∈ P' := fun {x} hx => by
    have hx' := mem_pullSeq_iff.1 hx
    exact (hP x).2 ⟨hl.2.1 _ hx', by rw [hlβ _ hx', Option.bind_some, hβ]; rfl⟩
  obtain ⟨u, w, huw⟩ : ∃ u w, pullSeq θ l = u ++ c ++ w := exists_append_of_mem_cutAfter hc
  have hpw := pairwise_pullSeq (θ := θ) hl.2.2.1
  rw [huw, List.pairwise_append, List.pairwise_append] at hpw
  obtain ⟨⟨-, hcc, huc⟩, -, hcw⟩ := hpw
  have hlist := isList_of_mem_pieces (h.isList hl) hc
  obtain ⟨c₁, e, rfl, he, hc₁⟩ := hlist.exists_last
  have hsub : ∀ {x}, x ∈ c₁ ++ [e] → x ∈ pullSeq θ l := fun {x} hx => by
    rw [huw]; simp only [List.mem_append] at hx ⊢; exact Or.inl (Or.inr hx)
  -- crossings comparable to those of the component come from the component
  have hclosed : ∀ {p x}, p ∈ c₁ ++ [e] → LexBefore θ r p x ∨ LexBefore θ r x p →
      x ∈ pullSeq θ l := fun hp => mem_pullSeq_of_lexBefore hl (hsub hp)
  have hpair : (c₁ ++ [e]).Pairwise r' := by
    refine hcc.imp_of_mem fun {p q} hp hq hpq =>
      (hr p (hL (hsub hp)) q (hL (hsub hq))).2 ⟨hpq, fun x _ hpx hxq => ?_⟩
    have hxc : x ∈ c₁ ++ [e] := by
      rcases hpx with rfl | hpx
      · exact hp
      have hx := hclosed hp (Or.inl hpx)
      rw [huw, List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact absurd hpx (h.lexBefore_asymm (huc x hx p hp))
      · exact hx
      · exact absurd hxq (h.lexBefore_asymm (hcw q (List.mem_append_right u hq) x hx))
    rcases List.mem_append.1 hxc with hx | hx
    · exact hc₁ x hx
    · obtain rfl := List.mem_singleton.1 hx
      rcases List.mem_append.1 hq with hq' | hq'
      · exact absurd hxq (h.lexBefore_asymm
          ((List.pairwise_append.1 hcc).2.2 q hq' x (List.mem_singleton_self x)))
      · obtain rfl := List.mem_singleton.1 hq'
        exact absurd hxq (h.lexBefore_asymm hxq)
  obtain ⟨f, rest, hf⟩ : ∃ f rest, c₁ ++ [e] = f :: rest := by
    cases c₁ <;> exact ⟨_, _, rfl⟩
  have hfirst : ∀ q, ¬ r' q f := fun q hq =>
    ((h'.exists_before_iff f (hL (hsub (by rw [hf]; exact List.mem_cons_self ..)))).1 ⟨q, hq⟩)
      (IsList.isEnd_inn_head (hf ▸ hlist))
  have hlast : ∀ q, ¬ r' e q := fun q hq =>
    ((h'.exists_after_iff e (hL (hsub (by simp)))).1 ⟨q, hq⟩) he
  refine h'.mem_lists_family.2 ⟨⟨by simp, fun p hp => hL (hsub hp), hpair, ?_⟩, fun p hp => ?_⟩
  · intro p hp q hq
    have hq' : q ∈ P' := hq.elim (fun e => (h'.mem e).2) fun e => (h'.mem e).1
    rcases hq with hq | hq
    · have hlex := ((hr p (hL (hsub hp)) q hq').1 hq).1
      have hqL := hclosed hp (Or.inl hlex)
      rw [huw, List.mem_append, List.mem_append] at hqL
      rcases hqL with (hqL | hqL) | hqL
      · exact absurd hlex (h.lexBefore_asymm (huc q hqL p hp))
      · exact hqL
      · exfalso
        have hpe : p = e ∨ r' p e := by
          rcases List.mem_append.1 hp with hp' | hp'
          · exact Or.inr ((List.pairwise_append.1 hpair).2.2 p hp' e (List.mem_singleton_self e))
          · exact Or.inl (List.mem_singleton.1 hp')
        rcases hpe with rfl | hpe
        · exact hlast q hq
        rcases h'.linear_after hpe hq with rfl | h₁ | h₁
        · exact h.lexBefore_asymm (hcw e (List.mem_append_right u (by simp)) e hqL)
            (hcw e (List.mem_append_right u (by simp)) e hqL)
        · exact hlast q h₁
        · exact h.lexBefore_asymm (hcw e (List.mem_append_right u (by simp)) q hqL)
            ((hr q hq' e (hL (hsub (by simp)))).1 h₁).1
    · have hlex := ((hr q hq' p (hL (hsub hp))).1 hq).1
      have hqL := hclosed hp (Or.inr hlex)
      rw [huw, List.mem_append, List.mem_append] at hqL
      rcases hqL with (hqL | hqL) | hqL
      · exfalso
        have hfmem : f ∈ c₁ ++ [e] := hf ▸ List.mem_cons_self ..
        have hfp : f = p ∨ r' f p := by
          rw [hf] at hp hpair
          rcases List.mem_cons.1 hp with e' | hp'
          · exact Or.inl e'.symm
          · exact Or.inr ((List.pairwise_cons.1 hpair).1 p hp')
        rcases hfp with rfl | hfp
        · exact hfirst q hq
        rcases h'.linear_before hfp hq with rfl | h₁ | h₁
        · exact h.lexBefore_asymm (huc f hqL f hfmem) (huc f hqL f hfmem)
        · exact h.lexBefore_asymm (huc q hqL f hfmem)
            ((hr f (hL (hsub hfmem)) q hq').1 h₁).1
        · exact hfirst q h₁
      · exact hqL
      · exact absurd hlex (h.lexBefore_asymm (hcw p (List.mem_append_right u hp) q hqL))
  · rw [hlab p (hL (hsub hp)), hlβ _ (mem_pullSeq_iff.1 (hsub hp)), Option.bind_some, hβ]

/-- The family of a new precedence, the lexicographic one cut at the outer slabs, is the image of
the family. -/
theorem family_eq_pull {φ : Fin m → Option (Fin m')} {P' : Finset (Pt k')}
    {lab' : Pt k' → Option (Fin m')} {r' : Pt k' → Pt k' → Prop} (h' : IsPrecedence P' lab' r')
    (hP : ∀ p, p ∈ P' ↔ oldCrossing θ p ∈ P ∧ ((lab (oldCrossing θ p)).bind φ).isSome)
    (hlab : ∀ p ∈ P', lab' p = (lab (oldCrossing θ p)).bind φ)
    (hr : ∀ p ∈ P', ∀ q ∈ P', r' p q ↔ LexBefore θ r p q ∧
      ∀ x ∈ P', x = p ∨ LexBefore θ r p x → LexBefore θ r x q → ¬ IsEnd k' x.1.out) :
    h'.family = h.family.pull φ θ := by
  have key := fun {β β'} (hβ : φ β = some β') {l} (hl : l ∈ h.family.lists β) {c}
      (hc : c ∈ pieces θ l) => h.mem_lists_family_of_mem_pieces h' hP hlab hr hβ hl hc
  ext1
  funext β'
  ext c
  rw [Family.mem_lists_pull]
  refine ⟨fun hc => ?_, fun ⟨β, hβ, l, hl, hc⟩ => key hβ hl hc⟩
  obtain ⟨hc, hcβ⟩ := h'.mem_lists_family.1 hc
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil c hc.1
  obtain ⟨l, hl, hpl⟩ := h.exists_isClass ((hP p).1 (hc.2.1 p hp)).1
  obtain ⟨β, hβ, hφ⟩ := Option.bind_eq_some_iff.1 ((hlab p (hc.2.1 p hp)).symm.trans (hcβ p hp))
  have hlmem : l ∈ h.family.lists β :=
    h.mem_lists_family.2 ⟨hl, fun q hq => by
      rcases IsPrecedence.comparable hl hpl hq with e | e | e
      · exact e ▸ hβ
      · exact (h.label_eq e).symm.trans hβ
      · exact (h.label_eq e).trans hβ⟩
  refine ⟨_, hφ, l, hlmem, ?_⟩
  obtain ⟨c', hc', hpc'⟩ : ∃ c' ∈ pieces θ l, p ∈ c' := by
    rw [← List.mem_flatten, pieces, split, flatten_cutAfter]
    exact mem_pullSeq_iff.2 hpl
  rwa [h'.isClass_unique hc (h'.mem_lists_family.1 (key hφ hlmem hc')).1 hp hpc']

end IsPrecedence

end CobordismLow.DimensionOne.Lists
