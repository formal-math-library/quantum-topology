import Canon.Lemmas.BordismPresentation.StringNet.Forest.Glue

/-!
# The keys of a picture at stops

In a picture keyed by stops a part of an interval between two stops has a negative leg at its
first stop, and a picture without node has parts between two stops only.

## Main results

* `BordismPresentation.StringNets.exists_negative_of_key`: the leg at the first stop of a part.
* `BordismPresentation.StringNets.inr_notMem_keys`: without node no part reaches an end.
* `BordismPresentation.StringNets.keys_disjoint`: two pictures at one cut have different keys.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet (opposite)

universe v u

/-- A value taken by one member of a list without repetition is no duplicate. -/
theorem not_duplicate_map {α β : Type*} (g : α → β) (k : β) :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, g x = k → g y = k → x = y) →
      ¬ List.Duplicate k (l.map g)
  | [], _, _ => by simp
  | a :: l, hn, h => by
    obtain ⟨hal, hn⟩ := List.nodup_cons.1 hn
    rw [List.map_cons, List.duplicate_cons_iff]
    rintro (⟨hga, hm⟩ | hd)
    · obtain ⟨x, hx, hxk⟩ := List.mem_map.1 hm
      exact hal (h x (List.mem_cons_of_mem _ hx) a List.mem_cons_self hxk hga ▸ hx)
    · exact not_duplicate_map g k hn (fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hd

variable {C : Type u} {T : Set Stop} {l : List (Marked C)}

/-- Two positive legs do not look at one part of an interval. -/
theorem eq_of_stopKey_true (hT : T.Finite) {p q : Stop} (hp : p ∈ T) (hq : q ∈ T)
    (h : stopKey T p true = stopKey T q true) : p = q := by
  obtain ⟨e, t⟩ := p
  obtain ⟨e', t'⟩ := q
  rcases lt_trichotomy t t' with hlt | rfl | hgt
  · exfalso
    by_cases he : e = e'
    · subst he
      have hne : (stopsBefore T (e, t')).Nonempty := ⟨t, hlt, hp⟩
      rw [stopKey, stopKey, if_pos hne] at h
      split_ifs at h with h1
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      have := le_sSup_stopsBefore (p := (e, t')) hT ⟨hlt, hp⟩
      have := (sSup_stopsBefore_mem hT h1).1
      simp only at this
      linarith
    · simp only [stopKey] at h
      split_ifs at h <;> simp [he] at h
  · simp only [stopKey] at h
    split_ifs at h <;> simp at h <;> simp [h]
  · exfalso
    by_cases he : e = e'
    · subst he
      have hne : (stopsBefore T (e, t)).Nonempty := ⟨t', hgt, hq⟩
      rw [stopKey, stopKey, if_pos hne] at h
      split_ifs at h with h1
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      have := le_sSup_stopsBefore (p := (e, t)) hT ⟨hgt, hq⟩
      have := (sSup_stopsBefore_mem hT h1).1
      simp only at this
      linarith
    · simp only [stopKey] at h
      split_ifs at h <;> simp [he] at h

/-- Two negative legs do not look at one part of an interval. -/
theorem eq_of_stopKey_false {p q : Stop} (hp : p ∈ T) (hq : q ∈ T)
    (h : stopKey T p false = stopKey T q false) : p = q := by
  simp only [stopKey] at h
  split_ifs at h with h1 h2 h3
  · simpa using h
  · simp at h
    obtain ⟨e, t⟩ := p
    obtain ⟨e', t'⟩ := q
    replace h : e = e' := h
    subst h
    rcases lt_trichotomy t t' with hlt | rfl | hgt
    · exact absurd ⟨t', hlt, hq⟩ h1
    · rfl
    · exact absurd ⟨t, hgt, hp⟩ h3

/-- A key of legs of one sign is no duplicate. -/
theorem not_duplicate_keys (hT : T.Finite) (hn : (l.map Prod.snd).Nodup)
    (hl : ∀ x ∈ l, x.2 ∈ T) (k : PartKey) (b : Bool)
    (hb : ∀ x ∈ l, stopKey T x.2 x.1.2 = k → x.1.2 = b) :
    ¬ List.Duplicate k ((keyed T l).map Prod.snd) := by
  rw [keyed, List.map_map]
  refine not_duplicate_map _ k hn.of_map fun x hx y hy ex ey => ?_
  simp only [Function.comp] at ex ey
  refine List.inj_on_of_nodup_map hn hx hy ?_
  have hbx := hb x hx ex
  have hby := hb y hy ey
  rw [hbx] at ex
  rw [hby] at ey
  cases b
  · exact eq_of_stopKey_false (hl x hx) (hl y hy) (ex.trans ey.symm)
  · exact eq_of_stopKey_true hT (hl x hx) (hl y hy) (ex.trans ey.symm)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {nl : List ((C × Bool) × PartKey)}
  {f : listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)} {L : List (C × Bool)}
  {c : listObj lineLetter [] ⟶ listObj lineLetter L}

/-- A part between two stops has a negative leg at the first. -/
theorem exists_negative_of_key (hnl : ∀ x ∈ nl, ∃ p, x.2 = Sum.inr p)
    (hF : linePairing.IsForest nl f (keyed T l) L c) (hT : T.Finite)
    (hn : (l.map Prod.snd).Nodup) (hl : ∀ x ∈ l, x.2 ∈ T) {p : Stop}
    (hp : Sum.inl p ∈ (keyed T l).map Prod.snd) :
    ∃ x ∈ l, x.2 = p ∧ x.1.2 = false := by
  by_contra hno
  have hb : ∀ x ∈ l, stopKey T x.2 x.1.2 = Sum.inl p → x.1.2 = true := by
    intro x hx e
    cases hs : x.1.2
    · rw [hs, stopKey] at e
      split_ifs at e
      simp only [Sum.inl.injEq] at e
      exact absurd ⟨x, hx, e, hs⟩ hno
    · rfl
  have h1 := not_duplicate_keys hT hn hl _ true hb
  refine h1 (hF.duplicate_key (fun hm => ?_) hp)
  obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
  obtain ⟨r, hr⟩ := hnl x hx
  simp [hr] at e

/-- Without node no part reaches the end of an interval. -/
theorem inr_notMem_keys
    (hF : linePairing.IsForest ([] : List ((C × Bool) × PartKey)) (𝟙 _) (keyed T l) L c)
    (hT : T.Finite) (hn : (l.map Prod.snd).Nodup) (hl : ∀ x ∈ l, x.2 ∈ T) (r : ℕ × Bool) :
    Sum.inr r ∉ (keyed T l).map Prod.snd := by
  intro hr
  have hb : ∀ x ∈ l, stopKey T x.2 x.1.2 = Sum.inr r → x.1.2 = r.2 := by
    intro x hx e
    cases hs : x.1.2 <;> rw [hs, stopKey] at e <;> split_ifs at e <;>
      simp only [Sum.inr.injEq] at e <;> rw [← e]
  have h1 := not_duplicate_keys hT hn hl _ r.2 hb
  exact h1 (hF.duplicate_key (by simp) hr)

/-- Pictures on the two sides of a cut, whose legs at common stops have opposite signs, have
different keys, one of the two being without node. -/
theorem keys_disjoint {l' : List (Marked C)} {L' : List (C × Bool)}
    {d : listObj lineLetter [] ⟶ listObj lineLetter L'} (hnl : ∀ x ∈ nl, ∃ p, x.2 = Sum.inr p)
    (hF : linePairing.IsForest nl f (keyed T l) L c)
    (hF' : linePairing.IsForest ([] : List ((C × Bool) × PartKey)) (𝟙 _) (keyed T l') L' d)
    (hT : T.Finite) (hn : (l.map Prod.snd).Nodup) (hl : ∀ x ∈ l, x.2 ∈ T)
    (hn' : (l'.map Prod.snd).Nodup) (hl' : ∀ x ∈ l', x.2 ∈ T)
    (hsign : ∀ x ∈ l, ∀ y ∈ l', x.2 = y.2 → x.1.2 = !y.1.2) :
    ∀ k ∈ (keyed T l).map Prod.snd, k ∉ (keyed T l').map Prod.snd := by
  rintro (p | r) hk hk'
  · obtain ⟨x, hx, hxp, hxs⟩ := exists_negative_of_key hnl hF hT hn hl hk
    obtain ⟨y, hy, hyp, hys⟩ := exists_negative_of_key (by simp) hF' hT hn' hl' hk'
    have := hsign x hx y hy (hxp.trans hyp.symm)
    simp [hxs, hys] at this
  · exact inr_notMem_keys hF' hT hn' hl' r hk'

end BordismPresentation.StringNets
