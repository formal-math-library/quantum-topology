/-
Orientations of subdivided surfaces.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Symmetry

/-!
# Orientations pass to subdivisions

An orientation of the triangles of a complex names one of the two cyclic orders of each. The small
triangles of the subdivision then have the orientation of the triangle around them.

## Main definitions and results

* `FinePattern.IsOrientation`, `FinePattern.finePositive`.
* `FinePattern.isOrientation_finePositive`, `FinePattern.finePositive_map`.
-/

universe u v z

namespace FinePattern

variable {V : Type u}

/-- One of the two cyclic orders for each triangle of a complex. -/
structure IsOrientation [DecidableEq V] (K : Set (Finset V)) (P : V → V → V → Prop) : Prop where
  /-- Positive triples are triangles. -/
  mem : ∀ {a b c}, P a b c → a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({a, b, c} : Finset V) ∈ K
  /-- The order is cyclic. -/
  rotate : ∀ {a b c}, P a b c → P b c a
  /-- At most one order is positive. -/
  not_swap : ∀ {a b c}, P a b c → ¬ P b a c
  /-- Each triangle has a positive order. -/
  total : ∀ {a b c}, a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset V) ∈ K → P a b c ∨ P b a c

variable [DecidableEq V]

/-- The positive small triangles from one of their vertices on. -/
def PositiveFrom (P : V → V → V → Prop) (x y z : Node V) : Prop :=
  ∃ a b c, P a b c ∧
    ((x = .old a ∧ y = .mid {a, b} ∧ z = .inner {a, b, c} a) ∨
      (x = .old a ∧ y = .inner {a, b, c} a ∧ z = .mid {a, c}) ∨
      (x = .mid {a, b} ∧ y = .inner {a, b, c} b ∧ z = .inner {a, b, c} a) ∨
      (x = .inner {a, b, c} a ∧ y = .inner {a, b, c} b ∧ z = .inner {a, b, c} c))

/-- The orientation of the small triangles. -/
def finePositive {K : Set (Finset V)} (P : V → V → V → Prop) (x y z : FineVertex K) : Prop :=
  PositiveFrom P x.1 y.1 z.1 ∨ PositiveFrom P y.1 z.1 x.1 ∨ PositiveFrom P z.1 x.1 y.1

variable {K : Set (Finset V)} {P : V → V → V → Prop}

private theorem pair_eq {a b a' b' : V} (h : ({a, b} : Finset V) = {a', b'}) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have h' : s(a, b) = s(a', b') := Sym2.ext fun x => by
    simpa using congrArg (x ∈ ·) h
  simpa using h'

private theorem triple_mem {a b c a' b' c' : V} (h : ({a, b, c} : Finset V) = {a', b', c'}) :
    (a = a' ∨ a = b' ∨ a = c') ∧ (b = a' ∨ b = b' ∨ b = c') ∧ (c = a' ∨ c = b' ∨ c = c') :=
  ⟨by simpa using h.subset (by simp : a ∈ _), by simpa using h.subset (by simp : b ∈ _),
    by simpa using h.subset (by simp : c ∈ _)⟩

private theorem exists_third {t : Finset V} {a b : V} (ht : t.card = 3) (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) : ∃ c, a ≠ c ∧ b ≠ c ∧ t = {a, b, c} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show ((t.erase a).erase b).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, ht])
  have hc' : c ∈ (t.erase a).erase b := by rw [hc]; simp
  simp only [Finset.mem_erase, ne_eq] at hc'
  refine ⟨c, Ne.symm hc'.2.1, Ne.symm hc'.1, ?_⟩
  rw [← hc, Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.insert_erase ha]

private theorem not_positiveFrom (hP : IsOrientation K P) {x y z : Node V}
    (h : PositiveFrom P x y z) :
    ¬ PositiveFrom P y x z ∧ ¬ PositiveFrom P x z y ∧ ¬ PositiveFrom P z y x := by
  obtain ⟨a, b, c, hp, h⟩ := h
  obtain ⟨hab, hac, hbc, -⟩ := hP.mem hp
  have := hP.rotate hp
  have := hP.rotate (hP.rotate hp)
  have := hP.not_swap hp
  have := hP.not_swap (hP.rotate hp)
  have := hP.not_swap (hP.rotate (hP.rotate hp))
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨a', b', c', hp', h'⟩ <;>
    obtain ⟨hab', hac', hbc', -⟩ := hP.mem hp' <;>
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Node.old.injEq, Node.mid.injEq, Node.inner.injEq, reduceCtorEq, false_and,
      and_false, or_false, false_or] at h' <;>
    grind [pair_eq, triple_mem]

private theorem positiveFrom_or (hP : IsOrientation K P) {x y z : Node V}
    (hx : x.IsValid K) (hy : y.IsValid K) (hz : z.IsValid K) (h : IsSmallTriangle x y z) :
    (PositiveFrom P x y z ∨ PositiveFrom P y z x ∨ PositiveFrom P z x y) ∨
      (PositiveFrom P y x z ∨ PositiveFrom P x z y ∨ PositiveFrom P z y x) := by
  induction h with
  | corner a e t ha he =>
    obtain ⟨b, hne, rfl⟩ : ∃ b, a ≠ b ∧ e = {a, b} := by
      obtain ⟨u, w, hne, rfl⟩ := Finset.card_eq_two.1 hy.2
      rcases (by simpa using ha) with rfl | rfl
      · exact ⟨w, hne, rfl⟩
      · exact ⟨u, hne.symm, Finset.pair_comm u a⟩
    obtain ⟨c, hac', hbc', rfl⟩ := exists_third hz.2.1 hz.2.2 (he (by simp : b ∈ _)) hne
    rcases hP.total hne hac' hbc' hz.1 with hp | hp
    · exact .inl (.inl ⟨a, b, c, hp, .inl ⟨rfl, rfl, rfl⟩⟩)
    · refine .inr (.inr (.inl ⟨a, c, b, hP.rotate hp, .inr (.inl ⟨rfl, ?_, rfl⟩)⟩))
      rw [Finset.pair_comm c b]
  | side e t a b hab ha hb he =>
    obtain rfl : e = {a, b} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
      (by rw [Finset.card_pair hab, hx.2])).symm
    obtain ⟨c, hac', hbc', rfl⟩ := exists_third hy.2.1 hy.2.2 hz.2.2 hab
    rcases hP.total hab hac' hbc' hy.1 with hp | hp
    · exact .inr (.inr (.inl ⟨a, b, c, hp, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩))
    · refine .inl (.inl ⟨b, a, c, hp, .inr (.inr (.inl ⟨?_, ?_, ?_⟩))⟩)
      · rw [Finset.pair_comm b a]
      all_goals rw [Finset.insert_comm b a]
  | middle t a b c hab hac hbc =>
    obtain rfl : t = {a, b, c} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hx.2.2 (Finset.insert_subset hy.2.2
        (Finset.singleton_subset_iff.2 hz.2.2)))
      (by rw [hx.2.1, Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_pair hbc])).symm
    rcases hP.total hab hac hbc hx.1 with hp | hp
    · exact .inl (.inl ⟨a, b, c, hp, .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩)
    · refine .inr (.inl ⟨b, a, c, hp, .inr (.inr (.inr ⟨?_, ?_, ?_⟩))⟩) <;>
        rw [Finset.insert_comm b a]
  | rotate _ ih => rcases ih hz hx hy with h | h <;> tauto
  | swap _ ih => rcases ih hy hx hz with h | h <;> tauto

/-- **The small triangles are oriented by the triangles around them.** -/
theorem isOrientation_finePositive (hP : IsOrientation K P) :
    IsOrientation (cliques (fineGraph K)) (finePositive (K := K) P) where
  mem {x y z} h := by
    have key : ∀ {x y z : FineVertex K}, PositiveFrom P x.1 y.1 z.1 →
        (fineGraph K).Adj x y ∧ (fineGraph K).Adj y z ∧ (fineGraph K).Adj x z := by
      rintro x y z ⟨a, b, c, hp, h⟩
      obtain ⟨hab, hac, hbc, -⟩ := hP.mem hp
      simp only [fineGraph_adj]
      rcases h with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ <;>
        simp [e₁, e₂, e₃, Node.Adjacent, Finset.insert_subset_iff, hab, hac, hbc, hab.symm,
          hac.symm, hbc.symm]
    obtain ⟨h₁, h₂, h₃⟩ : (fineGraph K).Adj x y ∧ (fineGraph K).Adj y z ∧ (fineGraph K).Adj x z := by
      rcases h with h | h | h
      · exact key h
      · exact ⟨(key h).2.2.symm, (key h).1, (key h).2.1.symm⟩
      · exact ⟨(key h).2.1, (key h).2.2.symm, (key h).1.symm⟩
    refine ⟨h₁.ne, h₃.ne, h₂.ne, (Finset.card_le_three), ?_⟩
    simp [SimpleGraph.isClique_insert, h₁, h₂, h₃]
  rotate h := by unfold finePositive at h ⊢; tauto
  not_swap {x y z} h := by
    unfold finePositive at h ⊢
    have key := fun x y z => not_positiveFrom (x := x) (y := y) (z := z) hP
    rintro (h' | h' | h') <;> rcases h with h | h | h <;>
      first
        | exact (key _ _ _ h).1 h'
        | exact (key _ _ _ h).2.1 h'
        | exact (key _ _ _ h).2.2 h'
  total {x y z} hxy hxz hyz h := by
    have := positiveFrom_or hP x.2 y.2 z.2 (isSmallTriangle_of_adj
      (h.2 (by simp) (by simp) hxy) (h.2 (by simp) (by simp) hyz) (h.2 (by simp) (by simp) hxz))
    unfold finePositive
    tauto

/-- Symmetries that keep the orientation keep that of the small triangles. -/
theorem finePositive_map {π : Type z} [Group π] (φ : π →* Equiv.Perm V)
    (hφ : ∀ g : π, ∀ s ∈ K, s.image (φ g) ∈ K)
    (hP : ∀ g {a b c}, P a b c → P (φ g a) (φ g b) (φ g c)) (g : π) {x y z : FineVertex K}
    (h : finePositive P x y z) :
    finePositive P (fineHom φ hφ g x) (fineHom φ hφ g y) (fineHom φ hφ g z) := by
  have key : ∀ {x y z : Node V}, PositiveFrom P x y z →
      PositiveFrom P (x.map (φ g)) (y.map (φ g)) (z.map (φ g)) := by
    rintro x y z ⟨a, b, c, hp, h⟩
    refine ⟨_, _, _, hP g hp, ?_⟩
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [Node.map, Finset.image_insert]
  exact h.imp key (Or.imp key key)

end FinePattern
