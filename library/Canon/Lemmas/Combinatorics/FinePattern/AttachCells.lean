/-
The triangles at the edges between old and new faces of a refined pattern.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Attach
import Mathlib.Data.Set.Card

/-!
# Triangles at an attached boundary

An edge between a new boundary face and an old face has two triangles if the label does not change
there.  At a change it has one triangle with the next face on its side, and one with the other
label if the two are adjacent.  Two consecutive boundary faces touch one old face.

## Main results

* `FinePattern.encard_common_same`, `FinePattern.encard_common_change_adj`,
  `FinePattern.encard_common_change_not_adj`.
* `FinePattern.touches_consecutive_iff`.
-/

universe u v w

namespace FinePattern

variable {T : Type v} {P : Type u} {X : Type w} {G R : SimpleGraph T} {H : SimpleGraph P}
  {b : X → P} {σ : Equiv.Perm X} {l : X → T}

/-- Before a change of label there is none. -/
theorem IsLabelling.gap_back (hl : IsLabelling R σ l) {x : X} (hne : l x ≠ l (σ x)) :
    l (σ.symm x) = l x := by
  by_contra h
  have := hl.gap (σ.symm x) (by rwa [σ.apply_symm_apply])
  rw [σ.apply_symm_apply] at this
  exact hne this

/-- A boundary face touches its label and the one before. -/
theorem touches_self (x : X) : Touches b σ l (b x) (l x) :=
  ⟨σ.symm x, by rw [σ.apply_symm_apply], .inr (by rw [σ.apply_symm_apply])⟩

/-- The face after a position touches its label. -/
theorem touches_succ (x : X) : Touches b σ l (b (σ x)) (l x) := ⟨x, rfl, .inl rfl⟩

/-- The faces that touch one label beside a face that does. -/
theorem touches_neighbour_iff (hH : IsInducedBoundary H b σ) (hl : IsLabelling R σ l) {x : X}
    {q : P} {t : T} (ht : t = l x ∨ t = l (σ x)) :
    H.Adj (b (σ x)) q ∧ Touches b σ l q t ↔
      (q = b x ∧ t = l x) ∨ (q = b (σ (σ x)) ∧ t = l (σ x)) := by
  constructor
  · rintro ⟨h, hq⟩
    obtain ⟨y, ⟨e, rfl⟩ | ⟨rfl, e⟩, rfl⟩ :=
      attach_junction hH hl h ((touches_apply_iff hH.injective).2 ht) hq
    · obtain rfl : σ x = y := hH.injective e
      exact .inr ⟨rfl, rfl⟩
    · obtain rfl : x = y := σ.injective (hH.injective e)
      exact .inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(hH.adj_iff _ _).2 (.inr rfl), touches_self x⟩
    · exact ⟨(hH.adj_iff _ _).2 (.inl rfl), touches_succ (σ x)⟩

/-- **A label that does not change at a face has two triangles with it.** -/
theorem encard_common_same (hH : IsInducedBoundary H b σ) (hl : IsLabelling R σ l) {x : X}
    (he : l x = l (σ x)) :
    {z | (attach G H b σ l).Adj (.inr (b (σ x))) z ∧
      (attach G H b σ l).Adj (.inl (l x)) z}.encard = 2 := by
  rw [show {z | (attach G H b σ l).Adj (.inr (b (σ x))) z ∧
      (attach G H b σ l).Adj (.inl (l x)) z} = {.inr (b x), .inr (b (σ (σ x)))} from ?_,
    Set.encard_pair fun e => hH.apply_apply_ne x (hH.injective (Sum.inr_injective e)).symm]
  ext (s | q)
  · simp only [Set.mem_ofPred_eq, attach_inr_inl, attach_inl_inl, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_and]
    intro hs hG
    rcases (touches_apply_iff hH.injective).1 hs with rfl | rfl
    · exact hG.ne rfl
    · exact hG.ne he
  · simp only [Set.mem_ofPred_eq, attach_inr_inr, attach_inl_inr, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inr.injEq]
    rw [touches_neighbour_iff hH hl (.inl rfl)]
    exact or_congr (and_iff_left rfl) (and_iff_left he)

private theorem common_change (hH : IsInducedBoundary H b σ) (hl : IsLabelling R σ l) {x : X}
    (hne : l x ≠ l (σ x)) {t : T} (ht : t = l x ∨ t = l (σ x)) :
    ∃ q t', (t' = l x ∨ t' = l (σ x)) ∧ t' ≠ t ∧
      {z | (attach G H b σ l).Adj (.inr (b (σ x))) z ∧ (attach G H b σ l).Adj (.inl t) z} =
        insert (Sum.inr q) {z | z = .inl t' ∧ G.Adj t t'} := by
  have key : ∀ q t', (t' = l x ∨ t' = l (σ x)) → t' ≠ t →
      (∀ r, H.Adj (b (σ x)) r ∧ Touches b σ l r t ↔ r = q) →
      {z | (attach G H b σ l).Adj (.inr (b (σ x))) z ∧ (attach G H b σ l).Adj (.inl t) z} =
        insert (Sum.inr q) {z | z = .inl t' ∧ G.Adj t t'} := by
    intro q t' ht' hne' hq
    ext (s | r)
    · simp only [Set.mem_ofPred_eq, attach_inr_inl, attach_inl_inl, Set.mem_insert_iff,
        reduceCtorEq, false_or, Sum.inl.injEq]
      refine ⟨fun ⟨hs, hG⟩ => ?_, fun ⟨e, hG⟩ => e ▸ ⟨(touches_apply_iff hH.injective).2 ht', hG⟩⟩
      have hs' := (touches_apply_iff hH.injective).1 hs
      have hst : s ≠ t := hG.ne'
      obtain rfl : s = t' := by grind
      exact ⟨rfl, hG⟩
    · simp only [Set.mem_ofPred_eq, attach_inr_inr, attach_inl_inr, Set.mem_insert_iff,
        reduceCtorEq, false_and, or_false, Sum.inr.injEq]
      exact hq r
  rcases ht with rfl | rfl
  · refine ⟨b x, l (σ x), .inr rfl, hne.symm, key _ _ (.inr rfl) hne.symm fun r => ?_⟩
    rw [touches_neighbour_iff hH hl (.inl rfl)]
    simp [hne]
  · refine ⟨b (σ (σ x)), l x, .inl rfl, hne, key _ _ (.inl rfl) hne fun r => ?_⟩
    rw [touches_neighbour_iff hH hl (.inr rfl)]
    simp [hne.symm]

/-- **At a change between adjacent labels each has two triangles with the face.** -/
theorem encard_common_change_adj (hH : IsInducedBoundary H b σ) (hl : IsLabelling R σ l) {x : X}
    (hne : l x ≠ l (σ x)) (hG : G.Adj (l x) (l (σ x))) {t : T} (ht : t = l x ∨ t = l (σ x)) :
    {z | (attach G H b σ l).Adj (.inr (b (σ x))) z ∧
      (attach G H b σ l).Adj (.inl t) z}.encard = 2 := by
  obtain ⟨q, t', ht', htt, e⟩ := common_change (G := G) hH hl hne ht
  have hadj : G.Adj t t' := by
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    exacts [absurd rfl htt, hG, hG.symm, absurd rfl htt]
  rw [e, show {z : T ⊕ P | z = .inl t' ∧ G.Adj t t'} = {.inl t'} from
    Set.ext fun z => and_iff_left hadj, Set.encard_pair Sum.inr_ne_inl]

/-- **At a change between labels that are not adjacent each has one triangle with the face.** -/
theorem encard_common_change_not_adj (hH : IsInducedBoundary H b σ) (hl : IsLabelling R σ l)
    {x : X} (hne : l x ≠ l (σ x)) (hG : ¬G.Adj (l x) (l (σ x))) {t : T}
    (ht : t = l x ∨ t = l (σ x)) :
    {z | (attach G H b σ l).Adj (.inr (b (σ x))) z ∧
      (attach G H b σ l).Adj (.inl t) z}.encard = 1 := by
  obtain ⟨q, t', ht', htt, e⟩ := common_change (G := G) hH hl hne ht
  have hadj : ¬G.Adj t t' := by
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    exacts [absurd rfl htt, hG, fun h => hG h.symm, absurd rfl htt]
  rw [e, show {z : T ⊕ P | z = .inl t' ∧ G.Adj t t'} = ∅ from
    Set.eq_empty_of_forall_notMem fun z hz => hadj hz.2]
  rw [insert_empty_eq]
  exact Set.encard_singleton _

/-- **Two consecutive boundary faces touch the label between them and no other.** -/
theorem touches_consecutive_iff (hH : IsInducedBoundary H b σ) (hl : IsLabelling R σ l) {x : X}
    {t : T} : Touches b σ l (b x) t ∧ Touches b σ l (b (σ x)) t ↔ t = l x := by
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun e => e ▸ ⟨touches_self x, touches_succ x⟩⟩
  obtain ⟨y, ⟨e, -⟩ | ⟨e, e'⟩, rfl⟩ :=
    attach_junction hH hl ((hH.adj_iff _ _).2 (.inl rfl)) h₁ h₂
  · rw [hH.injective e]
  · refine absurd ?_ (hH.apply_apply_ne x)
    rw [hH.injective e, ← hH.injective e']

end FinePattern
