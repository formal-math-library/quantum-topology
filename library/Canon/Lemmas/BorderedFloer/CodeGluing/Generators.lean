/-
The generators of a glued code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Polygons

/-!
# Generators of the glued code

As the first loop of each piece continues into the second loop of the other, a generator of the
glued code is the same as a pair of generators of the pieces in one idempotent.

## Main definitions

* `BorderedFloer.CodeGluing.firstPart`: the crossings in the first piece.

## Main statements

* `BorderedFloer.CodeGluing.IsGluedCode.isGenerator_joinGenerator`,
  `BorderedFloer.CodeGluing.IsGluedCode.isBorderedGenerator_firstPart`: the two directions.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)} {x₁ : Finset (Fin m₁)} {x₂ : Finset (Fin m₂)}

/-- The crossings of `x` that lie in the first piece. -/
def firstPart (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) (x : Finset (Fin n)) :
    Finset (Fin m₁) :=
  Finset.univ.filter fun p => ∃ h : p ≠ p₁, e (Sum.inl ⟨p, h⟩) ∈ x

/-- The extra point is in no first part. -/
theorem notMem_firstPart (x : Finset (Fin n)) : p₁ ∉ firstPart e x := by
  simp [firstPart]

/-- A set of crossings is joined from its parts. -/
theorem joinGenerator_parts (x : Finset (Fin n)) :
    joinGenerator e (firstPart e x) (firstPart ((Equiv.sumComm _ _).trans e) x) = x := by
  ext r
  obtain ⟨p | q, rfl⟩ := e.surjective r
  · simp [mem_joinGenerator_left, firstPart, p.2]
  · simp [mem_joinGenerator_right, firstPart, q.2]

/-- The first part of a joined set. -/
theorem firstPart_joinGenerator (h : p₁ ∉ x₁) :
    firstPart e (joinGenerator e x₁ x₂) = x₁ := by
  ext p
  by_cases hp : p = p₁
  · subst hp
    exact iff_of_false (notMem_firstPart _) h
  · simp [firstPart, hp, mem_joinGenerator_left ⟨p, hp⟩]

/-- The second part of a joined set. -/
theorem secondPart_joinGenerator (h : p₂ ∉ x₂) :
    firstPart ((Equiv.sumComm _ _).trans e) (joinGenerator e x₁ x₂) = x₂ := by
  rw [← joinGenerator_comm, firstPart_joinGenerator h]

/-- A count in a joined set, piece by piece. -/
theorem card_filter_joinGenerator (h₁ : p₁ ∉ x₁) (h₂ : p₂ ∉ x₂) (K : Fin n → Prop)
    [DecidablePred K] (K₁ : Fin m₁ → Prop) [DecidablePred K₁] (K₂ : Fin m₂ → Prop)
    [DecidablePred K₂] (hl : ∀ p : {p // p ≠ p₁}, K (e (Sum.inl p)) ↔ K₁ p.1)
    (hr : ∀ q : {q // q ≠ p₂}, K (e (Sum.inr q)) ↔ K₂ q.1) :
    ((joinGenerator e x₁ x₂).filter K).card = (x₁.filter K₁).card + (x₂.filter K₂).card := by
  have hunion : (joinGenerator e x₁ x₂).filter K =
      univ.filter fun r => r ∈ joinGenerator e x₁ x₂ ∧ K r := by
    ext r
    simp
  rw [hunion, card_filter, sum_pieces e _
    (F₁ := fun p => if p ∈ x₁ ∧ K₁ p then 1 else 0)
    (F₂ := fun q => if q ∈ x₂ ∧ K₂ q then 1 else 0)
    (fun p => by simp only [mem_joinGenerator_left, hl])
    (fun q => by simp only [mem_joinGenerator_right, hr]),
    ← card_filter, ← card_filter]
  congr 1 <;> refine congrArg Finset.card (Finset.ext fun p => ?_) <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;>
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  · exact fun hp => h₁ (hp ▸ h.1)
  · exact fun hp => h₂ (hp ▸ h.1)

/-- The points of a generator on one loop. -/
theorem card_filter_loop (hx : IsBorderedGenerator p₁ low₁ up₁ x₁) (t : Fin 2) :
    (x₁.filter fun p => low₁ p = Sum.inr t).card =
      if (t = 0) ↔ generatorIdem low₁ x₁ = 0 then 1 else 0 := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hx.2.2.2
  have hq' : ∀ p, p ∈ x₁ ∧ (∃ s, low₁ p = Sum.inr s) ↔ p = q := fun p => by
    rw [← Finset.mem_singleton, ← hq, Finset.mem_filter]
  obtain ⟨hqx, s, hs⟩ := (hq' q).2 rfl
  have hex : (∃ p ∈ x₁, low₁ p = Sum.inr 0) ↔ s = 0 := by
    refine ⟨fun ⟨p, hp, h⟩ => ?_, fun h => ⟨q, hqx, h ▸ hs⟩⟩
    obtain rfl := (hq' p).1 ⟨hp, 0, h⟩
    exact Sum.inr_injective (hs.symm.trans h)
  have hfilter : x₁.filter (fun p => low₁ p = Sum.inr t) = if s = t then {q} else ∅ := by
    ext p
    rw [Finset.mem_filter]
    split_ifs with hst
    · rw [Finset.mem_singleton]
      exact ⟨fun h => (hq' p).1 ⟨h.1, t, h.2⟩, fun h => h ▸ ⟨hqx, hst ▸ hs⟩⟩
    · refine iff_of_false (fun h => hst ?_) (Finset.notMem_empty p)
      obtain rfl := (hq' p).1 ⟨h.1, t, h.2⟩
      exact Sum.inr_injective (hs.symm.trans h.2)
  rw [hfilter, generatorIdem, apply_ite Finset.card, Finset.card_singleton, Finset.card_empty]
  simp only [hex]
  fin_cases s <;> fin_cases t <;> rfl

/-- A set with one point on every β-circle and α-circle is a generator. -/
theorem isBorderedGenerator_of_fibres (hp : p₁ ∉ x₁)
    (hu : ∀ j, (x₁.filter fun p => up₁ p = j).card = 1)
    (hl : ∀ i, (x₁.filter fun p => low₁ p = Sum.inl i).card = 1) :
    IsBorderedGenerator p₁ low₁ up₁ x₁ := by
  refine ⟨hp, hu, hl, ?_⟩
  have hcard : x₁.card = g₁ + 1 := by
    rw [Finset.card_eq_sum_card_fiberwise (t := univ) fun p _ => Finset.mem_univ (up₁ p)]
    simp [hu]
  have hsplit : x₁.card = g₁ + (x₁.filter fun p => ∃ s, low₁ p = Sum.inr s).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := univ) fun p _ => Finset.mem_univ (low₁ p),
      Fintype.sum_sum_type]
    simp only [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [← Finset.card_biUnion fun s _ t _ hst => Finset.disjoint_left.2 fun p hs ht => hst <|
      Sum.inr_injective ((Finset.mem_filter.1 hs).2.symm.trans (Finset.mem_filter.1 ht).2)]
    congr 2
    ext p
    simp
  omega

namespace IsGluedCode

variable (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)

include H in
/-- The count of a joined set on a lower circle. -/
theorem card_filter_lower (h₁ : p₁ ∉ x₁) (h₂ : p₂ ∉ x₂) (c : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2) :
    ((joinGenerator e x₁ x₂).filter fun r => circ (r, false) = a c).card =
      (x₁.filter fun p => Sum.map Sum.inl id (low₁ p) = c).card +
        (x₂.filter fun q => Sum.map Sum.inr Fin.rev (low₂ q) = c).card :=
  card_filter_joinGenerator h₁ h₂ _ (fun p => Sum.map Sum.inl id (low₁ p) = c)
    (fun q => Sum.map Sum.inr Fin.rev (low₂ q) = c)
    (fun p => by rw [H.circ_left, a.apply_eq_iff_eq])
    (fun q => by rw [H.circ_right, a.apply_eq_iff_eq])

include H in
/-- The count of a joined set on an upper circle. -/
theorem card_filter_upper (h₁ : p₁ ∉ x₁) (h₂ : p₂ ∉ x₂) (c : Fin (g₁ + 1) ⊕ Fin (g₂ + 1)) :
    ((joinGenerator e x₁ x₂).filter fun r => circ (r, true) = b c).card =
      (x₁.filter fun p => Sum.inl (up₁ p) = c).card +
        (x₂.filter fun q => Sum.inr (up₂ q) = c).card :=
  card_filter_joinGenerator h₁ h₂ _ (fun p => Sum.inl (up₁ p) = c)
    (fun q => Sum.inr (up₂ q) = c)
    (fun p => by rw [H.circ_upper, b.apply_eq_iff_eq]; rfl)
    (fun q => by rw [H.circ_upper, b.apply_eq_iff_eq]; rfl)

include H in
/-- The counts of a joined set on the circles of the first piece and on the joined loops. -/
theorem card_filter_circles (h₁ : p₁ ∉ x₁) (h₂ : p₂ ∉ x₂) :
    (∀ i, ((joinGenerator e x₁ x₂).filter fun r => circ (r, false) = a (Sum.inl (Sum.inl i))).card
        = (x₁.filter fun p => low₁ p = Sum.inl i).card) ∧
      (∀ j, ((joinGenerator e x₁ x₂).filter fun r => circ (r, true) = b (Sum.inl j)).card =
        (x₁.filter fun p => up₁ p = j).card) ∧
      ∀ t, ((joinGenerator e x₁ x₂).filter fun r => circ (r, false) = a (Sum.inr t)).card =
        (x₁.filter fun p => low₁ p = Sum.inr t).card +
          (x₂.filter fun q => low₂ q = Sum.inr (Fin.rev t)).card := by
  refine ⟨fun i => ?_, fun j => ?_, fun t => ?_⟩
  · rw [H.card_filter_lower h₁ h₂]
    have h0 : (x₂.filter fun q => Sum.map Sum.inr Fin.rev (low₂ q) =
        (Sum.inl (Sum.inl i) : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun q _ h => by rcases hq : low₂ q <;> simp [hq] at h
    rw [h0, Finset.card_empty, add_zero]
    refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
    rcases hp : low₁ p <;> simp
  · rw [H.card_filter_upper h₁ h₂]
    simp
  · rw [H.card_filter_lower h₁ h₂]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
    · rcases hp : low₁ p <;> simp
    · rcases hp : low₂ p <;> simp [Fin.rev_eq_iff]

include H in
/-- **Generators of one idempotent join to a generator.** -/
theorem isGenerator_joinGenerator (hx₁ : IsBorderedGenerator p₁ low₁ up₁ x₁)
    (hx₂ : IsBorderedGenerator p₂ low₂ up₂ x₂)
    (hidem : generatorIdem low₁ x₁ = generatorIdem low₂ x₂) :
    IsGenerator circ (joinGenerator e x₁ x₂) := by
  obtain ⟨hA, hB, hC⟩ := H.card_filter_circles hx₁.1 hx₂.1
  obtain ⟨hA', hB', -⟩ := H.symm.card_filter_circles (x₁ := x₂) (x₂ := x₁) hx₂.1 hx₁.1
  simp only [joinGenerator_comm] at hA' hB'
  intro s i
  cases s with
  | false =>
    obtain ⟨(i | i) | t, rfl⟩ := a.surjective i
    · rw [hA]; exact hx₁.2.2.1 i
    · exact (hA' i).trans (hx₂.2.2.1 i)
    · rw [hC, card_filter_loop hx₁, card_filter_loop hx₂, hidem]
      by_cases h : generatorIdem low₂ x₂ = 0 <;> fin_cases t <;> simp [h]
  | true =>
    obtain ⟨j | j, rfl⟩ := b.surjective i
    · rw [hB]; exact hx₁.2.1 j
    · exact (hB' j).trans (hx₂.2.1 j)

include H in
/-- **The parts of a generator are generators of one idempotent.** -/
theorem isBorderedGenerator_firstPart {x : Finset (Fin n)} (hx : IsGenerator circ x) :
    IsBorderedGenerator p₁ low₁ up₁ (firstPart e x) ∧
      IsBorderedGenerator p₂ low₂ up₂ (firstPart ((Equiv.sumComm _ _).trans e) x) ∧
      generatorIdem low₁ (firstPart e x) =
        generatorIdem low₂ (firstPart ((Equiv.sumComm _ _).trans e) x) := by
  have hn₁ : p₁ ∉ firstPart e x := notMem_firstPart x
  have hn₂ : p₂ ∉ firstPart ((Equiv.sumComm _ _).trans e) x := notMem_firstPart x
  obtain ⟨hA, hB, hC⟩ := H.card_filter_circles hn₁ hn₂
  obtain ⟨hA', hB', -⟩ := H.symm.card_filter_circles hn₂ hn₁
  simp only [joinGenerator_comm, joinGenerator_parts] at hA hB hC hA' hB'
  have g₁' := isBorderedGenerator_of_fibres hn₁ (fun j => (hB j).symm.trans (hx true _))
    fun i => (hA i).symm.trans (hx false _)
  have g₂' := isBorderedGenerator_of_fibres hn₂ (fun j => (hB' j).symm.trans (hx true _))
    fun i => (hA' i).symm.trans (hx false _)
  refine ⟨g₁', g₂', ?_⟩
  have := (hC 0).symm.trans (hx false _)
  rw [card_filter_loop g₁', card_filter_loop g₂'] at this
  generalize generatorIdem low₁ (firstPart e x) = i at this ⊢
  generalize generatorIdem low₂ (firstPart ((Equiv.sumComm _ _).trans e) x) = k at this ⊢
  revert i k
  decide

end IsGluedCode

end BorderedFloer.CodeGluing
