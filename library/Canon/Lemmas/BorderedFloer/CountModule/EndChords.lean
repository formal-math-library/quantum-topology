/-
The chords at the ends of one dimensional moduli spaces.
-/
import Canon.BorderedFloer.CurveEnds
import Canon.Lemmas.BorderedFloer.CountModule.EndsParity
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.BorderedFloer.ChordIota

/-!
# Chords at the ends

Chains of sets of chords are strongly boundary monotone.  At a level of such a sequence the
resolutions of a crossing are the weak splittings and weak shuffles, exclusively, and the
collisions of two levels are the joins that lose no chord.  Neither changes the multiplicities.

## Main results

* `BorderedFloer.isStronglyBoundaryMonotone_of_isChordChain`.
* `BorderedFloer.isResolution_iff_isWeak`, `BorderedFloer.not_isWeakShuffle_of_isWeakSplitting`.
* `BorderedFloer.card_joinChordSets_eq_iff`, `BorderedFloer.mult_joinChordSets`.
-/

open Finset

namespace BorderedFloer

open AnalyticBorderedDiagram MatchedAlgebra

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- Each level of a chain has a section over the pairs occupied below it. -/
theorem IsChordChain.hasSection : ∀ {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {s : Finset (Fin (2 * k))}, IsChordChain Z s ρs → ∀ m (hm : m < ρs.length),
      HasSection Z (occupiedAfter Z s (ρs.take m)) ρs[m]
  | [], _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | ρ :: ρs, s, h, 0, _ => h.1
  | ρ :: ρs, s, h, m + 1, hm => by
    simpa [occupiedAfter, pairsAfter] using h.2.hasSection m (Nat.succ_lt_succ_iff.1 hm)

/-- What a section says about its set of chords. -/
theorem levelSpec_of_hasSection {t : Finset (Fin (2 * k))}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} (h : HasSection Z t ρ) :
    (∀ c ∈ ρ, c.1 < c.2) ∧
      Set.InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.1) (ρ : Set _) ∧
      Set.InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.2) (ρ : Set _) ∧
      (∀ c ∈ ρ, Z.matching c.1 ∈ t) ∧
      ∀ c ∈ ρ, Z.matching c.2 ∈ t → ∃ d ∈ ρ, Z.matching d.1 = Z.matching c.2 := by
  classical
  obtain ⟨f, ⟨hs, ht⟩, rfl, rfl⟩ := h
  have hsrc : ∀ {a b : Fin (4 * k)}, f.1 a = some b → a ∈ f.source := fun {a b} e =>
    Strand.mem_source.2 ⟨b, e⟩
  have htgt : ∀ {a b : Fin (4 * k)}, f.1 a = some b → b ∈ f.target := fun {a b} e =>
    Strand.mem_target.2 ⟨a, e⟩
  refine ⟨fun c hc => ChordIota.lt_of_mem_moving hc, fun c hc d hd e => ?_, fun c hc d hd e => ?_,
    fun c hc => ?_, fun c hc hct => ?_⟩
  · obtain ⟨hc, -⟩ := Strand.mem_moving.1 hc
    obtain ⟨hd, -⟩ := Strand.mem_moving.1 hd
    have he := hs (hsrc hc) (hsrc hd) e
    exact Prod.ext he (Option.some.inj (hc.symm.trans (he ▸ hd)))
  · obtain ⟨hc, -⟩ := Strand.mem_moving.1 hc
    obtain ⟨hd, -⟩ := Strand.mem_moving.1 hd
    have he := ht (htgt hc) (htgt hd) e
    exact Prod.ext (f.inj hc (he ▸ hd)) he
  · exact mem_image_of_mem _ (hsrc (Strand.mem_moving.1 hc).1)
  · obtain ⟨a, ha, he⟩ := mem_image.1 hct
    obtain ⟨hc, hne⟩ := Strand.mem_moving.1 hc
    obtain ⟨b, hb⟩ := Strand.mem_source.1 ha
    by_cases hab : a = b
    · subst hab
      have h2 : a = c.2 := ht (htgt hb) (htgt hc) he
      subst h2
      exact absurd (f.inj hc hb) hne
    · exact ⟨(a, b), Strand.mem_moving.2 ⟨hb, hab⟩, he⟩

/-- **Chains are strongly boundary monotone.** -/
theorem isStronglyBoundaryMonotone_of_isChordChain {H : AnalyticBorderedDiagram Z}
    {x : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : IsChordChain Z (H.occupied x) ρs) :
    IsStronglyBoundaryMonotone Z (H.occupied x) ρs := by
  refine ⟨CurveArcs.card_occupied x, fun ρ hρ => ?_, fun i => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hρ
    exact (levelSpec_of_hasSection (h.hasSection m hm)).1
  · exact (levelSpec_of_hasSection (h.hasSection i i.2)).2

variable {n : ℕ} {ρ σ τ : Finset (Fin n × Fin n)}

/-- **The resolutions at a monotone level** are the weak splittings and the weak shuffles. -/
theorem isResolution_iff_isWeak (hρ : ∀ c ∈ ρ, c.1 < c.2)
    (h₁ : Set.InjOn Prod.fst (ρ : Set (Fin n × Fin n)))
    (h₂ : Set.InjOn Prod.snd (ρ : Set (Fin n × Fin n))) :
    IsResolution ρ τ ↔ IsWeakSplitting ρ τ ∨ IsWeakShuffle ρ τ := by
  rw [isResolution_iff hρ]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨a, b, c, hab, hbc, hac, rfl⟩
    refine ⟨a, b, c, hab, hbc, hac, fun h => hbc.ne (congrArg Prod.snd (h₁ h hac rfl)),
      fun h => hab.ne' (congrArg Prod.fst (h₂ h hac rfl)), ?_⟩
    ext e
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  · rintro ⟨a, b, c, hab, hbc, hac, -, -, rfl⟩
    refine ⟨a, b, c, hab, hbc, hac, ?_⟩
    ext e
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  · rintro ⟨a, b, c, d, hab, hbc, hcd, had, hbc', rfl⟩
    refine ⟨a, b, c, d, hab, hbc, hcd, had, hbc',
      fun h => hcd.ne (congrArg Prod.snd (h₁ h had rfl)),
      fun h => hab.ne' (congrArg Prod.fst (h₂ h had rfl)), ?_⟩
    ext e
    simp only [mem_union, mem_insert, mem_singleton, mem_sdiff, mem_erase]
    tauto
  · rintro ⟨a, b, c, d, hab, hbc, hcd, had, hbc', -, -, rfl⟩
    refine ⟨a, b, c, d, hab, hbc, hcd, had, hbc', ?_⟩
    ext e
    simp only [mem_union, mem_insert, mem_singleton, mem_sdiff, mem_erase]
    tauto

/-- A weak splitting has one chord more than the set, so it is no weak shuffle. -/
theorem not_isWeakShuffle_of_isWeakSplitting (h : IsWeakSplitting ρ τ) :
    ¬ IsWeakShuffle ρ τ := by
  obtain ⟨a, b, c, hab, hbc, hac, hab', hbc', rfl⟩ := h
  rintro ⟨a', b', c', d', hab₂, hbc₂, hcd₂, had, hbc'', hac₂, hbd, he⟩
  have hne : (a', d') ≠ (b', c') := fun e => hab₂.ne (congrArg Prod.fst e)
  have hl : (insert (a, b) (insert (b, c) (ρ.erase (a, c)))).card = ρ.card + 1 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem hac]
    · have := card_pos.2 ⟨_, hac⟩
      omega
    · simp [hbc']
    · simp only [mem_insert, mem_erase, Prod.mk.injEq]
      rintro (⟨e, -⟩ | ⟨-, h⟩)
      exacts [hab.ne e, hab' h]
  have hr : (insert (a', c') (insert (b', d') ((ρ.erase (a', d')).erase (b', c')))).card =
      ρ.card := by
    rw [card_insert_of_notMem, card_insert_of_notMem,
      card_erase_of_mem (mem_erase.2 ⟨hne.symm, hbc''⟩), card_erase_of_mem had]
    · have := one_lt_card.2 ⟨_, had, _, hbc'', hne⟩
      omega
    · simp [hbd]
    · simp only [mem_insert, mem_erase, Prod.mk.injEq]
      rintro (⟨e, -⟩ | ⟨-, -, h⟩)
      exacts [hab₂.ne e, hac₂ h]
  rw [he] at hl
  omega

/-- A resolution at a monotone level keeps the multiplicities, and its chords go up. -/
theorem mult_of_isWeak (hρ : ∀ c ∈ ρ, c.1 < c.2)
    (h : IsWeakSplitting ρ τ ∨ IsWeakShuffle ρ τ) :
    ChordIota.mult τ = ChordIota.mult ρ ∧ ∀ c ∈ τ, c.1 < c.2 := by
  rcases h with ⟨a, b, c, hab, hbc, hac, hab', hbc', rfl⟩ |
    ⟨a, b, c, d, hab, hbc, hcd, had, hbc', hac', hbd', rfl⟩
  · refine ⟨funext fun p => ?_, fun e he => ?_⟩
    · rw [ChordIota.mult, ChordIota.mult, sum_insert, sum_insert,
        ← add_sum_erase ρ _ hac, ChordIota.twiceMultiplicity_split hab hbc, add_assoc]
      · simp [hbc']
      · simp only [mem_insert, mem_erase, Prod.mk.injEq]
        rintro (⟨e, -⟩ | ⟨-, h⟩)
        exacts [hab.ne e, hab' h]
    · simp only [mem_insert, mem_erase] at he
      rcases he with rfl | rfl | ⟨-, he⟩
      exacts [hab, hbc, hρ e he]
  · have hne : (b, c) ≠ (a, d) := fun e => hab.ne (congrArg Prod.fst e).symm
    refine ⟨funext fun p => ?_, fun e he => ?_⟩
    · rw [ChordIota.mult, ChordIota.mult, sum_insert, sum_insert,
        ← add_sum_erase ρ _ had, ← add_sum_erase _ _ (mem_erase.2 ⟨hne, hbc'⟩), ← add_assoc,
        ← add_assoc, ChordIota.twiceMultiplicity_shuffle hab hbc hcd]
      · simp [hbd']
      · simp only [mem_insert, mem_erase, Prod.mk.injEq]
        rintro (⟨e, -⟩ | ⟨-, -, h⟩)
        exacts [hab.ne e, hac' h]
    · simp only [mem_insert, mem_erase] at he
      rcases he with rfl | rfl | ⟨-, -, he⟩
      exacts [hab.trans hbc, hbc.trans hcd, hρ e he]

/-- The join is made of the chords kept and the chords joined. -/
theorem joinChordSets_eq (ρ σ : Finset (Fin n × Fin n)) :
    joinChordSets ρ σ = keptLeft ρ σ ∪ keptRight ρ σ ∪
      joinedChords ρ σ := by
  ext c
  simp [joinChordSets, composablePairs, keptLeft, keptRight,
    joinedChords]
  grind

variable (h₁ : Set.InjOn Prod.fst (ρ : Set (Fin n × Fin n)))
  (h₂ : Set.InjOn Prod.snd (ρ : Set (Fin n × Fin n)))
  (h₁' : Set.InjOn Prod.fst (σ : Set (Fin n × Fin n)))
  (h₂' : Set.InjOn Prod.snd (σ : Set (Fin n × Fin n)))
include h₁ h₂ h₁' h₂'

/-- The parts of a join of two monotone levels. -/
theorem join_parts :
    ρ \ keptLeft ρ σ = (composablePairs ρ σ).image Prod.fst ∧
      σ \ keptRight ρ σ = (composablePairs ρ σ).image Prod.snd ∧
      Set.InjOn Prod.fst (composablePairs ρ σ : Set ((Fin n × Fin n) × Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (composablePairs ρ σ : Set ((Fin n × Fin n) × Fin n × Fin n)) ∧
      Set.InjOn (fun q : (Fin n × Fin n) × Fin n × Fin n => (q.1.1, q.2.2))
        (composablePairs ρ σ : Set ((Fin n × Fin n) × Fin n × Fin n)) ∧
      Disjoint (keptLeft ρ σ ∪ keptRight ρ σ) (joinedChords ρ σ) := by
  have hm : ∀ q, q ∈ composablePairs ρ σ ↔ q.1 ∈ ρ ∧ q.2 ∈ σ ∧ q.1.2 = q.2.1 := fun q => by
    simp [composablePairs, and_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, disjoint_left.2 fun c hc hj => ?_⟩
  · ext c
    simp [keptLeft, hm]
    grind
  · ext c
    simp [keptRight, hm]
    grind
  · intro q hq q' hq' e
    obtain ⟨-, ha, hb⟩ := (hm q).1 hq
    obtain ⟨-, ha', hb'⟩ := (hm q').1 hq'
    exact Prod.ext e (h₁' ha ha' (by rw [← hb, ← hb', e]))
  · intro q hq q' hq' e
    obtain ⟨ha, -, hb⟩ := (hm q).1 hq
    obtain ⟨ha', -, hb'⟩ := (hm q').1 hq'
    exact Prod.ext (h₂ ha ha' (by rw [hb, hb', e])) e
  · intro q hq q' hq' e
    obtain ⟨ha, hb, -⟩ := (hm q).1 hq
    obtain ⟨ha', hb', -⟩ := (hm q').1 hq'
    have e₁ : q.1.1 = q'.1.1 := (Prod.ext_iff.1 e).1
    have e₂ : q.2.2 = q'.2.2 := (Prod.ext_iff.1 e).2
    exact Prod.ext (h₁ ha ha' e₁) (h₂' hb hb' e₂)
  · simp only [joinedChords, mem_image, mem_filter, mem_product] at hj
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩ := hj
    rcases mem_union.1 hc with hc | hc
    · obtain ⟨hc, hkeep⟩ := mem_filter.1 hc
      have e : (a.1, b.2) = a := h₁ hc ha rfl
      exact hkeep b hb (e ▸ hab)
    · obtain ⟨hc, hkeep⟩ := mem_filter.1 hc
      have e : (a.1, b.2) = b := h₂' hc hb rfl
      exact hkeep a ha (e ▸ hab)

/-- **No chord is lost in a join** exactly if the kept chords are different. -/
theorem card_joinChordSets_eq_iff :
    (joinChordSets ρ σ).card + (composablePairs ρ σ).card = ρ.card + σ.card ↔
      Disjoint (keptLeft ρ σ) (keptRight ρ σ) := by
  obtain ⟨hl, hr, hf, hs, hj, hd⟩ := join_parts h₁ h₂ h₁' h₂'
  have hjoined : (joinedChords ρ σ).card = (composablePairs ρ σ).card :=
    card_image_of_injOn hj
  have sl : keptLeft ρ σ ⊆ ρ := filter_subset _ _
  have sr : keptRight ρ σ ⊆ σ := filter_subset _ _
  have el := card_sdiff_add_card_eq_card sl
  have er := card_sdiff_add_card_eq_card sr
  rw [hl, card_image_of_injOn hf] at el
  rw [hr, card_image_of_injOn hs] at er
  have hu := card_union_add_card_inter (keptLeft ρ σ)
    (keptRight ρ σ)
  rw [joinChordSets_eq, card_union_of_disjoint hd, disjoint_iff_inter_eq_empty,
    ← card_eq_zero]
  omega

variable (hρ : ∀ a ∈ ρ, a.1 < a.2) (hσ : ∀ b ∈ σ, b.1 < b.2)
include hρ hσ

/-- **A join without loss adds the multiplicities**, and its chords go up. -/
theorem mult_joinChordSets
    (hdisj : Disjoint (keptLeft ρ σ) (keptRight ρ σ)) :
    ChordIota.mult (joinChordSets ρ σ) = ChordIota.mult ρ + ChordIota.mult σ ∧
      ∀ c ∈ joinChordSets ρ σ, c.1 < c.2 := by
  obtain ⟨hl, hr, hf, hs, hj, hd⟩ := join_parts h₁ h₂ h₁' h₂'
  refine ⟨funext fun p => ?_, fun c hc => ?_⟩
  · simp only [Pi.add_apply, ChordIota.mult]
    have sl : keptLeft ρ σ ⊆ ρ := filter_subset _ _
    have sr : keptRight ρ σ ⊆ σ := filter_subset _ _
    rw [← sum_sdiff sl, ← sum_sdiff sr, hl, hr,
      sum_image hf, sum_image hs, joinChordSets_eq, sum_union hd, sum_union hdisj]
    have e : ∑ c ∈ joinedChords ρ σ, twiceMultiplicity c p =
        ∑ q ∈ composablePairs ρ σ,
          (twiceMultiplicity q.1 p + twiceMultiplicity q.2 p) := by
      refine (sum_image hj).trans (sum_congr rfl fun q hq => ?_)
      simp only [composablePairs, mem_filter, mem_product] at hq
      obtain ⟨⟨a, b⟩, c, d⟩ := q
      obtain ⟨⟨ha, hb⟩, e⟩ := hq
      dsimp only at e ha hb
      subst e
      exact ChordIota.twiceMultiplicity_split (hρ _ ha) (hσ _ hb) p
    rw [e, sum_add_distrib]
    abel
  · rw [joinChordSets_eq, mem_collision] at hc
    rcases hc with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨a, ha, b, hb, e, rfl⟩
    exacts [hρ c hc, hσ c hc, (hρ a ha).trans (e ▸ hσ b hb)]

end BorderedFloer
