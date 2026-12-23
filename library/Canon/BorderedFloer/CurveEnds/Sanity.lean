import Canon.BorderedFloer.CurveEnds
import Canon.BorderedFloer.StrandsAlgebra.Sanity
import Canon.Lemmas.BorderedFloer.ChordAlgebra.Collisions
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.RectangleCurve
import Canon.Lemmas.BorderedFloer.SphereDiagram
import Canon.Lemmas.BorderedFloer.TriangleCurve
import Mathlib.Data.Fintype.Pi

/-!
# Tests for the ends of one-dimensional spaces of curves

* Values of joins, weak splittings and weak shuffles; each lowers the index of a class by one.
* Smoothing a crossing of a strand diagram is a weak splitting or a weak shuffle of its chords.
* The join on the chords of strand diagrams: it holds the moving strands of the composite, tells
  which sets of chords are composable, and gives the product of `a₀(ρ)` and `a₀(σ)`.
* On the sphere, where no curve is rigid, there are no ends.
* The triangle with one chord is what is left where its level meets an empty one; a further level
  after these is kept, and then nothing is left.
* Two rectangles with two levels each are two stories of the sum of their classes, cut in the
  middle of the four levels.
* The conditions on the index say that the source of the space is glued from that of the end: the
  Euler characteristic is one more for a splitting or a shuffle and the same for a collision.
* The join curve ends of one chord with one inner point, and the odd shuffle ends of one nested
  pair, are the curves with the one split or shuffled set.
-/

namespace BorderedFloer.CurveEndsTest

open BorderedFloer AnalyticBorderedDiagram

/-- The composable pairs are those where the first chord ends at the start of the second. -/
theorem composablePairs_values :
    composablePairs ({(0, 1)} : Finset (Fin 4 × Fin 4)) {(1, 2)} = {((0, 1), (1, 2))} ∧
      composablePairs ({(1, 2)} : Finset (Fin 4 × Fin 4)) {(0, 1)} = ∅ := by
  decide

/-- The join concatenates composable pairs only, and depends on the order. -/
theorem joinChordSets_values :
    joinChordSets ({(0, 1)} : Finset (Fin 4 × Fin 4)) {(1, 2)} = {(0, 2)} ∧
      joinChordSets ({(1, 2)} : Finset (Fin 4 × Fin 4)) {(0, 1)} = {(0, 1), (1, 2)} ∧
      joinChordSets ({(0, 1)} : Finset (Fin 4 × Fin 4)) {(2, 3)} = {(0, 1), (2, 3)} ∧
      joinChordSets ({(0, 1), (3, 4)} : Finset (Fin 8 × Fin 8)) {(1, 2), (4, 5)} =
        {(0, 2), (3, 5)} ∧
      joinChordSets ({(0, 1), (3, 4)} : Finset (Fin 8 × Fin 8)) {(1, 2), (6, 7)} =
        {(0, 2), (3, 4), (6, 7)} ∧
      joinChordSets (∅ : Finset (Fin 4 × Fin 4)) {(1, 2)} = {(1, 2)} := by
  decide

/-- A weak splitting cuts one chord at an inner point. -/
theorem isWeakSplitting_values :
    IsWeakSplitting ({(0, 2)} : Finset (Fin 4 × Fin 4)) {(0, 1), (1, 2)} ∧
      IsWeakSplitting ({(0, 3), (1, 2)} : Finset (Fin 4 × Fin 4)) {(0, 2), (1, 2), (2, 3)} ∧
      ¬ IsWeakSplitting ({(0, 1), (1, 2)} : Finset (Fin 4 × Fin 4)) {(0, 2)} ∧
      ¬ IsWeakSplitting ({(0, 2)} : Finset (Fin 4 × Fin 4)) {(0, 1), (2, 3)} ∧
      ¬ IsWeakSplitting ({(0, 2), (0, 1)} : Finset (Fin 4 × Fin 4)) {(0, 1), (1, 2)} := by
  unfold IsWeakSplitting
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A weak shuffle interleaves a nested pair, not the other way round. -/
theorem isWeakShuffle_values :
    IsWeakShuffle ({(0, 3), (1, 2)} : Finset (Fin 4 × Fin 4)) {(0, 2), (1, 3)} ∧
      ¬ IsWeakShuffle ({(0, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) {(0, 3), (1, 2)} ∧
      ¬ IsWeakShuffle ({(0, 1), (2, 3)} : Finset (Fin 4 × Fin 4)) {(0, 2), (1, 3)} ∧
      ¬ IsWeakShuffle ({(0, 3), (1, 2)} : Finset (Fin 4 × Fin 4)) {(0, 3), (1, 2)} := by
  unfold IsWeakShuffle
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A weak splitting adds one chord. -/
theorem isWeakSplitting_card {n : ℕ} {ρ ρ' : Finset (Fin n × Fin n)} (h : IsWeakSplitting ρ ρ') :
    ρ'.card = ρ.card + 1 := by
  obtain ⟨a, b, c, hab, hbc, hm, h1, h2, rfl⟩ := h
  have hne : (a, b) ≠ (b, c) := fun e => hab.ne (Prod.ext_iff.1 e).1
  have e1 : (b, c) ∉ ρ.erase (a, c) := fun e => h2 (Finset.mem_of_mem_erase e)
  have e2 : (a, b) ∉ insert (b, c) (ρ.erase (a, c)) := fun e =>
    (Finset.mem_insert.1 e).elim hne fun e => h1 (Finset.mem_of_mem_erase e)
  rw [Finset.card_insert_of_notMem e2, Finset.card_insert_of_notMem e1,
    Finset.card_erase_add_one hm]

/-- A weak shuffle keeps the number of chords. -/
theorem isWeakShuffle_card {n : ℕ} {ρ ρ' : Finset (Fin n × Fin n)} (h : IsWeakShuffle ρ ρ') :
    ρ'.card = ρ.card := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hm, hm', h1, h2, rfl⟩ := h
  have hne : (a, c) ≠ (b, d) := fun e => hab.ne (Prod.ext_iff.1 e).1
  have hne' : (b, c) ≠ (a, d) := fun e => hab.ne' (Prod.ext_iff.1 e).1
  have e1 : (b, d) ∉ (ρ.erase (a, d)).erase (b, c) := fun e =>
    h2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase e))
  have e2 : (a, c) ∉ insert (b, d) ((ρ.erase (a, d)).erase (b, c)) := fun e =>
    (Finset.mem_insert.1 e).elim hne fun e =>
      h1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase e))
  rw [Finset.card_insert_of_notMem e2, Finset.card_insert_of_notMem e1,
    Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hne', hm'⟩), Finset.card_erase_add_one hm]

/-- **Consistent sets**: where no two chords of `ρ` share an initial or a final point, any chord and
any inner point of it give a weak splitting. -/
theorem isWeakSplitting_iff {n : ℕ} {ρ ρ' : Finset (Fin n × Fin n)}
    (h₁ : Set.InjOn Prod.fst (ρ : Set (Fin n × Fin n)))
    (h₂ : Set.InjOn Prod.snd (ρ : Set (Fin n × Fin n))) :
    IsWeakSplitting ρ ρ' ↔ ∃ a b c, a < b ∧ b < c ∧ (a, c) ∈ ρ ∧
      ρ' = insert (a, b) (insert (b, c) (ρ.erase (a, c))) := by
  refine ⟨fun ⟨a, b, c, hab, hbc, hm, _, _, e⟩ => ⟨a, b, c, hab, hbc, hm, e⟩,
    fun ⟨a, b, c, hab, hbc, hm, e⟩ => ⟨a, b, c, hab, hbc, hm, fun h => ?_, fun h => ?_, e⟩⟩
  · exact hbc.ne (congrArg Prod.snd (h₁ h hm rfl))
  · exact hab.ne' (congrArg Prod.fst (h₂ h hm rfl))

/-- **Consistent sets**: there any nested pair gives a weak shuffle. -/
theorem isWeakShuffle_iff {n : ℕ} {ρ ρ' : Finset (Fin n × Fin n)}
    (h₁ : Set.InjOn Prod.fst (ρ : Set (Fin n × Fin n)))
    (h₂ : Set.InjOn Prod.snd (ρ : Set (Fin n × Fin n))) :
    IsWeakShuffle ρ ρ' ↔ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ (a, d) ∈ ρ ∧ (b, c) ∈ ρ ∧
      ρ' = insert (a, c) (insert (b, d) ((ρ.erase (a, d)).erase (b, c))) := by
  refine ⟨fun ⟨a, b, c, d, hab, hbc, hcd, hm, hm', _, _, e⟩ =>
      ⟨a, b, c, d, hab, hbc, hcd, hm, hm', e⟩,
    fun ⟨a, b, c, d, hab, hbc, hcd, hm, hm', e⟩ =>
      ⟨a, b, c, d, hab, hbc, hcd, hm, hm', fun h => ?_, fun h => ?_, e⟩⟩
  · exact hcd.ne (congrArg Prod.snd (h₁ h hm rfl))
  · exact hab.ne' (congrArg Prod.fst (h₂ h hm rfl))

/-- The source's count: the splitting of `[0, 2]` and the shuffle of `[0, 3]`, `[1, 2]` lower `ι`
by one, and colliding `[0, 1]`, `[1, 2]` keeps `ι` and loses a level, so each end has index one
less. -/
theorem index_drops :
    twiceIotaSequence ([{(0, 1), (1, 2)}] : List (Finset (Fin 4 × Fin 4))) =
        twiceIotaSequence ([{(0, 2)}] : List (Finset (Fin 4 × Fin 4))) - 2 ∧
      twiceIotaSequence ([{(0, 2), (1, 3)}] : List (Finset (Fin 4 × Fin 4))) =
        twiceIotaSequence ([{(0, 3), (1, 2)}] : List (Finset (Fin 4 × Fin 4))) - 2 ∧
      twiceIotaSequence ([joinChordSets {(0, 1)} {(1, 2)}] : List (Finset (Fin 4 × Fin 4))) =
        twiceIotaSequence ([{(0, 1)}, {(1, 2)}] : List (Finset (Fin 4 × Fin 4))) := by
  decide

/-! ### Strand diagrams -/

section Strands

open Strand StrandsAlgebra Finset

variable {n : ℕ}

/-- **The chords of a join**: those of both sets that no chord of the other follows or precedes,
and the concatenations of the composable pairs. -/
theorem mem_joinChordSets {ρ σ : Finset (Fin n × Fin n)} {c : Fin n × Fin n} :
    c ∈ joinChordSets ρ σ ↔ (c ∈ ρ ∧ ∀ b ∈ σ, c.2 ≠ b.1) ∨ (c ∈ σ ∧ ∀ a ∈ ρ, a.2 ≠ c.1) ∨
      ∃ a ∈ ρ, ∃ b ∈ σ, a.2 = b.1 ∧ (a.1, b.2) = c := by
  simp only [joinChordSets, composablePairs, mem_union, mem_sdiff, mem_image, mem_filter,
    mem_product, Prod.exists]
  grind

/-- **The join of two sets of Reeb chords is a set of Reeb chords**: its pairs go up. -/
theorem lt_of_mem_joinChordSets {ρ σ : Finset (Fin n × Fin n)} (hρ : ∀ c ∈ ρ, c.1 < c.2)
    (hσ : ∀ c ∈ σ, c.1 < c.2) : ∀ c ∈ joinChordSets ρ σ, c.1 < c.2 := by
  intro c hc
  rcases mem_joinChordSets.1 hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨a, ha, b, hb, hab, rfl⟩
  · exact hρ c h
  · exact hσ c h
  · exact (hρ a ha).trans (hab ▸ hσ b hb)

/-- **The moving strands of a composite** are the join of those of the two diagrams. -/
theorem moving_comp_eq {f g : Strand n} (h : f.target = g.source) :
    (f.comp g).moving = joinChordSets f.moving g.moving := by
  ext c
  rw [(moving_comp h).2, mem_collision, mem_joinChordSets]

/-- **The source's consistent sets**: where the chords of `ρ` and `σ` are the moving strands of two
diagrams that can be composed, no two chords of `ρ ⊎ σ` share an initial or a final point. -/
theorem injOn_joinChordSets {f g : Strand n} (h : f.target = g.source) :
    Set.InjOn Prod.fst (joinChordSets f.moving g.moving : Set (Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (joinChordSets f.moving g.moving : Set (Fin n × Fin n)) := by
  rw [← moving_comp_eq h]
  refine ⟨fun p hp q hq e => Prod.ext e ?_, fun p hp q hq e => Prod.ext ?_ e⟩
  · have h₁ := (mem_moving.1 hp).1
    rw [e, (mem_moving.1 hq).1] at h₁
    exact (Option.some.inj h₁).symm
  · exact (f.comp g).inj (mem_moving.1 hp).1 ((mem_moving.1 hq).1.trans (congrArg some e.symm))

/-- **Smoothed crossings**: undoing one crossing of a strand diagram splits a chord, where a moving
strand meets a horizontal one, or shuffles two chords, where two moving strands meet. -/
theorem isWeakSplitting_or_isWeakShuffle_smooth {f : Strand n} {q : Fin n × Fin n}
    (hq : q ∈ inversions f.value) :
    IsWeakSplitting f.moving (f.smooth q hq).moving ∨
      IsWeakShuffle f.moving (f.smooth q hq).moving := by
  obtain ⟨m, l, hi, hj, hij, hjm, hml⟩ := exists_of_mem_inversions hq
  have hil : (q.1, l) ∈ f.moving := mem_moving.2 ⟨hi, (hij.trans_le (hjm.trans hml.le)).ne⟩
  have h₁ : (q.1, m) ∉ f.moving := fun h =>
    hml.ne (Option.some.inj ((mem_moving.1 h).1.symm.trans hi))
  have h₂ : (q.2, l) ∉ f.moving := fun h =>
    hml.ne' (Option.some.inj ((mem_moving.1 h).1.symm.trans hj))
  have he : (f.smooth q hq).moving = (f.moving \ {(q.1, l), (q.2, m)}) ∪ {(q.1, m), (q.2, l)} := by
    rw [moving_swap hi hj hij.ne rfl, filter_true_of_mem]
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact (hij.trans_le hjm).ne
    · rw [mem_singleton.1 hc]
      exact (hjm.trans_lt hml).ne
  rcases eq_or_lt_of_le hjm with rfl | hjm
  · refine .inl ⟨q.1, q.2, l, hij, hml, hil, h₁, h₂, he.trans ?_⟩
    have hne : (q.2, q.2) ∉ f.moving := fun h => (mem_moving.1 h).2 rfl
    ext c
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, mem_erase]
    grind
  · refine .inr ⟨q.1, q.2, m, l, hij, hjm, hml, hil, mem_moving.2 ⟨hj, hjm.ne⟩, h₁, h₂,
      he.trans ?_⟩
    ext c
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, mem_erase]
    tauto

/-- The inversions of a diagram are the pairs of strands that cross. -/
theorem mem_inversions_value {f : Strand n} {p : Fin n × Fin n} :
    p ∈ inversions f.value ↔ p.1 < p.2 ∧ ∃ a b, f.1 p.1 = some a ∧ f.1 p.2 = some b ∧ b < a := by
  rw [mem_inversions]
  rcases h₁ : f.1 p.1 with _ | a <;> rcases h₂ : f.1 p.2 with _ | b <;> simp [value, h₁, h₂]

/-- Two diagrams have a product other than zero just when no two strands cross in both. -/
theorem composable_iff_not_twice {f g : Strand n} (h : f.target = g.source) :
    f.Composable g ↔ ∀ i i' m m' a a', i < i' → m' < m → f.1 i = some m → f.1 i' = some m' →
      g.1 m = some a → g.1 m' = some a' → a' < a := by
  refine ⟨fun ⟨_, e⟩ i i' m m' a a' hi hm h₁ h₂ h₃ h₄ => ?_, fun H => ⟨h, ?_⟩⟩
  · by_contra hlt
    have hne : a ≠ a' := fun e => hm.ne (g.inj h₄ (h₃.trans (congrArg some e)))
    have hlt' : a < a' := lt_of_le_of_ne (not_lt.1 hlt) hne
    have hf : (i, i') ∈ inversions f.value := mem_inversions_value.2 ⟨hi, m, m', h₁, h₂, hm⟩
    have hg : (m', m) ∈ inversions g.value := mem_inversions_value.2 ⟨hm, a', a, h₄, h₃, hlt'⟩
    have hc : (f.smooth _ hf).comp (g.smooth _ hg) = f.comp g := by
      ext l : 1
      show (f.1 (Equiv.swap i i' l)).bind (fun b => g.1 (Equiv.swap m' m b)) = (f.1 l).bind g.1
      by_cases e₁ : l = i
      · subst e₁; simp [h₁, h₂]
      · by_cases e₂ : l = i'
        · subst e₂; simp [h₁, h₂]
        · rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂]
          rcases hl : f.1 l with _ | b
          · rfl
          · have n₁ : b ≠ m := fun e => e₁ (f.inj (hl.trans (congrArg some e)) h₁)
            have n₂ : b ≠ m' := fun e => e₂ (f.inj (hl.trans (congrArg some e)) h₂)
            simp [Equiv.swap_apply_of_ne_of_ne n₂ n₁]
    have l₁ := inv_comp_le (f.smooth _ hf) (g.smooth _ hg)
    have l₂ : (f.smooth _ hf).inv < f.inv := card_inversions_swap_lt hf
    have l₃ : (g.smooth _ hg).inv < g.inv := card_inversions_swap_lt hg
    rw [hc] at l₁
    omega
  · refine le_antisymm (inv_comp_le f g) ?_
    have hpre : ∀ m : Fin n, ∃ i, m ∈ f.target → f.1 i = some m := fun m => by
      by_cases hm : m ∈ f.target
      · obtain ⟨i, hi⟩ := mem_target.1 hm
        exact ⟨i, fun _ => hi⟩
      · exact ⟨m, fun h => absurd h hm⟩
    choose pre hpre using hpre
    rw [Strand.inv, Strand.inv, Strand.inv, ← card_disjSum]
    have hB : ∀ q ∈ inversions g.value, f.1 (pre q.1) = some q.1 ∧ f.1 (pre q.2) = some q.2 ∧
        pre q.1 < pre q.2 := fun q hq => by
      obtain ⟨hlt, a, b, ha, hb, hba⟩ := mem_inversions_value.1 hq
      have e₁ := hpre q.1 (h ▸ mem_source.2 ⟨a, ha⟩)
      have e₂ := hpre q.2 (h ▸ mem_source.2 ⟨b, hb⟩)
      refine ⟨e₁, e₂, lt_of_not_ge fun hle => ?_⟩
      have hne : pre q.2 ≠ pre q.1 := fun e => hlt.ne (Option.some.inj (e₁.symm.trans (e ▸ e₂)))
      exact (H _ _ _ _ _ _ (lt_of_le_of_ne hle hne) hlt e₂ e₁ hb ha).asymm hba
    refine card_le_card_of_injOn (Sum.elim id fun q => (pre q.1, pre q.2)) ?_ ?_
    · rintro (q | q) hq
      · obtain ⟨hlt, a, b, ha, hb, hba⟩ := mem_inversions_value.1 (inl_mem_disjSum.1 hq)
        obtain ⟨c, hc⟩ := mem_source.1 (h ▸ mem_target.2 ⟨_, ha⟩)
        obtain ⟨d, hd⟩ := mem_source.1 (h ▸ mem_target.2 ⟨_, hb⟩)
        exact mem_inversions_value.2 ⟨hlt, c, d, by simp [comp_apply, ha, hc],
          by simp [comp_apply, hb, hd], H _ _ _ _ _ _ hlt hba ha hb hc hd⟩
      · have hq' := inr_mem_disjSum.1 hq
        obtain ⟨e₁, e₂, hlt⟩ := hB q hq'
        obtain ⟨-, a, b, ha, hb, hba⟩ := mem_inversions_value.1 hq'
        exact mem_inversions_value.2 ⟨hlt, a, b, by simp [comp_apply, e₁, ha],
          by simp [comp_apply, e₂, hb], hba⟩
    · have key : ∀ q ∈ inversions f.value, ∀ r ∈ inversions g.value,
          q ≠ (pre r.1, pre r.2) := by
        rintro q hq r hr rfl
        obtain ⟨-, a, b, ha, hb, hba⟩ := mem_inversions_value.1 hq
        obtain ⟨e₁, e₂, -⟩ := hB r hr
        obtain rfl := Option.some.inj (ha.symm.trans e₁)
        obtain rfl := Option.some.inj (hb.symm.trans e₂)
        exact hba.asymm (mem_inversions_value.1 hr).1
      rintro (q | q) hq (r | r) hr e
      · exact congrArg _ e
      · exact absurd e (key q (inl_mem_disjSum.1 hq) r (inr_mem_disjSum.1 hr))
      · exact absurd e.symm (key r (inl_mem_disjSum.1 hr) q (inr_mem_disjSum.1 hq))
      · obtain ⟨e₁, e₂, -⟩ := hB q (inr_mem_disjSum.1 hq)
        obtain ⟨e₃, e₄, -⟩ := hB r (inr_mem_disjSum.1 hr)
        obtain ⟨p₁, p₂⟩ := Prod.mk.inj (e : (pre q.1, pre q.2) = (pre r.1, pre r.2))
        exact congrArg _ (Prod.ext (Option.some.inj (e₁.symm.trans (p₁ ▸ e₃)))
          (Option.some.inj (e₂.symm.trans (p₂ ▸ e₄))))

/-- **Composable sets of chords**: the sets `ρ` and `σ` of moving strands of two diagrams that fit
have a product other than zero just when no chord `p` of `ρ` and `q` of `σ` cross twice in `ρ ⊎ σ`.
Here `j` is the end of the chord which `p` is joined to, or else its own, and `i` the start of the
chord which `q` is joined to, or else its own. -/
theorem composable_iff_joinChordSets {f g : Strand n} (h : f.target = g.source) :
    f.Composable g ↔ ¬ ∃ p ∈ f.moving, ∃ q ∈ g.moving, ∃ i j,
      ((i, q.1) ∈ f.moving ∨ i = q.1 ∧ ∀ l, (l, q.1) ∉ f.moving) ∧
        ((p.2, j) ∈ g.moving ∨ j = p.2 ∧ ∀ l, (p.2, l) ∉ g.moving) ∧
        p.1 < i ∧ q.1 < p.2 ∧ j < q.2 := by
  rw [composable_iff_not_twice h]
  constructor
  · rintro H ⟨p, hp, q, hq, i, j, hi, hj, h₁, h₂, h₃⟩
    obtain ⟨hp', -⟩ := mem_moving.1 hp
    obtain ⟨hq', -⟩ := mem_moving.1 hq
    have hi' : f.1 i = some q.1 := by
      rcases hi with hi | ⟨rfl, hi⟩
      · exact (mem_moving.1 hi).1
      · obtain ⟨l, hl⟩ := mem_target.1 (h ▸ mem_source.2 ⟨_, hq'⟩)
        by_cases e : l = q.1
        · rwa [e] at hl
        · exact absurd (mem_moving.2 ⟨hl, e⟩) (hi l)
    have hj' : g.1 p.2 = some j := by
      rcases hj with hj | ⟨rfl, hj⟩
      · exact (mem_moving.1 hj).1
      · exact apply_eq_self (h ▸ mem_target.2 ⟨_, hp'⟩) hj
    exact (H _ _ _ _ _ _ h₁ h₂ hp' hi' hj' hq').asymm h₃
  · intro H i i' m m' a a' hi hm h₁ h₂ h₃ h₄
    by_contra hlt
    have hlt' : a < a' := lt_of_le_of_ne (not_lt.1 hlt) fun e =>
      hm.ne (g.inj h₄ (h₃.trans (congrArg some e)))
    have l₂ := f.le h₂
    have l₃ := g.le h₃
    refine H ⟨(i, m), mem_moving.2 ⟨h₁, ?_⟩, (m', a'), mem_moving.2 ⟨h₄, ?_⟩, i', a, ?_, ?_, hi, hm,
      hlt'⟩
    · exact ((hi.trans_le l₂).trans hm).ne
    · exact ((hm.trans_le l₃).trans hlt').ne
    · by_cases e : i' = m'
      · exact .inr ⟨e, fun l hl => (mem_moving.1 hl).2 (f.inj (mem_moving.1 hl).1 (e ▸ h₂))⟩
      · exact .inl (mem_moving.2 ⟨h₂, e⟩)
    · by_cases e : m = a
      · refine .inr ⟨e.symm, fun l hl => (mem_moving.1 hl).2 ?_⟩
        exact e.trans (Option.some.inj (h₃.symm.trans (mem_moving.1 hl).1))
      · exact .inl (mem_moving.2 ⟨h₃, e⟩)

/-- **The product of `a₀(ρ)` and `a₀(σ)`** on the initial points of a diagram with the moving
strands `ρ`: it is that of `a₀(ρ ⊎ σ)` where `ρ` and `σ` are composable, and zero otherwise. -/
theorem idempotent_mul_chordSum_mul {f g : Strand n} (h : f.target = g.source) :
    single (idStrand f.source) * StrandsAlgebra.chordSum f.moving *
        StrandsAlgebra.chordSum g.moving =
      if f.Composable g then
        single (idStrand f.source) *
          StrandsAlgebra.chordSum (joinChordSets f.moving g.moving) else 0 := by
  have e : single f * single (idStrand g.source) = single f := by
    rw [StrandsAlgebraTest.single_mul_single, ← h, if_pos, (idStrand_comp f).2]
    exact ⟨(target_idStrand _).2.1.symm, by rw [(idStrand_comp f).2, (target_idStrand _).2.2]; rfl⟩
  rw [StrandsAlgebraTest.basis_chords.1, ← e, mul_assoc, StrandsAlgebraTest.basis_chords.1,
    StrandsAlgebraTest.single_mul_single, ← moving_comp_eq h, ← (target_comp h).2,
    StrandsAlgebraTest.basis_chords.1]
  rfl

end Strands

/-! ### Curves -/

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
  (J : H.StructureFamily) (x y : H.Generator) (n : H.Surface → ℤ)

/-- **Only spaces of index two have two-story ends**, as the index of two stories adds up. -/
theorem embeddedIndex_of_mem_twoStoryEnds {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {e : {w : Set H.Surface // H.IsGenerator w} × ℕ × H.MapClass × H.MapClass}
    (he : e ∈ H.twoStoryEnds J x y n ρs) : H.embeddedIndex x y n ρs = 2 := by
  obtain ⟨-, n₁, n₂, hn, h₁, h₂, hc, hd⟩ := he
  obtain ⟨⟨V, hV, hJ⟩, S, _, u, v, -, hu, hcurve, -⟩ := exists_isEmbeddedCurve hc
  obtain ⟨-, S', _, u', v', -, hu', hcurve', -⟩ := exists_isEmbeddedCurve hd
  have h := embeddedIndex_add (J := J) hV hJ
    (show _ ∈ H.curves J x e.1 n₁ (ρs.take e.2.1) from ⟨_, _, _, _, _, _, u, v, hcurve, hu, rfl⟩)
    (show _ ∈ H.curves J e.1 y n₂ (ρs.drop e.2.1) from
      ⟨_, _, _, _, _, _, u', v', hcurve', hu', rfl⟩)
  rw [List.take_append_drop, h₁, h₂] at h
  rw [← embeddedIndex_congr (n := n₁ + n₂) (n' := n) fun a ha => hn a ha, h]
  norm_num

/-- In a space of index two the curves of index one with one set of chords changed are those whose
source gives that of the space when a disc is glued to two of its punctures: its Euler
characteristic is one more. -/
theorem embeddedIndex_eq_one_iff {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : H.embeddedIndex x y n ρs = 2)
    (hl : ρs'.length = ρs.length) :
    H.embeddedIndex x y n ρs' = 1 ↔
      H.embeddedCharacteristic x y n ρs' = H.embeddedCharacteristic x y n ρs + 1 := by
  simp only [embeddedIndex, embeddedCharacteristic, hl] at h ⊢
  constructor <;> intro h' <;> linarith

/-- Those with two levels joined are the ones with a source of the same Euler characteristic, as
arcs are contracted. -/
theorem embeddedIndex_eq_one_iff_of_join {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : H.embeddedIndex x y n ρs = 2) (hl : ρs'.length + 1 = ρs.length) :
    H.embeddedIndex x y n ρs' = 1 ↔
      H.embeddedCharacteristic x y n ρs' = H.embeddedCharacteristic x y n ρs := by
  have hl' : (ρs'.length : ℚ) + 1 = ρs.length := by exact_mod_cast hl
  simp only [embeddedIndex, embeddedCharacteristic] at h ⊢
  constructor <;> intro h' <;> linarith

/-- Chords between neighbouring points cannot split, so no join curve runs off. -/
theorem joinCurveEnds_short (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (h : ∀ ρ ∈ ρs, ∀ c ∈ ρ, (c.2 : ℕ) ≤ c.1 + 1) : H.joinCurveEnds J x y n ρs = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨he, ⟨a, b, c, hab, hbc, hm, -⟩, -⟩
  have := h _ (List.getElem_mem he) _ hm
  simp only [Fin.lt_def] at hab hbc
  simp only at this
  omega

/-- A single chord has no nested pair, so no odd shuffle curve runs off. -/
theorem oddShuffleEnds_single (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (h : ∀ ρ ∈ ρs, ρ.card ≤ 1) : H.oddShuffleEnds J x y n ρs = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨he, ⟨a, b, c, d, hab, -, -, hm, hm', -⟩, -⟩
  exact hab.ne (Prod.ext_iff.1 (Finset.card_le_one.1 (h _ (List.getElem_mem he)) _ hm _ hm')).1

/-- One level alone collides with nothing. -/
theorem collisionEnds_single (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    H.collisionEnds J x y n [ρ] = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨he, -⟩
  simp at he

open DiagramModels in
/-- On the sphere a curve has index zero, so there are no two-story ends. -/
theorem sphere_twoStoryEnds (J : sphereDiagram.StructureFamily)
    (n : sphereDiagram.Surface → ℤ) (ρs : List (Finset (Fin (4 * 0) × Fin (4 * 0)))) :
    sphereDiagram.twoStoryEnds J sphereGenerator sphereGenerator n ρs = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨-, n₁, n₂, -, hi, -, he, -⟩
  obtain ⟨_, S, _, u, v, -, hn, hu, -⟩ := exists_isEmbeddedCurve he
  have := sphere_curve_isEmpty hu
  replace hi := (sphere_embeddedIndex _ e.1 n₁ (sphere_domain_eq_zero hn) _).symm.trans hi
  have hl : (ρs.take e.2.1).length = 1 := by exact_mod_cast hi
  obtain ⟨ρ, hρ⟩ := List.length_eq_one_iff.1 hl
  exact Finset.not_nonempty_iff_eq_empty.2 (noPoints_chords ρ)
    (hu.nonempty_chords ρ (by rw [hρ]; exact List.mem_singleton_self ρ))

open AnalyticDiagramTest TriangleCurve in
/-- The index of the class of the triangle with other chords. -/
theorem triangle_embeddedIndex (ρs : List (Finset (Fin 4 × Fin 4))) :
    diagonalTorus.embeddedIndex start finish multiplicity ρs =
      1 / 2 + ρs.length + (twiceIotaSequence ρs : ℚ) / 2 := by
  have h1 : ∑ᶠ a ∈ start.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) multiplicity a = 1 / 4 :=
    finsum_mem_singleton.trans (pointMeasureAt_corner (Or.inl rfl))
  have h2 : ∑ᶠ a ∈ finish.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) multiplicity a = 1 / 4 :=
    finsum_mem_singleton.trans (pointMeasureAt_corner (Or.inr rfl))
  rw [AnalyticBorderedDiagram.embeddedIndex, eulerMeasure_triangle, h1, h2]
  ring

open AnalyticDiagramTest TriangleCurve in
/-- **Value.** An empty level joined with the chord of the triangle leaves the triangle; with a
third level, which the collision keeps, the index is no longer one. -/
theorem collisionEnds_triangle :
    (diagonalTorus.collisionEnds structureFamily start finish multiplicity
        [∅, {((0 : Fin 4), (1 : Fin 4))}]).Nonempty ∧
      diagonalTorus.collisionEnds structureFamily start finish multiplicity
        [{((0 : Fin 4), (1 : Fin 4))}, ∅, {((2 : Fin 4), (3 : Fin 4))}] = ∅ := by
  have e : joinChordSets (∅ : Finset (Fin 4 × Fin 4)) {((0 : Fin 4), (1 : Fin 4))} =
      {((0 : Fin 4), (1 : Fin 4))} := by decide
  obtain ⟨O, hO, -⟩ := isCurve_triangle.exists_mem
    ⟨Set.univ, Filter.univ_mem, smul_I_mem_structuresSplitOver _ _⟩ isDomain_triangle
  refine ⟨⟨(0, O), Nat.one_lt_two, ?_, ?_, ?_⟩, Set.eq_empty_of_forall_notMem ?_⟩
  · show (joinChordSets (∅ : Finset (Fin 4 × Fin 4)) {(0, 1)}).card +
      (composablePairs (∅ : Finset (Fin 4 × Fin 4)) {(0, 1)}).card =
        (∅ : Finset (Fin 4 × Fin 4)).card + ({(0, 1)} : Finset (Fin 4 × Fin 4)).card
    decide
  · simpa [e] using embeddedIndex_triangle
  · simpa [e] using hO
  · have e0 : twiceIotaSequence [joinChordSets {((0 : Fin 4), (1 : Fin 4))} ∅,
        {((2 : Fin 4), (3 : Fin 4))}] = -2 := by decide
    have e1 : twiceIotaSequence [{((0 : Fin 4), (1 : Fin 4))},
        joinChordSets ∅ {((2 : Fin 4), (3 : Fin 4))}] = -2 := by decide
    rintro ⟨i, O'⟩ ⟨hi, -, hindex, -⟩
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;>
      simp only [triangle_embeddedIndex, List.getElem_cons_zero, List.getElem_cons_succ,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append,
        List.cons_append, List.length_cons, List.length_nil, zero_add, e0, e1] at hindex <;>
      norm_num at hindex

open AnalyticDiagramTest RectangleCurve SolidTorusCrossing in
/-- **Value.** On the solid torus the rectangle followed by itself: the cut is after the second of
the four levels, each story having index one. -/
theorem twoStoryEnds_rectangle :
    ∃ O, ((gen, 2, O, O) : {w : Set solidTorus.Surface // solidTorus.IsGenerator w} × ℕ ×
        solidTorus.MapClass × solidTorus.MapClass) ∈
      solidTorus.twoStoryEnds RectangleCurve.structureFamily gen gen
        (fun a => RectangleCurve.multiplicity a + RectangleCurve.multiplicity a)
        (chordSets ++ chordSets) := by
  obtain ⟨O, hO, -⟩ := isCurve_rectangle.exists_mem
    ⟨Set.univ, Filter.univ_mem, smul_I_mem_structuresSplitOver _ _⟩ isDomain_rectangle
  exact ⟨O, by simp [chordSets], _, _, fun _ _ => rfl, embeddedIndex_rectangle,
    embeddedIndex_rectangle, hO, hO⟩

open AnalyticDiagramTest in
/-- **Values.** The one weak splitting of `[0, 2]` gives the join curve ends, the one weak shuffle
of `[0, 3]`, `[1, 2]` the odd shuffle ends: curves of index one with the new set at that level. -/
theorem joinCurveEnds_value (J : solidTorus.StructureFamily) (x y : solidTorus.Generator)
    (n : solidTorus.Surface → ℤ) :
    solidTorus.joinCurveEnds J x y n [{((0 : Fin 4), (2 : Fin 4))}] =
        {e | e.1 = 0 ∧ e.2.1 = {((0 : Fin 4), (1 : Fin 4)), (1, 2)} ∧
          solidTorus.embeddedIndex x y n [{((0 : Fin 4), (1 : Fin 4)), (1, 2)}] = 1 ∧
          e.2.2 ∈ solidTorus.moduliSpace J x y n [{((0 : Fin 4), (1 : Fin 4)), (1, 2)}]} ∧
      solidTorus.oddShuffleEnds J x y n [{((0 : Fin 4), (3 : Fin 4)), (1, 2)}] =
        {e | e.1 = 0 ∧ e.2.1 = {((0 : Fin 4), (2 : Fin 4)), (1, 3)} ∧
          solidTorus.embeddedIndex x y n [{((0 : Fin 4), (2 : Fin 4)), (1, 3)}] = 1 ∧
          e.2.2 ∈ solidTorus.moduliSpace J x y n [{((0 : Fin 4), (2 : Fin 4)), (1, 3)}]} := by
  have h1 : ∀ ρ : Finset (Fin 4 × Fin 4), IsWeakSplitting {((0 : Fin 4), (2 : Fin 4))} ρ ↔
      ρ = {((0 : Fin 4), (1 : Fin 4)), (1, 2)} := fun ρ => by
    constructor
    · rintro ⟨a, b, c, hab, hbc, hm, -, -, rfl⟩
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain rfl : b = 1 := by simp only [Fin.lt_def] at hab hbc; omega
      decide
    · rintro rfl
      exact ⟨0, 1, 2, by decide⟩
  have h2 : ∀ ρ : Finset (Fin 4 × Fin 4), IsWeakShuffle {((0 : Fin 4), (3 : Fin 4)), (1, 2)} ρ ↔
      ρ = {((0 : Fin 4), (2 : Fin 4)), (1, 3)} := fun ρ => by
    constructor
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hm, hm', -, -, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm hm'
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Fin.lt_def] at hab hbc hcd <;> first | omega | decide
    · rintro rfl
      exact ⟨0, 1, 2, 3, by decide⟩
  refine ⟨Set.ext fun ⟨i, ρ, O⟩ => ⟨?_, ?_⟩, Set.ext fun ⟨i, ρ, O⟩ => ⟨?_, ?_⟩⟩
  · rintro ⟨hi, hs, hind, hO⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    obtain rfl := (h1 ρ).1 hs
    exact ⟨rfl, rfl, hind, hO⟩
  · rintro ⟨rfl, rfl, hind, hO⟩
    exact ⟨Nat.one_pos, (h1 _).2 rfl, hind, hO⟩
  · rintro ⟨hi, hs, hind, hO⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    obtain rfl := (h2 ρ).1 hs
    exact ⟨rfl, rfl, hind, hO⟩
  · rintro ⟨rfl, rfl, hind, hO⟩
    exact ⟨Nat.one_pos, (h2 _).2 rfl, hind, hO⟩

end BorderedFloer.CurveEndsTest
