/-
The strands of two levels that collide.
-/
import Canon.Lemmas.BorderedFloer.ChordIota

/-!
# The strands of two levels that collide

Follow each sheet of a collision from its point below both levels through that between them to
that above.  If the Maslov component of the join is that of the two sets with their linking, no
two sheets cross in both levels.  If the two levels are strongly boundary monotone and the merged
one keeps its sheets on different arcs below and above, then it does between, too.

## Main results

* `BorderedFloer.Strips.East.not_crossed_twice`: no double crossing.
* `BorderedFloer.Strips.East.matching_middle`: different arcs between the levels.
-/

open Finset

noncomputable section

namespace BorderedFloer.Strips.East

variable {n : ℕ} {ι : Type*} [Fintype ι] {p m r : ι → Fin n}

open scoped Classical in
/-- The strands from the points `a` to the points `b`. -/
def strandBetween (a b : ι → Fin n) (ha : a.Injective) (hb : b.Injective) (hle : ∀ i, a i ≤ b i) :
    Strand n :=
  ⟨Function.extend a (fun i => some (b i)) fun _ => none, fun x y h => by
    by_cases hx : ∃ i, a i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [ha.extend_apply] at h
      exact (Option.some.inj h) ▸ hle i
    · rw [Function.extend_apply' _ _ _ hx] at h
      exact absurd h (by simp), fun x x' y h h' => by
    by_cases hx : ∃ i, a i = x <;> by_cases hx' : ∃ i, a i = x'
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hx'
      rw [ha.extend_apply] at h h'
      rw [hb ((Option.some.inj h).trans (Option.some.inj h').symm)]
    all_goals first
      | (rw [Function.extend_apply' _ _ _ hx] at h; exact absurd h (by simp))
      | (rw [Function.extend_apply' _ _ _ hx'] at h'; exact absurd h' (by simp))⟩

section Between

variable {a b : ι → Fin n} (ha : a.Injective) (hb : b.Injective) (hle : ∀ i, a i ≤ b i)

theorem strandBetween_apply_iff {x y : Fin n} :
    (strandBetween a b ha hb hle).1 x = some y ↔ ∃ i, a i = x ∧ b i = y := by
  simp only [strandBetween]
  by_cases hx : ∃ i, a i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [ha.extend_apply]
    exact ⟨fun h => ⟨i, rfl, Option.some.inj h⟩, fun ⟨j, hj, h⟩ => by rw [← ha hj, h]⟩
  · rw [Function.extend_apply' _ _ _ hx]
    exact ⟨fun h => absurd h (by simp), fun ⟨i, hi, _⟩ => absurd ⟨i, hi⟩ hx⟩

theorem source_strandBetween :
    (strandBetween a b ha hb hle).source = univ.image a := by
  ext x
  simp only [Strand.mem_source, strandBetween_apply_iff, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨_, i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨_, i, hi, rfl⟩⟩

theorem target_strandBetween :
    (strandBetween a b ha hb hle).target = univ.image b := by
  ext x
  simp only [Strand.mem_target, strandBetween_apply_iff, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨_, i, rfl, hi⟩⟩

theorem moving_strandBetween :
    (strandBetween a b ha hb hle).moving =
      (univ.filter fun i => a i ≠ b i).image fun i => (a i, b i) := by
  ext ⟨x, y⟩
  simp only [Strand.moving, Finset.mem_filter, mem_univ, true_and, strandBetween_apply_iff,
    mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨⟨i, h1, h2⟩, hne⟩ => ⟨i, h1 ▸ h2 ▸ hne, h1, h2⟩,
    fun ⟨i, hne, h1, h2⟩ => ⟨⟨i, h1, h2⟩, h1 ▸ h2 ▸ hne⟩⟩

theorem inv_strandBetween :
    ((strandBetween a b ha hb hle).inv : ℤ) =
      ∑ i, ∑ j, if a i < a j ∧ b j < b i then 1 else 0 := by
  have he : ∀ i, ChordIota.endOf (strandBetween a b ha hb hle) (a i) = b i := fun i =>
    ChordIota.endOf_eq ((strandBetween_apply_iff ha hb hle).2 ⟨i, rfl, rfl⟩)
  rw [ChordIota.inv_eq_sum, source_strandBetween, sum_image ha.injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_image ha.injOn]
  simp only [he]

end Between

/-- **No double crossing.**  If the component of the chords from `p` to `r` is that of those from
`p` to `m` and from `m` to `r` with their linking, no two sheets cross below and above `m`. -/
theorem not_crossed_twice (hp : p.Injective) (hm : m.Injective) (hr : r.Injective)
    (hpm : ∀ i, p i ≤ m i) (hmr : ∀ i, m i ≤ r i) {ρ σ τ : Finset (Fin n × Fin n)}
    (hρ : ∀ e, e ∈ ρ ↔ ∃ i, p i ≠ m i ∧ (p i, m i) = e)
    (hσ : ∀ e, e ∈ σ ↔ ∃ i, m i ≠ r i ∧ (m i, r i) = e)
    (hτ : ∀ e, e ∈ τ ↔ ∃ i, p i ≠ r i ∧ (p i, r i) = e)
    (hι : twiceIota τ = twiceIota ρ + twiceIota σ + twiceLink ρ σ) (i j : ι) :
    ¬ (p i < p j ∧ m j < m i ∧ r i < r j) := by
  have hpr : ∀ i, p i ≤ r i := fun i => (hpm i).trans (hmr i)
  set f := strandBetween p m hp hm hpm
  set g := strandBetween m r hm hr hmr
  set h := strandBetween p r hp hr hpr
  have hmeet : f.target = g.source := by rw [target_strandBetween, source_strandBetween]
  have hcomp : f.comp g = h := by
    ext x : 1
    refine Option.ext fun y => ?_
    rw [Strand.comp_apply, Option.bind_eq_some_iff]
    simp only [f, g, h, strandBetween_apply_iff]
    exact ⟨fun ⟨_, ⟨i, h1, h2⟩, j, h3, h4⟩ => ⟨i, h1, by rw [← h4, hm (h3.trans h2.symm)]⟩,
      fun ⟨i, h1, h2⟩ => ⟨_, ⟨i, h1, rfl⟩, i, rfl, h2⟩⟩
  have hmov : ∀ {a b : ι → Fin n} (ha : a.Injective) (hb : b.Injective) (hle : ∀ i, a i ≤ b i)
      {S : Finset (Fin n × Fin n)}, (∀ e, e ∈ S ↔ ∃ i, a i ≠ b i ∧ (a i, b i) = e) →
      (strandBetween a b ha hb hle).moving = S := fun ha hb hle S hS => by
    ext e
    rw [hS, moving_strandBetween]
    simp
  have hC : Strand.Composable f g := by
    rw [← ChordIota.twiceIota_comp_eq_iff hmeet, hcomp, hmov hp hr hpr hτ, hmov hp hm hpm hρ,
      hmov hm hr hmr hσ]
    exact hι
  let T : ι → ι → ℤ := fun i j => (if p i < p j ∧ m j < m i then 1 else 0) +
    (if m i < m j ∧ r j < r i then 1 else 0) - if p i < p j ∧ r j < r i then 1 else 0
  have hsum : ∑ i, ∑ j, T i j = 0 := by
    have h1 : ((f.comp g).inv : ℤ) = f.inv + g.inv := by exact_mod_cast hC.2
    rw [hcomp, inv_strandBetween, inv_strandBetween, inv_strandBetween] at h1
    simp only [T, sum_sub_distrib, sum_add_distrib]
    linarith
  have hzero : ∑ i, ∑ j, (T i j + T j i) = 0 := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => T j i), hsum, add_zero]
  have hnonneg : ∀ i j, 0 ≤ T i j + T j i := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · simp [T]
    have h1 := hp.ne hij
    have h2 := hm.ne hij
    have h3 := hr.ne hij
    simp only [T]
    split_ifs <;> omega
  have hij := (sum_eq_zero_iff_of_nonneg fun j _ => hnonneg i j).1
    ((sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => hnonneg i j).1 hzero i
      (mem_univ i)) j (mem_univ j)
  rintro ⟨h1, h2, h3⟩
  simp only [T, h1, h2, h3, and_self, if_true, h1.not_gt, h2.not_gt, h3.not_gt, and_false,
    false_and, if_false] at hij
  omega

omit [Fintype ι] in
/-- **Different arcs between the levels.**  `O` are the arcs occupied below, `A` those of the other
points; the sheets moved by the lower level arrive at free arcs or arcs just left. -/
theorem matching_middle {κ : Type*} (M : Fin n → κ) {O A : Set κ}
    {ρ : Finset (Fin n × Fin n)} (hρ : ∀ e, e ∈ ρ ↔ ∃ i, p i ≠ m i ∧ (p i, m i) = e)
    (hρinj : Set.InjOn (fun c : Fin n × Fin n => M c.2) (ρ : Set (Fin n × Fin n)))
    (hρfree : ∀ c ∈ ρ, M c.2 ∈ O → ∃ d ∈ ρ, M d.1 = M c.2)
    (hp : Function.Injective (M ∘ p)) (hO : O = A ∪ Set.range (M ∘ p))
    (hd : Disjoint A (Set.range (M ∘ p))) :
    Function.Injective (M ∘ m) ∧ ∀ i, M (m i) ∉ A := by
  have hstay : ∀ {i}, p i ≠ m i → M (m i) ∈ O → ∃ j, p j ≠ m j ∧ M (p j) = M (m i) := fun hi hO =>
      by
    obtain ⟨d, hd, e⟩ := hρfree _ ((hρ _).2 ⟨_, hi, rfl⟩) hO
    obtain ⟨j, hj, rfl⟩ := (hρ d).1 hd
    exact ⟨j, hj, e⟩
  have hmemO : ∀ i, M (p i) ∈ O := fun i => hO ▸ .inr ⟨i, rfl⟩
  have hmixed : ∀ {i j}, p i ≠ m i → p j = m j → M (m i) ≠ M (m j) := fun {i j} hi hj e => by
    obtain ⟨l, hl, hle⟩ := hstay hi (e ▸ hj ▸ hmemO j)
    obtain rfl : l = j := hp (by simp [hle, e, hj])
    exact hl hj
  refine ⟨fun i j e => ?_, fun i hA => ?_⟩
  · by_cases hi : p i = m i <;> by_cases hj : p j = m j
    · exact hp (by simpa [hi, hj] using e)
    · exact absurd e.symm (hmixed hj hi)
    · exact absurd e (hmixed hi hj)
    · have := hρinj ((hρ _).2 ⟨i, hi, rfl⟩) ((hρ _).2 ⟨j, hj, rfl⟩) e
      exact hp (congrArg M (Prod.mk.inj this).1)
  · by_cases hi : p i = m i
    · exact Set.disjoint_left.1 hd hA ⟨i, by simp [hi]⟩
    · obtain ⟨l, -, hle⟩ := hstay hi (hO ▸ .inl hA)
      exact Set.disjoint_left.1 hd hA ⟨l, hle⟩

end BorderedFloer.Strips.East
