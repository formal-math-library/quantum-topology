/-
The differential of the element of a set of chords, chord by chord.
-/
import Canon.Lemmas.BorderedFloer.ChordAlgebra.MovingStrands
import Canon.Lemmas.BorderedFloer.ChordIota
import Canon.Lemmas.BorderedFloer.CountModule.Constants

/-!
# Resolved crossings of sets of chords

Undoing a crossing exchanges the ends of two strands.  When the lower one is horizontal this cuts a
chord at that point, when it moves two nested chords become interleaved.  The crossing contributes
to the differential exactly when the Maslov component of the set of chords drops by one.

## Main results

* `BorderedFloer.isResolution_iff`: the two kinds of resolved crossings.
* `BorderedFloer.MatchedAlgebra.diffConstant_eq`: the coefficients of the differential.
-/

namespace BorderedFloer

open Finset Strand

variable {n : ℕ}

/-- The set `ρ'` is `ρ` with one crossing resolved: two strands, the lower one horizontal or
moving, exchange their ends. -/
def IsResolution (ρ ρ' : Finset (Fin n × Fin n)) : Prop :=
  ∃ i j m l, i < j ∧ j ≤ m ∧ m < l ∧ (i, l) ∈ ρ ∧ (j = m ∨ (j, m) ∈ ρ) ∧
    ρ' = (ρ \ {(i, l), (j, m)}) ∪ {(i, m), (j, l)}

/-- A resolved crossing cuts a chord at an inner point or interleaves two nested chords. -/
theorem isResolution_iff {ρ ρ' : Finset (Fin n × Fin n)} (hρ : ∀ c ∈ ρ, c.1 < c.2) :
    IsResolution ρ ρ' ↔
      (∃ a b c, a < b ∧ b < c ∧ (a, c) ∈ ρ ∧ ρ' = ρ.erase (a, c) ∪ {(a, b), (b, c)}) ∨
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ (a, d) ∈ ρ ∧ (b, c) ∈ ρ ∧
        ρ' = (ρ \ {(a, d), (b, c)}) ∪ {(a, c), (b, d)} := by
  have hdiag : ∀ a l b, ρ \ {(a, l), (b, b)} = ρ.erase (a, l) := fun a l b => by
    ext c
    simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun e => (hρ c h.2).ne (e ▸ rfl)⟩⟩
  constructor
  · rintro ⟨i, j, m, l, hij, hjm, hml, hil, hj | hj, rfl⟩
    · subst hj
      exact .inl ⟨i, j, l, hij, hml, hil, by rw [hdiag]⟩
    · exact .inr ⟨i, j, m, l, hij, hρ _ hj, hml, hil, hj, rfl⟩
  · rintro (⟨a, b, c, hab, hbc, hac, rfl⟩ | ⟨a, b, c, d, hab, hbc, hcd, had, hbc', rfl⟩)
    · exact ⟨a, b, b, c, hab, le_rfl, hbc, hac, .inl rfl, by rw [hdiag]⟩
    · exact ⟨a, b, c, d, hab, hbc.le, hcd, had, .inr hbc', rfl⟩

namespace Strand

/-- Exchanging the ends of two strands that stay upward. -/
theorem exists_swap {f : Strand n} {i j m l : Fin n} (hi : f.1 i = some l) (hj : f.1 j = some m)
    (him : i ≤ m) (hjl : j ≤ l) :
    ∃ g : Strand n, g.1 = (fun a => f.1 (Equiv.swap i j a)) ∧ g.source = f.source ∧
      g.target = f.target := by
  have key : ∀ g : Strand n, g.1 = (fun a => f.1 (Equiv.swap i j a)) →
      g.source = f.source ∧ g.target = f.target := by
    intro g hg
    constructor
    · ext a
      rw [mem_source, mem_source, hg]
      rcases eq_or_ne a i with rfl | h₁
      · simp [hi, hj]
      · rcases eq_or_ne a j with rfl | h₂
        · simp [hi, hj]
        · simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · ext b
      rw [mem_target, mem_target, hg]
      exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨Equiv.swap i j a, by simpa using ha⟩⟩
  refine ⟨⟨fun a => f.1 (Equiv.swap i j a), fun a b h => ?_, fun a a' b h h' =>
    (Equiv.swap i j).injective (f.inj h h')⟩, rfl, key _ rfl⟩
  simp only [Equiv.swap_apply_def] at h
  split_ifs at h with e₁ e₂
  · subst e₁; exact him.trans (Option.some.inj (hj.symm.trans h)).le
  · subst e₂; exact hjl.trans (Option.some.inj (hi.symm.trans h)).le
  · exact f.le h

/-- The moving strands after exchanging two ends. -/
theorem moving_swap {f g : Strand n} {i j m l : Fin n} (hi : f.1 i = some l)
    (hj : f.1 j = some m) (hij : i ≠ j) (hg : g.1 = fun a => f.1 (Equiv.swap i j a)) :
    g.moving = (f.moving \ {(i, l), (j, m)}) ∪
      ({(i, m), (j, l)} : Finset (Fin n × Fin n)).filter fun c => c.1 ≠ c.2 := by
  ext ⟨a, b⟩
  simp only [mem_moving, hg, mem_union, mem_sdiff, mem_filter, mem_insert, mem_singleton,
    Prod.mk.injEq]
  rcases eq_or_ne a i with rfl | h₁
  · rw [Equiv.swap_apply_left, hi, hj]
    simp only [Option.some.injEq]
    grind
  · rcases eq_or_ne a j with rfl | h₂
    · rw [Equiv.swap_apply_right, hi, hj]
      simp only [Option.some.injEq]
      grind
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      grind

/-- Exchanging two ends keeps the multiplicities. -/
theorem mult_swap {f g : Strand n} {i j m l : Fin n} (hi : f.1 i = some l)
    (hj : f.1 j = some m) (hij : i < j) (hjm : j ≤ m) (hml : m < l) (hs : g.source = f.source)
    (hg : g.1 = fun a => f.1 (Equiv.swap i j a)) :
    ChordIota.mult g.moving = ChordIota.mult f.moving := by
  funext p
  simp only [ChordIota.mult, ChordIota.sum_moving, hs]
  have hiS : i ∈ f.source := mem_source.2 ⟨l, hi⟩
  have hjS : j ∈ f.source.erase i := mem_erase.2 ⟨hij.ne', mem_source.2 ⟨m, hj⟩⟩
  have e₁ : ChordIota.endOf g i = m := ChordIota.endOf_eq (by rw [hg]; simpa using hj)
  have e₂ : ChordIota.endOf g j = l := ChordIota.endOf_eq (by rw [hg]; simpa using hi)
  rw [← add_sum_erase _ _ hiS, ← add_sum_erase _ _ hjS, ← add_sum_erase _ _ hiS,
    ← add_sum_erase _ _ hjS, ← add_assoc, ← add_assoc, e₁, e₂, ChordIota.endOf_eq hi,
    ChordIota.endOf_eq hj]
  congr 1
  · have him : i < m := hij.trans_le hjm
    have hjl : j < l := hjm.trans_lt hml
    rw [if_neg him.ne, if_neg hjl.ne, if_neg (him.trans hml).ne]
    rcases eq_or_lt_of_le hjm with rfl | hlt
    · rw [if_pos rfl, add_zero]
      exact (ChordIota.twiceMultiplicity_split hij hml p).symm
    · rw [if_neg hlt.ne]
      exact (ChordIota.twiceMultiplicity_shuffle hij hlt hml p).symm
  · refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨haj, hai, haS⟩ : a ≠ j ∧ a ≠ i ∧ a ∈ f.source := by simpa [mem_erase] using ha
    have : ChordIota.endOf g a = ChordIota.endOf f a := by
      simp [ChordIota.endOf, hg, Equiv.swap_apply_of_ne_of_ne hai haj]
    rw [this]

/-- The inversions drop by one exactly when the Maslov component does. -/
theorem inv_succ_iff_twiceIota {f g : Strand n} (hs : g.source = f.source)
    (hm : ChordIota.mult g.moving = ChordIota.mult f.moving) :
    g.inv + 1 = f.inv ↔ twiceIota g.moving = twiceIota f.moving - 2 := by
  rw [ChordIota.twiceIota_moving, ChordIota.twiceIota_moving, hs, hm]
  omega

/-- An inversion is two strands, the lower one ending below. -/
theorem exists_of_mem_inversions {f : Strand n} {q : Fin n × Fin n}
    (hq : q ∈ inversions f.value) :
    ∃ m l, f.1 q.1 = some l ∧ f.1 q.2 = some m ∧ q.1 < q.2 ∧ q.2 ≤ m ∧ m < l := by
  obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hq
  rcases h₁ : f.1 q.1 with _ | l <;> rcases h₂ : f.1 q.2 with _ | m <;>
    simp only [value, h₁, h₂, Option.elim] at h0 hgt <;> try omega
  exact ⟨m, l, rfl, rfl, hlt, f.le h₂, Fin.lt_def.2 (by omega)⟩

end Strand

namespace MatchedAlgebra

open PointedMatchedCircle

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- Some section over the pairs `s` at the initial end has exactly the chords `ρ`. -/
def HasSection (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) : Prop :=
  ∃ f : Strand (4 * k), Z.IsSection f ∧ f.moving = ρ ∧ f.source.image Z.matching = s

/-- A crossing of a set of chords over a section resolves to the section with the ends
exchanged. -/
theorem exists_inversion_of_isResolution {h : Strand (4 * k)} (hh : Z.IsSection h)
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {f₀ : Strand (4 * k)} (hf₀ : f₀.moving = ρ)
    (hr : IsResolution ρ h.moving) (hι : twiceIota h.moving = twiceIota ρ - 2) :
    ∃ f, Z.IsSection f ∧ f.moving = ρ ∧ f.source = h.source ∧
      ∃ q ∈ inversions f.value,
        (fun a => f.1 (Equiv.swap q.1 q.2 a)) = h.1 ∧ h.inv + 1 = f.inv := by
  obtain ⟨i, j, m, l, hij, hjm, hml, hil, hjm', he⟩ := hr
  have hi : h.1 i = some m := (mem_moving.1 (he ▸ by simp : (i, m) ∈ h.moving)).1
  have hj : h.1 j = some l := (mem_moving.1 (he ▸ by simp : (j, l) ∈ h.moving)).1
  obtain ⟨f, hf, hfs, hft⟩ :=
    Strand.exists_swap hi hj ((hij.trans_le hjm).le.trans hml.le) hjm
  have hfi : f.1 i = some l := by rw [hf]; simpa using hj
  have hfj : f.1 j = some m := by rw [hf]; simpa using hi
  have hback : h.1 = fun a => f.1 (Equiv.swap i j a) := by
    funext a
    rw [hf]
    simp
  have hfm : f.moving = ρ := by
    rw [Strand.moving_swap hi hj hij.ne hf, he, ← hf₀]
    rw [← hf₀] at hil hjm'
    have h₁ : f₀.1 i = some l := (mem_moving.1 hil).1
    have hne₁ : (i, m) ∉ f₀.moving := fun e =>
      hml.ne (Option.some.inj ((mem_moving.1 e).1.symm.trans h₁))
    have hne₂ : (j, l) ∉ f₀.moving := fun e => hij.ne (f₀.inj h₁ (mem_moving.1 e).1)
    have hd : ∀ c ∈ f₀.moving, c.1 ≠ c.2 := fun c hc => (mem_moving.1 hc).2
    ext ⟨a, b⟩
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, mem_filter, Prod.mk.injEq]
    grind
  refine ⟨f, ⟨hfs ▸ hh.1, hft ▸ hh.2⟩, hfm, hfs, (i, j), ?_, hback.symm, ?_⟩
  · exact mem_inversions.2 ⟨hij, by simp [value, hfj], by simpa [value, hfi, hfj] using hml⟩
  · rw [Strand.inv_succ_iff_twiceIota hfs.symm
      (Strand.mult_swap hfi hfj hij hjm hml hfs.symm hback), hfm]
    exact hι

open Classical in
/-- **The coefficients of the differential.** -/
theorem diffConstant_eq (s : Finset (Fin (2 * k))) (ρ ρ' : Finset (Fin (4 * k) × Fin (4 * k))) :
    diffConstant Z s ρ ρ' =
      if HasSection Z s ρ ∧ HasSection Z s ρ' ∧ IsResolution ρ ρ' ∧
        twiceIota ρ' = twiceIota ρ - 2 then 1 else 0 := by
  unfold diffConstant coeffAt
  by_cases hs' : ∃ f, Z.IsSection f ∧ f.moving = ρ' ∧ f.source.image Z.matching = s
  swap
  · rw [dif_neg hs', if_neg fun e => hs' e.2.1]
  rw [dif_pos hs']
  obtain ⟨hh, hm, hsrc⟩ := hs'.choose_spec
  generalize hs'.choose = h at hh hm hsrc ⊢
  have hval : ∀ f, (chordElement Z ρ).toStrands f = if Z.IsSection f ∧ f.moving = ρ then 1 else 0 :=
    fun _ => rfl
  change StrandsAlgebra.differential (chordElement Z ρ).toStrands h = _
  rw [StrandsAlgebra.differential_apply]
  split_ifs with hc
  · obtain ⟨⟨f₀, -, hf₀, -⟩, -, hr, hι⟩ := hc
    rw [← hm] at hr hι
    obtain ⟨f, hf, hfm, hfs, q, hq, he, hinv⟩ := exists_inversion_of_isResolution hh hf₀ hr hι
    rw [Finset.sum_eq_single f, Finset.sum_eq_single q, if_pos ⟨he, hinv⟩, hval, if_pos ⟨hf, hfm⟩]
    · intro q' hq' hne
      refine if_neg fun ⟨he', _⟩ => hne ?_
      obtain ⟨m, l, h1, h2, hlt, -, -⟩ := Strand.exists_of_mem_inversions hq
      obtain ⟨-, -, -, -, hlt', -, -⟩ := Strand.exists_of_mem_inversions hq'
      have e := congrFun (he'.trans he.symm) q.1
      rw [Equiv.swap_apply_left, h2] at e
      have e' := f.inj e h2
      rw [Equiv.swap_apply_def] at e'
      ext : 1 <;> (split_ifs at e' <;> grind)
    · exact fun e => absurd hq e
    · intro f' _ hne
      refine Finset.sum_eq_zero fun q' hq' => ?_
      rw [hval]
      split_ifs with hc' hf'
      · refine absurd ?_ hne
        obtain ⟨m, l, h1, h2, hlt, hle, hml⟩ := Strand.exists_of_mem_inversions hq'
        obtain ⟨g, hg, hgs, -⟩ :=
          Strand.exists_swap h1 h2 (hlt.le.trans hle) (hle.trans hml.le)
        obtain rfl : g = h := Subtype.ext (hg.trans hc'.1)
        exact Strand.ext_of_source_moving (hgs.symm.trans hfs.symm) (hf'.2.trans hfm.symm)
      all_goals rfl
    · simp
  · refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun q hq => ?_
    rw [hval]
    split_ifs with hc' hf'
    · refine absurd ?_ hc
      obtain ⟨m, l, h1, h2, hlt, hle, hml⟩ := Strand.exists_of_mem_inversions hq
      obtain ⟨g, hg, hgs, -⟩ :=
        Strand.exists_swap h1 h2 (hlt.le.trans hle) (hle.trans hml.le)
      obtain rfl : g = h := Subtype.ext (hg.trans hc'.1)
      refine ⟨⟨f, hf'.1, hf'.2, hgs ▸ hsrc⟩, ⟨g, hh, hm, hsrc⟩,
        ⟨q.1, q.2, m, l, hlt, hle, hml, ?_, ?_, ?_⟩, ?_⟩
      · exact hf'.2 ▸ mem_moving.2 ⟨h1, (hlt.trans_le (hle.trans hml.le)).ne⟩
      · rcases eq_or_ne q.2 m with e | e
        · exact .inl e
        · exact .inr (hf'.2 ▸ mem_moving.2 ⟨h2, e⟩)
      · rw [← hm, Strand.moving_swap h1 h2 hlt.ne hg, hf'.2]
        congr 1
        rw [Finset.filter_eq_self]
        intro c hc
        rcases mem_insert.1 hc with rfl | hc
        · exact (hlt.trans_le hle).ne
        · exact mem_singleton.1 hc ▸ (hle.trans_lt hml).ne
      · rw [← hf'.2, ← hm]
        exact (Strand.inv_succ_iff_twiceIota hgs
          (Strand.mult_swap h1 h2 hlt hle hml hgs hg)).1 hc'.2
    all_goals rfl

end MatchedAlgebra

end BorderedFloer
