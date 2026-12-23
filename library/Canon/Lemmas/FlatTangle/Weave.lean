import Canon.Lemmas.FlatTangle.Strand
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat

/-!
# Weaves: strands that still meet at junctions of the middle line

When a flat `(k, m)`-tangle is put on top of a flat `(m, n)`-tangle, the arcs of the two
tangles meet in the `2 m` points of the middle line.  A *weave* with `c` open junctions is a
family of strands, indexed by their ends, that are disjoint except at the first `c` junctions,
where exactly two ends of strands meet, together with finitely many rings.  Closing the last
open junction either joins two strands into one or closes a strand into a ring
(`FlatTangle.Weave.step`); a weave without open junctions is a flat tangle
(`FlatTangle.Weave.isFlatTangle`).
-/

open Set

namespace FlatTangle

/-- The `l`-th point of the middle line. -/
noncomputable def junction (l : ℕ) : ℝ × ℝ := ((l : ℝ) + 1, 1 / 2)

/-- The points `junction l` of the middle line are pairwise different. -/
theorem junction_injective : Function.Injective junction := fun l l' h => by
  have := congrArg Prod.fst h
  simp only [junction, add_left_inj, Nat.cast_inj] at this
  exact this

/-- No point `junction l` of the middle line is a marked point. -/
theorem junction_notMem_markedPoints (k n l : ℕ) : junction l ∉ markedPoints k n := by
  rintro ⟨j, ⟨-, h⟩ | ⟨-, h⟩⟩ <;>
    · have := congrArg Prod.snd h
      norm_num [junction] at this

/-- A weave with `c` open junctions: strands indexed by their ends in `D`, of which those in
`act` are in use, with the other end `mate d` of the strand of `d`, the position `pt d` of the
end `d`, and a set of rings; the union of all of them is `U`. -/
structure Weave (D : Type) (k n c : ℕ) (U : Set (ℝ × ℝ)) where
  /-- The ends in use. -/
  act : Set D
  /-- The other end of the same strand. -/
  mate : D → D
  /-- The position of an end. -/
  pt : D → ℝ × ℝ
  /-- The strand of an end. -/
  strand : D → Set (ℝ × ℝ)
  /-- The rings. -/
  rings : Set (Set (ℝ × ℝ))
  mate_mem : ∀ d ∈ act, mate d ∈ act
  mate_mate : ∀ d ∈ act, mate (mate d) = d
  mate_ne : ∀ d ∈ act, mate d ≠ d
  strand_mate : ∀ d ∈ act, strand (mate d) = strand d
  isStrand : ∀ d ∈ act, IsStrand (strand d) (pt d) (pt (mate d))
  inter : ∀ d ∈ act, ∀ d' ∈ act, d' ≠ d → d' ≠ mate d → ∀ x ∈ strand d, x ∈ strand d' →
    ∃ l < c, x = junction l
  interior : ∀ d ∈ act, ∀ x ∈ strand d, x ≠ pt d → x ≠ pt (mate d) →
    x.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ l < c, x ≠ junction l
  pt_mem : ∀ d ∈ act, pt d ∈ markedPoints k n ∨ ∃ l < c, pt d = junction l
  marked : ∀ x ∈ markedPoints k n, ∃ d ∈ act, pt d = x ∧ ∀ d' ∈ act, pt d' = x → d' = d
  junctions : ∀ l < c, ∃ a ∈ act, ∃ b ∈ act, a ≠ b ∧ pt a = junction l ∧ pt b = junction l ∧
    ∀ d ∈ act, pt d = junction l → d = a ∨ d = b
  finite_rings : rings.Finite
  isRing : ∀ Y ∈ rings, IsRing Y
  rings_disjoint : ∀ Y ∈ rings, ∀ Y' ∈ rings, Y ≠ Y' → Disjoint Y Y'
  strand_ring : ∀ d ∈ act, ∀ Y ∈ rings, Disjoint (strand d) Y
  union : (⋃ d ∈ act, strand d) ∪ ⋃₀ rings = U

namespace Weave

variable {D : Type} {k n c : ℕ} {U : Set (ℝ × ℝ)}

/-- An open junction on a strand is one of its two ends. -/
theorem pt_eq_of_junction_mem (w : Weave D k n c U) {d : D} (hd : d ∈ w.act) {l : ℕ}
    (hl : l < c) (h : junction l ∈ w.strand d) :
    w.pt d = junction l ∨ w.pt (w.mate d) = junction l := by
  by_contra hcon
  rw [not_or] at hcon
  exact (w.interior d hd _ h (Ne.symm hcon.1) (Ne.symm hcon.2)).2 l hl rfl

/-- Closing the last open junction of a weave. -/
theorem step (w : Weave D k n (c + 1) U) : Nonempty (Weave D k n c U) := by
  classical
  obtain ⟨a, ha, b, hb, hab, hpa, hpb, huniq⟩ := w.junctions c (Nat.lt_succ_self c)
  have hJmem : (junction c).2 ∈ Ioo (0 : ℝ) 1 := by norm_num [junction]
  have hJne : ∀ l < c, junction c ≠ junction l := fun l hl h =>
    hl.ne' (junction_injective h)
  -- facts that do not depend on the case
  have hpt : ∀ d ∈ w.act, d ≠ a → d ≠ b →
      w.pt d ∈ markedPoints k n ∨ ∃ l < c, w.pt d = junction l := by
    intro d hd hda hdb
    rcases w.pt_mem d hd with h | ⟨l, hl, h⟩
    · exact Or.inl h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | rfl
      · exact Or.inr ⟨l, hl', h⟩
      · rcases huniq d hd h with h' | h'
        · exact absurd h' hda
        · exact absurd h' hdb
  have hmarked : ∀ x ∈ markedPoints k n, ∃ d ∈ w.act \ {a, b}, w.pt d = x ∧
      ∀ d' ∈ w.act \ {a, b}, w.pt d' = x → d' = d := by
    intro x hx
    obtain ⟨d, hd, hdx, hu⟩ := w.marked x hx
    refine ⟨d, ⟨hd, ?_⟩, hdx, fun d' hd' h => hu d' hd'.1 h⟩
    rintro (rfl | rfl)
    · exact junction_notMem_markedPoints k n c (hpa ▸ hdx ▸ hx)
    · exact junction_notMem_markedPoints k n c (hpb ▸ hdx ▸ hx)
  have hjunctions : ∀ l < c, ∃ p ∈ w.act \ {a, b}, ∃ q ∈ w.act \ {a, b}, p ≠ q ∧
      w.pt p = junction l ∧ w.pt q = junction l ∧
      ∀ d ∈ w.act \ {a, b}, w.pt d = junction l → d = p ∨ d = q := by
    intro l hl
    obtain ⟨p, hp, q, hq, hpq, hpp, hqq, hu⟩ := w.junctions l (Nat.lt_succ_of_lt hl)
    have hne : ∀ d, w.pt d = junction l → d ∉ ({a, b} : Set D) := by
      rintro d hd (rfl | rfl)
      · exact hJne l hl (hpa.symm.trans hd)
      · exact hJne l hl (hpb.symm.trans hd)
    exact ⟨p, ⟨hp, hne p hpp⟩, q, ⟨hq, hne q hqq⟩, hpq, hpp, hqq,
      fun d hd h => hu d hd.1 h⟩
  have hJs : ∀ d ∈ w.act, junction c ∈ w.strand d →
      d = a ∨ d = b ∨ d = w.mate a ∨ d = w.mate b := by
    intro d hd h
    rcases w.pt_eq_of_junction_mem hd (Nat.lt_succ_self c) h with h1 | h1
    · rcases huniq d hd h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · rcases huniq _ (w.mate_mem d hd) h1 with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (by rw [← h2, w.mate_mate d hd])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← h2, w.mate_mate d hd])))
  by_cases hm : b = w.mate a
  · -- the two ends belong to one strand, which closes into a ring
    have hmb : w.mate b = a := by rw [hm, w.mate_mate a ha]
    have hJs' : ∀ d ∈ w.act, junction c ∈ w.strand d → d = a ∨ d = b := by
      intro d hd h
      rcases hJs d hd h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (h.trans hm.symm)
      · exact Or.inl (h.trans hmb)
    have hmate : ∀ d ∈ w.act \ {a, b}, w.mate d ∈ w.act \ {a, b} := by
      intro d hd
      refine ⟨w.mate_mem d hd.1, ?_⟩
      rintro (h | h)
      · exact hd.2 (Or.inr (show d = b by rw [hm, ← h, w.mate_mate d hd.1]))
      · exact hd.2 (Or.inl (show d = a by rw [← hmb, ← h, w.mate_mate d hd.1]))
    have hring : IsStrand (w.strand a) (junction c) (junction c) := by
      have := w.isStrand a ha
      rwa [← hm, hpa, hpb] at this
    have hringmem : ∀ x ∈ w.strand a, x.2 ∈ Ioo (0 : ℝ) 1 := by
      intro x hx
      by_cases hxJ : x = junction c
      · rw [hxJ]
        exact hJmem
      · exact (w.interior a ha x hx (by rwa [hpa]) (by rwa [← hm, hpb])).1
    refine ⟨⟨w.act \ {a, b}, w.mate, w.pt, w.strand, insert (w.strand a) w.rings, hmate,
      fun d hd => w.mate_mate d hd.1, fun d hd => w.mate_ne d hd.1,
      fun d hd => w.strand_mate d hd.1, fun d hd => w.isStrand d hd.1, ?_, ?_,
      fun d hd => hpt d hd.1 (fun h => hd.2 (Or.inl h)) (fun h => hd.2 (Or.inr h)), hmarked,
      hjunctions, w.finite_rings.insert _, ?_, ?_, ?_, ?_⟩⟩
    · intro d hd d' hd' hne hne' x hx hx'
      obtain ⟨l, hl, rfl⟩ := w.inter d hd.1 d' hd'.1 hne hne' x hx hx'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | rfl
      · exact ⟨l, hl', rfl⟩
      · exact absurd (hJs' d hd.1 hx) hd.2
    · intro d hd x hx h1 h2
      have := w.interior d hd.1 x hx h1 h2
      exact ⟨this.1, fun l hl => this.2 l (Nat.lt_succ_of_lt hl)⟩
    · rintro Y (rfl | hY)
      · exact hring.isRing hringmem
      · exact w.isRing Y hY
    · rintro Y (rfl | hY) Y' (rfl | hY') hne
      · exact absurd rfl hne
      · exact w.strand_ring a ha Y' hY'
      · exact (w.strand_ring a ha Y hY).symm
      · exact w.rings_disjoint Y hY Y' hY' hne
    · rintro d hd Y (rfl | hY)
      · rw [Set.disjoint_left]
        intro x hxd hxa
        have hda : a ≠ d := fun h => hd.2 (Or.inl h.symm)
        have hda' : a ≠ w.mate d := fun h =>
          hd.2 (Or.inr (show d = b by rw [hm, h, w.mate_mate d hd.1]))
        obtain ⟨l, hl, rfl⟩ := w.inter d hd.1 a ha hda hda' x hxd hxa
        have hJ : junction l = junction c := by
          rcases w.pt_eq_of_junction_mem ha hl hxa with h | h
          · rw [← h, hpa]
          · rw [← h, ← hm, hpb]
        rw [hJ] at hxd
        exact hd.2 (hJs' d hd.1 hxd)
      · exact w.strand_ring d hd.1 Y hY
    · refine Eq.trans ?_ w.union
      rw [sUnion_insert]
      ext x
      simp only [mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro (⟨d, hd, hx⟩ | hx | hx)
        · exact Or.inl ⟨d, hd.1, hx⟩
        · exact Or.inl ⟨a, ha, hx⟩
        · exact Or.inr hx
      · rintro (⟨d, hd, hx⟩ | hx)
        · by_cases hda : d = a
          · exact Or.inr (Or.inl (hda ▸ hx))
          · by_cases hdb : d = b
            · refine Or.inr (Or.inl ?_)
              rw [hdb, hm, w.strand_mate a ha] at hx
              exact hx
            · exact Or.inl ⟨d, ⟨hd, fun h => h.elim hda hdb⟩, hx⟩
        · exact Or.inr (Or.inr hx)
  · -- the two ends belong to different strands, which are joined
    obtain ⟨a', ha'⟩ : ∃ a', a' = w.mate a := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b', b' = w.mate b := ⟨_, rfl⟩
    have ha'm : a' ∈ w.act := ha' ▸ w.mate_mem a ha
    have hb'm : b' ∈ w.act := hb' ▸ w.mate_mem b hb
    have ha'a : a' ≠ a := ha' ▸ w.mate_ne a ha
    have hb'b : b' ≠ b := hb' ▸ w.mate_ne b hb
    have ha'b : a' ≠ b := fun h => hm (by rw [← h, ha'])
    have hma' : w.mate a' = a := by rw [ha', w.mate_mate a ha]
    have hmb' : w.mate b' = b := by rw [hb', w.mate_mate b hb]
    have hb'a : b' ≠ a := fun h => hm (by rw [← hmb', h])
    have ha'b' : a' ≠ b' := fun h => hab (by rw [← hma', h, hmb'])
    have hsa' : w.strand a' = w.strand a := by rw [ha', w.strand_mate a ha]
    have hsb' : w.strand b' = w.strand b := by rw [hb', w.strand_mate b hb]
    have hJs' : ∀ d ∈ w.act, junction c ∈ w.strand d → d = a ∨ d = b ∨ d = a' ∨ d = b' := by
      rw [ha', hb']
      exact hJs
    -- the mate of an end away from the four ends is away from them
    have hmo : ∀ d ∈ w.act, d ≠ a → d ≠ b → d ≠ a' → d ≠ b' →
        w.mate d ≠ a ∧ w.mate d ≠ b ∧ w.mate d ≠ a' ∧ w.mate d ≠ b' := by
      intro d hd h1 h2 h3 h4
      refine ⟨fun h => h3 ?_, fun h => h4 ?_, fun h => h1 ?_, fun h => h2 ?_⟩
      · rw [ha', ← h, w.mate_mate d hd]
      · rw [hb', ← h, w.mate_mate d hd]
      · rw [← hma', ← h, w.mate_mate d hd]
      · rw [← hmb', ← h, w.mate_mate d hd]
    obtain ⟨S, hS⟩ : ∃ S, S = w.strand a ∪ w.strand b := ⟨_, rfl⟩
    obtain ⟨mate', hmate'⟩ : ∃ mate', mate' =
        Function.update (Function.update w.mate a' b') b' a' := ⟨_, rfl⟩
    obtain ⟨strand', hstrand'⟩ : ∃ strand', strand' =
        Function.update (Function.update w.strand a' S) b' S := ⟨_, rfl⟩
    have hmate_a : mate' a' = b' := by
      rw [hmate', Function.update_of_ne ha'b', Function.update_self]
    have hmate_b : mate' b' = a' := by rw [hmate', Function.update_self]
    have hmate_o : ∀ d, d ≠ a' → d ≠ b' → mate' d = w.mate d := fun d h1 h2 => by
      rw [hmate', Function.update_of_ne h2, Function.update_of_ne h1]
    have hstrand_a : strand' a' = S := by
      rw [hstrand', Function.update_of_ne ha'b', Function.update_self]
    have hstrand_b : strand' b' = S := by rw [hstrand', Function.update_self]
    have hstrand_o : ∀ d, d ≠ a' → d ≠ b' → strand' d = w.strand d := fun d h1 h2 => by
      rw [hstrand', Function.update_of_ne h2, Function.update_of_ne h1]
    have ha'act : a' ∈ w.act \ {a, b} := ⟨ha'm, fun h => h.elim ha'a ha'b⟩
    have hb'act : b' ∈ w.act \ {a, b} := ⟨hb'm, fun h => h.elim hb'a hb'b⟩
    have hPJ : w.pt a' ≠ junction c := fun h => (huniq a' ha'm h).elim ha'a ha'b
    have hQJ : w.pt b' ≠ junction c := fun h => (huniq b' hb'm h).elim hb'a hb'b
    have hXa : IsStrand (w.strand a) (w.pt a') (junction c) := by
      have := w.isStrand a' ha'm
      rwa [hma', hsa', hpa] at this
    have hYb : IsStrand (w.strand b) (junction c) (w.pt b') := by
      have := w.isStrand b hb
      rwa [hpb, ← hb'] at this
    have hXY : ∀ x ∈ w.strand a, x ∈ w.strand b →
        x = junction c ∨ (x = w.pt a' ∧ x = w.pt b') := by
      intro x hxa hxb
      obtain ⟨l, hl, rfl⟩ := w.inter a ha b hb (Ne.symm hab) hm x hxa hxb
      rcases w.pt_eq_of_junction_mem ha hl hxa with h1 | h1
      · exact Or.inl (by rw [← h1, hpa])
      · rcases w.pt_eq_of_junction_mem hb hl hxb with h2 | h2
        · exact Or.inl (by rw [← h2, hpb])
        · exact Or.inr ⟨by rw [ha', h1], by rw [hb', h2]⟩
    have hSstrand : IsStrand S (w.pt a') (w.pt b') := hS ▸ hXa.merge hYb hPJ hQJ hXY
    have hSint : ∀ x ∈ S, x ≠ w.pt a' → x ≠ w.pt b' →
        x.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ l < c, x ≠ junction l := by
      intro x hx h1 h2
      by_cases hxJ : x = junction c
      · rw [hxJ]
        exact ⟨hJmem, hJne⟩
      · rw [hS] at hx
        rcases hx with hx | hx
        · have := w.interior a ha x hx (by rwa [hpa]) (by rwa [← ha'])
          exact ⟨this.1, fun l hl => this.2 l (Nat.lt_succ_of_lt hl)⟩
        · have := w.interior b hb x hx (by rwa [hpb]) (by rwa [← hb'])
          exact ⟨this.1, fun l hl => this.2 l (Nat.lt_succ_of_lt hl)⟩
    have hSinter : ∀ d' ∈ w.act, d' ≠ a → d' ≠ b → d' ≠ a' → d' ≠ b' → ∀ x ∈ S,
        x ∈ w.strand d' → ∃ l < c, x = junction l := by
      intro d' hd' h1 h2 h3 h4 x hx hx'
      have h : ∃ l < c + 1, x = junction l := by
        rw [hS] at hx
        rcases hx with hx | hx
        · exact w.inter a ha d' hd' h1 (by rwa [← ha']) x hx hx'
        · exact w.inter b hb d' hd' h2 (by rwa [← hb']) x hx hx'
      obtain ⟨l, hl, rfl⟩ := h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | rfl
      · exact ⟨l, hl', rfl⟩
      · rcases hJs' d' hd' hx' with h | h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3
        · exact absurd h h4
    have hnotab : ∀ d ∈ w.act \ {a, b}, d ≠ a ∧ d ≠ b := fun d hd =>
      ⟨fun h => hd.2 (Or.inl h), fun h => hd.2 (Or.inr h)⟩
    refine ⟨⟨w.act \ {a, b}, mate', w.pt, strand', w.rings, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun d hd => hpt d hd.1 (hnotab d hd).1 (hnotab d hd).2, hmarked, hjunctions,
      w.finite_rings, w.isRing, w.rings_disjoint, ?_, ?_⟩⟩
    · -- mate_mem
      intro d hd
      by_cases h1 : d = a'
      · rw [h1, hmate_a]
        exact hb'act
      · by_cases h2 : d = b'
        · rw [h2, hmate_b]
          exact ha'act
        · rw [hmate_o d h1 h2]
          have := hmo d hd.1 (hnotab d hd).1 (hnotab d hd).2 h1 h2
          exact ⟨w.mate_mem d hd.1, fun h => h.elim this.1 this.2.1⟩
    · -- mate_mate
      intro d hd
      by_cases h1 : d = a'
      · rw [h1, hmate_a, hmate_b]
      · by_cases h2 : d = b'
        · rw [h2, hmate_b, hmate_a]
        · have := hmo d hd.1 (hnotab d hd).1 (hnotab d hd).2 h1 h2
          rw [hmate_o d h1 h2, hmate_o _ this.2.2.1 this.2.2.2, w.mate_mate d hd.1]
    · -- mate_ne
      intro d hd
      by_cases h1 : d = a'
      · rw [h1, hmate_a]
        exact Ne.symm ha'b'
      · by_cases h2 : d = b'
        · rw [h2, hmate_b]
          exact ha'b'
        · rw [hmate_o d h1 h2]
          exact w.mate_ne d hd.1
    · -- strand_mate
      intro d hd
      by_cases h1 : d = a'
      · rw [h1, hmate_a, hstrand_a, hstrand_b]
      · by_cases h2 : d = b'
        · rw [h2, hmate_b, hstrand_a, hstrand_b]
        · have := hmo d hd.1 (hnotab d hd).1 (hnotab d hd).2 h1 h2
          rw [hmate_o d h1 h2, hstrand_o _ this.2.2.1 this.2.2.2, hstrand_o d h1 h2,
            w.strand_mate d hd.1]
    · -- isStrand
      intro d hd
      by_cases h1 : d = a'
      · rw [h1, hmate_a, hstrand_a]
        exact hSstrand
      · by_cases h2 : d = b'
        · rw [h2, hmate_b, hstrand_b]
          exact hSstrand.symm
        · rw [hmate_o d h1 h2, hstrand_o d h1 h2]
          exact w.isStrand d hd.1
    · -- inter
      intro d hd d' hd' hne hne' x hx hx'
      by_cases h1 : d = a' ∨ d = b'
      · have hxS : x ∈ S := by
          rcases h1 with h1 | h1
          · rwa [h1, hstrand_a] at hx
          · rwa [h1, hstrand_b] at hx
        by_cases h2 : d' = a' ∨ d' = b'
        · exfalso
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact hne (h2.trans h1.symm)
          · exact hne' (by rw [h1, hmate_a, h2])
          · exact hne' (by rw [h1, hmate_b, h2])
          · exact hne (h2.trans h1.symm)
        · rw [not_or] at h2
          rw [hstrand_o d' h2.1 h2.2] at hx'
          exact hSinter d' hd'.1 (hnotab d' hd').1 (hnotab d' hd').2 h2.1 h2.2 x hxS hx'
      · rw [not_or] at h1
        rw [hstrand_o d h1.1 h1.2] at hx
        by_cases h2 : d' = a' ∨ d' = b'
        · have hxS : x ∈ S := by
            rcases h2 with h2 | h2
            · rwa [h2, hstrand_a] at hx'
            · rwa [h2, hstrand_b] at hx'
          exact hSinter d hd.1 (hnotab d hd).1 (hnotab d hd).2 h1.1 h1.2 x hxS hx
        · rw [not_or] at h2
          rw [hstrand_o d' h2.1 h2.2] at hx'
          rw [hmate_o d h1.1 h1.2] at hne'
          obtain ⟨l, hl, rfl⟩ := w.inter d hd.1 d' hd'.1 hne hne' x hx hx'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | rfl
          · exact ⟨l, hl', rfl⟩
          · rcases hJs' d hd.1 hx with h | h | h | h
            · exact absurd h (hnotab d hd).1
            · exact absurd h (hnotab d hd).2
            · exact absurd h h1.1
            · exact absurd h h1.2
    · -- interior
      intro d hd x hx hx1 hx2
      by_cases h1 : d = a'
      · rw [h1, hstrand_a] at hx
        rw [h1] at hx1
        rw [h1, hmate_a] at hx2
        exact hSint x hx hx1 hx2
      · by_cases h2 : d = b'
        · rw [h2, hstrand_b] at hx
          rw [h2] at hx1
          rw [h2, hmate_b] at hx2
          exact hSint x hx hx2 hx1
        · rw [hstrand_o d h1 h2] at hx
          rw [hmate_o d h1 h2] at hx2
          have := w.interior d hd.1 x hx hx1 hx2
          exact ⟨this.1, fun l hl => this.2 l (Nat.lt_succ_of_lt hl)⟩
    · -- strand_ring
      intro d hd Y hY
      have hSY : Disjoint S Y := by
        rw [hS]
        exact (w.strand_ring a ha Y hY).union_left (w.strand_ring b hb Y hY)
      by_cases h1 : d = a'
      · rwa [h1, hstrand_a]
      · by_cases h2 : d = b'
        · rwa [h2, hstrand_b]
        · rw [hstrand_o d h1 h2]
          exact w.strand_ring d hd.1 Y hY
    · -- union
      refine Eq.trans ?_ w.union
      congr 1
      ext x
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨d, hd, hx⟩
        by_cases h1 : d = a' ∨ d = b'
        · have hxS : x ∈ S := by
            rcases h1 with h1 | h1
            · rwa [h1, hstrand_a] at hx
            · rwa [h1, hstrand_b] at hx
          rw [hS] at hxS
          rcases hxS with h | h
          · exact ⟨a, ha, h⟩
          · exact ⟨b, hb, h⟩
        · rw [not_or] at h1
          rw [hstrand_o d h1.1 h1.2] at hx
          exact ⟨d, hd.1, hx⟩
      · rintro ⟨d, hd, hx⟩
        by_cases h1 : d = a ∨ d = a'
        · refine ⟨a', ha'act, ?_⟩
          rw [hstrand_a, hS]
          rcases h1 with h1 | h1
          · exact Or.inl (h1 ▸ hx)
          · exact Or.inl (hsa' ▸ h1 ▸ hx)
        · by_cases h2 : d = b ∨ d = b'
          · refine ⟨a', ha'act, ?_⟩
            rw [hstrand_a, hS]
            rcases h2 with h2 | h2
            · exact Or.inr (h2 ▸ hx)
            · exact Or.inr (hsb' ▸ h2 ▸ hx)
          · rw [not_or] at h1 h2
            refine ⟨d, ⟨hd, fun h => h.elim h1.1 h2.1⟩, ?_⟩
            rw [hstrand_o d h1.2 h2.2]
            exact hx

/-- All junctions of a weave can be closed. -/
theorem exists_zero : ∀ c, Weave D k n c U → Nonempty (Weave D k n 0 U)
  | 0, w => ⟨w⟩
  | c + 1, w => by
    obtain ⟨w'⟩ := w.step
    exact exists_zero c w'

/-- A weave without open junctions is a flat tangle. -/
theorem isFlatTangle [Finite D] (w : Weave D k n 0 U) : IsFlatTangle k n U := by
  classical
  have : Finite ↥(w.strand '' w.act) := ((Set.toFinite w.act).image _).to_subtype
  have : Finite ↥w.rings := w.finite_rings.to_subtype
  have h1 : ∀ Y : ↥(w.strand '' w.act), ∃ d ∈ w.act, w.strand d = Y := fun Y => Y.2
  choose dY hdY hdYs using h1
  have h2 : ∀ Y : ↥(w.strand '' w.act),
      IsStrand (Y : Set (ℝ × ℝ)) (w.pt (dY Y)) (w.pt (w.mate (dY Y))) :=
    fun Y => hdYs Y ▸ w.isStrand _ (hdY Y)
  unfold IsStrand at h2
  choose γ hγ hγi hγinj hγ0 hγ1 hγX ε hε hγv using h2
  have h3 : ∀ Y : ↥w.rings, IsRing (Y : Set (ℝ × ℝ)) := fun Y => w.isRing Y Y.2
  unfold IsRing at h3
  choose lam hlam hper himm hinj hmem hrange using h3
  obtain ⟨eA⟩ : Nonempty (Fin (Nat.card ↥(w.strand '' w.act)) ≃ ↥(w.strand '' w.act)) :=
    ⟨(Finite.equivFin _).symm⟩
  obtain ⟨eL⟩ : Nonempty (Fin (Nat.card ↥w.rings) ≃ ↥w.rings) := ⟨(Finite.equivFin _).symm⟩
  -- no junction is open
  have hpt : ∀ d ∈ w.act, w.pt d ∈ markedPoints k n := fun d hd => by
    rcases w.pt_mem d hd with h | ⟨l, hl, -⟩
    · exact h
    · exact absurd hl (Nat.not_lt_zero l)
  have hne : ∀ d ∈ w.act, w.pt d ≠ w.pt (w.mate d) := fun d hd h => by
    obtain ⟨d₀, -, -, hu⟩ := w.marked _ (hpt d hd)
    exact w.mate_ne d hd ((hu _ (w.mate_mem d hd) h.symm).trans (hu d hd rfl).symm)
  have hdisj : ∀ Y Y' : ↥(w.strand '' w.act), ∀ x ∈ (Y : Set (ℝ × ℝ)),
      x ∈ (Y' : Set (ℝ × ℝ)) → Y = Y' := by
    intro Y Y' x hx hx'
    by_contra hYY
    have hne1 : dY Y' ≠ dY Y := fun h =>
      hYY (Subtype.ext (by rw [← hdYs Y, ← hdYs Y', h]))
    have hne2 : dY Y' ≠ w.mate (dY Y) := fun h =>
      hYY (Subtype.ext (by rw [← hdYs Y, ← hdYs Y', h, w.strand_mate _ (hdY Y)]))
    obtain ⟨l, hl, -⟩ := w.inter _ (hdY Y) _ (hdY Y') hne1 hne2 x
      (by rw [hdYs Y]; exact hx) (by rw [hdYs Y']; exact hx')
    exact Nat.not_lt_zero l hl
  have hγmem : ∀ Y : ↥(w.strand '' w.act), ∀ s ∈ Icc (0 : ℝ) 1, γ Y s ∈ (Y : Set (ℝ × ℝ)) :=
    fun Y s hs => by
      rw [← hγX Y]
      exact mem_image_of_mem _ hs
  have hlmem : ∀ Y : ↥w.rings, ∀ s, lam Y s ∈ (Y : Set (ℝ × ℝ)) := fun Y s => by
    rw [← hrange Y]
    exact mem_range_self s
  have hγinj' : ∀ Y, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ Y s = γ Y s' → s = s' := by
    intro Y s hs s' hs' h
    rcases hγinj Y s hs s' hs' h with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · exact absurd ((hγ0 Y).symm.trans (h.trans (hγ1 Y))) (hne _ (hdY Y))
    · exact absurd ((hγ0 Y).symm.trans (h.symm.trans (hγ1 Y))) (hne _ (hdY Y))
  refine ⟨⟨Nat.card ↥(w.strand '' w.act), Nat.card ↥w.rings, fun i => γ (eA i),
    fun j => lam (eL j), fun i => hγ _, fun j => hlam _, fun j => hper _, fun i => hγi _,
    fun j => himm _, ?_, ?_, ?_, ?_, fun j => hmem _, ?_, ?_⟩, ?_⟩
  · -- arc_inj
    intro i i' s hs s' hs' h
    have hY : eA i = eA i' := hdisj _ _ _ (hγmem _ s hs) (h ▸ hγmem _ s' hs')
    have hi : i = i' := eA.injective hY
    subst hi
    exact ⟨rfl, hγinj' _ s hs s' hs' h⟩
  · -- loop_inj
    intro j j' s s' h
    have hY : eL j = eL j' := by
      by_contra hne'
      have := w.rings_disjoint _ (eL j).2 _ (eL j').2 fun h' => hne' (Subtype.ext h')
      exact Set.disjoint_left.1 this (hlmem _ s) (h ▸ hlmem _ s')
    have hj : j = j' := eL.injective hY
    subst hj
    exact ⟨rfl, hinj _ s s' h⟩
  · -- arc_ne_loop
    intro i j s hs s' h
    have := w.strand_ring _ (hdY (eA i)) _ (eL j).2
    rw [hdYs] at this
    exact Set.disjoint_left.1 this (hγmem _ s hs) (h ▸ hlmem _ s')
  · -- arc_mem
    intro i s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    refine (w.interior _ (hdY (eA i)) (γ (eA i) s) (by rw [hdYs]; exact hγmem _ s hs')
      (fun h => ?_) (fun h => ?_)).1
    · rw [← hγ0 (eA i)] at h
      exact hs.1.ne' (hγinj' _ s hs' 0 ⟨le_rfl, zero_le_one⟩ h)
    · rw [← hγ1 (eA i)] at h
      exact hs.2.ne (hγinj' _ s hs' 1 ⟨zero_le_one, le_rfl⟩ h)
  · -- ends
    intro x
    constructor
    · intro hx
      obtain ⟨d, hd, hdx, -⟩ := w.marked x hx
      obtain ⟨Y, hY⟩ : ∃ Y : ↥(w.strand '' w.act), (Y : Set (ℝ × ℝ)) = w.strand d :=
        ⟨⟨w.strand d, d, hd, rfl⟩, rfl⟩
      have hcase : dY Y = d ∨ dY Y = w.mate d := by
        by_contra hcon
        rw [not_or] at hcon
        obtain ⟨l, hl, -⟩ := w.inter d hd _ (hdY Y) hcon.1 hcon.2 (w.pt d)
          (w.isStrand d hd).left_mem (by rw [hdYs Y, hY]; exact (w.isStrand d hd).left_mem)
        exact Nat.not_lt_zero l hl
      refine ⟨eA.symm Y, ?_⟩
      rw [Equiv.apply_symm_apply]
      rcases hcase with h | h
      · exact Or.inl (by rw [hγ0, h, hdx])
      · exact Or.inr (by rw [hγ1, h, w.mate_mate d hd, hdx])
    · rintro ⟨i, h | h⟩
      · rw [← h, hγ0]
        exact hpt _ (hdY _)
      · rw [← h, hγ1]
        exact hpt _ (w.mate_mem _ (hdY _))
  · -- vertical
    intro i
    refine ⟨ε (eA i), hε _, fun s hs => ?_⟩
    rw [hγ0, hγ1]
    exact hγv _ s hs
  · -- image
    show (⋃ i, γ (eA i) '' Icc 0 1) ∪ ⋃ j, range (lam (eL j)) = U
    refine Eq.trans ?_ w.union
    congr 1
    · ext x
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨i, hx⟩
        rw [hγX] at hx
        exact ⟨dY (eA i), hdY _, by rw [hdYs]; exact hx⟩
      · rintro ⟨d, hd, hx⟩
        refine ⟨eA.symm ⟨w.strand d, d, hd, rfl⟩, ?_⟩
        rw [Equiv.apply_symm_apply, hγX]
        exact hx
    · ext x
      simp only [mem_iUnion, mem_sUnion]
      constructor
      · rintro ⟨j, hx⟩
        rw [hrange] at hx
        exact ⟨_, (eL j).2, hx⟩
      · rintro ⟨Y, hY, hx⟩
        refine ⟨eL.symm ⟨Y, hY⟩, ?_⟩
        rw [Equiv.apply_symm_apply, hrange]
        exact hx

end Weave

end FlatTangle
