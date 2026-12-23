import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.StrandChord.StrandLettersRaw

/-!
# The letters read by the Jacobi diagram of a chord diagram

Upwards along a strand the legs of the Jacobi diagram of a chord diagram run through the letters
of the strand turned over.

## Main results

* `FiniteTypeFoundations.exists_letter_chordTangle`.
-/

open StrandChord ChordDiagram Jacobi

noncomputable section

namespace FiniteTypeFoundations

variable {X : Type} [DecidableEq X]

/-- The end points on a component, by increasing height. -/
theorem map_val_sortByHeight (D : StrandChord.Diagram X) (x : X) :
    (sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) x).map Subtype.val =
      (List.range (D.count x)).map (Prod.mk x) := by
  set l := sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) x
  have hl : l.Pairwise fun a b => a.1.2 ≤ b.1.2 := by
    refine (List.pairwise_mergeSort (le := fun a b : {z // z ∈ Raw.points D.chords} =>
      decide (a.1.2 ≤ b.1.2)) (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp
        fun h => of_decide_eq_true h
    · exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
    · rcases le_total a.1.2 b.1.2 with h | h <;> simp [h]
  have h1 : (l.map Subtype.val).Pairwise fun a b => a.2 < b.2 := by
    rw [List.pairwise_map]
    refine (hl.and (nodup_sortByHeight _ x)).imp_of_mem fun {a b} ha hb h => ?_
    refine lt_of_le_of_ne h.1 fun e => h.2 (Subtype.ext (Prod.ext ?_ e))
    exact ((mem_sortByHeight _).1 ha).trans ((mem_sortByHeight _).1 hb).symm
  have h2 : ((List.range (D.count x)).map (Prod.mk x)).Pairwise fun a b => a.2 < b.2 := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab hba.asymm) h1 h2 ?_
  refine (List.perm_ext_iff_of_nodup (h1.imp fun h e => h.ne (congrArg Prod.snd e))
    (h2.imp fun h e => h.ne (congrArg Prod.snd e))).2 fun z => ?_
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hx : a.1.1 = x := (mem_sortByHeight _).1 ha
    exact ⟨a.1.2, hx ▸ (D.mem_points_iff a.1.1 a.1.2).1 a.2, Prod.ext hx.symm rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨(x, h), (D.mem_points_iff x h).2 hh⟩, (mem_sortByHeight _).2 rfl, rfl⟩

/-- **The legs run through the letters of the strands turned over.** -/
theorem exists_letter_chordTangle (D : StrandChord.Diagram X) :
    ∃ κ : (chordTangle D).L → Finset (Sym2 (X × ℕ)),
      (∀ l l', l ≠ l' →
        (κ l = κ l' ↔ (chordTangle D).graph.pair (Sum.inr l) = Sum.inr l')) ∧
        ∀ x, ((chordTangle D).legs x).map κ =
          (D.glue (fun a => (a, 0)) fun _ => true).strandLetters x := by
  obtain ⟨F, hF, hglue⟩ := Diagram.strandLetters_glue
    (p := fun a : X => (a, 0)) (fun _ _ h => (Prod.mk.inj h).1) (fun _ => true) D
  refine ⟨fun l : {z // z ∈ Raw.points D.chords} => F (chordsAt D.chords l.1), ?_, fun x => ?_⟩
  · intro l l' hne
    change {z // z ∈ Raw.points D.chords} at l l'
    obtain ⟨c, hc, hlc, e⟩ := Diagram.exists_chordsAt_eq_of_isValid D.isValid_chords l.2
    obtain ⟨c', hc', hlc', e'⟩ := Diagram.exists_chordsAt_eq_of_isValid D.isValid_chords l'.2
    have hmem : ∀ m : {z // z ∈ Raw.points D.chords},
        chordsAt D.chords m.1 ∈ D.strandLetters m.1.1 := fun m =>
      List.mem_map.2 ⟨m.1.2,
        List.mem_reverse.2 (List.mem_range.2 ((D.mem_points_iff _ _).1 m.2)), rfl⟩
    show F (chordsAt D.chords l.1) = F (chordsAt D.chords l'.1) ↔
      (Sum.inr (partner l) : (Fin 0 × Fin 3) ⊕ _) = Sum.inr l'
    rw [Sum.inr.injEq]
    constructor
    · intro h
      have := hF _ _ _ _ (hmem l) (hmem l') h
      rw [e, e', Finset.singleton_inj] at this
      subst this
      refine partner_eq D.isValid_chords ?_
      rw [show s(l.1, l'.1) = c from
        ((Sym2.mem_and_mem_iff fun h => hne (Subtype.ext h)).1 ⟨hlc, hlc'⟩).symm]
      exact hc
    · intro h
      subst h
      have h' := mk_partner_mem l
      rw [e, e', D.isValid_chords.eq_of_mem hc h' hlc (Sym2.mem_mk_left _ _),
        D.isValid_chords.eq_of_mem hc' h' hlc' (Sym2.mem_mk_right _ _)]
  · rw [hglue x [x] (fun a => by simp) (List.pairwise_singleton _ _)]
    show (sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) x).map
        (fun l => F (chordsAt D.chords l.1)) = _
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, if_pos rfl, Diagram.strandLetters,
      ← List.map_reverse, List.reverse_reverse, List.map_map,
      show (fun l : {z // z ∈ Raw.points D.chords} => F (chordsAt D.chords l.1)) =
        (fun z => F (chordsAt D.chords z)) ∘ Subtype.val from rfl,
      ← List.map_map, map_val_sortByHeight, List.map_map]
    rfl

end FiniteTypeFoundations

end
