/-
Arrow diagrams as sets of oriented chords on the line.
-/
import Canon.Lemmas.FurtherTheory.HandleCycles.Columns
import Canon.Lemmas.WKnot.ArrowDiagram

/-!
# Arrow diagrams and oriented chords on a line

The arrows of an arrow diagram are drawn on a long line.  So they are finitely many ordered pairs of
points of the line, all end points different, up to increasing bijections of the line.  These
classes are the words `WKnot.ArrowDiagram`, read along the line.

## Main definitions

* `Checks.OrientedChords.IsChordSet C`: the end points of the chords `C` on the line are different.
* `Checks.OrientedChords.IsReadOff C D`: `D` is the word read along the line with the chords `C`.

## Main results

* `Checks.OrientedChords.existsUnique_isReadOff`, `Checks.OrientedChords.exists_isReadOff`: every
  set of chords gives one arrow diagram, and every arrow diagram arises.
* `Checks.OrientedChords.eq_iff_exists_orderIso`: two sets of chords give the same arrow diagram
  exactly when an increasing bijection of the line carries one to the other.
-/

open WKnot

namespace Checks.OrientedChords

/-- The place on the line of an end of a chord, the tail `Sum.inl (x, y)` of the chord from `x` to
`y` or its head `Sum.inr (x, y)`. -/
def place : (ℝ × ℝ) ⊕ (ℝ × ℝ) → ℝ :=
  Sum.elim Prod.fst Prod.snd

/-- The chords `(x, y)` of the set `C`, directed from `x` to `y`, have different end points. -/
def IsChordSet (C : Finset (ℝ × ℝ)) : Prop :=
  Set.InjOn place {x | arrowOf x ∈ C}

/-- The letters of `w` are the ends of the chords `C`, in their order along the line. -/
def IsWordAlong (C : Finset (ℝ × ℝ)) (w : List ((ℝ × ℝ) ⊕ (ℝ × ℝ))) : Prop :=
  (∀ x, x ∈ w ↔ arrowOf x ∈ C) ∧ w.Pairwise fun x y => place x < place y

open Classical in
/-- The arrow diagram `D` is read along the line with the chords `C`. -/
def IsReadOff (C : Finset (ℝ × ℝ)) (D : ArrowDiagram) : Prop :=
  ∃ w, IsWordAlong C w ∧ ArrowDiagram.ofWord w = D

variable {C C' : Finset (ℝ × ℝ)} {w w' : List ((ℝ × ℝ) ⊕ (ℝ × ℝ))} {D D' : ArrowDiagram}

/-- No end is met twice. -/
theorem IsWordAlong.nodup (h : IsWordAlong C w) : w.Nodup :=
  h.2.imp fun hxy e => hxy.ne (congrArg place e)

/-- Every chord has one tail and one head. -/
theorem IsWordAlong.valid (h : IsWordAlong C w) : Valid w := by
  have hl : (tails w).Nodup := h.nodup.filterMap fun x y z hx hy => by
    cases x <;> cases y <;> simp_all
  have hr : (heads w).Nodup := h.nodup.filterMap fun x y z hx hy => by
    cases x <;> cases y <;> simp_all
  refine ⟨hl, (List.perm_ext_iff_of_nodup hr hl).2 fun a => ?_⟩
  rw [mem_heads, mem_tails, h.1, h.1, arrowOf_inl, arrowOf_inr]

/-- The ends of the chords have one order along the line. -/
theorem IsWordAlong.eq (h : IsWordAlong C w) (h' : IsWordAlong C w') : w = w' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 h2.asymm) h.2 h'.2
    ((List.perm_ext_iff_of_nodup h.nodup h'.nodup).2 fun x => by rw [h.1, h'.1])

/-- The ends of the chords can be read along the line. -/
theorem exists_isWordAlong (hC : IsChordSet C) : ∃ w, IsWordAlong C w := by
  have hS : ∀ x, x ∈ C.disjSum C ↔ arrowOf x ∈ C := fun x => by cases x <;> simp
  let g := Function.invFunOn place (C.disjSum C : Set _)
  have hg : ∀ r ∈ (C.disjSum C).image place, g r ∈ C.disjSum C ∧ place (g r) = r := fun r hr =>
    Function.invFunOn_pos (by simpa using hr)
  refine ⟨(((C.disjSum C).image place).sort (· ≤ ·)).map g, fun x => ?_, List.pairwise_map.2 ?_⟩
  · rw [List.mem_map, ← hS]
    refine ⟨fun ⟨r, hr, h⟩ => h ▸ (hg r ((Finset.mem_sort _).1 hr)).1, fun hx => ?_⟩
    have hp := Finset.mem_image_of_mem place hx
    exact ⟨place x, (Finset.mem_sort _).2 hp,
      hC ((hS _).1 (hg _ hp).1) ((hS x).1 hx) (hg _ hp).2⟩
  · refine ((Finset.sortedLT_sort _).pairwise).imp_of_mem fun hr hs h => ?_
    rwa [(hg _ ((Finset.mem_sort _).1 hr)).2, (hg _ ((Finset.mem_sort _).1 hs)).2]

/-- **A set of oriented chords on the line has one arrow diagram.** -/
theorem existsUnique_isReadOff (hC : IsChordSet C) : ∃! D, IsReadOff C D := by
  classical
  obtain ⟨w, hw⟩ := exists_isWordAlong hC
  refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
  rintro _ ⟨w', hw', rfl⟩
  rw [hw.eq hw']

/-- **Every arrow diagram is the diagram of oriented chords on the line.** -/
theorem exists_isReadOff (D : ArrowDiagram) : ∃ C, IsChordSet C ∧ IsReadOff C D := by
  classical
  let _ : BEq (ℕ ⊕ ℕ) := instBEqOfDecidableEq
  let f : ℕ → ℝ × ℝ := fun a => (D.word.idxOf (Sum.inl a), D.word.idxOf (Sum.inr a))
  have hf : ∀ x, place (Sum.map f f x) = D.word.idxOf x := fun x => by cases x <;> rfl
  have hC : ∀ x, arrowOf x ∈ (tails D.word).toFinset.image f ↔ ∃ y ∈ D.word, Sum.map f f y = x := by
    intro x
    cases x <;> simp [D.valid_word.inr_mem_iff]
  refine ⟨(tails D.word).toFinset.image f, fun x hx y hy h => ?_, D.word.map (Sum.map f f),
    ⟨fun x => List.mem_map.trans (hC x).symm, ?_⟩, ?_⟩
  · obtain ⟨x, hxw, rfl⟩ := (hC x).1 hx
    obtain ⟨y, -, rfl⟩ := (hC y).1 hy
    rw [hf, hf, Nat.cast_inj] at h
    rw [(List.idxOf_inj hxw).1 h]
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rwa [hf, hf, D.valid_word.nodup.idxOf_getElem, D.valid_word.nodup.idxOf_getElem, Nat.cast_lt]
  · rw [ArrowDiagram.ofWord_map, ArrowDiagram.ofWord_word]
    intro a ha b hb h
    have := (List.idxOf_inj (mem_tails.1 (D.valid_word.mem_arrows_iff.1 ha))).1
      (Nat.cast_injective (congrArg Prod.fst h))
    exact Sum.inl_injective this

/-- Two words along the line with the same renumbering: an increasing bijection that matches their
letters carries chords to chords. -/
theorem IsWordAlong.map_mem [DecidableEq (ℝ × ℝ)] (h : IsWordAlong C w) (h' : IsWordAlong C' w')
    (e : renumber w = renumber w') {X : ℝ → ℝ}
    (hX : ∀ i (hi : i < w.length) (hi' : i < w'.length), X (place w[i]) = place w'[i]) {c : ℝ × ℝ}
    (hc : c ∈ C) : Prod.map X X c ∈ C' := by
  have hl : w.length = w'.length := by simpa [renumber_eq_map] using congrArg List.length e
  obtain ⟨i, hi, hic⟩ := List.getElem_of_mem ((h.1 (Sum.inl c)).2 hc)
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem ((h.1 (Sum.inr c)).2 hc)
  have ei := List.getElem_of_eq e (i := i) (by simpa [renumber_eq_map] using hi)
  have ej := List.getElem_of_eq e (i := j) (by simpa [renumber_eq_map] using hj)
  have hXi := hX i hi (hl ▸ hi)
  have hXj := hX j hj (hl ▸ hj)
  have hmi : w'[i] ∈ w' := List.getElem_mem _
  have hmj : w'[j] ∈ w' := List.getElem_mem _
  simp only [renumber_eq_map, List.getElem_map, hic, hjc] at ei ej
  rw [hic] at hXi
  rw [hjc] at hXj
  generalize w'[i] = x at ei hXi hmi
  generalize w'[j] = y at ej hXj hmj
  cases x <;> cases y <;> simp at ei ej
  rename_i c₁ c₂
  let _ : BEq (ℝ × ℝ) := instBEqOfDecidableEq
  have hcc : c₁ = c₂ := (List.idxOf_inj (mem_tails.2 hmi)).1 (ei.symm.trans ej)
  subst hcc
  have : Prod.map X X c = c₁ := Prod.ext hXi hXj
  rw [this]
  exact (h'.1 _).1 hmi

/-- **Arrow diagrams are oriented chords up to increasing bijections of the line**: two sets of
oriented chords have the same arrow diagram exactly when such a bijection carries one to the
other. -/
theorem eq_iff_exists_orderIso (h : IsReadOff C D) (h' : IsReadOff C' D') :
    D = D' ↔ ∃ X : ℝ ≃o ℝ, C.image (Prod.map X X) = C' := by
  classical
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  constructor
  · intro e
    have hr : renumber w = renumber w' := by
      rw [← ArrowDiagram.word_ofWord hw.valid, ← ArrowDiagram.word_ofWord hw'.valid]
      convert congrArg ArrowDiagram.word e
    have hl : w.length = w'.length := by simpa [renumber_eq_map] using congrArg List.length hr
    obtain ⟨X, hX⟩ := FurtherTheory.HandleCycles.exists_orderIso
      (p := fun i : Fin w.length => place w[i]) (q := fun i => place (w'[i]'(hl ▸ i.2)))
      (fun i j hij => List.pairwise_iff_getElem.1 hw.2 i j _ _ hij)
      (fun i j hij => List.pairwise_iff_getElem.1 hw'.2 i j _ _ hij)
    refine ⟨X, Finset.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
    · obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hc
      exact hw.map_mem hw' hr (fun i hi _ => hX ⟨i, hi⟩) hc'
    · refine Finset.mem_image.2
        ⟨_, hw'.map_mem hw hr.symm (X := X.symm) (fun i _ hi => ?_) hc, ?_⟩
      · exact (X.symm_apply_eq).2 (hX ⟨i, hi⟩).symm
      · ext <;> simp
  · rintro ⟨X, rfl⟩
    have hm : IsWordAlong (C.image (Prod.map X X))
        (w.map (Sum.map (Prod.map X X) (Prod.map X X))) := by
      refine ⟨fun x => ?_, ?_⟩
      · cases x <;> simp [hw.1]
      · refine List.pairwise_map.2 (hw.2.imp fun {x y} hxy => ?_)
        cases x <;> cases y <;> simpa [place] using hxy
    rw [hw'.eq hm, ArrowDiagram.ofWord_map]
    exact (X.injective.prodMap X.injective).injOn

end Checks.OrientedChords
