/-
The chord diagram of the closure of a marked braid word, through its Gauss word.
-/
import Canon.Lemmas.Braid.MarkedWord.Realise
import Canon.Lemmas.ChordDiagram.Code

/-!
# The chord diagram of a marked word is that of its Gauss word

`Braid.MarkedWord.chordDiagramFrom w k₀` is defined by the coordinates of the feet of the chords
along the closed strand. Here it is identified with the chord diagram of the Gauss word
`(ev w).gauss k₀`, the marks met turn after turn, and equality of such chord diagrams is turned
into a rotation and a renumbering of the marks.
-/

namespace Braid

namespace MarkedWord

variable {n n' k : ℕ}

/-- The contacts of a marked word join different slots. -/
private theorem ne_of_mem_contacts (w : MarkedWord n k) :
    ∀ c ∈ contacts w, c.2.1 ≠ c.2.2 := by
  induction w with
  | nil =>
    intro c hc
    exact absurd hc List.not_mem_nil
  | cons l w ih =>
    obtain ⟨i, x⟩ := l
    have key : ∀ c ∈ (contacts w).map (relabelC (BraidGroup.adjSwap n i)), c.2.1 ≠ c.2.2 := by
      intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact fun h => ih c' hc' ((BraidGroup.adjSwap n i).injective h)
    cases x with
    | inl b => exact key
    | inr j' =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · intro h
        have h' : (left i).val = (right i).val := congrArg Fin.val h
        simp [left, right] at h'
      · exact key c hc

/-- The contacts and the permutation of a marked word whose closure is a
singular knot are valid. -/
theorem valid_ev (w : MarkedWord n k) (hw : w.IsMarked) (k₀ : Fin n)
    (hc : ∀ s, w.perm.SameCycle k₀ s) : (ev w).Valid k₀ where
  ne := ne_of_mem_contacts w
  marks j := (isMarked_iff_count_contacts w).mp hw j
  cycle := hc

/-- Along a permutation with one cycle, the sum of a function over the slots met in the first
`n` turns from a slot is its sum over all slots. -/
private theorem sum_map_pow_apply {π : Equiv.Perm (Fin n)} {k₀ : Fin n}
    (hc : ∀ s, π.SameCycle k₀ s) (f : Fin n → ℕ) :
    ((List.range n).map fun τ => f ((π ^ τ) k₀)).sum = ∑ x, f x := by
  have hcyc : π.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    ⟨by simp, fun x _ y _ => (hc x).symm.trans (hc y)⟩
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have h1 : ((List.range n).map fun τ => f ((π ^ τ) k₀)).sum =
      ∑ τ ∈ Finset.range n, f ((π ^ τ) k₀) := rfl
  rw [h1]
  refine Finset.sum_bij (fun τ _ => (π ^ τ) k₀) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro a ha b hb hab
    have hmod := (hcyc.pow_apply_eq_pow_apply (Finset.mem_univ k₀)).mp hab
    rw [hcard] at hmod
    exact Nat.ModEq.eq_of_lt_of_lt hmod (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  · intro x _
    obtain ⟨τ, hτ, h⟩ := hcyc.exists_pow_eq (Finset.mem_univ k₀) (Finset.mem_univ x)
    exact ⟨τ, Finset.mem_range.mpr (hcard ▸ hτ), h⟩

/-- The number of times a mark is met during the turn that starts in a slot. -/
private theorem count_turnMarks (cs : List (Fin k × Fin n × Fin n)) (x : Fin n) (j : Fin k) :
    (Data.turnMarks cs x).count j =
      cs.countP fun c => decide (c.1 = j) && decide (c.2.1 = x ∨ c.2.2 = x) := by
  unfold Data.turnMarks
  rw [List.count_eq_countP, List.countP_map, List.countP_filter]
  congr 1

/-- A contact between two different slots is met in exactly two turns. -/
private theorem sum_countP_slots (cs : List (Fin k × Fin n × Fin n))
    (hne : ∀ c ∈ cs, c.2.1 ≠ c.2.2) (j : Fin k) :
    ∑ x : Fin n, cs.countP (fun c => decide (c.1 = j) && decide (c.2.1 = x ∨ c.2.2 = x)) =
      2 * cs.countP fun c => decide (c.1 = j) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have ih' := ih fun c' hc' => hne c' (List.mem_cons_of_mem _ hc')
    have hc := hne c List.mem_cons_self
    simp only [List.countP_cons, Finset.sum_add_distrib, ih', mul_add]
    congr 1
    by_cases hj : c.1 = j
    · have hset : (Finset.univ.filter fun x : Fin n => c.2.1 = x ∨ c.2.2 = x) =
          {c.2.1, c.2.2} := by
        ext x
        simp [eq_comm]
      simp only [hj, decide_true, Bool.true_and, decide_eq_true_eq, if_true, mul_one]
      rw [Finset.sum_boole, hset, Finset.card_pair hc]
      rfl
    · simp [hj]

/-- In the Gauss word of a valid list of contacts every mark occurs exactly
twice. -/
theorem Data.count_gauss (d : Data n k) (k₀ : Fin n) (hd : d.Valid k₀) (j : Fin k) :
    (d.gauss k₀).count j = 2 := by
  have h1 := sum_map_pow_apply hd.cycle fun x => (Data.turnMarks d.contacts x).count j
  have h2 : d.contacts.countP (fun c => decide (c.1 = j)) =
      (d.contacts.map Prod.fst).count j := by
    rw [List.count_eq_countP, List.countP_map]
    congr 1
  have h3 : (d.gauss k₀).count j =
      ((List.range n).map fun τ => (Data.turnMarks d.contacts ((d.perm ^ τ) k₀)).count j).sum := by
    unfold Data.gauss
    rw [List.count_flatMap]
    rfl
  rw [h3, h1]
  simp only [count_turnMarks]
  rw [sum_countP_slots _ hd.ne, h2, hd.marks]

/-- The Gauss word of a valid list of contacts is a Gauss code. -/
theorem Data.isCode_gauss (d : Data n k) (k₀ : Fin n) (hd : d.Valid k₀) :
    ChordDiagram.IsCode fun _ : Fin 1 => (d.gauss k₀).map Fin.val := by
  intro c a ha
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [List.count_map_of_injective _ _ Fin.val_injective]
  exact d.count_gauss k₀ hd j

/-- Valid lists of contacts whose Gauss words have the same chord diagram have
Gauss words that differ by a rotation and a renumbering of the marks. -/
theorem Data.exists_rotate_of_mk_eq (d : Data n k) (d' : Data n' k) (k₀ : Fin n) (k₀' : Fin n')
    (hd : d.Valid k₀) (hd' : d'.Valid k₀')
    (h : ChordDiagram.OnCircles.mk (fun _ : Fin 1 => (d.gauss k₀).map Fin.val)
        (d.isCode_gauss k₀ hd) =
      ChordDiagram.OnCircles.mk (fun _ : Fin 1 => (d'.gauss k₀').map Fin.val)
        (d'.isCode_gauss k₀' hd')) :
    ∃ σ : Equiv.Perm (Fin k), d'.gauss k₀' ~r (d.gauss k₀).map σ := by
  obtain ⟨r, f, hf, hw⟩ := (ChordDiagram.OnCircles.mk_eq_mk_iff (d.isCode_gauss k₀ hd)
    (d'.isCode_gauss k₀' hd')).mp h.symm
  have hw0 : (d'.gauss k₀').map Fin.val =
      (((d.gauss k₀).map Fin.val).rotate (r 0)).map f := hw 0
  -- every mark occurs in the Gauss word of `d`
  have hmem : ∀ j : Fin k, j ∈ d.gauss k₀ := fun j =>
    List.count_pos_iff.mp (by rw [d.count_gauss k₀ hd j]; norm_num)
  have hflat : ∀ j : Fin k,
      (j : ℕ) ∈ ChordDiagram.flat (fun _ : Fin 1 => (d.gauss k₀).map Fin.val) := fun j =>
    ChordDiagram.mem_flat.mpr ⟨0, List.mem_map.mpr ⟨j, hmem j, rfl⟩⟩
  -- the renaming of the letters sends marks to marks
  have hlt : ∀ j : Fin k, f j < k := by
    intro j
    have h1 : f j ∈ (d'.gauss k₀').map Fin.val := by
      rw [hw0]
      exact List.mem_map.mpr
        ⟨j, List.mem_rotate.mpr (List.mem_map.mpr ⟨j, hmem j, rfl⟩), rfl⟩
    obtain ⟨j', -, hj'⟩ := List.mem_map.mp h1
    rw [← hj']
    exact j'.isLt
  have hinj : Function.Injective fun j : Fin k => (⟨f j, hlt j⟩ : Fin k) := fun a b hab =>
    Fin.ext (hf a (hflat a) b (hflat b) (congrArg Fin.val hab))
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  have hmap : (d'.gauss k₀').map Fin.val =
      (((d.gauss k₀).map fun j : Fin k => (⟨f j, hlt j⟩ : Fin k)).rotate (r 0)).map Fin.val := by
    rw [hw0, List.map_rotate, List.map_rotate, List.map_map, List.map_map]
    rfl
  rw [List.map_injective_iff.mpr Fin.val_injective hmap]
  exact List.IsRotated.symm ⟨r 0, rfl⟩

end MarkedWord

end Braid
