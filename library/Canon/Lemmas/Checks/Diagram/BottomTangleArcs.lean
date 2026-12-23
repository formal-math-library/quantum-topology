import Canon.Diagram.BottomTangle
import Canon.Lemmas.Diagram.SlicedEnds
import Canon.Lemmas.Hennings.PassageCount
import Canon.Lemmas.Hopf.TangleBeads

/-!
# The components of a bottom tangle

A bottom tangle with `n` components is a tangle that consists of `n` arcs, the `i`-th of which joins
the end points `2i - 1` and `2i` of the bottom line. `Diagram.Sliced.IsBottomTangle` follows the
strands from the end points and counts the pieces passed. Here the components are those of the drawn
curve: two points belong to one component when they are joined by pieces of strands.
-/

namespace Checks.BottomTangleArcs

open Diagram Diagram.Sliced

variable {w : List (List Elementary)}

/-- Two ends of pieces lie on one component of the drawn curve: they are joined by a chain of pieces
of strands, each of which begins where the last one ends. -/
def Joined (w : List (List Elementary)) : ℕ × Bool × ℕ → ℕ × Bool × ℕ → Prop :=
  Relation.EqvGen fun x y => IsEnd w x ∧ (y = exit w x ∨ isOuter w x = false ∧ y = cross x)

/-- The ends of the pieces on the strand followed from `g`. -/
def strand (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : List (ℕ × Bool × ℕ) :=
  orbit w g ++ (orbit w g).map (exit w)

/-- A word has twice as many ends of pieces as it has pieces of strands. -/
theorem length_allEnds (w : List (List Elementary)) : (allEnds w).length = 2 * numStrands w := by
  have h (j : ℕ) (s : List Elementary) : ((List.range s.length).flatMap fun k =>
      pieceEnds j (s.getD k Elementary.id) (simpleEnds (s.take k) true)
        (simpleEnds (s.take k) false)).length =
      2 * (s.map fun e => if e.isCross then 2 else 1).sum := by
    rw [length_flatMap_range s Elementary.id (fun e => 2 * if e.isCross then 2 else 1) _ s.length
      le_rfl fun k _ => ?_, List.take_length, List.sum_map_mul_left]
    rw [pieceEnds, List.length_append, List.length_reverse, List.length_map, List.length_map,
      List.length_range, List.length_range]
    cases s.getD k Elementary.id <;> simp [Elementary.ends, Elementary.isCross]
  refine (length_flatMap_range w []
    (fun s => 2 * (s.map fun e => if e.isCross then 2 else 1).sum) _ w.length le_rfl
    fun j _ => h j (layer w j)).trans ?_
  rw [List.take_length, List.sum_map_mul_left, numStrands]

section Walk

variable {b t m : ℕ} {g : ℕ × Bool × ℕ}

/-- A strand does not enter a piece where it has left it before. -/
theorem exit_ne_iterate (hend : ∀ i ≤ m, IsEnd w ((next w)^[i] g))
    (hmid : ∀ i < m, isOuter w (exit w ((next w)^[i] g)) = false) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ m) : exit w ((next w)^[i] g) ≠ (next w)^[j] g := by
  intro h
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact (hend i hj).exit_ne h
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h₁ : next w ((next w)^[i] g) = exit w ((next w)^[j] g) := by
    rw [next, h, Function.iterate_succ_apply', next,
      cross_cross_of_isOuter_eq_false (hmid j (by omega))]
  rw [← Function.iterate_succ_apply' (next w)] at h₁
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hlt'
  · rw [Function.iterate_succ_apply'] at h₁
    exact cross_ne_self _ h₁
  · refine exit_ne_iterate hend hmid (i := i + 1) (j := j) (by omega) (by omega) ?_
    rw [h₁, (hend j (by omega)).exit_exit]
termination_by j - i

/-- A strand that starts at an end point enters no piece twice at the same end. -/
theorem iterate_ne_iterate (hg : isOuter w g = true) (hend : ∀ i ≤ m, IsEnd w ((next w)^[i] g))
    (hmid : ∀ i < m, isOuter w (exit w ((next w)^[i] g)) = false) {i j : ℕ} (hij : i < j)
    (hj : j ≤ m) : (next w)^[i] g ≠ (next w)^[j] g := by
  intro h
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  induction i generalizing j with
  | zero =>
    have h₁ := (hend j (by omega)).exit.isOuter_cross (hmid j (by omega))
    rw [show cross (exit w ((next w)^[j] g)) = g from
      (Function.iterate_succ_apply' _ _ _).symm.trans h.symm, hg] at h₁
    exact Bool.noConfusion h₁
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ih j (by omega) (by omega) ?_
    have h₁ := congrArg cross h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (j + 1), next, next,
      cross_cross_of_isOuter_eq_false (hmid i (by omega)),
      cross_cross_of_isOuter_eq_false (hmid (j + 1) (by omega))] at h₁
    rw [← (hend i (by omega)).exit_exit, h₁, (hend (j + 1) (by omega)).exit_exit]

/-- **The component of an end point of the picture is an arc.** The strand followed from the end
point `g` passes all ends of pieces on the component of `g`, and each of them once; it leaves the
picture at an end point `y`, and the component has no end points but `g` and `y`. -/
theorem strand_spec (hw : IsSliced w b t) (hg : IsEnd w g) (ho : isOuter w g = true) :
    (strand w g).Nodup ∧ (∀ z, z ∈ strand w g ↔ Joined w g z) ∧ (∀ z ∈ strand w g, IsEnd w z) ∧
      ∃ y, (orbit w g).getLast?.map (exit w) = some y ∧ Joined w g y ∧
        ∀ z ∈ strand w g, isOuter w z = true → z = g ∨ z = y := by
  obtain ⟨L, hL, hmemL⟩ := exists_list_isEnd w
  have hN : 0 < numEnds w := hL ▸ List.length_pos_of_mem (hmemL g hg)
  obtain ⟨M, hM, hpos, heq, hmid, hlast⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by have := hpos hN; omega⟩
  replace hmid (i) (hi : i < m) : isOuter w (exit w ((next w)^[i] g)) = false :=
    (hmid i (by omega)).1
  have hend (i) (hi : i ≤ m) : IsEnd w ((next w)^[i] g) := by
    induction i with
    | zero => exact hg
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (ih (by omega)).exit.cross_of_isOuter_eq_false hw (hmid i hi)
  have horb : orbit w g = (List.range (m + 1)).map fun i => (next w)^[i] g := by
    rw [List.range_map_iterate]
    exact heq
  have hmem (z) : z ∈ strand w g ↔ ∃ i ≤ m, z = (next w)^[i] g ∨ z = exit w ((next w)^[i] g) := by
    simp only [strand, horb, List.map_map, List.mem_append, List.mem_map, List.mem_range,
      Function.comp_apply, Nat.lt_succ_iff]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      exacts [⟨i, hi, Or.inl rfl⟩, ⟨i, hi, Or.inr rfl⟩]
    · rintro ⟨i, hi, rfl | rfl⟩
      exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, hi, rfl⟩]
  have hisEnd (z) (hz : z ∈ strand w g) : IsEnd w z := by
    obtain ⟨i, hi, rfl | rfl⟩ := (hmem z).1 hz
    exacts [hend i hi, (hend i hi).exit]
  have hinj (i) (hi : i ≤ m) (j) (hj : j ≤ m) (h : (next w)^[i] g = (next w)^[j] g) : i = j := by
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (iterate_ne_iterate ho hend hmid h' hj)
    · exact h'
    · exact absurd h.symm (iterate_ne_iterate ho hend hmid h' hi)
  have hnodup : (strand w g).Nodup := by
    rw [strand, horb, List.map_map, List.nodup_append]
    refine ⟨List.nodup_range.map_on fun i hi j hj => ?_,
      List.nodup_range.map_on fun i hi j hj h => ?_, ?_⟩
    · rw [List.mem_range, Nat.lt_succ_iff] at hi hj
      exact hinj i hi j hj
    · rw [List.mem_range, Nat.lt_succ_iff] at hi hj
      refine hinj i hi j hj ?_
      rw [← (hend i hi).exit_exit, ← (hend j hj).exit_exit]
      exact congrArg (exit w) h
    · simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff, Function.comp_apply]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ h
      rcases le_total i j with h' | h'
      · refine exit_ne_iterate hend hmid h' hj ?_
        rw [h, (hend j hj).exit_exit]
      · exact exit_ne_iterate hend hmid h' hi h.symm
  have hout : isOuter w (exit w ((next w)^[m] g)) = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    rcases eq_or_lt_of_le hM with h | h
    · have := (List.subperm_of_subset hnodup fun z hz => hmemL z (hisEnd z hz)).length_le
      rw [hL, strand, List.length_append, List.length_map, horb, List.length_map,
        List.length_range] at this
      omega
    · rcases hlast h with h | h
      · rw [Nat.add_sub_cancel, hc] at h
        exact Bool.noConfusion h
      · have h₁ := (hend m le_rfl).exit.isOuter_cross hc
        rw [Function.iterate_succ_apply'] at h
        rw [show cross (exit w ((next w)^[m] g)) = g from h, ho] at h₁
        exact Bool.noConfusion h₁
  -- the strand is closed under the steps of the relation
  have hexit (z) (hz : z ∈ strand w g) : exit w z ∈ strand w g := by
    obtain ⟨i, hi, rfl | rfl⟩ := (hmem z).1 hz
    · exact (hmem _).2 ⟨i, hi, Or.inr rfl⟩
    · exact (hmem _).2 ⟨i, hi, Or.inl (hend i hi).exit_exit⟩
  have hfirst (i) (hi : i ≤ m) (h : isOuter w ((next w)^[i] g) = true) : i = 0 := by
    cases i with
    | zero => rfl
    | succ i =>
      rw [Function.iterate_succ_apply', next,
        (hend i (by omega)).exit.isOuter_cross (hmid i hi)] at h
      exact Bool.noConfusion h
  have hcross (z) (hz : z ∈ strand w g) (h : isOuter w z = false) : cross z ∈ strand w g := by
    obtain ⟨i, hi, rfl | rfl⟩ := (hmem z).1 hz
    · cases i with
      | zero => exact absurd (h.symm.trans ho) Bool.false_ne_true
      | succ i =>
        refine (hmem _).2 ⟨i, by omega, Or.inr ?_⟩
        rw [Function.iterate_succ_apply', next, cross_cross_of_isOuter_eq_false (hmid i hi)]
    · rcases eq_or_lt_of_le hi with rfl | hi
      · exact absurd (h.symm.trans hout) Bool.false_ne_true
      · exact (hmem _).2 ⟨i + 1, hi, Or.inl (Function.iterate_succ_apply' (next w) i g).symm⟩
  have hto (i) (hi : i ≤ m) : Joined w g ((next w)^[i] g) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (ih (by omega)).trans _ _ _ ((Relation.EqvGen.rel _ _
        ⟨hend i (by omega), Or.inl rfl⟩).trans _ _ _ (.rel _ _
          ⟨(hend i (by omega)).exit, Or.inr ⟨hmid i hi, rfl⟩⟩))
  have hto' (i) (hi : i ≤ m) : Joined w g (exit w ((next w)^[i] g)) :=
    (hto i hi).trans _ _ _ (.rel _ _ ⟨hend i hi, Or.inl rfl⟩)
  have hjoin (x y) (h : Joined w x y) : x ∈ strand w g ↔ y ∈ strand w g := by
    induction h with
    | rel x y h =>
      obtain ⟨hx, rfl | ⟨hx', rfl⟩⟩ := h
      · exact ⟨hexit x, fun h => hx.exit_exit ▸ hexit _ h⟩
      · exact ⟨fun h => hcross x h hx', fun h =>
          cross_cross_of_isOuter_eq_false hx' ▸ hcross _ h (hx.isOuter_cross hx')⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨hnodup, fun z => ⟨fun hz => ?_, fun h => (hjoin g z h).1 ((hmem g).2
    ⟨0, Nat.zero_le m, Or.inl rfl⟩)⟩, hisEnd, exit w ((next w)^[m] g), ?_, hto' m le_rfl,
    fun z hz hzo => ?_⟩
  · obtain ⟨i, hi, rfl | rfl⟩ := (hmem z).1 hz
    exacts [hto i hi, hto' i hi]
  · rw [horb, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
    rfl
  · obtain ⟨i, hi, rfl | rfl⟩ := (hmem z).1 hz
    · obtain rfl := hfirst i hi hzo
      exact Or.inl rfl
    · rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inr rfl
      · exact absurd ((hmid i hi).symm.trans hzo) Bool.false_ne_true

end Walk

/-- **A word is a diagram of a bottom tangle with `n` components exactly if the drawn curve has no
end points at the top, `2n` end points at the bottom, and `n` components, the `i`-th of which joins
the bottom end points `2i` and `2i + 1`.** -/
theorem isBottomTangle_iff (w : List (List Elementary)) (n : ℕ) :
    IsBottomTangle w n ↔ IsSliced w (2 * n) 0 ∧
      (∀ i < n, Joined w (w.length - 1, false, 2 * i) (w.length - 1, false, 2 * i + 1)) ∧
      ∀ z, IsEnd w z → ∃ i < n, Joined w (w.length - 1, false, 2 * i) z := by
  refine and_congr_right fun hw => ?_
  let g (i : ℕ) : ℕ × Bool × ℕ := (w.length - 1, false, 2 * i)
  have hlen (i : ℕ) (hi : i < n) : w.length - 1 + 1 = w.length := by
    cases w with
    | nil => exact absurd (show 2 * n = 0 from hw) (by omega)
    | cons => simp
  have hg (i : ℕ) (hi : i < n) : IsEnd w (g i) := by
    rw [IsEnd, simpleEnds_layer_last_eq hw (hlen i hi)]
    show 2 * i < 2 * n
    omega
  have hout (i : ℕ) (hi : i < n) (a : ℕ) : isOuter w (w.length - 1, false, a) = true := by
    simp [isOuter, hlen i hi]
  have spec (i : ℕ) (hi : i < n) := strand_spec hw (hg i hi) (hout i hi _)
  have hends (i : ℕ) (hi : i < n) : (bottomPath w i).getLast?.map (exit w) =
      some (w.length - 1, false, 2 * i + 1) ↔ Joined w (g i) (w.length - 1, false, 2 * i + 1) := by
    obtain ⟨-, hJ, -, y, hy, hgy, hyo⟩ := spec i hi
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rwa [← Option.some_inj.1 (hy.symm.trans h)]
    · rcases hyo _ ((hJ _).2 h) (hout i hi _) with h' | h'
      · simp [g] at h'
      · exact h' ▸ hy
  rw [forall₂_congr hends]
  refine and_congr_right fun hJ => ?_
  have hnodup : ((List.range n).flatMap fun i => strand w (g i)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i hi => (spec i (List.mem_range.1 hi)).1,
      List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => List.disjoint_left.2
        fun z hz hz' => ?_⟩
    rw [List.mem_range] at hi hj
    obtain ⟨-, hi', -, y, -, -, hyo⟩ := spec i hi
    have h : Joined w (g i) (g j) :=
      ((hi' z).1 hz).trans _ _ _ (((spec j hj).2.1 z).1 hz').symm
    have hodd : (w.length - 1, false, 2 * i + 1) = y :=
      (hyo _ ((hi' _).2 (hJ i hi)) (hout i hi _)).resolve_left (by simp [g])
    rcases hyo _ ((hi' _).2 h) (hout j hj _) with h' | h'
    · exact hij (by simpa [g] using h'.symm)
    · have := congrArg (fun x => x.2.2) (h'.trans hodd.symm)
      simp only [g] at this
      omega
  have hlength : ((List.range n).flatMap fun i => strand w (g i)).length =
      2 * ((List.range n).map fun i => (bottomPath w i).length).sum := by
    rw [List.length_flatMap, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    rw [strand, List.length_append, List.length_map, two_mul]
    rfl
  have hsub : ((List.range n).flatMap fun i => strand w (g i)) ⊆ allEnds w := fun z hz => by
    obtain ⟨i, hi, hz⟩ := List.mem_flatMap.1 hz
    exact mem_allEnds_iff_isEnd.2 ((spec i (List.mem_range.1 hi)).2.2.1 z hz)
  have hmem (z) : z ∈ ((List.range n).flatMap fun i => strand w (g i)) ↔
      ∃ i < n, Joined w (g i) z := by
    simp only [List.mem_flatMap, List.mem_range]
    exact exists_congr fun i => and_congr_right fun hi => (spec i hi).2.1 z
  have hperm := List.subperm_of_subset hnodup hsub
  refine ⟨fun h z hz => (hmem z).1 ?_, fun h => ?_⟩
  · refine (hperm.perm_of_length_le ?_).mem_iff.2 (mem_allEnds_iff_isEnd.2 hz)
    rw [hlength, h, length_allEnds]
  · have := (List.subperm_of_subset (allEnds_nodup w) fun z hz =>
      (hmem z).2 (h z (mem_allEnds_iff_isEnd.1 hz))).length_le
    have := hperm.length_le
    rw [length_allEnds] at *
    omega

end Checks.BottomTangleArcs
