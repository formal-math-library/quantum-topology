import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.Leaves
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.CurveValue

/-!
# The crossings of the leaves that join two holes

For an `X`-point without negative hole sum, a leaf that joins two holes turns only to the right
after its last diagonal piece and, run backwards, before its first one. The pieces of such
leaves that are neither winding nor ends are the crossings; they are finitely many, their
number is not changed by a flip away from the flipped edge, and a point without crossings has
every such leaf straight.

## Main definitions

* `IsCross l s`, `crosses l`, `crossesOn l d`.
-/

namespace ConjectureProofs.FGDuality.Straighten

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint Function IXFlip

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {l : XTropicalPoint Γ}

variable (l) in
/-- From the piece on the leaf turns only to the right. -/
def AllRight (s : (E × Bool) × ℤ) : Prop :=
  ∀ n : ℕ, 0 ≤ (l.next^[n] s).2

variable (l) in
/-- A piece of a leaf that is not closed and that turns to the left at some later place in either
direction: a piece between the ends of a leaf that joins two holes. -/
def IsCross (s : (E × Bool) × ℤ) : Prop :=
  s ∉ periodicPts l.next ∧ ¬ AllRight l s ∧ ¬ AllRight l (l.rev s)

/-- Turning only to the right, one step at a time. -/
theorem allRight_iff (s : (E × Bool) × ℤ) : AllRight l s ↔ 0 ≤ s.2 ∧ AllRight l (l.next s) := by
  constructor
  · intro h
    exact ⟨h 0, fun n => by rw [← iterate_succ_apply]; exact h (n + 1)⟩
  · rintro ⟨h0, h⟩ (_ | n)
    · exact h0
    · rw [iterate_succ_apply]
      exact h n

/-- A piece in a negative position does not turn only to the right. -/
theorem not_allRight_of_neg {s : (E × Bool) × ℤ} (h : s.2 < 0) : ¬ AllRight l s :=
  fun h' => absurd (h' 0) (not_le.2 h)

/-- The position of the next piece run backwards. -/
theorem snd_rev_next (s : (E × Bool) × ℤ) : (l.rev (l.next s)).2 = -1 - s.2 := by
  unfold XTropicalPoint.next XTropicalPoint.rev
  split_ifs <;> simp only <;> ring

/-- The next piece turns only to the right backwards exactly when this piece turns to the left
and does so. -/
theorem allRight_rev_next (s : (E × Bool) × ℤ) :
    AllRight l (l.rev (l.next s)) ↔ s.2 < 0 ∧ AllRight l (l.rev s) := by
  rw [allRight_iff, next_rev_next, snd_rev_next]
  exact and_congr_left fun _ => by omega

/-- A piece run backwards is on a closed leaf when it is. -/
theorem rev_mem_periodicPts {s : (E × Bool) × ℤ} :
    l.rev s ∈ periodicPts l.next ↔ s ∈ periodicPts l.next := by
  have key : ∀ u, u ∈ periodicPts l.next → l.rev u ∈ periodicPts l.next := by
    rintro u ⟨P, hP, hp⟩
    exact mk_mem_periodicPts hP (next_iterate_rev_of_eq l hp)
  exact ⟨fun h => by simpa only [rev_rev] using key _ h, key s⟩

/-- The next piece is on a closed leaf when this one is. -/
theorem next_mem_periodicPts {s : (E × Bool) × ℤ} :
    l.next s ∈ periodicPts l.next ↔ s ∈ periodicPts l.next :=
  ⟨fun h => ((sameLeaf_iterate (l := l) 1 s).symm).mem_periodicPts h,
    fun h => (sameLeaf_iterate (l := l) 1 s).mem_periodicPts h⟩

/-- A crossing run backwards is a crossing. -/
theorem isCross_rev {s : (E × Bool) × ℤ} : IsCross l (l.rev s) ↔ IsCross l s := by
  unfold IsCross
  rw [rev_mem_periodicPts, rev_rev]
  tauto

/-- On one oriented edge, what is right of a piece that turns only to the right does so too. -/
theorem AllRight.mono {d : E × Bool} {i j : ℤ} (h : AllRight l (d, i)) (hij : i ≤ j) :
    AllRight l (d, j) := by
  have key : ∀ n, (l.next^[n] (d, i)).1 = (l.next^[n] (d, j)).1 ∧
      (l.next^[n] (d, i)).2 ≤ (l.next^[n] (d, j)).2 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hij⟩
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      have h1 := h n
      have e : ∀ v, 0 ≤ v.2 → l.next v = (Γ.right v.1, v.2 + l.coord (Γ.right v.1).1) :=
        fun v hv => if_neg (not_lt.2 hv)
      rw [e _ h1, e _ (h1.trans ih.2), ← ih.1]
      exact ⟨rfl, Int.add_le_add_right ih.2 _⟩
  exact fun n => (h n).trans (key n).2

/-- On one oriented edge, what is left of a piece that turns only to the right backwards does so
too. -/
theorem AllRight.mono_rev {d : E × Bool} {i j : ℤ} (h : AllRight l (l.rev (d, j))) (hij : i ≤ j) :
    AllRight l (l.rev (d, i)) :=
  AllRight.mono (d := otherEnd d) h (by show _ - _ - j ≤ _ - _ - i; dsimp only; omega)

variable [Fintype E]

variable (hD : ∀ p, 0 ≤ l.holeSum p)
include hD

/-- Backwards from a first diagonal piece the leaf turns only to the right. -/
theorem allRight_rev_of_mem_initial {t : (E × Bool) × ℤ} (ht : t ∈ l.initial) :
    AllRight l (l.rev t) := by
  obtain ⟨h0, h1⟩ := IXStates.initial_mainLR l hD ht
  have hq : Quiet l (l.rev t) := ((mem_initial_iff l t).1 ht).2
  have h2 : 0 ≤ (l.rev t).2 := by show 0 ≤ _ - _ - _; omega
  rcases quiet_iff_sign.1 hq with h | h
  · exact absurd h2 (not_le.2 (h 0))
  · exact h

/-- From the last diagonal piece the leaf turns only to the right. -/
theorem allRight_lastSwitch {t : (E × Bool) × ℤ} (ht : t ∈ l.initial) :
    AllRight l (l.lastSwitch t) := by
  have h := allRight_rev_of_mem_initial hD (rev_lastSwitch_mem_initial l ht).1
  rwa [rev_rev] at h

/-- A crossing comes after a first diagonal piece and before the last one. -/
theorem IsCross.exists_initial {s : (E × Bool) × ℤ} (hs : IsCross l s) :
    ∃ t ∈ l.initial, ∃ n < l.lastTime t, l.next^[n] t = s := by
  obtain ⟨hper, hf, hb⟩ := hs
  have hsw : HasSwitch l s := by
    by_contra hno
    have key : ∀ v, SameLeaf l v s → ¬ l.IsSwitch v := fun v hv h => hno ⟨v, h, hv⟩
    have hq : Quiet l s := fun n => key _ (sameLeaf_iterate (n + 1) s).symm
    rcases quiet_iff_sign.1 hq with h | h
    · have hq' : Quiet l (l.rev (l.next s)) := by
        intro n hn
        rw [← isSwitch_rev] at hn
        refine key _ ?_ hn
        have h1 := (sameLeaf_iterate (l := l) (n + 1) (l.rev (l.next s))).rev
        rw [rev_rev] at h1
        exact h1.symm.trans (sameLeaf_iterate 1 s).symm
      rcases quiet_iff_sign.1 hq' with h' | h'
      · have h0 := h' 0
        have h1 := h 0
        simp only [iterate_zero_apply, snd_rev_next] at h0 h1
        omega
      · exact hb ((allRight_rev_next s).1 h').2
    · exact hf h
  obtain ⟨t₁, ht₁, ht₁s⟩ := hsw
  obtain ⟨t, ht, hts₁⟩ := exists_mem_initial ht₁ fun hp => hper (ht₁s.mem_periodicPts hp)
  have hts := hts₁.trans ht₁s
  obtain ⟨n, hn⟩ : ∃ n, l.next^[n] t = s := by
    rcases hts.exists_iterate with h | ⟨n, hn⟩
    · exact h
    · refine absurd (fun m => ?_) hb
      have h1 := next_iterate_rev l n s
      rw [hn] at h1
      rw [← h1, ← iterate_add_apply]
      exact allRight_rev_of_mem_initial hD ht (m + n)
  refine ⟨t, ht, n, ?_, hn⟩
  by_contra hle
  refine hf fun m => ?_
  rw [← hn, ← iterate_add_apply,
    show m + n = m + n - l.lastTime t + l.lastTime t by omega, iterate_add_apply]
  exact allRight_lastSwitch hD ht _

omit hD

open Classical in
variable (l) in
/-- The crossings. -/
noncomputable def crosses : Finset ((E × Bool) × ℤ) :=
  (l.initial.biUnion fun t => (Finset.range (l.lastTime t)).image fun n => l.next^[n] t).filter
    (IsCross l)

open Classical in
variable (l) in
/-- The positions of the crossings on an oriented edge. -/
noncomputable def crossesOn (d : E × Bool) : Finset ℤ :=
  ((crosses l).filter fun s => s.1 = d).image Prod.snd

include hD

/-- The crossings are the pieces with the property of a crossing. -/
theorem mem_crosses {s : (E × Bool) × ℤ} : s ∈ crosses l ↔ IsCross l s := by
  classical
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨t, ht, n, hn, rfl⟩ := h.exists_initial hD
  exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, rfl⟩⟩

/-- The crossings on an oriented edge. -/
theorem mem_crossesOn {d : E × Bool} {j : ℤ} : j ∈ crossesOn l d ↔ IsCross l (d, j) := by
  classical
  rw [← mem_crosses hD]
  simp only [crossesOn, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨⟨d', j'⟩, ⟨h, (hd : d' = d)⟩, (hj : j' = j)⟩ => hd ▸ hj ▸ h,
    fun h => ⟨(d, j), ⟨h, rfl⟩, rfl⟩⟩

omit hD

/-- The crossings are counted edge by edge. -/
theorem card_crosses : (crosses l).card = ∑ d, (crossesOn l d).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun s _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [crossesOn, Finset.card_image_of_injOn]
  intro s hs t ht h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs ht
  exact Prod.ext (hs.2.trans ht.2.symm) h

include hD

/-- Both orientations of an edge have equally many crossings. -/
theorem card_crossesOn_otherEnd (d : E × Bool) :
    (crossesOn l (otherEnd d)).card = (crossesOn l d).card := by
  refine Finset.card_nbij' (fun j => l.coord d.1 - 1 - j) (fun j => l.coord d.1 - 1 - j)
    ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, mem_crossesOn hD] at hj ⊢
    have h := isCross_rev.2 hj
    unfold XTropicalPoint.rev at h
    rwa [otherEnd_otherEnd_eq] at h
  · intro j hj
    rw [Finset.mem_coe, mem_crossesOn hD] at hj ⊢
    exact isCross_rev.2 hj
  all_goals intro j _; simp only; omega

/-- **Without crossings the leaves that join two holes are straight.** -/
theorem lastTime_eq_zero (h : crosses l = ∅) {t : (E × Bool) × ℤ} (ht : t ∈ l.initial) :
    l.lastTime t = 0 := by
  by_contra hne
  obtain ⟨T, hT⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hlr := IXStates.initial_mainLR l hD ht
  have hb := allRight_rev_of_mem_initial hD ht
  have hc : IsCross l (l.next t) := by
    refine ⟨fun hp => notMem_periodicPts_of_mem_initial ht (next_mem_periodicPts.1 hp),
      fun hf => ?_, fun hr => ?_⟩
    · have h2 := (lastTime_spec l ht).1
      unfold XTropicalPoint.lastSwitch at h2
      rw [hT, Nat.succ_eq_add_one, iterate_succ_apply', isSwitch_next_iff] at h2
      have h0 : 0 ≤ (l.next^[T] t).2 := by
        cases T with
        | zero => exact hlr.1
        | succ m => rw [iterate_succ_apply]; exact hf m
      have h1 : 0 ≤ (l.next (l.next^[T] t)).2 := by
        rw [← iterate_succ_apply' l.next, iterate_succ_apply]
        exact hf T
      omega
    · have := ((allRight_rev_next t).1 hr).1
      omega
  exact Finset.notMem_empty _ (h ▸ (mem_crosses hD).2 hc)

omit hD

section Flip

variable {k : E} (hk : ¬ Γ.IsLoop k)
include hk

omit [Fintype E] in
/-- Turning only to the right is kept by the change of chart. -/
theorem allRight_shift {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) :
    AllRight (flipPoint k l) (shiftPiece k l u) ↔ AllRight l u := by
  have key : ∀ {Δ : TrivalentRibbonGraph E} (m : XTropicalPoint Δ) (v : (E × Bool) × ℤ),
      AllRight m v ↔ ∀ i, PassRight k m ((nextOff k m)^[i] v) := by
    intro Δ m v
    constructor
    · intro h i
      rw [← iterate_offTime]
      exact ⟨h _, fun _ => by rw [← iterate_succ_apply' m.next]; exact h _⟩
    · intro h n
      obtain ⟨j, hj | ⟨hj, hjk⟩⟩ := exists_offTime (k := k) (l := m) v n
      · rw [← hj, iterate_offTime]; exact (h j).1
      · rw [← hj, iterate_succ_apply', iterate_offTime]; exact (h j).2 hjk
  rw [key, key]
  refine forall_congr' fun i => ?_
  rw [nextOff_iterate_shiftPiece hk hu]
  exact (pass_shiftPiece k l hk _ (fst_nextOff_iterate_ne hk hu i)).2.2.2

omit [Fintype E] in
/-- Away from the flipped edge crossings correspond to crossings. -/
theorem isCross_shift {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) :
    IsCross (flipPoint k l) (shiftPiece k l u) ↔ IsCross l u := by
  unfold IsCross
  rw [mem_periodicPts_shift hk hu, allRight_shift hk hu, rev_shiftPiece k l hk u hu,
    allRight_shift hk (u := l.rev u) hu]

include hD

/-- Away from the flipped edge the numbers of the crossings are kept. -/
theorem card_crossesOn_flip (hD' : ∀ p, 0 ≤ (flipPoint k l).holeSum p) {d : E × Bool}
    (hd : d.1 ≠ k) : (crossesOn (flipPoint k l) d).card = (crossesOn l d).card := by
  refine (Finset.card_nbij' (fun j => j + endShift Γ k l.coord (otherEnd d))
    (fun j => j - endShift Γ k l.coord (otherEnd d)) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_coe, mem_crossesOn hD] at hj
    rw [Finset.mem_coe, mem_crossesOn hD']
    exact (isCross_shift hk (u := (d, j)) hd).2 hj
  · intro j hj
    rw [Finset.mem_coe, mem_crossesOn hD'] at hj
    rw [Finset.mem_coe, mem_crossesOn hD, ← isCross_shift hk hd]
    simpa [shiftPiece] using hj
  all_goals intro j _; simp

end Flip

end ConjectureProofs.FGDuality.Straighten
