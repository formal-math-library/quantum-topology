import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.LeafClasses

/-!
# Whole leaves of an integral `X`-point before and after a flip

The correspondence of the pieces off the flipped edge is extended to whole leaves: it preserves
the relations of lying on one leaf, of running along the same closed path and of being followed
only by a winding around a hole, as well as the existence of a diagonal piece on a leaf.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- Two pieces lie on one leaf, run in the same direction. -/
def SameLeaf (s t : (E × Bool) × ℤ) : Prop :=
  ∃ m n : ℕ, l.next^[m] s = l.next^[n] t

/-- No piece after the given one is diagonal: from there the leaf winds around a hole. -/
def Quiet (s : (E × Bool) × ℤ) : Prop :=
  ∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] s)

/-- The leaf through a piece has a diagonal piece. -/
def HasSwitch (s : (E × Bool) × ℤ) : Prop :=
  ∃ t, l.IsSwitch t ∧ SameLeaf l t s

/-- Two pieces are followed along the same oriented edges by the map `f`. -/
def SameFst (f : (E × Bool) × ℤ → (E × Bool) × ℤ) (s t : (E × Bool) × ℤ) : Prop :=
  ∀ i : ℕ, (f^[i] s).1 = (f^[i] t).1

/-- The leaves of two pieces run along the same path. -/
def Parallel (s t : (E × Bool) × ℤ) : Prop :=
  ∃ m, SameFst l.next (l.next^[m] s) t

/-- The pieces from which the leaves follow the same path as from the given one. -/
def companions (s : (E × Bool) × ℤ) : Set ((E × Bool) × ℤ) :=
  {t | SameFst l.next s t}

variable {l}

/-- To lie on one leaf is symmetric. -/
theorem SameLeaf.symm {s t} (h : SameLeaf l s t) : SameLeaf l t s :=
  let ⟨m, n, e⟩ := h
  ⟨n, m, e.symm⟩

/-- To lie on one leaf is transitive. -/
theorem SameLeaf.trans {s t u} (h : SameLeaf l s t) (h' : SameLeaf l t u) : SameLeaf l s u := by
  obtain ⟨m, n, e⟩ := h
  obtain ⟨p, q, e'⟩ := h'
  refine ⟨p + m, n + q, ?_⟩
  rw [iterate_add_apply, e, ← iterate_add_apply, Nat.add_comm p n, iterate_add_apply, e',
    ← iterate_add_apply]

/-- A piece and a piece after it lie on one leaf. -/
theorem sameLeaf_iterate (n : ℕ) (s) : SameLeaf l s (l.next^[n] s) :=
  ⟨n, 0, rfl⟩

/-- One of two pieces of a leaf comes after the other. -/
theorem SameLeaf.exists_iterate {s t} (h : SameLeaf l s t) :
    (∃ n, l.next^[n] s = t) ∨ ∃ n, l.next^[n] t = s := by
  obtain ⟨m, n, e⟩ := h
  rcases Nat.le_total m n with hmn | hmn
  · rw [show n = m + (n - m) by omega, iterate_add_apply] at e
    exact Or.inr ⟨n - m, ((next_injective l).iterate m e).symm⟩
  · rw [show m = n + (m - n) by omega, iterate_add_apply] at e
    exact Or.inl ⟨m - n, (next_injective l).iterate n e⟩

/-- Turning the pieces round keeps them on one leaf. -/
theorem SameLeaf.rev {s t} (h : SameLeaf l s t) : SameLeaf l (l.rev s) (l.rev t) := by
  have key : ∀ (n : ℕ) u, SameLeaf l (l.rev u) (l.rev (l.next^[n] u)) := fun n u =>
    ⟨0, n, (next_iterate_rev l n u).symm⟩
  obtain ⟨m, n, e⟩ := h
  have h1 := key m s
  rw [e] at h1
  exact h1.trans (key n t).symm

/-- If the leaf returns to a piece, it returns to all its pieces. -/
theorem SameLeaf.mem_periodicPts {s t} (h : SameLeaf l s t) (hs : s ∈ periodicPts l.next) :
    t ∈ periodicPts l.next := by
  obtain ⟨m, n, e⟩ := h
  obtain ⟨P, hP, hp⟩ := hs
  refine mk_mem_periodicPts hP ((next_injective l).iterate n ?_)
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, ← e, ← iterate_add_apply,
    Nat.add_comm, iterate_add_apply, hp.eq]

/-- The pieces after a winding wind. -/
theorem Quiet.iterate {s} (h : Quiet l s) (n : ℕ) : Quiet l (l.next^[n] s) := fun m => by
  rw [← iterate_add_apply, show m + 1 + n = m + n + 1 by omega]
  exact h (m + n)

/-- A diagonal piece on the leaf of a piece that is not diagonal and before which the leaf only
winds comes after that piece. -/
theorem exists_iterate_of_quiet_rev {s t} (hs : l.IsSwitch s) (ht : ¬ l.IsSwitch t)
    (hq : Quiet l (l.rev t)) (h : SameLeaf l s t) : ∃ p, l.next^[p + 1] t = s := by
  rcases h.exists_iterate with ⟨_ | n, e⟩ | ⟨_ | n, e⟩
  · exact absurd ((show s = t from e) ▸ hs) ht
  · refine absurd ?_ (hq n)
    rw [← e, next_iterate_rev, isSwitch_rev]
    exact hs
  · exact absurd ((show t = s from e) ▸ hs) ht
  · exact ⟨n, e⟩

/-- A piece after which the leaf winds keeps the side to which the leaf turns. -/
theorem quiet_iff_sign {s} : Quiet l s ↔
    (∀ n, (l.next^[n] s).2 < 0) ∨ ∀ n, 0 ≤ (l.next^[n] s).2 := by
  constructor
  · intro h
    have key : ∀ n, (l.next^[n] s).2 < 0 ↔ s.2 < 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have h1 := h n
        rw [iterate_succ_apply', isSwitch_next_iff] at h1
        rw [iterate_succ_apply']
        tauto
    by_cases hs : s.2 < 0
    · exact Or.inl fun n => (key n).2 hs
    · exact Or.inr fun n => not_lt.1 fun hn => hs ((key n).1 hn)
  · intro h n
    rw [iterate_succ_apply', isSwitch_next_iff]
    rcases h with h | h
    · have h1 := h n
      have h2 := h (n + 1)
      rw [iterate_succ_apply'] at h2
      tauto
    · have h1 := not_lt.2 (h n)
      have h2 := h (n + 1)
      rw [iterate_succ_apply'] at h2
      have h3 := not_lt.2 h2
      tauto

omit [DecidableEq E] in
/-- Iterates of pieces along the same oriented edges run along the same oriented edges. -/
theorem SameFst.iterate {f} {s t : (E × Bool) × ℤ} (h : SameFst f s t) (n : ℕ) :
    SameFst f (f^[n] s) (f^[n] t) := fun i => by
  rw [← iterate_add_apply, ← iterate_add_apply]
  exact h _

/-- Along the same oriented edges the positions keep their difference. -/
theorem SameFst.snd_sub {s t} (h : SameFst l.next s t) (i : ℕ) :
    (l.next^[i] s).2 - (l.next^[i] t).2 = s.2 - t.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := h (i + 1)
    rw [iterate_succ_apply', iterate_succ_apply'] at h1
    have e : ∀ v, (l.next v).2 = v.2 + l.coord (l.next v).1.1 := fun v => by
      unfold XTropicalPoint.next
      split_ifs <;> rfl
    rw [iterate_succ_apply', iterate_succ_apply', e, e (l.next^[i] t), h1]
    omega

/-- Along the same oriented edges a leaf returns after the same numbers of steps. -/
theorem SameFst.isPeriodicPt {s t} (h : SameFst l.next s t) {P : ℕ}
    (hP : IsPeriodicPt l.next P s) : IsPeriodicPt l.next P t := by
  have h1 := h.snd_sub P
  have h2 := h P
  rw [hP.eq] at h1 h2
  exact Prod.ext (h2.symm.trans (h 0)) (by omega)

/-- Along the same oriented edges closed leaves have their diagonal pieces at the same places. -/
theorem SameFst.isSwitch_iff {s t} (h : SameFst l.next s t) (hs : s ∈ periodicPts l.next) :
    l.IsSwitch s ↔ l.IsSwitch t := by
  obtain ⟨P, hP, hp⟩ := hs
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  have hsign : ∀ i, (l.next^[i] s).2 < 0 ↔ (l.next^[i] t).2 < 0 := fun i => by
    have h1 := h (i + 1)
    rw [iterate_succ_apply', iterate_succ_apply'] at h1
    rw [lt_zero_iff_left, lt_zero_iff_left, h1, h i]
  rw [← hp.eq, ← (h.isPeriodicPt hp).eq, Nat.succ_eq_add_one, iterate_succ_apply',
    iterate_succ_apply', isSwitch_next_iff, isSwitch_next_iff,
    ← iterate_succ_apply' l.next, ← iterate_succ_apply' l.next, hsign Q, hsign (Q + 1)]

/-- Closed paths from two pieces are equal exactly when the leaves run along the same oriented
edges. -/
theorem route_eq_iff {s t} (ht : t ∈ periodicPts l.next) :
    l.route s = l.route t ↔ SameFst l.next s t := by
  constructor
  · intro h i
    have hlen : minimalPeriod l.next s = minimalPeriod l.next t := by
      simpa [XTropicalPoint.route] using congrArg List.length h
    unfold XTropicalPoint.route at h
    rw [hlen] at h
    have h1 := List.map_inj_left.1 h (i % minimalPeriod l.next t)
      (List.mem_range.2 (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts ht)))
    rw [iterate_mod_minimalPeriod_eq] at h1
    conv_lhs at h1 => rw [← hlen, iterate_mod_minimalPeriod_eq]
    exact h1
  · intro h
    have hlen : minimalPeriod l.next s = minimalPeriod l.next t := by
      refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ⟨h.isPeriodicPt, ?_⟩
      exact fun hn => SameFst.isPeriodicPt (fun i => (h i).symm) hn
    unfold XTropicalPoint.route
    rw [hlen]
    exact List.map_congr_left fun i _ => h i

/-- The companions of a later piece of a closed leaf are later pieces of the companions. -/
theorem companions_iterate {s} (hs : s ∈ periodicPts l.next) (n : ℕ) :
    companions l (l.next^[n] s) = l.next^[n] '' companions l s := by
  obtain ⟨P, hP, hp⟩ := hs
  have hback : ∀ u, IsPeriodicPt l.next P u →
      l.next^[P * n - n] (l.next^[n] u) = u ∧ l.next^[n] (l.next^[P * n - n] u) = u := by
    intro u hu
    have : n ≤ P * n := Nat.le_mul_of_pos_left n hP
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_sub_cancel' this,
      Nat.sub_add_cancel this]
    exact ⟨(hu.mul_const n).eq, (hu.mul_const n).eq⟩
  ext t
  constructor
  · intro (ht : SameFst l.next _ t)
    have htp := ht.isPeriodicPt (hp.apply_iterate n)
    refine ⟨l.next^[P * n - n] t, ?_, (hback t htp).2⟩
    have h1 := ht.iterate (P * n - n)
    rw [(hback s hp).1] at h1
    exact h1
  · rintro ⟨u, hu, rfl⟩
    exact SameFst.iterate hu n

section Flip

variable {k : E} (hk : ¬ Γ.IsLoop k)

variable (k l) in
/-- The number of steps to the next piece off `k`. -/
def step (s : (E × Bool) × ℤ) : ℕ :=
  if (l.next s).1.1 = k then 2 else 1

variable (k l) in
/-- The number of steps to the piece reached by `j` steps to pieces off `k`. -/
def offTime (s : (E × Bool) × ℤ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => offTime s j + step l k ((nextOff k l)^[j] s)

/-- The next piece off `k` comes `step` steps later. -/
theorem nextOff_eq_iterate (s) : nextOff k l s = l.next^[step l k s] s := by
  unfold nextOff step
  split_ifs <;> rfl

/-- The piece after `j` steps to pieces off `k` comes `offTime` steps later. -/
theorem iterate_offTime (s) (j : ℕ) :
    l.next^[offTime l k s j] s = (nextOff k l)^[j] s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [offTime, Nat.add_comm, iterate_add_apply, ih, iterate_succ_apply', nextOff_eq_iterate]

/-- Each step to a piece off `k` takes some steps of the leaf. -/
theorem le_offTime (s) (j : ℕ) : j ≤ offTime l k s j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have : 1 ≤ step l k ((nextOff k l)^[j] s) := by unfold step; split_ifs <;> omega
    rw [offTime]
    omega

/-- The later steps come later. -/
theorem offTime_strictMono (s) : StrictMono (offTime l k s) :=
  strictMono_nat_of_lt_succ fun j => by
    have : 1 ≤ step l k ((nextOff k l)^[j] s) := by unfold step; split_ifs <;> omega
    rw [offTime]
    omega

/-- Every piece after a piece is reached by steps to pieces off `k`, up to one piece along `k`. -/
theorem exists_offTime (s) (n : ℕ) : ∃ j, offTime l k s j = n ∨
    (offTime l k s j + 1 = n ∧ (l.next ((nextOff k l)^[j] s)).1.1 = k) := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨j, hj | ⟨hj, hjk⟩⟩ := ih
    · by_cases h : (l.next ((nextOff k l)^[j] s)).1.1 = k
      · exact ⟨j, Or.inr ⟨by omega, h⟩⟩
      · refine ⟨j + 1, Or.inl ?_⟩
        rw [offTime, step, if_neg h, hj]
    · refine ⟨j + 1, Or.inl ?_⟩
      rw [offTime, step, if_pos hjk]
      omega

/-- A piece off `k` after a piece is reached by steps to pieces off `k`. -/
theorem exists_offTime_eq {s} {n : ℕ} (hn : (l.next^[n] s).1.1 ≠ k) :
    ∃ j, offTime l k s j = n := by
  obtain ⟨j, hj | ⟨hj, hjk⟩⟩ := exists_offTime (k := k) (l := l) s n
  · exact ⟨j, hj⟩
  · refine absurd ?_ hn
    rw [← hj, iterate_succ_apply', iterate_offTime]
    exact hjk

include hk

/-- After a piece along `k` comes a piece off `k`. -/
theorem fst_next_ne {s : (E × Bool) × ℤ} (hs : s.1.1 = k) : (l.next s).1.1 ≠ k := by
  obtain ⟨-, -, -, h3, h4⟩ := ends_ne Γ k hs hk
  have e : Γ.left s.1 = Γ.rot (Γ.rot (otherEnd s.1)) := by
    rw [← rot_left Γ s.1, Γ.rot_rot_rot]
  unfold XTropicalPoint.next
  split_ifs
  · rw [e]; exact h4
  · exact h3

/-- The next piece off `k` is off `k`. -/
theorem fst_nextOff_ne (s) : (nextOff k l s).1.1 ≠ k := by
  unfold nextOff
  split_ifs with h
  · exact fst_next_ne hk h
  · exact h

/-- Iterating keeps the pieces off `k`. -/
theorem fst_nextOff_iterate_ne {s : (E × Bool) × ℤ} (hs : s.1.1 ≠ k) (j : ℕ) :
    ((nextOff k l)^[j] s).1.1 ≠ k := by
  cases j with
  | zero => exact hs
  | succ j => rw [iterate_succ_apply']; exact fst_nextOff_ne hk _

/-- Every leaf runs along edges other than `k`. -/
theorem exists_sameLeaf_off (s) : ∃ u : (E × Bool) × ℤ, u.1.1 ≠ k ∧ SameLeaf l s u := by
  by_cases h : s.1.1 = k
  · exact ⟨_, fst_next_ne hk h, sameLeaf_iterate 1 s⟩
  · exact ⟨s, h, ⟨0, 0, rfl⟩⟩

/-- Steps to pieces off `k` commute with the change of chart. -/
theorem nextOff_iterate_shiftPiece {s : (E × Bool) × ℤ} (hs : s.1.1 ≠ k) (j : ℕ) :
    (nextOff k (flipPoint k l))^[j] (shiftPiece k l s) =
      shiftPiece k l ((nextOff k l)^[j] s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply',
      (pass_shiftPiece k l hk _ (fst_nextOff_iterate_ne hk hs j)).2.1]

omit hk

/-- Different pieces correspond to different pieces. -/
theorem shiftPiece_injective : Injective (shiftPiece k l) := by
  rintro ⟨d, i⟩ ⟨d', i'⟩ h
  obtain ⟨rfl, h2⟩ := Prod.mk.inj h
  exact Prod.ext rfl (by simpa using h2)

/-- Every piece corresponds to some piece. -/
theorem shiftPiece_surjective : Surjective (shiftPiece k l) := fun t =>
  ⟨(t.1, t.2 - endShift Γ k l.coord (otherEnd t.1)), Prod.ext rfl (sub_add_cancel _ _)⟩

include hk

/-- Two pieces off `k` are on one leaf exactly when steps to pieces off `k` lead to one piece. -/
theorem sameLeaf_iff_nextOff {u v : (E × Bool) × ℤ} :
    SameLeaf l u v ↔ ∃ i j : ℕ, (nextOff k l)^[i] u = (nextOff k l)^[j] v := by
  constructor
  · rintro ⟨m, n, e⟩
    obtain ⟨m', n', e', hoff⟩ : ∃ m' n', l.next^[m'] u = l.next^[n'] v ∧
        (l.next^[m'] u).1.1 ≠ k := by
      by_cases h : (l.next^[m] u).1.1 = k
      · refine ⟨m + 1, n + 1, ?_, ?_⟩
        · rw [iterate_succ_apply', iterate_succ_apply', e]
        · rw [iterate_succ_apply']; exact fst_next_ne hk h
      · exact ⟨m, n, e, h⟩
    obtain ⟨i, hi⟩ := exists_offTime_eq hoff
    obtain ⟨j, hj⟩ := exists_offTime_eq (e' ▸ hoff)
    exact ⟨i, j, by rw [← iterate_offTime, ← iterate_offTime, hi, hj, e']⟩
  · rintro ⟨i, j, e⟩
    exact ⟨offTime l k u i, offTime l k v j, by rw [iterate_offTime, iterate_offTime, e]⟩

/-- The change of chart preserves the relation of lying on one leaf. -/
theorem sameLeaf_shift {u v : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) (hv : v.1.1 ≠ k) :
    SameLeaf (flipPoint k l) (shiftPiece k l u) (shiftPiece k l v) ↔ SameLeaf l u v := by
  rw [sameLeaf_iff_nextOff (not_isLoop_flip Γ k hk), sameLeaf_iff_nextOff hk]
  simp only [nextOff_iterate_shiftPiece hk hu, nextOff_iterate_shiftPiece hk hv,
    shiftPiece_injective.eq_iff]

omit hk in
/-- A piece off `k` is on a closed leaf exactly when steps to pieces off `k` lead back to it. -/
theorem mem_periodicPts_iff_nextOff {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) :
    u ∈ periodicPts l.next ↔ u ∈ periodicPts (nextOff k l) := by
  constructor
  · rintro ⟨P, hP, hp⟩
    obtain ⟨j, hj⟩ := exists_offTime_eq (s := u) (n := P) (by rw [hp.eq]; exact hu)
    refine mk_mem_periodicPts (n := j) ?_ ?_
    · rcases Nat.eq_zero_or_pos j with rfl | h
      · simp [offTime] at hj; omega
      · exact h
    · exact (iterate_offTime u j).symm.trans (by rw [hj]; exact hp)
  · rintro ⟨j, hj, hp⟩
    exact mk_mem_periodicPts (lt_of_lt_of_le hj (le_offTime u j))
      ((iterate_offTime u j).trans hp)

/-- Closed leaves correspond to closed leaves, with the same number of pieces off `k`. -/
theorem minimalPeriod_shift {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) :
    minimalPeriod (nextOff k (flipPoint k l)) (shiftPiece k l u) =
      minimalPeriod (nextOff k l) u := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  simp only [IsPeriodicPt, IsFixedPt, nextOff_iterate_shiftPiece hk hu,
    shiftPiece_injective.eq_iff]

/-- Closed leaves correspond to closed leaves. -/
theorem mem_periodicPts_shift {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) :
    shiftPiece k l u ∈ periodicPts (flipPoint k l).next ↔ u ∈ periodicPts l.next := by
  rw [mem_periodicPts_iff_nextOff (u := shiftPiece k l u) hu,
    mem_periodicPts_iff_nextOff hu, ← minimalPeriod_pos_iff_mem_periodicPts,
    ← minimalPeriod_pos_iff_mem_periodicPts, minimalPeriod_shift hk hu]

omit hk in
/-- A winding consists of passes that turn to one side only. -/
theorem quiet_iff_pass {u : (E × Bool) × ℤ} : Quiet l u ↔
    (∀ i, PassLeft k l ((nextOff k l)^[i] u)) ∨ ∀ i, PassRight k l ((nextOff k l)^[i] u) := by
  rw [quiet_iff_sign]
  refine or_congr ⟨fun h i => ?_, fun h n => ?_⟩ ⟨fun h i => ?_, fun h n => ?_⟩
  · rw [← iterate_offTime]
    exact ⟨h _, fun _ => by rw [← iterate_succ_apply' l.next]; exact h _⟩
  · obtain ⟨j, hj | ⟨hj, hjk⟩⟩ := exists_offTime (k := k) (l := l) u n
    · rw [← hj, iterate_offTime]; exact (h j).1
    · rw [← hj, iterate_succ_apply', iterate_offTime]; exact (h j).2 hjk
  · rw [← iterate_offTime]
    exact ⟨h _, fun _ => by rw [← iterate_succ_apply' l.next]; exact h _⟩
  · obtain ⟨j, hj | ⟨hj, hjk⟩⟩ := exists_offTime (k := k) (l := l) u n
    · rw [← hj, iterate_offTime]; exact (h j).1
    · rw [← hj, iterate_succ_apply', iterate_offTime]; exact (h j).2 hjk

/-- Windings correspond to windings. -/
theorem quiet_shift {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) :
    Quiet (flipPoint k l) (shiftPiece k l u) ↔ Quiet l u := by
  rw [quiet_iff_pass (k := k), quiet_iff_pass (k := k)]
  refine or_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · rw [nextOff_iterate_shiftPiece hk hu]
    exact (pass_shiftPiece k l hk _ (fst_nextOff_iterate_ne hk hu i)).2.2.1
  · rw [nextOff_iterate_shiftPiece hk hu]
    exact (pass_shiftPiece k l hk _ (fst_nextOff_iterate_ne hk hu i)).2.2.2

/-- A winding turns to the same side before and after the flip. -/
theorem sign_shift {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) (h : Quiet l u) :
    (shiftPiece k l u).2 < 0 ↔ u.2 < 0 := by
  obtain ⟨-, -, hL, hR⟩ := pass_shiftPiece k l hk u hu
  rcases quiet_iff_pass.1 h with h | h
  · exact iff_of_true (hL.2 (h 0)).1 (h 0).1
  · exact iff_of_false (not_lt.2 (hR.2 (h 0)).1) (not_lt.2 (h 0).1)

omit hk in
/-- A leaf has no diagonal piece exactly when it only winds on both sides of two consecutive
pieces off `k`. -/
theorem not_hasSwitch_iff {u : (E × Bool) × ℤ} : ¬ HasSwitch l u ↔
    Quiet l u ∧ Quiet l (l.rev u) ∧ Quiet l (l.rev (nextOff k l u)) := by
  constructor
  · intro h
    have key : ∀ v, SameLeaf l v u → ¬ l.IsSwitch v := fun v hv hsw => h ⟨v, hsw, hv⟩
    have back : ∀ v, SameLeaf l v u → Quiet l (l.rev v) := by
      intro v hv n hn
      rw [← isSwitch_rev] at hn
      refine key _ ?_ hn
      have h1 := (sameLeaf_iterate (l := l) (n + 1) (l.rev v)).rev
      rw [rev_rev] at h1
      exact h1.symm.trans hv
    refine ⟨fun n => key _ (sameLeaf_iterate (n + 1) u).symm, back u ⟨0, 0, rfl⟩, back _ ?_⟩
    rw [nextOff_eq_iterate]
    exact (sameLeaf_iterate _ u).symm
  · rintro ⟨h1, h2, h3⟩ ⟨t, ht, htu⟩
    have hu : ¬ l.IsSwitch u := by
      intro hu
      obtain ⟨m, hm⟩ : ∃ m, step l k u = m + 1 :=
        ⟨step l k u - 1, by unfold step; split_ifs <;> rfl⟩
      refine h3 m ?_
      rw [nextOff_eq_iterate, hm, next_iterate_rev, isSwitch_rev]
      exact hu
    obtain ⟨p, hp⟩ := exists_iterate_of_quiet_rev ht hu h2 htu
    exact h1 p (hp ▸ ht)

/-- Leaves with a diagonal piece correspond to leaves with a diagonal piece. -/
theorem hasSwitch_shift {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) :
    HasSwitch (flipPoint k l) (shiftPiece k l u) ↔ HasSwitch l u := by
  have hrev : ∀ v : (E × Bool) × ℤ, v.1.1 ≠ k → (l.rev v).1.1 ≠ k := fun _ h => h
  rw [← not_iff_not, not_hasSwitch_iff (k := k), not_hasSwitch_iff (k := k),
    (pass_shiftPiece k l hk u hu).2.1, rev_shiftPiece k l hk u hu,
    rev_shiftPiece k l hk _ (fst_nextOff_ne hk u), quiet_shift hk hu,
    quiet_shift hk (hrev u hu), quiet_shift hk (hrev _ (fst_nextOff_ne hk u))]

/-- The oriented edges at both ends of a pass determine it. -/
theorem fst_next_eq_of_fst_nextOff_eq {u v : (E × Bool) × ℤ} (h1 : u.1 = v.1)
    (h2 : (nextOff k l u).1 = (nextOff k l v).1) : (l.next u).1 = (l.next v).1 := by
  have key : ∀ w : (E × Bool) × ℤ, ∀ d, w.1 = d →
      ((l.next w).1 = Γ.left d ∧ (nextOff k l w).1 ∈
        (if (Γ.left d).1 = k then {Γ.left (Γ.left d), Γ.right (Γ.left d)}
          else {Γ.left d} : Set (E × Bool))) ∨
      ((l.next w).1 = Γ.right d ∧ (nextOff k l w).1 ∈
        (if (Γ.right d).1 = k then {Γ.left (Γ.right d), Γ.right (Γ.right d)}
          else {Γ.right d} : Set (E × Bool))) := by
    rintro w d rfl
    have e : ∀ x, (l.next x).1 = Γ.left x.1 ∨ (l.next x).1 = Γ.right x.1 := fun x => by
      unfold XTropicalPoint.next
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
    rcases e w with hw | hw
    · refine Or.inl ⟨hw, ?_⟩
      unfold nextOff
      simp only [hw]
      split_ifs with hb
      · rcases e (l.next w) with h | h <;> simp [h, hw]
      · simp [hw]
    · refine Or.inr ⟨hw, ?_⟩
      unfold nextOff
      simp only [hw]
      split_ifs with hb
      · rcases e (l.next w) with h | h <;> simp [h, hw]
      · simp [hw]
  generalize hd : u.1 = d at *
  have hl := rot_left Γ d
  have hr : Γ.right d = Γ.rot (Γ.rot (Γ.left d)) := by rw [hl, right_apply]
  have hlr : Γ.left d = Γ.rot (Γ.right d) := by rw [hr, Γ.rot_rot_rot]
  have distinct : ∀ {a b : E × Bool},
      a ∈ (if (Γ.left d).1 = k then {Γ.left (Γ.left d), Γ.right (Γ.left d)}
          else {Γ.left d} : Set (E × Bool)) →
      b ∈ (if (Γ.right d).1 = k then {Γ.left (Γ.right d), Γ.right (Γ.right d)}
          else {Γ.right d} : Set (E × Bool)) → a ≠ b := by
    have e : ∀ x, Γ.left x = Γ.rot (Γ.rot (otherEnd x)) := fun x => by
      rw [← rot_left Γ x, Γ.rot_rot_rot]
    intro a b ha hb hab
    subst hab
    by_cases c : (Γ.left d).1 = k
    · obtain ⟨⟨-, -, -, g1, g2, -⟩, -, g3, -, -⟩ := ends_ne Γ k c hk
      rw [← hr] at g1 g2 g3
      rw [if_pos c] at ha
      rw [if_neg g3, Set.mem_singleton_iff] at hb
      subst hb
      rcases ha with ha | ha
      · exact g2 (ha.trans (e _))
      · exact g1 ha
    · rw [if_neg c, Set.mem_singleton_iff] at ha
      subst ha
      by_cases c' : (Γ.right d).1 = k
      · obtain ⟨⟨-, g1, g2, -, -, -⟩, -⟩ := ends_ne Γ k c' hk
        rw [← hlr] at g1 g2
        rw [if_pos c'] at hb
        rcases hb with hb | hb
        · exact g2 (hb.trans (e _))
        · exact g1 hb
      · rw [if_neg c', Set.mem_singleton_iff] at hb
        exact Γ.rot_ne _ (hlr.symm.trans hb)
  rcases key u d hd with ⟨eu, au⟩ | ⟨eu, au⟩ <;> rcases key v d h1.symm with ⟨ev, av⟩ | ⟨ev, av⟩
  · rw [eu, ev]
  · exact absurd h2 (distinct au av)
  · exact absurd h2.symm (distinct av au)
  · rw [eu, ev]

/-- Pieces off `k` are followed along the same oriented edges exactly when this holds for the
pieces off `k` after them. -/
theorem sameFst_nextOff_iff {u v : (E × Bool) × ℤ} :
    SameFst (nextOff k l) u v ↔ SameFst l.next u v := by
  constructor
  · intro h i
    have key : ∀ j, offTime l k u j = offTime l k v j ∧
        ∀ i ≤ offTime l k u j, (l.next^[i] u).1 = (l.next^[i] v).1 := by
      intro j
      induction j with
      | zero => exact ⟨rfl, fun i hi => by rw [Nat.le_zero.1 hi]; exact h 0⟩
      | succ j ih =>
        obtain ⟨e, he⟩ := ih
        have hn := h (j + 1)
        rw [iterate_succ_apply', iterate_succ_apply'] at hn
        have hm := fst_next_eq_of_fst_nextOff_eq hk (h j) hn
        have hstep : step l k ((nextOff k l)^[j] u) = step l k ((nextOff k l)^[j] v) := by
          unfold step
          rw [hm]
        refine ⟨by rw [offTime, offTime, e, hstep], fun i hi => ?_⟩
        rw [offTime] at hi
        have hle : step l k ((nextOff k l)^[j] u) ≤ 2 := by unfold step; split_ifs <;> omega
        rcases Nat.lt_or_ge i (offTime l k u j + 1) with hij | hij
        · exact he i (by omega)
        obtain rfl | hi2 : i = offTime l k u j + 1 ∨ i = offTime l k u j + 2 := by omega
        · rw [iterate_succ_apply', iterate_succ_apply', iterate_offTime, e, iterate_offTime]
          exact hm
        · have e2 : i = offTime l k u (j + 1) := by rw [offTime]; omega
          rw [show l.next^[i] u = (nextOff k l)^[j + 1] u by rw [e2, iterate_offTime],
            show l.next^[i] v = (nextOff k l)^[j + 1] v by
              rw [e2, offTime, e, hstep, ← offTime, iterate_offTime]]
          exact h (j + 1)
    exact (key i).2 i (le_offTime u i)
  · intro h j
    have key : ∀ j, offTime l k u j = offTime l k v j := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hm := h (offTime l k u j + 1)
        rw [iterate_succ_apply', iterate_succ_apply', iterate_offTime, ih, iterate_offTime] at hm
        rw [offTime, offTime, ih]
        unfold step
        rw [hm]
    have hj := h (offTime l k u j)
    rw [iterate_offTime, key j, iterate_offTime] at hj
    exact hj

/-- The change of chart preserves being followed along the same oriented edges. -/
theorem sameFst_shift {u v : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) (hv : v.1.1 ≠ k) :
    SameFst (flipPoint k l).next (shiftPiece k l u) (shiftPiece k l v) ↔
      SameFst l.next u v := by
  rw [← sameFst_nextOff_iff (not_isLoop_flip Γ k hk), ← sameFst_nextOff_iff hk]
  refine forall_congr' fun i => ?_
  rw [nextOff_iterate_shiftPiece hk hu, nextOff_iterate_shiftPiece hk hv]
  rfl

/-- The change of chart preserves the companions of a piece off `k`. -/
theorem companions_shift {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) :
    companions (flipPoint k l) (shiftPiece k l u) = shiftPiece k l '' companions l u := by
  ext t
  constructor
  · intro (ht : SameFst (flipPoint k l).next _ t)
    obtain ⟨v, rfl⟩ := shiftPiece_surjective (k := k) (l := l) t
    have hv : v.1.1 ≠ k := by
      have h0 : u.1 = v.1 := ht 0
      rwa [← h0]
    exact ⟨v, (sameFst_shift hk hu hv).1 ht, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : v.1.1 ≠ k := by
      have h0 : u.1 = v.1 := hv 0
      rwa [← h0]
    exact (sameFst_shift hk hu hv').2 hv

/-- The change of chart preserves the relation of running along the same path. -/
theorem parallel_shift {u v : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) (hv : v.1.1 ≠ k) :
    Parallel (flipPoint k l) (shiftPiece k l u) (shiftPiece k l v) ↔ Parallel l u v := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨j, hj⟩ := exists_offTime_eq (k := k) (l := flipPoint k l) (s := shiftPiece k l u)
      (n := m) (fun h => hv ((congrArg Prod.fst (hm 0)).symm.trans h))
    rw [← hj, iterate_offTime, nextOff_iterate_shiftPiece hk hu,
      sameFst_shift hk (fst_nextOff_iterate_ne hk hu j) hv, ← iterate_offTime] at hm
    exact ⟨_, hm⟩
  · rintro ⟨m, hm⟩
    obtain ⟨j, hj⟩ := exists_offTime_eq (k := k) (l := l) (s := u) (n := m)
      (fun h => hv ((congrArg Prod.fst (hm 0)).symm.trans h))
    rw [← hj, iterate_offTime,
      ← sameFst_shift hk (fst_nextOff_iterate_ne hk hu j) hv,
      ← nextOff_iterate_shiftPiece hk hu, ← iterate_offTime] at hm
    exact ⟨_, hm⟩

end Flip

end ConjectureProofs.FGDuality.IXFlip
