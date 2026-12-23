import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Split
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.StateTop
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Leaves

/-!
# The pieces of a set of classes of closed leaves

For a set of representatives of the classes of parallel closed leaves, the pieces of all the
leaves of these classes, in both directions, form a finite set that is closed under following a
leaf, turning round and passing to a parallel leaf, and that meets each edge in one direction as
often as the classes run along it.

## Main results

* `mem_classPieces`: membership.
* `next_mem_classPieces`, `rev_mem_classPieces`, `mem_classPieces_of_sameFst`: closure.
* `card_classPieces`: the number of the pieces along an oriented edge.
* `mem_classPieces_closedReps`, `mem_of_mem_classPieces`: exhaustion and separation.
-/

namespace ConjectureProofs.FGDuality.AtomicX

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint IXFlip IXStates
  Function

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : XTropicalPoint Γ)

section Classes

variable {l}

omit [Fintype E] in
/-- A leaf that returns has a first return, and its closed path is read up to it. -/
theorem exists_first_return {p : (E × Bool) × ℤ} (hp : p ∈ periodicPts l.next) :
    ∃ P, l.next^[P + 1] p = p ∧ (∀ k < P, l.next^[k + 1] p ≠ p) ∧
      l.route p = orbit l p P := by
  obtain ⟨P, hP⟩ := Nat.exists_eq_succ_of_ne_zero
    (minimalPeriod_pos_of_mem_periodicPts hp).ne'
  have h1 : l.next^[P + 1] p = p :=
    (congrArg (fun n => l.next^[n] p) hP.symm).trans iterate_minimalPeriod
  have h2 : ∀ k < P, l.next^[k + 1] p ≠ p := fun k hk he =>
    not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero k) (by omega) he
  exact ⟨P, h1, h2, (route_eq_orbit l h1 h2).2⟩

omit [Fintype E] in
/-- A leaf that returns, run in the opposite direction, returns. -/
theorem rev_mem_periodicPts {p : (E × Bool) × ℤ} (hp : p ∈ periodicPts l.next) :
    l.rev p ∈ periodicPts l.next := by
  obtain ⟨P, hP, h⟩ := hp
  exact mk_mem_periodicPts hP (next_iterate_rev_of_eq l h)

omit [Fintype E] in
/-- Later pieces of a leaf that returns return. -/
theorem iterate_mem_periodicPts {p : (E × Bool) × ℤ} (hp : p ∈ periodicPts l.next) (n : ℕ) :
    l.next^[n] p ∈ periodicPts l.next :=
  (sameLeaf_iterate n p).mem_periodicPts hp

omit [Fintype E] in
/-- Pieces along the same oriented edges as a piece whose leaf returns return. -/
theorem mem_periodicPts_of_sameFst {p q : (E × Bool) × ℤ} (h : SameFst l.next p q)
    (hp : p ∈ periodicPts l.next) : q ∈ periodicPts l.next := by
  obtain ⟨P, hP, h1⟩ := hp
  exact mk_mem_periodicPts hP (h.isPeriodicPt h1)

omit [Fintype E] in
/-- The pieces of a leaf that returns, run in the opposite direction, are its earlier pieces
turned round. -/
theorem iterate_rev_eq {p : (E × Bool) × ℤ} {P : ℕ} (h : IsPeriodicPt l.next P p) (hP : 0 < P)
    (n : ℕ) : l.next^[n] (l.rev p) = l.rev (l.next^[P * n - n] p) := by
  have h1 := next_iterate_rev l n (l.next^[P * n - n] p)
  rwa [← iterate_add_apply, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left n hP),
    (h.mul_const n).eq] at h1

omit [Fintype E] in
/-- Pieces along the same oriented edges keep this property when they are turned round. -/
theorem sameFst_rev {p q : (E × Bool) × ℤ} (h : SameFst l.next p q)
    (hp : p ∈ periodicPts l.next) : SameFst l.next (l.rev p) (l.rev q) := by
  obtain ⟨P, hP, h1⟩ := hp
  intro i
  rw [iterate_rev_eq h1 hP, iterate_rev_eq (h.isPeriodicPt h1) hP]
  exact congrArg otherEnd (h _)

omit [Fintype E] in
/-- The class of the closed path can be read from any later piece. -/
theorem routeClass_iterate {p : (E × Bool) × ℤ} (hp : p ∈ periodicPts l.next) (n : ℕ) :
    routeClass (l.route (l.next^[n] p)) = routeClass (l.route p) := by
  obtain ⟨P, h, hmin, hr⟩ := exists_first_return hp
  have h1 := (route_eq_orbit l (iterate_periodic l n h) (min_period_iterate l n hmin)).2
  rw [h1, hr, orbit_iterate l n h]
  unfold routeClass
  rw [Cycle.coe_eq_coe.2 (List.IsRotated.symm ⟨n, rfl⟩ : (orbit l p P).rotate n ~r orbit l p P)]

omit [Fintype E] in
/-- The class of the closed path does not depend on the direction. -/
theorem routeClass_rev {p : (E × Bool) × ℤ} (hp : p ∈ periodicPts l.next) :
    routeClass (l.route (l.rev p)) = routeClass (l.route p) := by
  obtain ⟨P, h, hmin, hr⟩ := exists_first_return hp
  have h1 := (route_eq_orbit l (next_iterate_rev_of_eq l h) (min_period_rev l hmin)).2
  have h2 : orbit l (l.rev p) P ~r (orbit l p P).reverse.map otherEnd := ⟨1, orbit_rev l h⟩
  rw [h1, hr]
  unfold routeClass
  rw [Cycle.coe_eq_coe.2 h2]
  simp [Cycle.reverse_coe, Cycle.map_coe, List.map_reverse, Function.comp_def,
    otherEnd_otherEnd_eq, Sym2.eq_swap]

omit [Fintype E] in
/-- Closed paths of one class are followed by parallel leaves, in one of the two directions. -/
theorem exists_sameFst_of_routeClass_eq {p q : (E × Bool) × ℤ} (hp : p ∈ periodicPts l.next)
    (hq : q ∈ periodicPts l.next) (h : routeClass (l.route p) = routeClass (l.route q)) :
    ∃ i, SameFst l.next (l.next^[i] p) q ∨ SameFst l.next (l.next^[i] p) (l.rev q) := by
  have key : ∀ {q : (E × Bool) × ℤ}, q ∈ periodicPts l.next → l.route p ~r l.route q →
      ∃ i, SameFst l.next (l.next^[i] p) q := by
    intro q hq h
    obtain ⟨P, h1, -, hr⟩ := exists_first_return hp
    obtain ⟨Q, h2, -, hr'⟩ := exists_first_return hq
    rw [hr, hr'] at h
    obtain ⟨k, hk⟩ := h
    rw [← orbit_iterate l k h1] at hk
    obtain rfl := eq_of_orbit_eq l hk
    exact ⟨k, fun i => fst_iterate_eq l (iterate_periodic l k h1) h2 hk i⟩
  unfold routeClass at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨i, hi⟩ := key hq (Cycle.coe_eq_coe.1 h)
    exact ⟨i, Or.inl hi⟩
  · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
    obtain ⟨Q, h2, hmin, hr⟩ := exists_first_return hq
    obtain ⟨i, hi⟩ := key (rev_mem_periodicPts hq) (h.trans (List.IsRotated.symm ⟨1, by
      rw [(route_eq_orbit l (next_iterate_rev_of_eq l h2) (min_period_rev l hmin)).2, hr,
        orbit_rev l h2]⟩))
    exact ⟨i, Or.inr hi⟩

end Classes

/-- The pieces of the leaves of the classes of the representatives in `T`, in one direction. -/
noncomputable def forwardPieces (T : Finset ((E × Bool) × ℤ)) : Finset ((E × Bool) × ℤ) :=
  T.biUnion fun s => (l.closed.filter fun t => l.route t = l.route s).biUnion fun t =>
    (Finset.range (minimalPeriod l.next s)).image fun i => l.next^[i] t

/-- The pieces of the leaves of the classes of the representatives in `T`, in both
directions. -/
noncomputable def classPieces (T : Finset ((E × Bool) × ℤ)) : Finset ((E × Bool) × ℤ) :=
  forwardPieces l T ∪ (forwardPieces l T).image l.rev

variable {l} {T : Finset ((E × Bool) × ℤ)}

/-- The representatives are closed leaves. -/
theorem mem_periodicPts_of_mem {s : (E × Bool) × ℤ} (hT : T ⊆ closedReps l) (hs : s ∈ T) :
    l.IsSwitch s ∧ s ∈ periodicPts l.next :=
  (mem_closed_iff l s).1 ((exists_reps l).choose_spec.choose_spec.1.1 (hT hs))

/-- Different representatives have different classes. -/
theorem eq_of_routeClass_eq {s t : (E × Bool) × ℤ} (hs : s ∈ closedReps l) (ht : t ∈ closedReps l)
    (h : routeClass (l.route s) = routeClass (l.route t)) : s = t :=
  (exists_reps l).choose_spec.choose_spec.1.2.1 hs ht h

/-- The forward pieces are the pieces parallel to the later pieces of the representatives. -/
theorem mem_forwardPieces (hT : T ⊆ closedReps l) {q : (E × Bool) × ℤ} :
    q ∈ forwardPieces l T ↔ ∃ s ∈ T, ∃ i, SameFst l.next (l.next^[i] s) q := by
  simp only [forwardPieces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨s, hs, t, ⟨-, ht⟩, i, -, rfl⟩
    exact ⟨s, hs, i, fun j =>
      (((route_eq_iff (mem_periodicPts_of_mem hT hs).2).1 ht).iterate i j).symm⟩
  · rintro ⟨s, hs, i, h⟩
    obtain ⟨hsw, hper⟩ := mem_periodicPts_of_mem hT hs
    have hq : q ∈ companions l (l.next^[i] s) := h
    rw [companions_iterate hper] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    have ht' : SameFst l.next s t := ht
    refine ⟨s, hs, t, ⟨(mem_closed_iff l t).2
      ⟨(ht'.isSwitch_iff hper).1 hsw, mem_periodicPts_of_sameFst ht' hper⟩,
      (route_eq_iff hper).2 fun j => (ht' j).symm⟩, i % minimalPeriod l.next s,
      Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hper), ?_⟩
    exact IsPeriodicPt.iterate_mod_apply
      (ht'.isPeriodicPt (isPeriodicPt_minimalPeriod _ _)) i

/-- **Membership**: parallel to a piece of a representative in one of the two directions. -/
theorem mem_classPieces (hT : T ⊆ closedReps l) {p : (E × Bool) × ℤ} :
    p ∈ classPieces l T ↔ ∃ s ∈ T, ∃ i,
      SameFst l.next (l.next^[i] s) p ∨ SameFst l.next (l.next^[i] s) (l.rev p) := by
  simp only [classPieces, Finset.mem_union, Finset.mem_image, mem_forwardPieces hT]
  constructor
  · rintro (⟨s, hs, i, h⟩ | ⟨q, ⟨s, hs, i, h⟩, rfl⟩)
    · exact ⟨s, hs, i, Or.inl h⟩
    · exact ⟨s, hs, i, Or.inr (by rwa [IXFlip.rev_rev])⟩
  · rintro ⟨s, hs, i, h | h⟩
    · exact Or.inl ⟨s, hs, i, h⟩
    · exact Or.inr ⟨_, ⟨s, hs, i, h⟩, IXFlip.rev_rev l p⟩

/-- The pieces return. -/
theorem periodicPts_of_mem_classPieces (hT : T ⊆ closedReps l) {p : (E × Bool) × ℤ}
    (hp : p ∈ classPieces l T) : p ∈ periodicPts l.next := by
  obtain ⟨s, hs, i, h | h⟩ := (mem_classPieces hT).1 hp <;>
    have h1 := mem_periodicPts_of_sameFst h
      (iterate_mem_periodicPts (mem_periodicPts_of_mem hT hs).2 i)
  · exact h1
  · rw [← IXFlip.rev_rev l p]
    exact rev_mem_periodicPts h1

/-- The pieces of the classes have their closed paths. -/
theorem exists_routeClass_eq (hT : T ⊆ closedReps l) {p : (E × Bool) × ℤ}
    (hp : p ∈ classPieces l T) : ∃ s ∈ T, routeClass (l.route p) = routeClass (l.route s) := by
  have hper := periodicPts_of_mem_classPieces hT hp
  obtain ⟨s, hs, i, h | h⟩ := (mem_classPieces hT).1 hp <;> refine ⟨s, hs, ?_⟩ <;>
    rw [← routeClass_iterate (mem_periodicPts_of_mem hT hs).2 i]
  · rw [(route_eq_iff hper).2 h]
  · rw [(route_eq_iff (rev_mem_periodicPts hper)).2 h, routeClass_rev hper]

/-- A leaf that returns through a diagonal piece turns to both sides. -/
theorem isClosedPiece_of_isSwitch {s : (E × Bool) × ℤ} (hs : l.IsSwitch s)
    (hper : s ∈ periodicPts l.next) : IsClosedPiece Γ l.coord s := by
  obtain ⟨P, hP, h⟩ := hper
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  refine ⟨mk_mem_periodicPts hP h, ?_⟩
  have hsw : l.IsSwitch (l.next (l.next^[Q] s)) := by
    rw [← iterate_succ_apply' l.next, h.eq]
    exact hs
  rw [isSwitch_next_iff, ← iterate_succ_apply' l.next, h.eq] at hsw
  rcases lt_or_ge s.2 0 with h0 | h0
  · exact ⟨⟨0, h0⟩, Q, not_lt.1 fun hlt => (hsw.1 hlt) h0⟩
  · exact ⟨⟨Q, hsw.2 (not_lt.2 h0)⟩, 0, h0⟩

/-- Pieces along the same oriented edges as a closed piece are closed pieces. -/
theorem isClosedPiece_of_sameFst {p q : (E × Bool) × ℤ} (h : SameFst l.next p q)
    (hp : IsClosedPiece Γ l.coord p) : IsClosedPiece Γ l.coord q := by
  obtain ⟨hper, ⟨a, ha⟩, b, hb⟩ := hp
  have hsign : ∀ i, (l.next^[i] p).2 < 0 ↔ (l.next^[i] q).2 < 0 := fun i => by
    have h1 := h (i + 1)
    rw [iterate_succ_apply', iterate_succ_apply'] at h1
    rw [lt_zero_iff_left, lt_zero_iff_left, h1, h i]
  exact ⟨mem_periodicPts_of_sameFst h hper, ⟨a, (hsign a).1 ha⟩,
    b, not_lt.1 fun hlt => not_lt.2 hb ((hsign b).2 hlt)⟩

/-- The pieces lie on closed leaves that turn to both sides. -/
theorem isClosedPiece_of_mem_classPieces (hT : T ⊆ closedReps l) {p : (E × Bool) × ℤ}
    (hp : p ∈ classPieces l T) : IsClosedPiece Γ l.coord p := by
  obtain ⟨s, hs, i, h⟩ := (mem_classPieces hT).1 hp
  obtain ⟨hsw, hper⟩ := mem_periodicPts_of_mem hT hs
  have h1 := (isClosedPiece_of_isSwitch hsw hper).iterate i
  rcases h with h | h
  · exact isClosedPiece_of_sameFst h h1
  · rw [← IXFlip.rev_rev l p]
    exact (isClosedPiece_of_sameFst h h1).rev

/-- The pieces are closed under turning round. -/
theorem rev_mem_classPieces (hT : T ⊆ closedReps l) {p : (E × Bool) × ℤ}
    (hp : p ∈ classPieces l T) : l.rev p ∈ classPieces l T := by
  obtain ⟨s, hs, i, h⟩ := (mem_classPieces hT).1 hp
  exact (mem_classPieces hT).2 ⟨s, hs, i, by rw [IXFlip.rev_rev]; exact h.symm⟩

/-- The pieces are closed under following a leaf. -/
theorem next_mem_classPieces (hT : T ⊆ closedReps l) {p : (E × Bool) × ℤ}
    (hp : p ∈ classPieces l T) : l.next p ∈ classPieces l T := by
  obtain ⟨P, hP, hper⟩ := periodicPts_of_mem_classPieces hT hp
  obtain ⟨s, hs, i, h | h⟩ := (mem_classPieces hT).1 hp
  · refine (mem_classPieces hT).2 ⟨s, hs, i + 1, Or.inl ?_⟩
    have h1 := h.iterate 1
    rwa [← iterate_add_apply, Nat.add_comm] at h1
  · refine (mem_classPieces hT).2 ⟨s, hs, i + (P - 1), Or.inr ?_⟩
    have h1 := h.iterate (P - 1)
    have hback : l.next^[P - 1] (l.rev p) = l.rev (l.next p) := by
      rw [← next_rev_next l p, ← iterate_succ_apply, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hP]
      exact (next_iterate_rev_of_eq l (hper.apply_iterate 1).eq : _)
    rwa [hback, ← iterate_add_apply, Nat.add_comm] at h1

/-- The pieces are closed under passing to a parallel leaf. -/
theorem mem_classPieces_of_sameFst (hT : T ⊆ closedReps l) {p q : (E × Bool) × ℤ}
    (hp : p ∈ classPieces l T) (h : SameFst l.next p q) : q ∈ classPieces l T := by
  have hper := periodicPts_of_mem_classPieces hT hp
  obtain ⟨s, hs, i, h' | h'⟩ := (mem_classPieces hT).1 hp
  · exact (mem_classPieces hT).2 ⟨s, hs, i, Or.inl fun j => (h' j).trans (h j)⟩
  · exact (mem_classPieces hT).2
      ⟨s, hs, i, Or.inr fun j => (h' j).trans (sameFst_rev h hper j)⟩

/-- No forward piece is a forward piece turned round. -/
theorem disjoint_forwardPieces (hT : T ⊆ closedReps l) :
    Disjoint (forwardPieces l T) ((forwardPieces l T).image l.rev) := by
  refine Finset.disjoint_left.2 fun q hq hrev => ?_
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hrev
  obtain ⟨s, hs, i, h⟩ := (mem_forwardPieces hT).1 hq
  obtain ⟨s', hs', j, h'⟩ := (mem_forwardPieces hT).1 hq'
  have hps := (mem_periodicPts_of_mem hT hs).2
  have hps' := (mem_periodicPts_of_mem hT hs').2
  have h'' := sameFst_rev h' (iterate_mem_periodicPts hps' j)
  have hss : SameFst l.next (l.next^[i] s) (l.rev (l.next^[j] s')) :=
    fun k => (h k).trans (h'' k).symm
  obtain rfl : s = s' := by
    refine eq_of_routeClass_eq (hT hs) (hT hs') ?_
    rw [← routeClass_iterate hps i, ← routeClass_iterate hps' j,
      (route_eq_iff (rev_mem_periodicPts (iterate_mem_periodicPts hps' j))).2 hss,
      routeClass_rev (iterate_mem_periodicPts hps' j)]
  obtain ⟨P, hper, -, -⟩ := exists_first_return hps
  have hj : j ≤ (P + 1) * j := Nat.le_mul_of_pos_left _ P.succ_pos
  refine orbit_ne_rev l (iterate_periodic l j hper) (m := i + ((P + 1) * j - j))
    (List.map_congr_left fun k _ => ?_)
  rw [← iterate_add_apply _ (i + _) j, show i + ((P + 1) * j - j) + j = i + (P + 1) * j by omega,
    iterate_add_apply _ i, (IsPeriodicPt.mul_const hper j).eq]
  exact hss k

open Classical in
/-- The pieces along an oriented edge are as many as the classes run along the edge. -/
theorem card_classPieces (hT : T ⊆ closedReps l) (e : E) :
    ((classPieces l T).filter fun p => p.1 = (e, false)).card = (∑ s ∈ T, fullCount l s) e := by
  have hinjrev : Set.InjOn l.rev (forwardPieces l T : Set _) :=
    fun a _ b _ h => by rw [← IXFlip.rev_rev l a, h, IXFlip.rev_rev]
  have hsum : ((classPieces l T).filter fun p => p.1 = (e, false)).card =
      ∑ q ∈ forwardPieces l T, if q.1.1 = e then 1 else 0 := by
    rw [Finset.card_filter, classPieces, Finset.sum_union (disjoint_forwardPieces hT),
      Finset.sum_image hinjrev, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨⟨e', b⟩, j⟩ := q
    by_cases he : e' = e
    · subst he
      cases b <;> simp [XTropicalPoint.rev, otherEnd]
    · simp [XTropicalPoint.rev, otherEnd, he]
  have hpar : ∀ {s t : (E × Bool) × ℤ}, s ∈ T →
      t ∈ l.closed.filter (fun t => l.route t = l.route s) → SameFst l.next t s :=
    fun hs ht => (route_eq_iff (mem_periodicPts_of_mem hT hs).2).1 (Finset.mem_filter.1 ht).2
  rw [hsum, forwardPieces, Finset.sum_biUnion, Finsupp.finsetSum_apply]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_biUnion]
    · have hinner : ∀ t ∈ l.closed.filter (fun t => l.route t = l.route s),
          (∑ q ∈ (Finset.range (minimalPeriod l.next s)).image (fun i => l.next^[i] t),
            if q.1.1 = e then 1 else 0) = ∑ i ∈ Finset.range (minimalPeriod l.next s),
              if (l.next^[i] s).1.1 = e then 1 else 0 := by
        intro t ht
        have hmin : minimalPeriod l.next t = minimalPeriod l.next s := by
          have := congrArg List.length (Finset.mem_filter.1 ht).2
          simpa [XTropicalPoint.route] using this
        rw [Finset.sum_image fun i hi j hj h => iterate_injOn_Iio_minimalPeriod (f := l.next)
          (x := t) (by rw [hmin]; exact Finset.mem_range.1 hi)
          (by rw [hmin]; exact Finset.mem_range.1 hj) h]
        exact Finset.sum_congr rfl fun i _ => by rw [hpar hs ht i]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, fullCount, Finsupp.smul_apply, orbitCount,
        Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply]
      rfl
    · intro t ht t' ht' hne
      refine Finset.disjoint_left.2 fun q hq hq' => hne ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, hj, hq'⟩ := Finset.mem_image.1 hq'
      rw [Finset.mem_range] at hi hj
      have key : ∀ {t t' : (E × Bool) × ℤ} {i j : ℕ},
          t ∈ l.closed.filter (fun t => l.route t = l.route s) →
          t' ∈ l.closed.filter (fun t => l.route t = l.route s) →
          i ≤ j → j < minimalPeriod l.next s → l.next^[i] t = l.next^[j] t' → t = t' := by
        intro t t' i j ht ht' hij hj he
        rw [show j = i + (j - i) by omega, iterate_add_apply] at he
        have h1 := (next_injective l).iterate i he
        obtain ⟨P, hp, -, -⟩ := exists_first_return (mem_periodicPts_of_mem hT hs).2
        have h2 : l.next^[j - i] s = s := orbit_aperiodic l hp
          (List.map_congr_left fun k _ => by
            rw [← hpar hs ht k, ← (hpar hs ht').iterate (j - i) k, ← h1])
        rcases Nat.eq_zero_or_pos (j - i) with h0 | h0
        · rw [h0] at h1
          exact h1
        · exact absurd h2
            (not_isPeriodicPt_of_pos_of_lt_minimalPeriod h0.ne' (by omega))
      rcases le_total i j with hij | hij
      · exact key ht ht' hij hj hq'.symm
      · exact (key ht' ht hij hi hq').symm
  · intro s hs s' hs' hne
    refine Finset.disjoint_left.2 fun q hq hq' => hne ?_
    have hclass : ∀ {s : (E × Bool) × ℤ}, s ∈ T →
        q ∈ ((l.closed.filter fun t => l.route t = l.route s).biUnion fun t =>
          (Finset.range (minimalPeriod l.next s)).image fun i => l.next^[i] t) →
        routeClass (l.route q) = routeClass (l.route s) := by
      intro s hs hq
      obtain ⟨t, ht, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      rw [routeClass_iterate ((mem_closed_iff l t).1 (Finset.mem_filter.1 ht).1).2,
        (Finset.mem_filter.1 ht).2]
    exact eq_of_routeClass_eq (hT hs) (hT hs') ((hclass hs hq).symm.trans (hclass hs' hq'))

/-- Every closed piece belongs to the classes of all the representatives. -/
theorem mem_classPieces_closedReps {p : (E × Bool) × ℤ} (hp : IsClosedPiece Γ l.coord p) :
    p ∈ classPieces l (closedReps l) := by
  obtain ⟨⟨P, hP, hper⟩, ⟨a, ha⟩, b, hb⟩ := hp
  have hperiodic : p ∈ periodicPts l.next := mk_mem_periodicPts hP hper
  obtain ⟨n, hn⟩ : ∃ n, l.IsSwitch (l.next^[n + 1] p) := by
    by_contra hno
    rcases quiet_iff_sign.1 (show Quiet l p from fun n hn => hno ⟨n, hn⟩) with h | h
    · exact absurd hb (not_le.2 (h b))
    · exact absurd ha (not_lt.2 (h a))
  set q := l.next^[n + 1] p with hq
  have hqc : q ∈ l.closed := (mem_closed_iff l q).2 ⟨hn, iterate_mem_periodicPts hperiodic _⟩
  classical
  obtain ⟨hsub, -, himg⟩ := (exists_reps l).choose_spec.choose_spec.1
  obtain ⟨s, hs, hsq⟩ := Finset.mem_image.1 (himg.symm.le
    (Finset.mem_image_of_mem (fun s => routeClass (l.route s)) hqc))
  have hmem : q ∈ classPieces l (closedReps l) := by
    obtain ⟨i, h⟩ := exists_sameFst_of_routeClass_eq ((mem_closed_iff l s).1 (hsub hs)).2
      ((mem_closed_iff l q).1 hqc).2 hsq
    exact (mem_classPieces subset_rfl).2 ⟨s, hs, i, h⟩
  have hiter : ∀ m, l.next^[m] q ∈ classPieces l (closedReps l) := by
    intro m
    induction m with
    | zero => exact hmem
    | succ m ih =>
      rw [iterate_succ_apply']
      exact next_mem_classPieces subset_rfl ih
  have h1 : n + 1 ≤ P * (n + 1) := Nat.le_mul_of_pos_left _ hP
  have h2 := hiter (P * (n + 1) - (n + 1))
  rwa [hq, ← iterate_add_apply, Nat.sub_add_cancel h1,
    ((show IsPeriodicPt l.next P p from hper).mul_const _).eq] at h2

/-- The classes of `T` contain no other representative. -/
theorem mem_of_mem_classPieces (hT : T ⊆ closedReps l) {s : (E × Bool) × ℤ}
    (hs : s ∈ closedReps l) (hp : s ∈ classPieces l T) : s ∈ T := by
  obtain ⟨t, ht, h⟩ := exists_routeClass_eq hT hp
  exact eq_of_routeClass_eq hs (hT ht) h ▸ ht

end ConjectureProofs.FGDuality.AtomicX
