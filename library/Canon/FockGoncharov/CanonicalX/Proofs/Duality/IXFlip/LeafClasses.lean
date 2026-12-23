import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Basic

/-!
# Closed leaves that give the same curve

The factors of the curves and arcs in the canonical function of a point of the `X`-space do not
depend on the piece or on the direction from which a leaf is read.

## Main results

* `mult_trace_eq_of_routeClass_eq`, `arc_eq_of_name_eq`: the factors of curves and of arcs.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint

section LeafClasses

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- The oriented edges of the pieces of a leaf, from the piece `u` for `P + 1` steps. -/
def orbit (u : (E × Bool) × ℤ) (P : ℕ) : List (E × Bool) :=
  (List.range (P + 1)).map fun i => (l.next^[i] u).1

/-- A leaf that returns to a piece returns to each of the pieces after it. -/
theorem iterate_periodic (k : ℕ) {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    l.next^[P + 1] (l.next^[k] u) = l.next^[k] u := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h]

/-- The pieces after a piece have the same first return as the piece. -/
theorem min_period_iterate (k : ℕ) {u : (E × Bool) × ℤ} {P : ℕ}
    (hmin : ∀ j < P, l.next^[j + 1] u ≠ u) :
    ∀ j < P, l.next^[j + 1] (l.next^[k] u) ≠ l.next^[k] u := by
  intro j hj heq
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at heq
  exact hmin j hj ((next_injective l).iterate k heq)

/-- A piece run in the opposite direction has the same first return as the piece. -/
theorem min_period_rev {u : (E × Bool) × ℤ} {P : ℕ} (hmin : ∀ j < P, l.next^[j + 1] u ≠ u) :
    ∀ j < P, l.next^[j + 1] (l.rev u) ≠ l.rev u := by
  intro j hj heq
  have h1 := next_iterate_rev_of_eq l heq
  rw [rev_rev] at h1
  exact hmin j hj h1

/-- The closed path from the piece after a piece is the same closed path, read from its second
oriented edge. -/
theorem orbit_next {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    orbit l (l.next u) P = (orbit l u P).rotate 1 := by
  unfold orbit
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_rotate]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [← Function.iterate_succ_apply]
    rcases Nat.lt_or_ge (i + 1) (P + 1) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3]
    · have h4 : i = P := by omega
      rw [h4, Nat.mod_self, h]
      rfl

/-- The closed path from the `k`-th piece after a piece is the same closed path, read from its
`k`-th oriented edge. -/
theorem orbit_iterate (k : ℕ) {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    orbit l (l.next^[k] u) P = (orbit l u P).rotate k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', orbit_next l (iterate_periodic l k h), ih,
      List.rotate_rotate]

/-- The closed path from a piece run in the opposite direction is the closed path run backwards,
up to the oriented edge from which it is read. -/
theorem orbit_rev {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    (orbit l (l.rev u) P).rotate 1 = (orbit l u P).reverse.map otherEnd := by
  unfold orbit
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_reverse, List.length_range] at h2
    have hi : l.next^[(i + 1) % (P + 1)] (l.rev u) = l.rev (l.next^[P - i] u) := by
      rcases Nat.lt_or_ge (i + 1) (P + 1) with h3 | h3
      · rw [Nat.mod_eq_of_lt h3]
        have h4 := next_iterate_rev l (i + 1) (l.next^[P - i] u)
        rw [← Function.iterate_add_apply] at h4
        have h5 : i + 1 + (P - i) = P + 1 := by omega
        rw [h5, h] at h4
        exact h4
      · have h4 : i = P := by omega
        rw [h4, Nat.mod_self, Nat.sub_self]
        rfl
    rw [List.getElem_rotate]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
      List.length_range]
    rw [hi]
    have h6 : P + 1 - 1 - i = P - i := by omega
    rw [h6]
    rfl

/-- A leaf turns left after a piece exactly when the position of the piece is negative. -/
theorem lt_zero_iff_left (v : (E × Bool) × ℤ) : v.2 < 0 ↔ (l.next v).1 = Γ.left v.1 := by
  unfold XTropicalPoint.next
  constructor
  · intro h
    rw [if_pos h]
  · intro h
    by_contra hv
    rw [if_neg hv] at h
    exact left_ne_right Γ v.1 h.symm

/-- The closed path from a piece of a leaf that returns to the piece is a closed path on the
graph without backtracking. -/
theorem isChain_orbit {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u) :
    List.IsChain (IsTurn Γ) (orbit l u P ++ (orbit l u P).take 1) := by
  have h1 : orbit l u P ++ (orbit l u P).take 1 =
      (List.range (P + 2)).map fun i => (l.next^[i] u).1 := by
    unfold orbit
    rw [List.range_succ (n := P + 1), List.map_append]
    congr 1
    rw [List.range_succ_eq_map]
    simp [h]
  rw [h1, List.isChain_map, List.isChain_range_succ]
  intro m _
  rw [Function.iterate_succ_apply']
  unfold IsTurn XTropicalPoint.next
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two leaves that return to their pieces `u` and `v` after the same number of steps along the
same closed path run along the same oriented edges for ever. -/
theorem fst_iterate_eq {u v : (E × Bool) × ℤ} {P : ℕ} (hu : l.next^[P + 1] u = u)
    (hv : l.next^[P + 1] v = v) (h : orbit l u P = orbit l v P) (i : ℕ) :
    (l.next^[i] u).1 = (l.next^[i] v).1 := by
  have h1 := (List.map_inj_left.1 h) (i % (P + 1))
    (List.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos P)))
  have h2 := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt l.next (P + 1) u from hu) i
  have h3 := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt l.next (P + 1) v from hv) i
  rw [← h2, ← h3]
  exact h1

/-- Two leaves along the same closed path have their diagonal pieces at the same places. -/
theorem isSwitch_iterate_iff {u v : (E × Bool) × ℤ} {P : ℕ} (hu : l.next^[P + 1] u = u)
    (hv : l.next^[P + 1] v = v) (h : orbit l u P = orbit l v P) (k : ℕ) :
    l.IsSwitch (l.next^[k] u) ↔ l.IsSwitch (l.next^[k] v) := by
  have tu : ∀ i, (l.next^[i] u).2 < 0 ↔ (l.next^[i] v).2 < 0 := by
    intro i
    rw [lt_zero_iff_left, lt_zero_iff_left, ← Function.iterate_succ_apply' l.next,
      ← Function.iterate_succ_apply' l.next, fst_iterate_eq l hu hv h (i + 1),
      fst_iterate_eq l hu hv h i]
  have key : ∀ k, l.IsSwitch (l.next^[k + 1] u) ↔ l.IsSwitch (l.next^[k + 1] v) := by
    intro k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', isSwitch_next_iff,
      isSwitch_next_iff, ← Function.iterate_succ_apply' l.next,
      ← Function.iterate_succ_apply' l.next, tu k, tu (k + 1)]
  cases k with
  | zero =>
    have h1 := key P
    rwa [hu, hv] at h1
  | succ k => exact key k

/-- The period of a piece whose leaf returns to it for the first time after `P + 1` steps, and
the closed path from it. -/
theorem route_eq_orbit {u : (E × Bool) × ℤ} {P : ℕ} (h : l.next^[P + 1] u = u)
    (hmin : ∀ k < P, l.next^[k + 1] u ≠ u) :
    Function.minimalPeriod l.next u = P + 1 ∧ l.route u = orbit l u P := by
  have hmem : u ∈ Function.periodicPts l.next := Function.mk_mem_periodicPts (Nat.succ_pos P) h
  have h1 : Function.minimalPeriod l.next u = P + 1 := by
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos P) h) ?_
    by_contra hlt
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hmem
    refine hmin (Function.minimalPeriod l.next u - 1) (by omega) ?_
    rw [show Function.minimalPeriod l.next u - 1 + 1 = Function.minimalPeriod l.next u by omega]
    exact Function.iterate_minimalPeriod
  exact ⟨h1, by unfold XTropicalPoint.route orbit; rw [h1]⟩

variable [Fintype E]

/-- A diagonal piece of a closed leaf returns to itself, and its closed path is the list of the
oriented edges of the pieces up to the first return. -/
theorem exists_period_of_mem_closed {u : (E × Bool) × ℤ} (h : u ∈ l.closed) :
    ∃ P, l.next^[P + 1] u = u ∧ (∀ k < P, l.next^[k + 1] u ≠ u) ∧
      Function.minimalPeriod l.next u = P + 1 ∧ l.route u = orbit l u P := by
  obtain ⟨P, hP⟩ := Nat.exists_eq_succ_of_ne_zero
    (Function.minimalPeriod_pos_of_mem_periodicPts ((mem_closed_iff l u).1 h).2).ne'
  have h1 : l.next^[P + 1] u = u :=
    (congrArg (fun n => l.next^[n] u) hP.symm).trans Function.iterate_minimalPeriod
  have h2 : ∀ k < P, l.next^[k + 1] u ≠ u := fun k hk he =>
    Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero k) (by omega) he
  exact ⟨P, h1, h2, route_eq_orbit l h1 h2⟩

omit [Fintype E] in
/-- Closed paths of the same length belong to the same number of steps. -/
theorem eq_of_orbit_eq {u v : (E × Bool) × ℤ} {P Q : ℕ} (h : orbit l u P = orbit l v Q) :
    P = Q := by
  have h1 := congrArg List.length h
  simpa [orbit] using h1

/-- At least as many diagonal pieces follow the closed path of a later diagonal piece of a
closed leaf as follow the closed path of the diagonal piece `s`. -/
theorem mult_le_mult_iterate (k : ℕ) {s : (E × Bool) × ℤ} (hs : s ∈ l.closed)
    (hk : l.IsSwitch (l.next^[k] s)) : l.mult s ≤ l.mult (l.next^[k] s) := by
  classical
  obtain ⟨P, h, hmin, -, hr⟩ := exists_period_of_mem_closed l hs
  have hrk := (route_eq_orbit l (iterate_periodic l k h) (min_period_iterate l k hmin)).2
  unfold XTropicalPoint.mult
  apply Finset.card_le_card_of_injOn (l.next^[k])
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨Q, h', hmin', -, hr'⟩ := exists_period_of_mem_closed l hu1
    have horb := (hr.symm.trans hu2.symm).trans hr'
    obtain rfl := eq_of_orbit_eq l horb
    refine ⟨(mem_closed_iff l _).2 ⟨(isSwitch_iterate_iff l h' h horb.symm k).2 hk,
      Function.mk_mem_periodicPts (Nat.succ_pos P) (iterate_periodic l k h')⟩, ?_⟩
    rw [(route_eq_orbit l (iterate_periodic l k h') (min_period_iterate l k hmin')).2, hrk,
      orbit_iterate l k h', orbit_iterate l k h, horb]
  · exact ((next_injective l).iterate k).injOn

/-- The weight of a closed leaf can be read from any of its diagonal pieces in the same
direction. -/
theorem mult_iterate (k : ℕ) {s : (E × Bool) × ℤ} (hs : s ∈ l.closed)
    (hk : l.IsSwitch (l.next^[k] s)) : l.mult (l.next^[k] s) = l.mult s := by
  obtain ⟨P, h, hmin, -, -⟩ := exists_period_of_mem_closed l hs
  have hs' : l.next^[k] s ∈ l.closed := (mem_closed_iff l _).2
    ⟨hk, Function.mk_mem_periodicPts (Nat.succ_pos P) (iterate_periodic l k h)⟩
  have h1 : l.next^[P * k + P + 1] (l.next^[k] s) = s := by
    rw [← Function.iterate_add_apply]
    have h2 : P * k + P + 1 + k = (P + 1) * (k + 1) := by ring
    rw [h2, Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (P + 1) s from h)]
  have h3 := mult_le_mult_iterate l (P * k + P + 1) hs'
    (by rw [h1]; exact ((mem_closed_iff l s).1 hs).1)
  rw [h1] at h3
  exact le_antisymm h3 (mult_le_mult_iterate l k hs hk)

/-- Diagonal pieces whose closed paths differ only in the oriented edge from which they are read
lie on closed leaves of the same weight. -/
theorem mult_eq_of_isRotated {s t : (E × Bool) × ℤ} (hs : s ∈ l.closed) (ht : t ∈ l.closed)
    (h : l.route s ~r l.route t) : l.mult s = l.mult t := by
  obtain ⟨P, hp, hmin, -, hr⟩ := exists_period_of_mem_closed l hs
  obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l ht
  rw [hr, hr'] at h
  obtain ⟨k, hk⟩ : ∃ k, (orbit l s P).rotate k = orbit l t Q := h
  rw [← orbit_iterate l k hp] at hk
  obtain rfl := eq_of_orbit_eq l hk
  have hsw : l.IsSwitch (l.next^[k] s) :=
    (isSwitch_iterate_iff l (iterate_periodic l k hp) hq hk 0).2 ((mem_closed_iff l t).1 ht).1
  have hrk : l.route (l.next^[k] s) = l.route t := by
    rw [(route_eq_orbit l (iterate_periodic l k hp) (min_period_iterate l k hmin)).2, hk, hr']
  rw [← mult_iterate l k hs hsw]
  unfold XTropicalPoint.mult
  rw [hrk]

/-- A diagonal piece of a closed leaf, run in the opposite direction, is a diagonal piece of a
closed leaf of the same weight. -/
theorem mult_rev {t : (E × Bool) × ℤ} (ht : t ∈ l.closed) :
    l.rev t ∈ l.closed ∧ l.mult (l.rev t) = l.mult t := by
  classical
  have hmem : ∀ {u : (E × Bool) × ℤ}, u ∈ l.closed → l.rev u ∈ l.closed := by
    intro u hu
    obtain ⟨P, hp, -⟩ := exists_period_of_mem_closed l hu
    exact (mem_closed_iff l _).2 ⟨(isSwitch_rev l u).2 ((mem_closed_iff l u).1 hu).1,
      Function.mk_mem_periodicPts (Nat.succ_pos P) (next_iterate_rev_of_eq l hp)⟩
  have hle : ∀ {u : (E × Bool) × ℤ}, u ∈ l.closed → l.mult u ≤ l.mult (l.rev u) := by
    intro u hu
    obtain ⟨P, hp, hmin, -, hr⟩ := exists_period_of_mem_closed l hu
    unfold XTropicalPoint.mult
    apply Finset.card_le_card_of_injOn l.rev
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      obtain ⟨hv1, hv2⟩ := hv
      obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l hv1
      have horb := (hr.symm.trans hv2.symm).trans hr'
      obtain rfl := eq_of_orbit_eq l horb
      refine ⟨hmem hv1, ?_⟩
      rw [(route_eq_orbit l (next_iterate_rev_of_eq l hp) (min_period_rev l hmin)).2,
        (route_eq_orbit l (next_iterate_rev_of_eq l hq) (min_period_rev l hmin')).2]
      apply List.rotate_injective 1
      show (orbit l (l.rev v) P).rotate 1 = (orbit l (l.rev u) P).rotate 1
      rw [orbit_rev l hq, orbit_rev l hp, horb]
    · intro v _ w _ hvw
      rw [← rev_rev l v, ← rev_rev l w, hvw]
  refine ⟨hmem ht, le_antisymm ?_ (hle ht)⟩
  have h1 := hle (hmem ht)
  rwa [rev_rev] at h1

/-- **The monodromy of a closed leaf.** The traces of the powers of the transport once around a
closed leaf are those of the product of the matrices of the turns along its closed path. -/
theorem trace_transport_eq {K : Type*} [Field K] (a : E → K) {s : (E × Bool) × ℤ}
    (ha : ∀ d ∈ l.route s, a d.1 ≠ 0) (hs : s ∈ l.closed) {n : ℕ} :
    Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ n) =
      Matrix.trace (loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (l.route s) ^ n) := by
  obtain ⟨P, h, -, hm, hr⟩ := exists_period_of_mem_closed l hs
  have h1 : orbit l s P ++ (orbit l s P).take 1 =
      (List.range (P + 1 + 1)).map fun i => (l.next^[i] s).1 := by
    unfold orbit
    rw [List.range_succ (n := P + 1), List.map_append]
    congr 1
    rw [List.range_succ_eq_map]
    simp [h]
  have ha' : ∀ i ≤ P + 1, a (l.next^[i] s).1.1 ≠ 0 := by
    intro i hi
    rw [hr] at ha
    refine ha _ (List.mem_map.2 ⟨i % (P + 1), List.mem_range.2 (Nat.mod_lt _ P.succ_pos), ?_⟩)
    exact congrArg Prod.fst (Function.IsPeriodicPt.iterate_mod_apply
      (show Function.IsPeriodicPt l.next (P + 1) s from h) i)
  have hsq := turnFrame_mul_self l a (v := s) (ha' 0 (Nat.zero_le _))
  let u : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨turnFrame l a s, turnFrame l a s, hsq, hsq⟩
  have h2 : loopMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) (l.route s) =
      (u : Matrix (Fin 2) (Fin 2) K) * l.transport a s (P + 1) *
        ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
    rw [hr, loopMatrix, h1, pathMatrix_leaf l a (P + 1) s ha', h]
    rfl
  rw [h2, hm, Units.conj_pow, Matrix.trace_units_conj]

/-- **The factor of a closed leaf in the canonical function does not depend on the diagonal
piece from which the leaf is read.** Two diagonal pieces of closed leaves whose closed paths are
the same up to the oriented edge from which they are read and up to the direction lie on leaves
of the same weight, and for coordinates that are not zero the transports around them have the
same traces of powers. -/
theorem mult_trace_eq_of_routeClass_eq {K : Type*} [Field K] (a : E → K) (ha : ∀ e, a e ≠ 0)
    {s t : (E × Bool) × ℤ} (hs : s ∈ l.closed) (ht : t ∈ l.closed)
    (h : routeClass (l.route s) = routeClass (l.route t)) :
    l.mult s = l.mult t ∧ ∀ n : ℕ,
      Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ n) =
        Matrix.trace (l.transport a t (Function.minimalPeriod l.next t) ^ n) := by
  simp only [trace_transport_eq l a (fun d _ => ha d.1) hs,
    trace_transport_eq l a (fun d _ => ha d.1) ht]
  unfold routeClass at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · rw [Cycle.coe_eq_coe] at h
    exact ⟨mult_eq_of_isRotated l hs ht h,
      fun n => (trace_loopMatrix_of_isRotated Γ _ _ h n).symm⟩
  · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
    obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l ht
    have hrt := (route_eq_orbit l (next_iterate_rev_of_eq l hq) (min_period_rev l hmin')).2
    rw [hr'] at h ⊢
    have h1 : l.route (l.rev t) ~r (orbit l t Q).reverse.map otherEnd := by
      rw [hrt]
      exact ⟨1, orbit_rev l hq⟩
    refine ⟨?_, fun n => ?_⟩
    · rw [mult_eq_of_isRotated l hs (mult_rev l ht).1 (h.trans h1.symm), (mult_rev l ht).2]
    · exact (trace_loopMatrix_of_isRotated Γ _ _ h n).symm.trans
        (trace_aLoopMatrix_reverse Γ a ha _ (isChain_orbit l hq) n)

/-- **A leaf that joins two holes is followed from either end with the same result**: the
transport from the last diagonal piece back to the first has the same upper right entry. -/
theorem arc_rev {K : Type*} [Field K] (a : E → K) {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    (l.transport a (l.rev (l.lastSwitch s)) (l.lastTime (l.rev (l.lastSwitch s))) *
        aCross a (l.lastSwitch (l.rev (l.lastSwitch s))).1.1) 0 1 =
      (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1 := by
  obtain ⟨-, hT, hz⟩ := rev_lastSwitch_mem_initial l hs
  have hsw := ((mem_initial_iff l s).1 hs).1
  have h1 : l.lastSwitch (l.rev (l.lastSwitch s)) = l.rev s := by
    have h2 := congrArg l.rev hz
    rwa [rev_rev] at h2
  rw [h1, hT, ← flipMatrix_apply_zero_one (l.transport a s (l.lastTime s) * _)]
  have h3 := transport_rev l a (l.lastTime s) s
  have h4 : crossIf l a (l.rev s) = aCross a (l.rev s).1.1 :=
    if_pos ((isSwitch_rev l s).2 hsw)
  have h5 : crossIf l a (l.next^[l.lastTime s] s) = aCross a (l.lastSwitch s).1.1 :=
    if_pos (lastTime_spec l hs).1
  rw [h4, h5] at h3
  exact congrFun (congrFun h3 0) 1

/-- The factor of a leaf that joins two holes does not depend on the end from which the leaf is
followed: two first diagonal pieces with the same name give the same entry of the transport. -/
theorem arc_eq_of_name_eq {K : Type*} [Field K] (a : E → K) {s t : (E × Bool) × ℤ}
    (ht : t ∈ l.initial)
    (h : s(s, l.rev (l.lastSwitch s)) = s(t, l.rev (l.lastSwitch t))) :
    (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1 =
      (l.transport a t (l.lastTime t) * aCross a (l.lastSwitch t).1.1) 0 1 := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rfl
  · exact arc_rev l a ht

omit [DecidableEq E] [Fintype E] in
/-- **The windings at the two ends do not change the `λ`-length.** More corners before the first
and after the last crossing leave the upper right entry of the transport as it is. -/
theorem winding_apply_zero_one {K : Type*} [Field K] (c c' : K)
    (M : Matrix (Fin 2) (Fin 2) K) : (aCorner c * M * aCorner c') 0 1 = M 0 1 := by
  simp [aCorner, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

end LeafClasses

end ConjectureProofs.FGDuality.IXFlip
