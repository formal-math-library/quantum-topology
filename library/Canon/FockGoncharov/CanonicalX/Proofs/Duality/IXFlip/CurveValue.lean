import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Leaves
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.PassMatrix

/-!
# The function of the curves of an integral `X`-point under a flip

The function `curveValue` of a point in the flipped chart, evaluated at the flipped coordinates
of a point of the `A`-space, is the function of the point in the chart of the graph
(`curveValue_flip`). The closed leaves and the leaves that join two holes correspond, a class of
parallel leaves to a class with the same number of leaves, and the transports along
corresponding leaves are products over the same passes of the same matrices.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint Function

/-- Two products over pairs of a name and a value agree when the elements of the two sets are
related in such a way that names are equal at the same time and values are equal. -/
theorem prod_image_pair_congr {α α' β β' M : Type*} [CommMonoid M] {dec : DecidableEq (β × M)}
    {dec' : DecidableEq (β' × M)} {s : Finset α} {s' : Finset α'} (R : α → α' → Prop)
    {c : α → β} {c' : α' → β'} {t : α → M} {t' : α' → M}
    (h : ∀ a ∈ s, ∃ a' ∈ s', R a a') (h' : ∀ a' ∈ s', ∃ a ∈ s, R a a')
    (hc : ∀ a ∈ s, ∀ b ∈ s, ∀ a' ∈ s', ∀ b' ∈ s', R a a' → R b b' →
      (c a = c b ↔ c' a' = c' b'))
    (ht : ∀ a ∈ s, ∀ a' ∈ s', R a a' → t a = t' a') :
    ∏ p ∈ @Finset.image _ _ dec' (fun a => (c' a, t' a)) s', p.2 =
      ∏ p ∈ @Finset.image _ _ dec (fun a => (c a, t a)) s, p.2 := by
  classical
  have pick : ∀ p ∈ @Finset.image _ _ dec (fun a => (c a, t a)) s,
      ∃ a ∈ s, ∃ a' ∈ s', R a a' ∧ (c a, t a) = p := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨a', ha', hR⟩ := h a ha
    exact ⟨a, ha, a', ha', hR, rfl⟩
  choose f hf g hg hR hp using pick
  symm
  refine Finset.prod_bij (fun p hp => (c' (g p hp), t' (g p hp))) (fun p hp => ?_)
    (fun p hp' q hq' e => ?_) (fun p' hp' => ?_) (fun p hp' => ?_)
  · exact Finset.mem_image.2 ⟨_, hg p hp, rfl⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← hp p hp', ← hp q hq']
    refine Prod.ext ((hc _ (hf p hp') _ (hf q hq') _ (hg p hp') _ (hg q hq') (hR p hp')
      (hR q hq')).2 e1) ?_
    change t (f p hp') = t (f q hq')
    rw [ht _ (hf p hp') _ (hg p hp') (hR p hp'), e2, ← ht _ (hf q hq') _ (hg q hq') (hR q hq')]
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨a, ha, haR⟩ := h' a' ha'
    have hm : (c a, t a) ∈ @Finset.image _ _ dec (fun a => (c a, t a)) s :=
      Finset.mem_image.2 ⟨a, ha, rfl⟩
    refine ⟨_, hm, ?_⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hp _ hm)
    refine Prod.ext ((hc _ (hf _ hm) _ ha _ (hg _ hm) _ ha' (hR _ hm) haR).1 e1) ?_
    change t' (g _ hm) = t' a'
    rw [← ht _ (hf _ hm) _ (hg _ hm) (hR _ hm), e2, ht _ ha _ ha' haR]
  · change p.2 = t' (g p hp')
    rw [← ht _ (hf p hp') _ (hg p hp') (hR p hp')]
    exact (congrArg Prod.snd (hp p hp')).symm

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- A piece of a closed leaf returns to itself after some steps, for the first time, and the
closed path from it is the list of the oriented edges of the pieces up to there. -/
theorem exists_period {s} (hs : s ∈ periodicPts l.next) :
    ∃ P, l.next^[P + 1] s = s ∧ (∀ i < P, l.next^[i + 1] s ≠ s) ∧
      minimalPeriod l.next s = P + 1 ∧ l.route s = orbit l s P := by
  obtain ⟨P, hP⟩ :=
    Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts hs).ne'
  have h1 : l.next^[P + 1] s = s :=
    (congrArg (fun n => l.next^[n] s) hP.symm).trans iterate_minimalPeriod
  have h2 : ∀ i < P, l.next^[i + 1] s ≠ s := fun i hi he =>
    not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero i) (by omega) he
  exact ⟨P, h1, h2, route_eq_orbit l h1 h2⟩

/-- The closed path from a later piece is the closed path read from a later edge. -/
theorem route_iterate {s} (hs : s ∈ periodicPts l.next) (m : ℕ) :
    l.route (l.next^[m] s) = (l.route s).rotate m := by
  obtain ⟨P, h, hmin, -, hr⟩ := exists_period l hs
  rw [(route_eq_orbit l (iterate_periodic l m h) (min_period_iterate l m hmin)).2, hr,
    orbit_iterate l m h]

/-- Closed paths are rotations of each other exactly when the leaves run along one path. -/
theorem isRotated_route_iff {s t} (hs : s ∈ periodicPts l.next) (ht : t ∈ periodicPts l.next) :
    l.route s ~r l.route t ↔ Parallel l s t := by
  constructor
  · rintro ⟨m, hm⟩
    rw [← route_iterate l hs] at hm
    exact ⟨m, (route_eq_iff ht).1 hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, (route_iterate l hs m).symm.trans ((route_eq_iff ht).2 hm)⟩

/-- The classes of two closed paths are equal exactly when the leaves run along one path in the
same or in the opposite direction. -/
theorem routeClass_route_eq_iff {s t} (hs : s ∈ periodicPts l.next)
    (ht : t ∈ periodicPts l.next) :
    routeClass (l.route s) = routeClass (l.route t) ↔
      Parallel l s t ∨ Parallel l s (l.rev t) := by
  obtain ⟨P, h, hmin, -, hr⟩ := exists_period l ht
  have ht' : l.rev t ∈ periodicPts l.next :=
    mk_mem_periodicPts P.succ_pos (next_iterate_rev_of_eq l h)
  have hrev : l.route (l.rev t) ~r (l.route t).reverse.map otherEnd := by
    rw [(route_eq_orbit l (next_iterate_rev_of_eq l h) (min_period_rev l hmin)).2, hr]
    exact ⟨1, orbit_rev l h⟩
  rw [← isRotated_route_iff l hs ht, ← isRotated_route_iff l hs ht']
  have twice : ∀ r : List (E × Bool), (r.reverse.map otherEnd).reverse.map otherEnd = r := by
    intro r
    simp [List.map_reverse, List.map_map, Function.comp_def, otherEnd_otherEnd_eq]
  unfold routeClass
  simp only [Cycle.reverse_coe, Cycle.map_coe, Sym2.eq_iff, Cycle.coe_eq_coe]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact Or.inl h1
    · exact Or.inr (h1.trans hrev.symm)
  · rintro (h1 | h1)
    · exact Or.inl ⟨h1, (h1.reverse).map otherEnd⟩
    · have h2 := h1.trans hrev
      exact Or.inr ⟨h2, by simpa only [twice] using (h2.reverse).map otherEnd⟩

variable {l}

/-- On a closed leaf every piece comes after every other one. -/
theorem SameLeaf.exists_iterate_of_periodic {s t} (h : SameLeaf l s t)
    (hs : s ∈ periodicPts l.next) : ∃ n, l.next^[n] s = t := by
  rcases h.exists_iterate with h | ⟨n, e⟩
  · exact h
  · obtain ⟨P, hP, hp⟩ := h.mem_periodicPts hs
    refine ⟨P * n - n, ?_⟩
    rw [← e, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hP)]
    exact (hp.mul_const n).eq

/-- The class of the closed path is the same all along a leaf. -/
theorem SameLeaf.routeClass_eq {s t} (h : SameLeaf l s t) (hs : s ∈ periodicPts l.next) :
    routeClass (l.route s) = routeClass (l.route t) :=
  (routeClass_route_eq_iff l hs (h.mem_periodicPts hs)).2 <| Or.inl <| by
    obtain ⟨n, hn⟩ := h.exists_iterate_of_periodic hs
    exact ⟨n, hn ▸ fun _ => rfl⟩

variable [Fintype E]

/-- The number of parallel closed leaves is the number of companions of any piece of one of
them. -/
theorem mult_eq_ncard {a u} (ha : a ∈ l.closed) (h : SameLeaf l a u) :
    l.mult a = (companions l u).ncard := by
  classical
  obtain ⟨hsw, hper⟩ := (mem_closed_iff l a).1 ha
  obtain ⟨n, rfl⟩ := h.exists_iterate_of_periodic hper
  rw [companions_iterate hper, Set.ncard_image_of_injective _ ((next_injective l).iterate n)]
  have he : companions l a = ↑(l.closed.filter fun t => l.route t = l.route a) := by
    ext t
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, companions, mem_closed_iff]
    constructor
    · intro ht
      obtain ⟨P, hP, hp⟩ := hper
      have hpt : t ∈ periodicPts l.next := mk_mem_periodicPts hP (ht.isPeriodicPt hp)
      exact ⟨⟨(ht.isSwitch_iff (mk_mem_periodicPts hP hp)).1 hsw, hpt⟩,
        ((route_eq_iff hpt).2 ht).symm⟩
    · rintro ⟨⟨-, hpt⟩, ht⟩
      exact (route_eq_iff hpt).1 ht.symm
  rw [he, Set.ncard_coe_finset]
  rfl

omit [Fintype E] in
/-- The transport along two runs in succession. -/
theorem transport_add {K : Type*} [Field K] (c : E → K) (n m : ℕ) (v : (E × Bool) × ℤ) :
    l.transport c v (n + m) = l.transport c v n * l.transport c (l.next^[n] v) m := by
  induction m with
  | zero => rw [Nat.add_zero, transport_zero, mul_one]
  | succ m ih =>
    rw [← Nat.add_assoc, transport_succ, ih, transport_succ, mul_assoc,
      Nat.add_comm n m, iterate_add_apply]

omit [Fintype E] in
/-- The matrix of a leaf up to a piece off `k` is the product of the matrices of its passes. -/
theorem pathMatrix_offTime {K : Type*} [Field K] (a : E → K) (ha : ∀ e, a e ≠ 0) (k : E)
    (u : (E × Bool) × ℤ) (j : ℕ) :
    pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a)
        ((List.range (offTime l k u j + 1)).map fun i => (l.next^[i] u).1) =
      ((List.range j).map fun i => pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a)
        (passDarts k l ((nextOff k l)^[i] u))).prod := by
  induction j with
  | zero => simp [offTime, pathMatrix]
  | succ j ih =>
    have hpass : ∀ v, passDarts k l v =
        (List.range (step l k v + 1)).map fun i => (l.next^[i] v).1 := by
      intro v
      unfold passDarts step
      split_ifs <;> simp [List.range_succ]
    rw [List.range_succ (n := j), List.map_append, List.prod_append, ← ih, List.map_singleton,
      List.prod_singleton, hpass, offTime, pathMatrix_leaf l a _ _ (fun i _ => ha _),
      pathMatrix_leaf l a _ _ (fun i _ => ha _), pathMatrix_leaf l a _ _ (fun i _ => ha _),
      transport_add, iterate_offTime, Nat.add_comm (offTime l k u j), iterate_add_apply,
        iterate_offTime]
    simp only [mul_assoc]
    rw [← mul_assoc (turnFrame l a ((nextOff k l)^[j] u)) (turnFrame l a ((nextOff k l)^[j] u)),
      turnFrame_mul_self l a (ha _), one_mul]

omit [Fintype E] in
/-- The matrices of corresponding runs of passes are equal. -/
theorem pathMatrix_shift {K : Type*} [Field K] {k : E} (hk : ¬ Γ.IsLoop k) (a : E → K)
    (ha : ∀ e, a e ≠ 0) (hak : aFlip Γ k a k ≠ 0) {u : (E × Bool) × ℤ} (hu : u.1.1 ≠ k) (j : ℕ) :
    pathMatrix (Γ.flip k) (aLeftStep (Γ.flip k) (aFlip Γ k a))
        (aRightStep (Γ.flip k) (aFlip Γ k a))
        ((List.range (offTime (flipPoint k l) k (shiftPiece k l u) j + 1)).map fun i =>
          ((flipPoint k l).next^[i] (shiftPiece k l u)).1) =
      pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a)
        ((List.range (offTime l k u j + 1)).map fun i => (l.next^[i] u).1) := by
  have ha' : ∀ e, aFlip Γ k a e ≠ 0 := by
    intro e
    by_cases he : e = k
    · rwa [he]
    · rw [aFlip_fst_of_ne Γ k a (e, false) he]
      exact ha e
  rw [pathMatrix_offTime _ ha' k, pathMatrix_offTime a ha k]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [nextOff_iterate_shiftPiece hk hu]
  exact pathMatrix_pass Γ k a
    (pass_shiftPiece k l hk _ (fst_nextOff_iterate_ne hk hu i)).1 hk ha hak

omit [Fintype E] in
/-- A closed leaf is cut into as many passes as it has pieces off `k`. -/
theorem offTime_minimalPeriod {k : E} {u : (E × Bool) × ℤ}
    (hu : u.1.1 ≠ k) (hp : u ∈ periodicPts l.next) :
    offTime l k u (minimalPeriod (nextOff k l) u) = minimalPeriod l.next u := by
  have hP := minimalPeriod_pos_of_mem_periodicPts hp
  have hp' := (mem_periodicPts_iff_nextOff hu).1 hp
  refine le_antisymm ?_ (IsPeriodicPt.minimalPeriod_le
    (lt_of_lt_of_le (minimalPeriod_pos_of_mem_periodicPts hp') (le_offTime u _))
    ((iterate_offTime u _).trans iterate_minimalPeriod))
  obtain ⟨j, hj⟩ := exists_offTime_eq (k := k) (l := l) (s := u) (n := minimalPeriod l.next u)
    (by rw [iterate_minimalPeriod]; exact hu)
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp [offTime] at hj; omega
    · exact h
  have hjp : IsPeriodicPt (nextOff k l) j u :=
    (iterate_offTime u j).symm.trans (by rw [hj]; exact iterate_minimalPeriod)
  rw [← hj]
  exact (offTime_strictMono u).monotone (hjp.minimalPeriod_le hj0)

/-- The trace of a closed leaf is computed from any piece off `k` on it. -/
theorem trace_transport_eq_offTime {K : Type*} [Field K] (c : E → K) (hc : ∀ e, c e ≠ 0)
    {k : E} {a u : (E × Bool) × ℤ} (ha : a ∈ l.closed) (hu : u.1.1 ≠ k) (h : SameLeaf l a u)
    (n : ℕ) :
    Matrix.trace (l.transport c a (minimalPeriod l.next a) ^ n) =
      Matrix.trace (pathMatrix Γ (aLeftStep Γ c) (aRightStep Γ c)
        ((List.range (offTime l k u (minimalPeriod (nextOff k l) u) + 1)).map
          fun i => (l.next^[i] u).1) ^ n) := by
  obtain ⟨-, hper⟩ := (mem_closed_iff l a).1 ha
  have hup := h.mem_periodicPts hper
  rw [trace_transport_eq l c (fun d _ => hc d.1) ha, offTime_minimalPeriod hu hup]
  obtain ⟨m, hm⟩ := h.exists_iterate_of_periodic hper
  obtain ⟨P, hP, -, hmin, hr⟩ := exists_period l hup
  rw [← trace_loopMatrix_of_isRotated Γ _ _ (r' := l.route u)
    ⟨m, by rw [← hm, route_iterate l hper]⟩, hr, hmin, loopMatrix]
  congr 3
  rw [List.range_succ (n := P + 1), List.map_append]
  unfold orbit
  congr 1
  rw [List.range_succ_eq_map]
  simp [hP]

omit [Fintype E] in
/-- A leaf with a diagonal piece corresponds to such a leaf of the same kind. -/
theorem exists_match {k : E} (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℤ} (ha : l.IsSwitch a) :
    ∃ u : (E × Bool) × ℤ, u.1.1 ≠ k ∧ SameLeaf l a u ∧
      ∃ a', (flipPoint k l).IsSwitch a' ∧ SameLeaf (flipPoint k l) a' (shiftPiece k l u) ∧
        (a' ∈ periodicPts (flipPoint k l).next ↔ a ∈ periodicPts l.next) := by
  obtain ⟨u, hu, hau⟩ := exists_sameLeaf_off (l := l) hk a
  obtain ⟨a', ha', hau'⟩ := (hasSwitch_shift hk hu).2 ⟨a, ha, hau⟩
  refine ⟨u, hu, hau, a', ha', hau', ?_⟩
  constructor
  · intro hp
    exact hau.symm.mem_periodicPts ((mem_periodicPts_shift hk hu).1 (hau'.mem_periodicPts hp))
  · intro hp
    exact hau'.symm.mem_periodicPts ((mem_periodicPts_shift hk hu).2 (hau.mem_periodicPts hp))

omit [Fintype E] in
/-- Every leaf with a diagonal piece in the flipped chart comes from such a leaf. -/
theorem exists_match' {k : E} (hk : ¬ Γ.IsLoop k) {a' : (E × Bool) × ℤ}
    (ha' : (flipPoint k l).IsSwitch a') :
    ∃ u : (E × Bool) × ℤ, u.1.1 ≠ k ∧ SameLeaf (flipPoint k l) a' (shiftPiece k l u) ∧
      ∃ a, l.IsSwitch a ∧ SameLeaf l a u ∧
        (a ∈ periodicPts l.next ↔ a' ∈ periodicPts (flipPoint k l).next) := by
  obtain ⟨v, hv, hav⟩ := exists_sameLeaf_off (l := flipPoint k l) (not_isLoop_flip Γ k hk) a'
  obtain ⟨u, rfl⟩ := shiftPiece_surjective (k := k) (l := l) v
  have hu : u.1.1 ≠ k := hv
  obtain ⟨a, ha, hau⟩ := (hasSwitch_shift hk hu).1 ⟨a', ha', hav⟩
  refine ⟨u, hu, hav, a, ha, hau, ?_⟩
  constructor
  · intro hp
    exact hav.symm.mem_periodicPts ((mem_periodicPts_shift hk hu).2 (hau.mem_periodicPts hp))
  · intro hp
    exact hau.symm.mem_periodicPts ((mem_periodicPts_shift hk hu).1 (hav.mem_periodicPts hp))

/-- The first diagonal pieces are on leaves that do not return. -/
theorem notMem_periodicPts_of_mem_initial {a} (ha : a ∈ l.initial) :
    a ∉ periodicPts l.next := by
  rintro ⟨P, hP, hp⟩
  exact iterate_ne_of_mem_initial l ha hP hp.eq.symm

/-- A leaf that does not return and has a diagonal piece has a first one. -/
theorem exists_mem_initial {s} (hs : l.IsSwitch s) (hp : s ∉ periodicPts l.next) :
    ∃ t ∈ l.initial, SameLeaf l t s := by
  rcases mem_closed_or_exists_initial l hs with h | ⟨t, ht, T, e⟩
  · exact absurd ((mem_closed_iff l s).1 h).2 hp
  · exact ⟨t, ht, e ▸ sameLeaf_iterate T t⟩

/-- Two first diagonal pieces on one leaf are equal. -/
theorem eq_of_mem_initial {a b} (ha : a ∈ l.initial) (hb : b ∈ l.initial) (h : SameLeaf l a b) :
    a = b := by
  obtain ⟨hsa, hqa⟩ := (mem_initial_iff l a).1 ha
  obtain ⟨hsb, hqb⟩ := (mem_initial_iff l b).1 hb
  rcases h.exists_iterate with ⟨_ | n, e⟩ | ⟨_ | n, e⟩
  · exact e
  · refine absurd ?_ (hqb n)
    rw [← e, next_iterate_rev, isSwitch_rev]
    exact hsa
  · exact e.symm
  · refine absurd ?_ (hqa n)
    rw [← e, next_iterate_rev, isSwitch_rev]
    exact hsb

/-- The names of two leaves that join two holes are equal exactly when the leaves are equal up to
the direction. -/
theorem arcName_eq_iff {a b} (ha : a ∈ l.initial) (hb : b ∈ l.initial) :
    s(a, l.rev (l.lastSwitch a)) = s(b, l.rev (l.lastSwitch b)) ↔
      SameLeaf l a b ∨ SameLeaf l a (l.rev b) := by
  obtain ⟨hτ, -, hττ⟩ := rev_lastSwitch_mem_initial l hb
  have hlast : SameLeaf l (l.rev (l.lastSwitch b)) (l.rev b) :=
    (sameLeaf_iterate (l := l) (l.lastTime b) b).symm.rev
  constructor
  · intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨0, 0, rfl⟩
    · exact Or.inr hlast
  · rintro (h | h)
    · rw [eq_of_mem_initial ha hb h]
    · rw [eq_of_mem_initial ha hτ (h.trans hlast.symm), hττ]
      exact Sym2.eq_swap

omit [Fintype E] in
/-- A run without diagonal pieces has the transport of one corner. -/
theorem exists_transport_eq_aCorner {K : Type*} [Field K] (c : E → K) (n : ℕ) :
    ∀ v, (∀ i < n, ¬ l.IsSwitch (l.next^[i] v)) → ∃ x, l.transport c v n = aCorner x := by
  induction n with
  | zero =>
    intro v _
    exact ⟨0, by rw [transport_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [aCorner]⟩
  | succ n ih =>
    intro v h
    obtain ⟨x, hx⟩ := ih v fun i hi => h i (by omega)
    refine ⟨x + cornerTerm Γ c (l.next^[n] v), ?_⟩
    rw [transport_succ, hx, stepMatrix, if_neg (h n (by omega)), one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [aCorner, Matrix.mul_apply, Fin.sum_univ_two]

/-- The `λ`-length of a leaf is read from any window with windings at both of its ends. -/
theorem arc_eq_window {K : Type*} [Field K] (c : E → K) {a u : (E × Bool) × ℤ} {N : ℕ}
    (ha : a ∈ l.initial) (h : SameLeaf l a u) (hu : ¬ l.IsSwitch u) (hqu : Quiet l (l.rev u))
    (hw : ¬ l.IsSwitch (l.next^[N] u)) (hqw : Quiet l (l.next^[N] u)) :
    (l.transport c a (l.lastTime a) * aCross c (l.lastSwitch a).1.1) 0 1 =
      l.transport c u N 0 1 := by
  obtain ⟨hsa, hqa⟩ := (mem_initial_iff l a).1 ha
  obtain ⟨hsl, hql⟩ := lastTime_spec l ha
  obtain ⟨p, hp⟩ := exists_iterate_of_quiet_rev hsa hu hqu h
  have hlast : l.next^[l.lastTime a + (p + 1)] u = l.lastSwitch a := by
    rw [iterate_add_apply, hp]
    rfl
  have hN : l.lastTime a + (p + 1) < N := by
    by_contra hN
    obtain ⟨_ | d, hd⟩ := Nat.exists_eq_add_of_le (not_lt.1 hN)
    · rw [hd, Nat.add_zero] at hlast
      exact hw (hlast ▸ hsl)
    · rw [hd, Nat.add_comm N, iterate_add_apply] at hlast
      exact hqw d (hlast ▸ hsl)
  obtain ⟨m, rfl⟩ : ∃ m, N = p + 1 + (l.lastTime a + (1 + m)) :=
    ⟨N - (l.lastTime a + (p + 1)) - 1, by omega⟩
  obtain ⟨x, hx⟩ := exists_transport_eq_aCorner (l := l) c (p + 1) u fun i hi hsw => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hi
    refine hqa d ?_
    rw [← hp, hd, show i + d + 1 = d + 1 + i by omega, iterate_add_apply l.next (d + 1) i u,
      next_iterate_rev,
      isSwitch_rev]
    exact hsw
  obtain ⟨y, hy⟩ := exists_transport_eq_aCorner (l := l) c m (l.next (l.lastSwitch a))
    fun i _ hsw => hql i (by rw [iterate_succ_apply]; exact hsw)
  have hstep : l.transport c (l.lastSwitch a) 1 =
      aCross c (l.lastSwitch a).1.1 * aCorner (cornerTerm Γ c (l.lastSwitch a)) := by
    rw [transport_succ, transport_zero, one_mul, iterate_zero, id, stepMatrix, if_pos hsl]
  have hT : l.next^[l.lastTime a] a = l.lastSwitch a := rfl
  rw [transport_add c (p + 1), hp, transport_add c (l.lastTime a), hT, transport_add c 1,
    iterate_one, hx, hy, hstep]
  have hc : aCorner (cornerTerm Γ c (l.lastSwitch a)) * aCorner y =
      aCorner (cornerTerm Γ c (l.lastSwitch a) + y) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [aCorner, Matrix.mul_apply, Fin.sum_univ_two]
  rw [mul_assoc (aCross c _), hc, ← mul_assoc (l.transport c a _), ← mul_assoc,
    winding_apply_zero_one]

/-- The function of the curves under the flip of an edge that is not a loop. -/
theorem curveValue_flip_of_not_isLoop {K : Type*} [Field K] {k : E} (hk : ¬ Γ.IsLoop k) (a : E → K)
    (ha : ∀ e, a e ≠ 0) (hak : aFlip Γ k a k ≠ 0) :
    (flipPoint k l).curveValue (aFlip Γ k a) = l.curveValue a := by
  classical
  have hne : ∀ d : E × Bool, d.1 ≠ k → aFlip Γ k a d.1 = a d.1 := aFlip_fst_of_ne Γ k a
  have ha' : ∀ e, aFlip Γ k a e ≠ 0 := by
    intro e
    by_cases he : e = k
    · rwa [he]
    · rw [hne (e, false) he]
      exact ha e
  let R : (E × Bool) × ℤ → (E × Bool) × ℤ → Prop := fun b b' =>
    ∃ u : (E × Bool) × ℤ, u.1.1 ≠ k ∧ SameLeaf l b u ∧
      SameLeaf (flipPoint k l) b' (shiftPiece k l u)
  unfold XTropicalPoint.curveValue
  congr 1
  · refine prod_image_pair_congr R ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨hsw, hper⟩ := (mem_closed_iff l b).1 hb
      obtain ⟨u, hu, hbu, b', hb', hbu', hiff⟩ := exists_match hk hsw
      exact ⟨b', (mem_closed_iff _ b').2 ⟨hb', hiff.2 hper⟩, u, hu, hbu, hbu'⟩
    · intro b' hb'
      obtain ⟨hsw, hper⟩ := (mem_closed_iff _ b').1 hb'
      obtain ⟨u, hu, hbu', b, hb, hbu, hiff⟩ := exists_match' hk hsw
      exact ⟨b, (mem_closed_iff l b).2 ⟨hb, hiff.2 hper⟩, u, hu, hbu, hbu'⟩
    · intro b hb c hc b' hb' c' hc' ⟨u, hu, hbu, hbu'⟩ ⟨v, hv, hcv, hcv'⟩
      have pb := ((mem_closed_iff l b).1 hb).2
      have pc := ((mem_closed_iff l c).1 hc).2
      have pb' := ((mem_closed_iff _ b').1 hb').2
      have pc' := ((mem_closed_iff _ c').1 hc').2
      rw [hbu.routeClass_eq pb, hcv.routeClass_eq pc, hbu'.routeClass_eq pb',
        hcv'.routeClass_eq pc', routeClass_route_eq_iff l (hbu.mem_periodicPts pb)
          (hcv.mem_periodicPts pc), routeClass_route_eq_iff _ (hbu'.mem_periodicPts pb')
          (hcv'.mem_periodicPts pc'), rev_shiftPiece k l hk v hv,
        parallel_shift hk hu hv, parallel_shift hk hu (show (l.rev v).1.1 ≠ k from hv)]
    · intro b hb b' hb' ⟨u, hu, hbu, hbu'⟩
      rw [mult_eq_ncard hb hbu, mult_eq_ncard hb' hbu', companions_shift hk hu,
        Set.ncard_image_of_injective _ shiftPiece_injective,
        trace_transport_eq_offTime a ha hb hu hbu,
        trace_transport_eq_offTime (aFlip Γ k a) ha' (u := shiftPiece k l u) hb' hu hbu',
        minimalPeriod_shift hk hu, pathMatrix_shift hk a ha hak hu]
  · refine prod_image_pair_congr R ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨u, hu, hbu, s, hs, hsu, hiff⟩ := exists_match hk ((mem_initial_iff l b).1 hb).1
      obtain ⟨b', hb', hb's⟩ :=
        exists_mem_initial hs fun h => notMem_periodicPts_of_mem_initial hb (hiff.1 h)
      exact ⟨b', hb', u, hu, hbu, hb's.trans hsu⟩
    · intro b' hb'
      obtain ⟨u, hu, hbu', s, hs, hsu, hiff⟩ := exists_match' hk ((mem_initial_iff _ b').1 hb').1
      obtain ⟨b, hb, hbs⟩ :=
        exists_mem_initial hs fun h => notMem_periodicPts_of_mem_initial hb' (hiff.1 h)
      exact ⟨b, hb, u, hu, hbs.trans hsu, hbu'⟩
    · intro b hb c hc b' hb' c' hc' ⟨u, hu, hbu, hbu'⟩ ⟨v, hv, hcv, hcv'⟩
      have e1 : ∀ {l' : XTropicalPoint Γ} {x y z w}, SameLeaf l' x z → SameLeaf l' y w →
          (SameLeaf l' x y ↔ SameLeaf l' z w) := fun hx hy =>
        ⟨fun h => (hx.symm.trans h).trans hy, fun h => (hx.trans h).trans hy.symm⟩
      have e2 : ∀ {x y z w}, SameLeaf (flipPoint k l) x z → SameLeaf (flipPoint k l) y w →
          (SameLeaf (flipPoint k l) x y ↔ SameLeaf (flipPoint k l) z w) := fun hx hy =>
        ⟨fun h => (hx.symm.trans h).trans hy, fun h => (hx.trans h).trans hy.symm⟩
      rw [arcName_eq_iff hb hc, arcName_eq_iff hb' hc', e1 hbu hcv, e1 hbu hcv.rev,
        e2 hbu' hcv', e2 hbu' hcv'.rev, rev_shiftPiece k l hk v hv, sameLeaf_shift hk hu hv,
        sameLeaf_shift hk hu (show (l.rev v).1.1 ≠ k from hv)]
    · intro b hb b' hb' ⟨u, hu, hbu, hbu'⟩
      obtain ⟨hsb, hqb⟩ := (mem_initial_iff l b).1 hb
      obtain ⟨hsl, hql⟩ := lastTime_spec l hb
      -- pieces off `k` inside the windings at the two ends
      obtain ⟨x, hx, hqx, hxb⟩ : ∃ x : (E × Bool) × ℤ,
          x.1.1 ≠ k ∧ Quiet l x ∧ SameLeaf l x (l.rev b) := by
        by_cases h : b.1.1 = k
        · exact ⟨l.next (l.rev b), fst_next_ne hk (s := l.rev b) h,
            Quiet.iterate (show Quiet l (l.rev b) from hqb) 1, (sameLeaf_iterate 1 _).symm⟩
        · exact ⟨l.rev b, h, hqb, ⟨0, 0, rfl⟩⟩
      obtain ⟨y, hy, hqy, hyb⟩ : ∃ y : (E × Bool) × ℤ,
          y.1.1 ≠ k ∧ Quiet l y ∧ SameLeaf l y (l.lastSwitch b) := by
        by_cases h : (l.lastSwitch b).1.1 = k
        · exact ⟨l.next (l.lastSwitch b), fst_next_ne hk h,
            Quiet.iterate (show Quiet l (l.lastSwitch b) from hql) 1,
            (sameLeaf_iterate 1 _).symm⟩
        · exact ⟨l.lastSwitch b, h, hql, ⟨0, 0, rfl⟩⟩
      -- one pass further: the piece is not diagonal, before and after the flip
      have further : ∀ (x : (E × Bool) × ℤ), x.1.1 ≠ k → Quiet l x →
          (nextOff k l x).1.1 ≠ k ∧ Quiet l (nextOff k l x) ∧ ¬ l.IsSwitch (nextOff k l x) ∧
            ¬ (flipPoint k l).IsSwitch (shiftPiece k l (nextOff k l x)) ∧
            SameLeaf l (nextOff k l x) x := by
        intro x hx hq
        have key : ∀ {Δ : TrivalentRibbonGraph E} (m : XTropicalPoint Δ) z, Quiet m z →
            ¬ m.IsSwitch (nextOff k m z) := by
          intro Δ m z hz
          rw [nextOff_eq_iterate]
          obtain ⟨q, hq⟩ : ∃ q, step m k z = q + 1 :=
            ⟨step m k z - 1, by unfold step; split_ifs <;> rfl⟩
          rw [hq]
          exact hz q
        refine ⟨fst_nextOff_ne hk x, ?_, key l x hq, ?_, ?_⟩
        · rw [nextOff_eq_iterate]
          exact hq.iterate _
        · rw [← (pass_shiftPiece k l hk x hx).2.1]
          exact key _ _ ((quiet_shift hk hx).2 hq)
        · rw [nextOff_eq_iterate]
          exact (sameLeaf_iterate _ x).symm
      obtain ⟨hp, hqp, hsp, hsp', hpx⟩ := further x hx hqx
      obtain ⟨hw, hqw, hsw, hsw', hwy⟩ := further y hy hqy
      set p := l.rev (nextOff k l x) with hp_def
      set w := nextOff k l y
      have hrp : l.rev p = nextOff k l x := rev_rev l _
      have hbp : SameLeaf l b p := by
        have h1 := (hpx.trans hxb).rev
        rw [rev_rev] at h1
        exact h1.symm
      have hbw : SameLeaf l b w :=
        (sameLeaf_iterate (l.lastTime b) b).trans (hyb.symm.trans hwy.symm)
      have hsp0 : ¬ l.IsSwitch p := fun h => hsp ((isSwitch_rev l _).1 h)
      -- the piece `w` comes after the piece `p`
      obtain ⟨i, hi⟩ := exists_iterate_of_quiet_rev hsb hsp0 (hrp ▸ hqp) hbp
      obtain ⟨N, hN⟩ : ∃ N, l.next^[N] p = w := by
        rcases (hbp.symm.trans hbw).exists_iterate with h | ⟨n, hn⟩
        · exact h
        · exact absurd ((show l.next^[i + n + 1] w = b by
            rw [show i + n + 1 = i + 1 + n by omega, iterate_add_apply, hn, hi]) ▸ hsb)
            (hqw (i + n))
      obtain ⟨j, rfl⟩ := exists_offTime_eq (k := k) (l := l) (s := p) (n := N) (hN ▸ hw)
      rw [iterate_offTime] at hN
      have hj : (nextOff k (flipPoint k l))^[j] (shiftPiece k l p) = shiftPiece k l w := by
        rw [nextOff_iterate_shiftPiece hk (show p.1.1 ≠ k from hp), hN]
      have hrp' : (flipPoint k l).rev (shiftPiece k l p) = shiftPiece k l (l.rev p) :=
        rev_shiftPiece k l hk p hp
      have hsp0' : ¬ (flipPoint k l).IsSwitch (shiftPiece k l p) := fun h => hsp' <| by
        rw [← hrp, ← hrp']
        exact (isSwitch_rev _ _).2 h
      have hbp' : SameLeaf (flipPoint k l) b' (shiftPiece k l p) :=
        hbu'.trans ((sameLeaf_shift hk hu (show p.1.1 ≠ k from hp)).2 (hbu.symm.trans hbp))
      rw [arc_eq_window a hb hbp hsp0 (hrp ▸ hqp) (N := offTime l k p j)
          (by rw [iterate_offTime, hN]; exact hsw) (by rw [iterate_offTime, hN]; exact hqw),
        arc_eq_window (aFlip Γ k a) hb' hbp' hsp0'
          (by rw [hrp', hrp]; exact (quiet_shift hk hp).2 hqp)
          (N := offTime (flipPoint k l) k (shiftPiece k l p) j)
          (by rw [iterate_offTime, hj]; exact hsw')
          (by rw [iterate_offTime, hj]; exact (quiet_shift hk hw).2 hqw)]
      have hM := pathMatrix_shift (l := l) hk a ha hak (show p.1.1 ≠ k from hp) j
      rw [pathMatrix_leaf _ _ _ _ (fun i _ => ha' _), pathMatrix_leaf _ _ _ _ (fun i _ => ha _),
        iterate_offTime, iterate_offTime, hj, hN] at hM
      have frame : ∀ {Δ : TrivalentRibbonGraph E} (m : XTropicalPoint Δ) (c : E → K) v,
          ¬ m.IsSwitch v → turnFrame m c v = if v.2 < 0 then 1 else aCross c v.1.1 := by
        intro Δ m c v hv
        unfold turnFrame
        by_cases h : v.2 < 0 <;> simp [h, hv]
      have hsign : (shiftPiece k l p).2 < 0 ↔ p.2 < 0 := by
        have flip_sign : ∀ {Δ : TrivalentRibbonGraph E} (m : XTropicalPoint Δ) v,
            ¬ m.IsSwitch v → ((m.rev v).2 < 0 ↔ ¬ v.2 < 0) := by
          intro Δ m v hv
          simp only [XTropicalPoint.IsSwitch] at hv
          simp only [XTropicalPoint.rev]
          omega
        have h1 := flip_sign _ _ hsp0'
        rw [hrp', hrp, sign_shift hk hp hqp, ← hrp, flip_sign l p hsp0] at h1
        exact (not_iff_not.1 h1).symm
      have ep : turnFrame (flipPoint k l) (aFlip Γ k a) (shiftPiece k l p) = turnFrame l a p := by
        rw [frame _ _ _ hsp0', frame _ _ _ hsp0]
        refine if_congr hsign rfl ?_
        simp only [aCross, show (shiftPiece k l p).1 = p.1 from rfl, hne p.1 hp]
      have ew : turnFrame (flipPoint k l) (aFlip Γ k a) (shiftPiece k l w) = turnFrame l a w := by
        rw [frame _ _ _ hsw', frame _ _ _ hsw]
        refine if_congr (sign_shift hk hw hqw) rfl ?_
        simp only [aCross, show (shiftPiece k l w).1 = w.1 from rfl, hne w.1 hw]
      rw [ep, ew] at hM
      have h2 := congrArg (fun M => turnFrame l a p * M * turnFrame l a w) hM
      simp only [← mul_assoc, turnFrame_mul_self l a (ha p.1.1), one_mul] at h2
      simp only [mul_assoc, turnFrame_mul_self l a (ha w.1.1), mul_one] at h2
      rw [h2]

/-- **The function of the curves under a flip.** In the flipped chart and at the flipped
coordinates the curves of a point have the same function. At a loop nothing changes. -/
theorem curveValue_flip {K : Type*} [Field K] (k : E) (l : XTropicalPoint Γ) (a : E → K)
    (ha : ∀ e, a e ≠ 0) (hak : aFlip Γ k a k ≠ 0) :
    (flipPoint k l).curveValue (aFlip Γ k a) = l.curveValue a := by
  by_cases hk : Γ.IsLoop k
  · have key : ∀ Δ : TrivalentRibbonGraph E, Δ = Γ → ∀ x : E → ℤ,
        (XTropicalPoint.ofCoord x : XTropicalPoint Δ).curveValue a =
          (XTropicalPoint.ofCoord x : XTropicalPoint Γ).curveValue a := by
      rintro Δ rfl x
      rfl
    rw [flipPoint, show aFlip Γ k a = a from if_pos hk,
      show tropXFlip Γ k l.coord = l.coord from if_pos hk, key (Γ.flip k) (if_pos hk)]
    rfl
  · exact curveValue_flip_of_not_isLoop hk a ha hak

end ConjectureProofs.FGDuality.IXFlip
