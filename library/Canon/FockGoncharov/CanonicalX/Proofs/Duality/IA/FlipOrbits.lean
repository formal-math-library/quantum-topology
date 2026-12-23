import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.FlipMatrices
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.StrandClasses

/-!
# Closed curves before and after a flip

Following the strands of an `A`-point while skipping the flipped edge gives the same closed
curves in both charts.

## Main results

* `orbit_eq_flatMap`: a curve is made up of passages.
* `mult_flipped`, `routeClass_flipped_eq_iff`: multiplicities and classes agree in the two charts.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section FlipOrbit

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ) (k : E)

/-- The strands of the curve through the strand `s` from `s` up to the strand `nextOff l k s`,
which is not included: `s` alone, or `s` and the strand along `k` that follows it. -/
def passStrands (s : (E × Bool) × ℕ) : List ((E × Bool) × ℕ) :=
  if (l.next s).1.1 = k then [s, l.next s] else [s]

/-- The strand at which a curve next runs along an edge other than `k` is a
strand. -/
theorem nextOff_mem_strands {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    nextOff l k s ∈ l.strands := by
  unfold nextOff
  split_ifs
  · exact next_mem_strands l (next_mem_strands l hs)
  · exact next_mem_strands l hs

/-- For an edge `k` that is not a loop, the strand that follows a strand along `k` runs along
another edge. -/
theorem fst_next_ne (hk : ¬ Γ.IsLoop k) {s : (E × Bool) × ℕ} (hs : s.1.1 = k) :
    (l.next s).1.1 ≠ k := by
  unfold ATropicalPoint.next
  split_ifs
  · exact fst_left_ne Γ k hk s.1 hs
  · rw [right_apply]
    exact (fst_ne_of_fst_eq Γ k hk s.1 hs).2.2.1

/-- For an edge `k` that is not a loop, `nextOff` leads to a strand along another
edge. -/
theorem fst_nextOff_ne (hk : ¬ Γ.IsLoop k) (s : (E × Bool) × ℕ) : (nextOff l k s).1.1 ≠ k := by
  unfold nextOff
  split_ifs with h
  · exact fst_next_ne l k hk h
  · exact h

/-- The iterates of `nextOff` from a strand are strands. -/
theorem nextOff_iterate_mem_strands (n : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    (nextOff l k)^[n] s ∈ l.strands := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih (nextOff_mem_strands l k hs)

/-- For an edge `k` that is not a loop, the iterates of `nextOff` from a strand along
another edge run along other edges. -/
theorem fst_nextOff_iterate_ne (hk : ¬ Γ.IsLoop k) (n : ℕ) {s : (E × Bool) × ℕ}
    (hs : s.1.1 ≠ k) : ((nextOff l k)^[n] s).1.1 ≠ k := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact fst_nextOff_ne l k hk _

/-- A pass that does not run along `k`: if `j` steps of `nextOff` from the strand `b` are `n`
steps of its curve, with the strands of the passes, and the strand after these runs along another
edge, then `j + 1` steps of `nextOff` are `n + 1` steps of the curve, with the strands of the
passes. -/
theorem nextOff_iterate_succ_of_ne {b : (E × Bool) × ℕ} {j n : ℕ}
    (hj : (nextOff l k)^[j] b = l.next^[n] b)
    (hL : (List.range n).map (fun i => l.next^[i] b) =
      (List.range j).flatMap fun i => passStrands l k ((nextOff l k)^[i] b))
    (h : (l.next^[n + 1] b).1.1 ≠ k) :
    (nextOff l k)^[j + 1] b = l.next^[n + 1] b ∧
      (List.range (n + 1)).map (fun i => l.next^[i] b) =
        (List.range (j + 1)).flatMap fun i => passStrands l k ((nextOff l k)^[i] b) := by
  rw [Function.iterate_succ_apply'] at h
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply', hj, nextOff, if_neg h, Function.iterate_succ_apply']
  · rw [List.range_succ, List.range_succ, List.map_append, List.flatMap_append, hL,
      List.flatMap_singleton, hj, passStrands, if_neg h]
    rfl

/-- A pass that runs along `k`: if `j` steps of `nextOff` from the strand `b` are `n` steps of
its curve, with the strands of the passes, and the strand after these runs along `k`, then
`j + 1` steps of `nextOff` are `n + 2` steps of the curve, with the strands of the passes. -/
theorem nextOff_iterate_succ_of_eq {b : (E × Bool) × ℕ} {j n : ℕ}
    (hj : (nextOff l k)^[j] b = l.next^[n] b)
    (hL : (List.range n).map (fun i => l.next^[i] b) =
      (List.range j).flatMap fun i => passStrands l k ((nextOff l k)^[i] b))
    (h : (l.next^[n + 1] b).1.1 = k) :
    (nextOff l k)^[j + 1] b = l.next^[n + 2] b ∧
      (List.range (n + 2)).map (fun i => l.next^[i] b) =
        (List.range (j + 1)).flatMap fun i => passStrands l k ((nextOff l k)^[i] b) := by
  rw [Function.iterate_succ_apply'] at h
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply', hj, nextOff, if_pos h, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  · rw [List.range_succ, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.flatMap_append, hL, List.flatMap_singleton, hj, passStrands, if_pos h,
      List.append_assoc]
    simp [Function.iterate_succ_apply']

/-- The strand reached from a strand `b` by `j` steps of `nextOff` lies on the curve of `b`, at
least `j` steps after `b`, and the strands of the curve before it are the strands of the `j`
passes. -/
theorem exists_next_iterate_eq_nextOff_iterate (j : ℕ) (b : (E × Bool) × ℕ) :
    ∃ n, j ≤ n ∧ (nextOff l k)^[j] b = l.next^[n] b ∧
      (List.range n).map (fun i => l.next^[i] b) =
        (List.range j).flatMap fun i => passStrands l k ((nextOff l k)^[i] b) := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨n, hjn, hj, hL⟩ := ih
    by_cases h : (l.next^[n + 1] b).1.1 = k
    · exact ⟨n + 2, by omega, nextOff_iterate_succ_of_eq l k hj hL h⟩
    · exact ⟨n + 1, by omega, nextOff_iterate_succ_of_ne l k hj hL h⟩

/-- For an edge `k` that is not a loop, a strand off `k` on the curve of a strand `b` off `k` is
reached from `b` by steps of `nextOff`, and the strands of the curve before it are the strands of
the passes. -/
theorem exists_nextOff_iterate_eq_next_iterate (hk : ¬ Γ.IsLoop k) {b : (E × Bool) × ℕ}
    (hb : b.1.1 ≠ k) (n : ℕ) (hn : (l.next^[n] b).1.1 ≠ k) :
    ∃ j, (nextOff l k)^[j] b = l.next^[n] b ∧
      (List.range n).map (fun i => l.next^[i] b) =
        (List.range j).flatMap fun i => passStrands l k ((nextOff l k)^[i] b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact ⟨0, rfl, rfl⟩
    by_cases h : (l.next^[n] b).1.1 = k
    · rcases n with _ | n
      · exact absurd h hb
      have h' : (l.next^[n] b).1.1 ≠ k := fun h' =>
        fst_next_ne l k hk h' (Function.iterate_succ_apply' l.next n b ▸ h)
      obtain ⟨j, hj, hL⟩ := ih n (by omega) h'
      exact ⟨j + 1, nextOff_iterate_succ_of_eq l k hj hL h⟩
    · obtain ⟨j, hj, hL⟩ := ih n (by omega) h
      exact ⟨j + 1, nextOff_iterate_succ_of_ne l k hj hL hn⟩

/-- **The curve of a strand, cut at its strands off the edge `k`.** For an edge `k`
that is not a loop and a strand `a` along another edge, the strands of the curve of `a`, once
around, are the strands of its passes: the pass from `a`, the pass from `nextOff l k a`, and so
on, until `nextOff` returns to `a` for the first time. -/
theorem orbit_eq_flatMap (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands)
    (hak : a.1.1 ≠ k) :
    0 < Function.minimalPeriod (nextOff l k) a ∧
      (List.range (l.route a).length).map (fun i => l.next^[i] a) =
        (List.range (Function.minimalPeriod (nextOff l k) a)).flatMap
          fun i => passStrands l k ((nextOff l k)^[i] a) := by
  obtain ⟨P, hP, hret, hmin⟩ := exists_period l ha
  have hlen : (l.route a).length = P + 1 := by
    rw [route_eq_map l hP hret hmin, List.length_map, List.length_range]
  obtain ⟨j, hj, hL⟩ := exists_nextOff_iterate_eq_next_iterate l k hk hak (P + 1)
    (by rw [hret]; exact hak)
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp [List.range_succ] at hL
    · exact h
  have hper : Function.IsPeriodicPt (nextOff l k) j a := hj.trans hret
  obtain ⟨n, hmn, hn, hL'⟩ :=
    exists_next_iterate_eq_nextOff_iterate l k (Function.minimalPeriod (nextOff l k) a) a
  have hm0 := hper.minimalPeriod_pos hj0
  have hpre : (List.range n).map (fun i => l.next^[i] a) <+:
      (List.range (P + 1)).map (fun i => l.next^[i] a) := by
    rw [hL, hL']
    refine List.IsPrefix.flatMap ?_ _
    rw [← Nat.min_eq_left (hper.minimalPeriod_le hj0), ← List.take_range]
    exact List.take_prefix _ _
  have hnP : n ≤ P + 1 := by simpa using hpre.length_le
  have hna : l.next^[n] a = a := hn.symm.trans Function.iterate_minimalPeriod
  have hnP' : n = P + 1 := by
    by_contra hne
    exact hmin (n - 1) (by omega) (by rw [show n - 1 + 1 = n by omega]; exact hna)
  exact ⟨hm0, by rw [hlen, ← hnP', hL']⟩

/-- The oriented edges of the strands of a pass begin with the edge of its first strand, and the
path of the pass is these edges followed by the edge of the strand at which the pass ends. -/
theorem exists_passDarts_eq (s : (E × Bool) × ℕ) :
    ∃ t : List (E × Bool), (passStrands l k s).map Prod.fst = s.1 :: t ∧
      passDarts l k s = s.1 :: (t ++ [(nextOff l k s).1]) := by
  unfold passStrands passDarts nextOff
  split_ifs
  · exact ⟨[(l.next s).1], rfl, rfl⟩
  · exact ⟨[], rfl, rfl⟩

/-- The matrix of the path along the first `m` passes from the strands `g 0`, `g 1`, … is the
product of the matrices of these passes. -/
theorem pathMatrix_flatMap_passStrands {K : Type*} [Field K]
    (stepL stepR : E × Bool → Matrix (Fin 2) (Fin 2) K) (a : (E × Bool) × ℕ) (m : ℕ) :
    pathMatrix Γ stepL stepR
        (((List.range m).flatMap fun i =>
          (passStrands l k ((nextOff l k)^[i] a)).map Prod.fst) ++ [((nextOff l k)^[m] a).1]) =
      ((List.range m).map fun i =>
        pathMatrix Γ stepL stepR (passDarts l k ((nextOff l k)^[i] a))).prod := by
  induction m with
  | zero => simp [pathMatrix]
  | succ m ih =>
    obtain ⟨t, h1, h2⟩ := exists_passDarts_eq l k ((nextOff l k)^[m] a)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, ← ih, h1, h2,
      Function.iterate_succ_apply', List.append_assoc, List.cons_append,
      pathMatrix_append]

/-- The number of oriented edges of the closed path of a strand is a period of the strand. -/
theorem next_iterate_length_route {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) :
    l.next^[(l.route a).length] a = a ∧ 0 < (l.route a).length ∧
      l.route a = (List.range (l.route a).length).map fun i => (l.next^[i] a).1 := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l ha
  have hr := route_eq_map l hP h hmin
  have hlen : (l.route a).length = P + 1 := by rw [hr]; simp
  rw [hlen]
  exact ⟨h, Nat.succ_pos P, hr⟩

/-- **The monodromy around a curve is the product of the monodromies of its
passes.** -/
theorem loopMatrix_route_eq_prod {K : Type*} [Field K] (hk : ¬ Γ.IsLoop k)
    {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) (hak : a.1.1 ≠ k)
    (stepL stepR : E × Bool → Matrix (Fin 2) (Fin 2) K) :
    loopMatrix Γ stepL stepR (l.route a) =
      ((List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
        pathMatrix Γ stepL stepR (passDarts l k ((nextOff l k)^[i] a))).prod := by
  obtain ⟨-, hpos, hr⟩ := next_iterate_length_route l ha
  obtain ⟨-, hflat⟩ := orbit_eq_flatMap l k hk ha hak
  have hmap : l.route a = ((List.range (Function.minimalPeriod (nextOff l k) a)).flatMap
      fun i => (passStrands l k ((nextOff l k)^[i] a)).map Prod.fst) := by
    rw [← List.map_flatMap, ← hflat, List.map_map]
    exact hr
  have htake : (l.route a).take 1 = [a.1] := by
    rw [hr]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hn, List.range_succ_eq_map]
    rfl
  rw [loopMatrix, htake, ← pathMatrix_flatMap_passStrands, Function.iterate_minimalPeriod,
    ← hmap]

/-- The product of a function once around the curve of a strand off `k` is the
product over its passes of the values at the strands of each pass. -/
theorem orbitProd_eq_prod {M : Type*} [CommMonoid M] (φ : (E × Bool) × ℕ → M)
    (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) :
    orbitProd l φ a =
      ((List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
        ((passStrands l k ((nextOff l k)^[i] a)).map φ).prod).prod := by
  obtain ⟨-, hflat⟩ := orbit_eq_flatMap l k hk ha hak
  have h : orbitProd l φ a
      = (((List.range (l.route a).length).map fun i => l.next^[i] a).map φ).prod := by
    rw [List.map_map]
    rfl
  rw [h, hflat, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  rfl

/-- A strand off `k` on the curve of a strand `a` off `k` is met from `a` by
`nextOff`. -/
theorem exists_nextOff_iterate_eq (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands)
    (hak : a.1.1 ≠ k) (i : ℕ) (hi : (l.next^[i] a).1.1 ≠ k) :
    ∃ j, (nextOff l k)^[j] a = l.next^[i] a := by
  obtain ⟨hper, hpos, -⟩ := next_iterate_length_route l ha
  obtain ⟨-, hflat⟩ := orbit_eq_flatMap l k hk ha hak
  have hmod : l.next^[i % (l.route a).length] a = l.next^[i] a :=
    Function.IsPeriodicPt.iterate_mod_apply hper i
  have hmem : l.next^[i] a ∈ (List.range (l.route a).length).map fun i => l.next^[i] a :=
    List.mem_map.2 ⟨i % (l.route a).length, List.mem_range.2 (Nat.mod_lt _ hpos), hmod⟩
  rw [hflat, List.mem_flatMap] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  refine ⟨j, ?_⟩
  unfold passStrands at hj
  split_ifs at hj with hnk
  · rcases List.mem_pair.1 hj with h | h
    · exact h.symm
    · exact absurd (h ▸ hnk) hi
  · exact (List.mem_singleton.1 hj).symm

/-- A strand met from a strand `a` by `nextOff` lies on the curve of `a`. -/
theorem exists_next_iterate_eq (j : ℕ) (a : (E × Bool) × ℕ) :
    ∃ i, l.next^[i] a = (nextOff l k)^[j] a := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨i, hi⟩ := ih
    rw [Function.iterate_succ_apply', ← hi]
    unfold nextOff
    split_ifs
    · exact ⟨i + 2, by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']⟩
    · exact ⟨i + 1, by rw [Function.iterate_succ_apply']⟩

end FlipOrbit

section FlipSame

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ) (k : E)

/-- In the flipped chart `nextOff` leads from a strand off `k` to the same strands
as before the flip. -/
theorem nextOff_flipped_iterate (hk : ¬ Γ.IsLoop k) (n : ℕ) {a : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) :
    (nextOff (flipped l k) k)^[n] a = (nextOff l k)^[n] a := by
  have _ := ha
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (flipPass_passDarts_of_fst_ne l k hk (fst_nextOff_iterate_ne l k hk n hak)).2

/-- In the flipped chart `nextOff` returns to a strand off `k` after the same
number of steps as before the flip. -/
theorem minimalPeriod_nextOff_flipped (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) :
    Function.minimalPeriod (nextOff (flipped l k) k) a =
      Function.minimalPeriod (nextOff l k) a := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [nextOff_flipped_iterate l k hk n ha hak]

/-- The reverse of a strand off `k` is the same strand in the flipped chart. -/
theorem srev_flipped {a : (E × Bool) × ℕ} (hak : a.1.1 ≠ k) :
    srev (flipped l k) a = srev l a := by
  unfold srev
  rw [width_flipped l k a.1 hak]

omit [Fintype E] [DecidableEq E] in
/-- A turn at the end of an oriented edge `d` leads to one of the two ends other than
`otherEnd d` at the vertex where `d` arrives. -/
theorem turn_eq_rot_otherEnd (Γ : TrivalentRibbonGraph E) {d x : E × Bool}
    (hx : x = Γ.left d ∨ x = Γ.right d) :
    x = Γ.rot (otherEnd d) ∨ x = Γ.rot (Γ.rot (otherEnd d)) := by
  rcases hx with rfl | rfl
  · right
    have h := (left_eq_iff Γ d (Γ.left d)).1 rfl
    rw [← h, Γ.rot_rot_rot]
  · left
    exact right_apply Γ d

omit [Fintype E] [DecidableEq E] in
/-- An end of an edge that is not a loop is not reached from an end of the edge by turning
around its vertex. -/
theorem ne_rot_of_fst_eq (Γ : TrivalentRibbonGraph E) (k : E) (h : ¬ Γ.IsLoop k)
    {x y : E × Bool} (hx : x.1 = k) (hy : y.1 = k) :
    y ≠ Γ.rot x ∧ y ≠ Γ.rot (Γ.rot x) := by
  obtain ⟨e, b⟩ := x
  obtain ⟨e', b'⟩ := y
  obtain rfl : e = k := hx
  obtain rfl : e' = e := hy
  obtain ⟨-, ⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8⟩⟩ := ends_ne Γ e' h
  cases b <;> cases b'
  · exact ⟨a1, a2⟩
  · exact ⟨a5, a6⟩
  · exact ⟨a3, a4⟩
  · exact ⟨a7, a8⟩

omit [Fintype E] [DecidableEq E] in
/-- The ends other than `u` at the vertex of an end `u` of an edge that is not a loop are
different from the ends other than `otherEnd u` at the other vertex of the edge. -/
theorem rot_ne_rot_otherEnd (Γ : TrivalentRibbonGraph E) (k : E) (h : ¬ Γ.IsLoop k)
    (u : E × Bool) (hu : u.1 = k) :
    Γ.rot u ≠ Γ.rot (otherEnd u) ∧ Γ.rot u ≠ Γ.rot (Γ.rot (otherEnd u)) ∧
      Γ.rot (Γ.rot u) ≠ Γ.rot (otherEnd u) ∧
      Γ.rot (Γ.rot u) ≠ Γ.rot (Γ.rot (otherEnd u)) := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  obtain ⟨⟨-, h2, h3, h4, h5, -⟩, -, -⟩ := ends_ne Γ e h
  cases b
  · exact ⟨h2, h3, h4, h5⟩
  · exact ⟨h2.symm, h4.symm, h3.symm, h5.symm⟩

/-- The strand that follows a strand runs along the oriented edge reached by a left or a right
turn. -/
theorem fst_next_eq_left_or_right (s : (E × Bool) × ℕ) :
    (l.next s).1 = Γ.left s.1 ∨ (l.next s).1 = Γ.right s.1 := by
  unfold ATropicalPoint.next
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two strands whose curves run along the same oriented edges at every step keep their
distance all along their curves. -/
theorem snd_iterate_sub_of_fst_iterate_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : ∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) (i : ℕ) :
    ((l.next^[i] u).2 : ℤ) - (l.next^[i] v).2 = (u.2 : ℤ) - v.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := h (i + 1)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h1 ⊢
    rw [← ih]
    exact snd_next_sub_snd_next l (iterate_mem_strands l i hu) (iterate_mem_strands l i hv)
      (h i) h1

/-- Two strands whose curves run along the same oriented edges at every step return to
themselves together. -/
theorem iterate_eq_self_of_fst_iterate_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : ∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) {n : ℕ}
    (hn : l.next^[n] u = u) : l.next^[n] v = v := by
  have h0 : u.1 = v.1 := h 0
  have h1 := h n
  have h2 := snd_iterate_sub_of_fst_iterate_eq l hu hv h n
  rw [hn] at h1 h2
  exact Prod.ext (h1.symm.trans h0) (by omega)

/-- Two strands whose curves run along the same oriented edges at every step have the same
closed path. -/
theorem route_eq_of_fst_iterate_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : ∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) :
    l.route u = l.route v := by
  obtain ⟨P, hP, hret, hmin⟩ := exists_period l hu
  have hret' : l.next^[P + 1] v = v := iterate_eq_self_of_fst_iterate_eq l hu hv h hret
  have hmin' : ∀ j < P, l.next^[j + 1] v ≠ v := fun j hj hjv =>
    hmin j hj (iterate_eq_self_of_fst_iterate_eq l hv hu (fun i => (h i).symm) hjv)
  rw [route_eq_map l hP hret hmin, route_eq_map l hP hret' hmin']
  exact List.map_congr_left fun i _ => h i

/-- The strand at which a curve next runs along an edge other than `k` is the first or the
second strand after the given one. -/
theorem nextOff_eq_iterate (s : (E × Bool) × ℕ) :
    nextOff l k s = l.next^[if (l.next s).1.1 = k then 2 else 1] s := by
  unfold nextOff
  split_ifs <;> rfl

/-- Two strands whose curves run along the same oriented edges at every step are led by
`nextOff` to two such strands. -/
theorem fst_iterate_nextOff_eq {u v : (E × Bool) × ℕ}
    (h : ∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) (i : ℕ) :
    (l.next^[i] (nextOff l k u)).1 = (l.next^[i] (nextOff l k v)).1 := by
  have h1 : (l.next u).1 = (l.next v).1 := h 1
  rw [nextOff_eq_iterate, nextOff_eq_iterate, ← h1, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply]
  exact h _

/-- Two strands whose curves run along the same oriented edges at every step are led by the
iterates of `nextOff` along the same oriented edges. -/
theorem fst_nextOff_iterate_eq_of_fst_iterate_eq (j : ℕ) :
    ∀ {u v : (E × Bool) × ℕ}, (∀ i, (l.next^[i] u).1 = (l.next^[i] v).1) →
      ((nextOff l k)^[j] u).1 = ((nextOff l k)^[j] v).1 := by
  induction j with
  | zero => exact fun h => h 0
  | succ j ih =>
    intro u v h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (fst_iterate_nextOff_eq l k h)

/-- For an edge `k` that is not a loop, let two strands run along one oriented edge, and let
the strands at which their curves next run along an edge other than `k` run along one oriented
edge. Then the strands that follow the two strands run both along `k`, or both along other
edges. -/
theorem fst_next_eq_iff_of_fst_nextOff_eq (hk : ¬ Γ.IsLoop k) {u v : (E × Bool) × ℕ}
    (h0 : u.1 = v.1) (h1 : (nextOff l k u).1 = (nextOff l k v).1) :
    (l.next u).1.1 = k ↔ (l.next v).1.1 = k := by
  have key : ∀ {u v : (E × Bool) × ℕ}, u.1 = v.1 → (nextOff l k u).1 = (nextOff l k v).1 →
      (l.next u).1.1 = k → (l.next v).1.1 = k := by
    intro u v h0 h1 hu
    by_contra hv
    have e1 : nextOff l k u = l.next (l.next u) := if_pos hu
    have e2 : nextOff l k v = l.next v := if_neg hv
    rw [e1, e2] at h1
    have t1 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l u)
    have t2 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l v)
    have t3 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l (l.next u))
    rw [← h0] at t2
    rw [h1] at t3
    obtain ⟨n1, n2, n3, n4⟩ := rot_ne_rot_otherEnd Γ k hk (l.next u).1 hu
    rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2
    · exact hv (by rw [t2, ← t1]; exact hu)
    · have hy : (l.next v).1 = Γ.rot (l.next u).1 := by rw [t2, ← t1]
      rcases t3 with t3 | t3
      · exact n1 (hy.symm.trans t3)
      · exact n2 (hy.symm.trans t3)
    · have hy : (l.next v).1 = Γ.rot (Γ.rot (l.next u).1) := by
        rw [t1, Γ.rot_rot_rot, t2]
      rcases t3 with t3 | t3
      · exact n3 (hy.symm.trans t3)
      · exact n4 (hy.symm.trans t3)
    · exact hv (by rw [t2, ← t1]; exact hu)
  exact ⟨key h0 h1, key h0.symm h1.symm⟩

/-- For an edge `k` that is not a loop, two strands along one oriented edge that are both
followed by strands along `k` are followed by strands along the same oriented edge. -/
theorem fst_next_eq_of_fst_eq (hk : ¬ Γ.IsLoop k) {u v : (E × Bool) × ℕ} (h0 : u.1 = v.1)
    (hu : (l.next u).1.1 = k) (hv : (l.next v).1.1 = k) : (l.next u).1 = (l.next v).1 := by
  have t1 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l u)
  have t2 := turn_eq_rot_otherEnd Γ (fst_next_eq_left_or_right l v)
  rw [← h0] at t2
  rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2
  · rw [t1, t2]
  · exact absurd (by rw [t2, t1]) (ne_rot_of_fst_eq Γ k hk hu hv).1
  · exact absurd (by rw [t1, t2]) (ne_rot_of_fst_eq Γ k hk hv hu).1
  · rw [t1, t2]

/-- For an edge `k` that is not a loop, two strands along edges other than `k` that are led by
the iterates of `nextOff` along the same oriented edges run along the same oriented edges at
every step of their curves. -/
theorem fst_iterate_eq_of_fst_nextOff_iterate_eq (hk : ¬ Γ.IsLoop k) (i : ℕ) :
    ∀ {u v : (E × Bool) × ℕ},
      (∀ j, ((nextOff l k)^[j] u).1 = ((nextOff l k)^[j] v).1) →
        (l.next^[i] u).1 = (l.next^[i] v).1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u v h
    have h0 : u.1 = v.1 := h 0
    have h1 : (nextOff l k u).1 = (nextOff l k v).1 := h 1
    have hQ : ∀ j, ((nextOff l k)^[j] (nextOff l k u)).1 =
        ((nextOff l k)^[j] (nextOff l k v)).1 := fun j => h (j + 1)
    have hiff := fst_next_eq_iff_of_fst_nextOff_eq l k hk h0 h1
    rcases i with _ | i
    · exact h0
    by_cases hc : (l.next u).1.1 = k
    · have hc' : (l.next v).1.1 = k := hiff.1 hc
      have e1 : nextOff l k u = l.next (l.next u) := if_pos hc
      have e2 : nextOff l k v = l.next (l.next v) := if_pos hc'
      rcases i with _ | i
      · exact fst_next_eq_of_fst_eq l k hk h0 hc hc'
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Function.iterate_succ_apply, Function.iterate_succ_apply, ← e1, ← e2]
        exact ih i (by omega) hQ
    · have hc' : ¬ (l.next v).1.1 = k := fun e => hc (hiff.2 e)
      have e1 : nextOff l k u = l.next u := if_neg hc
      have e2 : nextOff l k v = l.next v := if_neg hc'
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← e1, ← e2]
      exact ih i (by omega) hQ

/-- **Parallel strands are parallel in the flipped chart.** For an edge `k` that is
not a loop and two strands along other edges, the closed paths of the two strands are the same
before the flip exactly when they are the same after it. -/
theorem route_flipped_eq_iff (hk : ¬ Γ.IsLoop k) {a b : (E × Bool) × ℕ} (ha : a ∈ l.strands)
    (hak : a.1.1 ≠ k) (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k) :
    (flipped l k).route a = (flipped l k).route b ↔ l.route a = l.route b := by
  have ha' : a ∈ (flipped l k).strands := (mem_strands_flipped l k a hak).2 ha
  have hb' : b ∈ (flipped l k).strands := (mem_strands_flipped l k b hbk).2 hb
  have hk' : ¬ (Γ.flip k).IsLoop k := not_isLoop_flip Γ k hk
  constructor
  · intro h
    refine route_eq_of_fst_iterate_eq l ha hb fun i =>
      fst_iterate_eq_of_fst_nextOff_iterate_eq l k hk i fun j => ?_
    rw [← nextOff_flipped_iterate l k hk j ha hak, ← nextOff_flipped_iterate l k hk j hb hbk]
    exact fst_nextOff_iterate_eq_of_fst_iterate_eq (flipped l k) k j
      (fst_iterate_eq_of_route_eq (flipped l k) ha' hb' h)
  · intro h
    refine route_eq_of_fst_iterate_eq (flipped l k) ha' hb' fun i =>
      fst_iterate_eq_of_fst_nextOff_iterate_eq (flipped l k) k hk' i fun j => ?_
    rw [nextOff_flipped_iterate l k hk j ha hak, nextOff_flipped_iterate l k hk j hb hbk]
    exact fst_nextOff_iterate_eq_of_fst_iterate_eq l k j (fst_iterate_eq_of_route_eq l ha hb h)

/-- The number of curves parallel to the curve of a strand off `k` is the same in
the flipped chart. -/
theorem mult_flipped (hk : ¬ Γ.IsLoop k) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands)
    (hak : a.1.1 ≠ k) : (flipped l k).mult a = l.mult a := by
  have ha' : a ∈ (flipped l k).strands := (mem_strands_flipped l k a hak).2 ha
  unfold ATropicalPoint.mult
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ht', hr⟩
    have htk : t.1.1 ≠ k := by
      rw [fst_eq_of_route_eq (flipped l k) ht' ha' hr]
      exact hak
    have ht : t ∈ l.strands := (mem_strands_flipped l k t htk).1 ht'
    exact ⟨ht, (route_flipped_eq_iff l k hk ht htk ha hak).1 hr⟩
  · rintro ⟨ht, hr⟩
    have htk : t.1.1 ≠ k := by
      rw [fst_eq_of_route_eq l ht ha hr]
      exact hak
    exact ⟨(mem_strands_flipped l k t htk).2 ht, (route_flipped_eq_iff l k hk ht htk ha hak).2 hr⟩

/-- The closed paths of the strands of one curve have the same class. -/
theorem routeClass_route_iterate (n : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    routeClass (l.route (l.next^[n] s)) = routeClass (l.route s) := by
  rw [route_iterate l n hs, routeClass_eq_iff]
  exact Or.inl (List.IsRotated.symm ⟨n, rfl⟩)

/-- The closed path of a strand run in the opposite direction has the class of the closed path
of the strand. -/
theorem routeClass_route_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    routeClass (l.route (srev l s)) = routeClass (l.route s) := by
  rw [routeClass_eq_iff, ← route_srev l hs]
  exact Or.inr ⟨1, rfl⟩

/-- The closed paths of the strands met from a strand by `nextOff` have the class of the closed
path of the strand. -/
theorem routeClass_route_nextOff_iterate (j : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    routeClass (l.route ((nextOff l k)^[j] s)) = routeClass (l.route s) := by
  obtain ⟨i, hi⟩ := exists_next_iterate_eq l k j s
  rw [← hi, routeClass_route_iterate l i hs]

/-- If the closed path of a strand `a` off `k` is that of a strand `b` off `k`, read from
another oriented edge, then `nextOff` leads from `a` to a strand with the closed path of `b`. -/
theorem exists_route_nextOff_iterate_eq (hk : ¬ Γ.IsLoop k) {a b : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k)
    (h : l.route a ~r l.route b) : ∃ j, l.route ((nextOff l k)^[j] a) = l.route b := by
  obtain ⟨n, hn⟩ := h
  rw [← route_iterate l n ha] at hn
  have hi : (l.next^[n] a).1.1 ≠ k := by
    rw [fst_eq_of_route_eq l (iterate_mem_strands l n ha) hb hn]
    exact hbk
  obtain ⟨j, hj⟩ := exists_nextOff_iterate_eq l k hk ha hak n hi
  exact ⟨j, by rw [hj, hn]⟩

/-- Two strands off `k` lie on parallel curves, in either direction, exactly when
`nextOff` leads from the first to a strand with the closed path of the second or of its
reverse. -/
theorem routeClass_eq_iff_nextOff (hk : ¬ Γ.IsLoop k) {a b : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k) :
    routeClass (l.route a) = routeClass (l.route b) ↔
      (∃ j, l.route ((nextOff l k)^[j] a) = l.route b) ∨
        ∃ j, l.route ((nextOff l k)^[j] a) = l.route (srev l b) := by
  have hsb : srev l b ∈ l.strands := srev_mem_strands l hb
  have hsbk : (srev l b).1.1 ≠ k := hbk
  constructor
  · intro h
    rcases (routeClass_eq_iff _ _).1 h with h | h
    · exact Or.inl (exists_route_nextOff_iterate_eq l k hk ha hak hb hbk h)
    · rw [← route_srev l hb] at h
      exact Or.inr (exists_route_nextOff_iterate_eq l k hk ha hak hsb hsbk
        (h.trans (List.IsRotated.symm ⟨1, rfl⟩)))
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · rw [← hj, routeClass_route_nextOff_iterate l k j ha]
    · rw [← routeClass_route_srev l hb, ← hj, routeClass_route_nextOff_iterate l k j ha]

/-- **The classes of parallel curves are the same in the flipped chart.** -/
theorem routeClass_flipped_eq_iff (hk : ¬ Γ.IsLoop k) {a b : (E × Bool) × ℕ}
    (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) (hb : b ∈ l.strands) (hbk : b.1.1 ≠ k) :
    routeClass ((flipped l k).route a) = routeClass ((flipped l k).route b) ↔
      routeClass (l.route a) = routeClass (l.route b) := by
  have hsbk : (srev l b).1.1 ≠ k := hbk
  have key : ∀ (j : ℕ) {c : (E × Bool) × ℕ}, c ∈ l.strands → c.1.1 ≠ k →
      ((flipped l k).route ((nextOff l k)^[j] a) = (flipped l k).route c ↔
        l.route ((nextOff l k)^[j] a) = l.route c) := fun j _ hc hck =>
    route_flipped_eq_iff l k hk (nextOff_iterate_mem_strands l k j ha)
      (fst_nextOff_iterate_ne l k hk j hak) hc hck
  rw [routeClass_eq_iff_nextOff (flipped l k) k (not_isLoop_flip Γ k hk)
      ((mem_strands_flipped l k a hak).2 ha) hak ((mem_strands_flipped l k b hbk).2 hb) hbk,
    routeClass_eq_iff_nextOff l k hk ha hak hb hbk, srev_flipped l k hbk]
  simp only [nextOff_flipped_iterate l k hk _ ha hak, key _ hb hbk,
    key _ (srev_mem_strands l hb) hsbk]

/-- Every curve has a strand along an edge other than `k`, when `k` is not a
loop. -/
theorem exists_routeClass_eq_of_mem (hk : ¬ Γ.IsLoop k) {s : (E × Bool) × ℕ}
    (hs : s ∈ l.strands) :
    ∃ a ∈ l.strands, a.1.1 ≠ k ∧ routeClass (l.route a) = routeClass (l.route s) :=
  ⟨nextOff l k s, nextOff_mem_strands l k hs, fst_nextOff_ne l k hk s,
    routeClass_route_nextOff_iterate l k 1 hs⟩

end FlipSame

end ConjectureProofs.FGDuality.IA
