import Canon.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.CombinatorialMap.Trivalent
import Mathlib.Data.List.Iterate
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The visits of a plaquette at the vertices of a trivalent map

The curve of a plaquette of a plaquette system comes to a vertex across the middle of an edge,
runs through the two hexagons of the vertex, changing sheets at corners, and leaves across the
middle of an edge. Such a piece is a visit. An entry point is a point of the curve on the middle
of an edge, seen from the hexagon that the curve enters.

Since a curve runs along each edge at most once, a visit leaves by another dart than it came by,
a vertex is visited at most once, and the edges between successive visits are distinct.

## Main definitions

* `CombinatorialMapB.PlaquetteSystem.visitPoints`: the points at which a visit enters a hexagon.
* `CombinatorialMapB.PlaquetteSystem.nextEntry`: the entry point of the next visit.
* `CombinatorialMapB.PlaquetteSystem.exitPoint`: the point at which a visit leaves its vertex.
* `CombinatorialMapB.PlaquetteSystem.visitCount`: the number of visits of a plaquette.
-/

namespace CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}
  {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The point on the other side of the point on the other side of a point is the point. -/
theorem joinPoint_joinPoint : ∀ x : Γ.SidePoint mid corner, joinPoint (joinPoint x) = x
  | ⟨d, true, top, i⟩ => by simp [joinPoint]
  | ⟨d, false, top, i⟩ => by
    simp only [joinPoint]
    refine Sigma.ext (Γ.flip_flip d) ?_
    have key : ∀ (d' : D) (hd : d' = d) (j : Fin (Γ.sidePoints mid corner d' false top)),
        (j : ℕ) = i → HEq (⟨false, top, j⟩ : Σ c : Bool, Σ top : Bool,
          Fin (Γ.sidePoints mid corner d' c top))
          (⟨false, top, i⟩ : Σ c : Bool, Σ top : Bool,
            Fin (Γ.sidePoints mid corner d c top)) := by
      rintro d' rfl j hj
      rw [Fin.ext hj]
    refine key _ (Γ.flip_flip d) _ ?_
    simp only [Fin.val_cast, Fin.val_rev]
    have hm : mid (Γ.edge (Γ.flip d)) top = mid (Γ.edge d) top := by rw [Γ.edge_flip_apply]
    have hi := i.isLt
    simp only [sidePoints, cond_false] at hi ⊢
    omega

/-- The other side of a point is a middle exactly when the point is one. -/
theorem joinPoint_side : ∀ x : Γ.SidePoint mid corner, (joinPoint x).2.1 = x.2.1
  | ⟨_, true, _, _⟩ => rfl
  | ⟨_, false, _, _⟩ => rfl

/-- Across the middle of an edge the dart is flipped. -/
theorem joinPoint_dart_of_mid :
    ∀ {x : Γ.SidePoint mid corner}, x.2.1 = false → (joinPoint x).1 = Γ.flip x.1
  | ⟨_, true, _, _⟩, h => by simp at h
  | ⟨_, false, _, _⟩, _ => rfl

/-- Across a corner the dart stays. -/
theorem joinPoint_dart_of_corner :
    ∀ {x : Γ.SidePoint mid corner}, x.2.1 = true → (joinPoint x).1 = x.1
  | ⟨_, true, _, _⟩, _ => rfl
  | ⟨_, false, _, _⟩, h => by simp at h

/-- The chord from `x` to `y` turns `legsPassed x y` times. -/
theorem IsTrivalent.rot_pow_legsPassed [DecidableEq D] (hΓ : Γ.IsTrivalent)
    {x y : Γ.SidePoint mid corner} (hv : Γ.vert y.1 = Γ.vert x.1) :
    (Γ.rot ^ legsPassed x y) x.1 = y.1 := by
  unfold legsPassed
  split_ifs with h1 h2 h3
  · rw [show (3 : ℕ) = 1 + (1 + 1) by rfl]
    simp only [pow_add, pow_one, Equiv.Perm.mul_apply]
    rw [hΓ.rot_rot_rot, h1]
  · simpa using h1
  · simpa using h3
  · rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with e | e | e
    · exact absurd e.symm h1
    · exact absurd e.symm h3
    · rw [e, pow_two, Equiv.Perm.mul_apply]

namespace PlaquetteSystem

variable [DecidableEq D] {P : Type*} (L : Γ.PlaquetteSystem P)

/-- Passing to the next point is injective. -/
theorem next_injective : Function.Injective L.next := by
  intro x y h
  have h1 := congrArg joinPoint h
  simp only [next, joinPoint_joinPoint] at h1
  exact L.chord.injective h1

/-- Every point comes back to itself along its curve. -/
theorem mem_periodicPts_next (x : Γ.SidePoint L.mid L.corner) :
    x ∈ Function.periodicPts L.next :=
  L.next_injective.mem_periodicPts x

/-- The period of a point is positive. -/
theorem minimalPeriod_next_pos (x : Γ.SidePoint L.mid L.corner) :
    0 < Function.minimalPeriod L.next x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (L.mem_periodicPts_next x)

/-- The points of a loop are the iterates of its start. -/
theorem mem_loop_iff {p : P} {x : Γ.SidePoint L.mid L.corner} :
    x ∈ L.loop p ↔ ∃ n, L.next^[n] (L.start p) = x := by
  simp only [loop, List.mem_iterate]
  constructor
  · rintro ⟨n, _, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, Nat.mod_lt n (L.minimalPeriod_next_pos _),
      (Function.iterate_mod_minimalPeriod_eq).symm⟩

/-- The start is on the loop. -/
theorem start_mem_loop (p : P) : L.start p ∈ L.loop p :=
  L.mem_loop_iff.2 ⟨0, rfl⟩

/-- A loop is closed under passing to a later point. -/
theorem iterate_mem_loop {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (n : ℕ) :
    L.next^[n] x ∈ L.loop p := by
  obtain ⟨m, rfl⟩ := L.mem_loop_iff.1 hx
  exact L.mem_loop_iff.2 ⟨n + m, Function.iterate_add_apply _ _ _ _⟩

/-- Two entry points of one loop on one edge are equal. -/
theorem eq_of_edge_eq {p : P} {x y : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hy : y ∈ L.loop p) (hx0 : x.2.1 = false) (hy0 : y.2.1 = false)
    (h : Γ.edge x.1 = Γ.edge y.1) : x = y := by
  obtain ⟨m, rfl⟩ := L.mem_loop_iff.1 hx
  obtain ⟨n, rfl⟩ := L.mem_loop_iff.1 hy
  exact L.once p m n hx0 hy0 h

/-- The number of hexagons that a visit runs through. -/
noncomputable def visitLength (x : Γ.SidePoint L.mid L.corner) : ℕ :=
  sInf {r | 0 < r ∧ (L.next^[r] x).2.1 = false}

/-- The entry point of the next visit. -/
noncomputable def nextEntry (x : Γ.SidePoint L.mid L.corner) : Γ.SidePoint L.mid L.corner :=
  L.next^[L.visitLength x] x

/-- The point at which the visit that starts at `x` leaves its vertex. -/
noncomputable def exitPoint (x : Γ.SidePoint L.mid L.corner) : Γ.SidePoint L.mid L.corner :=
  L.chord (L.next^[L.visitLength x - 1] x)

/-- The points at which the visit that starts at `x` enters a hexagon. -/
noncomputable def visitPoints (x : Γ.SidePoint L.mid L.corner) :
    List (Γ.SidePoint L.mid L.corner) :=
  List.iterate L.next x (L.visitLength x)

/-- A visit has positive length and ends on the middle of an edge. -/
theorem visitLength_spec {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    0 < L.visitLength x ∧ (L.nextEntry x).2.1 = false :=
  Nat.sInf_mem (s := {r | 0 < r ∧ (L.next^[r] x).2.1 = false})
    ⟨_, L.minimalPeriod_next_pos x, by rw [Function.iterate_minimalPeriod]; exact hx⟩

/-- A visit meets no middle of an edge on its way. -/
theorem side_iterate_of_lt {x : Γ.SidePoint L.mid L.corner} {i : ℕ} (h0 : 0 < i)
    (h : i < L.visitLength x) : (L.next^[i] x).2.1 = true := by
  cases hc : (L.next^[i] x).2.1
  · exact absurd ⟨h0, hc⟩ (Nat.notMem_of_lt_sInf h)
  · rfl

/-- The first hexagon of the next visit lies across the exit point. -/
theorem joinPoint_exitPoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    joinPoint (L.exitPoint x) = L.nextEntry x := by
  obtain ⟨h0, -⟩ := L.visitLength_spec hx
  obtain ⟨k, hk⟩ : ∃ k, L.visitLength x = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  rw [nextEntry, exitPoint, hk, Function.iterate_succ_apply']
  rfl

/-- The exit point is on the middle of an edge. -/
theorem exitPoint_side {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    (L.exitPoint x).2.1 = false := by
  rw [← joinPoint_side, L.joinPoint_exitPoint hx]
  exact (L.visitLength_spec hx).2

/-- The next visit enters at the other end of the edge of the exit. -/
theorem nextEntry_dart {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    (L.nextEntry x).1 = Γ.flip (L.exitPoint x).1 := by
  rw [← L.joinPoint_exitPoint hx, joinPoint_dart_of_mid (L.exitPoint_side hx)]

/-- The exit and the next entry lie on one edge. -/
theorem edge_nextEntry {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    Γ.edge (L.nextEntry x).1 = Γ.edge (L.exitPoint x).1 := by
  rw [L.nextEntry_dart hx, Γ.edge_flip_apply]

/-- The points of a visit lie at one vertex. -/
theorem vert_iterate_of_lt {x : Γ.SidePoint L.mid L.corner} :
    ∀ {i : ℕ}, i < L.visitLength x → Γ.vert (L.next^[i] x).1 = Γ.vert x.1
  | 0, _ => rfl
  | i + 1, h => by
    have hc : (L.chord (L.next^[i] x)).2.1 = true := by
      rw [← joinPoint_side]
      have h1 := L.side_iterate_of_lt i.succ_pos h
      rwa [Function.iterate_succ_apply'] at h1
    rw [Function.iterate_succ_apply', next, joinPoint_dart_of_corner hc, L.chord_vert,
      vert_iterate_of_lt (i := i) (by omega)]

/-- The points of a visit lie at the vertex of its entry point. -/
theorem vert_of_mem_visitPoints {x y : Γ.SidePoint L.mid L.corner}
    (hy : y ∈ L.visitPoints x) : Γ.vert y.1 = Γ.vert x.1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1 hy
  exact L.vert_iterate_of_lt hi

/-- The exit point lies at the vertex of the visit. -/
theorem vert_exitPoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    Γ.vert (L.exitPoint x).1 = Γ.vert x.1 := by
  obtain ⟨h0, -⟩ := L.visitLength_spec hx
  rw [exitPoint, L.chord_vert, L.vert_iterate_of_lt (by omega)]

/-- The next entry point is on the loop. -/
theorem nextEntry_mem_loop {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) :
    L.nextEntry x ∈ L.loop p :=
  L.iterate_mem_loop hx _

/-- An entry dart is no exit dart of the same loop. -/
theorem dart_ne_exitPoint_dart {p : P} {x y : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hy : y ∈ L.loop p) (hx0 : x.2.1 = false) (hy0 : y.2.1 = false) :
    x.1 ≠ (L.exitPoint y).1 := by
  intro h
  have he : x = L.nextEntry y :=
    L.eq_of_edge_eq hx (L.nextEntry_mem_loop hy) hx0 (L.visitLength_spec hy0).2
      (by rw [L.edge_nextEntry hy0, h])
  rw [he, L.nextEntry_dart hy0] at h
  exact Γ.flip_ne _ h

/-- A visit is determined by the entry point of the next one. -/
theorem eq_of_nextEntry_eq {x y : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
    (hy : y.2.1 = false) (h : L.nextEntry x = L.nextEntry y) : x = y := by
  wlog hle : L.visitLength x ≤ L.visitLength y generalizing x y
  · exact (this hy hx h.symm (le_of_not_ge hle)).symm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [nextEntry, nextEntry, hk, Function.iterate_add_apply] at h
  have h' : x = L.next^[k] y := (L.next_injective.iterate _) h
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact h'
  · have hlt : k < L.visitLength y := by
      have := (L.visitLength_spec hx).1
      omega
    rw [h', L.side_iterate_of_lt hk0 hlt] at hx
    exact absurd hx (by simp)

/-- A trivalent vertex is visited at most once. -/
theorem eq_of_vert_eq (hΓ : Γ.IsTrivalent) {p : P} {x y : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hy : y ∈ L.loop p) (hx0 : x.2.1 = false) (hy0 : y.2.1 = false)
    (h : Γ.vert x.1 = Γ.vert y.1) : x = y := by
  by_contra hne
  refine hΓ.not_four_distinct (a := x.1) (b := y.1) (c := (L.exitPoint x).1)
    (d := (L.exitPoint y).1) h.symm (L.vert_exitPoint hx0)
    ((L.vert_exitPoint hy0).trans h.symm) ?_ (L.dart_ne_exitPoint_dart hx hx hx0 hx0)
    (L.dart_ne_exitPoint_dart hx hy hx0 hy0) (L.dart_ne_exitPoint_dart hy hx hy0 hx0)
    (L.dart_ne_exitPoint_dart hy hy hy0 hy0) ?_
  · exact fun e => hne (L.eq_of_edge_eq hx hy hx0 hy0 (congrArg Γ.edge e))
  · intro e
    refine hne (L.eq_of_nextEntry_eq hx0 hy0 (L.eq_of_edge_eq (L.nextEntry_mem_loop hx)
      (L.nextEntry_mem_loop hy) (L.visitLength_spec hx0).2 (L.visitLength_spec hy0).2 ?_))
    rw [L.edge_nextEntry hx0, L.edge_nextEntry hy0, e]

/-- The points between two middles of edges are those of the visits that start between them. -/
theorem exists_iterate_eq_flatMap_visitPoints :
    ∀ (n : ℕ) (x : Γ.SidePoint L.mid L.corner), x.2.1 = false → (L.next^[n] x).2.1 = false →
      ∃ m, L.nextEntry^[m] x = L.next^[n] x ∧
        List.iterate L.next x n = (List.iterate L.nextEntry x m).flatMap L.visitPoints := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, rfl, rfl⟩
    · have hle : L.visitLength x ≤ n := Nat.sInf_le ⟨hpos, hn⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨h0, h1⟩ := L.visitLength_spec hx
      have he : L.next^[k] (L.nextEntry x) = L.next^[n] x := by
        rw [nextEntry, ← Function.iterate_add_apply, hk, add_comm]
      obtain ⟨m, hm, hl⟩ := ih k (by omega) (L.nextEntry x) h1 (by rw [he]; exact hn)
      refine ⟨m + 1, by rw [Function.iterate_succ_apply, hm, he], ?_⟩
      rw [List.iterate, List.flatMap_cons, hk, List.iterate_add]
      exact congrArg (L.visitPoints x ++ ·) hl

/-- The number of visits of a plaquette. -/
noncomputable def visitCount (p : P) : ℕ :=
  Function.minimalPeriod L.nextEntry (L.start p)

/-- The entry point of visit number `i` of a plaquette, counted from its start. -/
noncomputable def entryPoint (p : P) (i : ℕ) : Γ.SidePoint L.mid L.corner :=
  L.nextEntry^[i] (L.start p)

/-- After all its visits a curve is back at its start. -/
theorem entryPoint_visitCount (p : P) : L.entryPoint p (L.visitCount p) = L.start p :=
  Function.iterate_minimalPeriod

/-- The points of a loop are distinct. -/
theorem nodup_loop (p : P) : (L.loop p).Nodup := by
  rw [loop, List.nodup_iff_injective_getElem]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  simp only [List.getElem_iterate] at h
  rw [List.length_iterate] at ha hb
  exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).1 h)

/-- The number of visits is positive, and a loop is the concatenation of its visits. -/
theorem visitCount_pos_and_loop_eq (p : P) : 0 < L.visitCount p ∧
    L.loop p = ((List.range (L.visitCount p)).map (L.entryPoint p)).flatMap L.visitPoints := by
  obtain ⟨m, hm, hl⟩ := L.exists_iterate_eq_flatMap_visitPoints
    (Function.minimalPeriod L.next (L.start p)) (L.start p) (L.start_mid p)
    (by rw [Function.iterate_minimalPeriod]; exact L.start_mid p)
  have hl' : L.loop p = (List.iterate L.nextEntry (L.start p) m).flatMap L.visitPoints := hl
  rw [Function.iterate_minimalPeriod] at hm
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero fun h => ?_
    have h' := L.start_mem_loop p
    rw [hl', h] at h'
    simp at h'
  have hper : Function.IsPeriodicPt L.nextEntry m (L.start p) := hm
  have hpos := hper.minimalPeriod_pos hm0
  have hle := hper.minimalPeriod_le hm0
  suffices heq : L.visitCount p = m by
    refine ⟨heq ▸ hm0, ?_⟩
    rw [heq, hl']
    exact congrArg (List.flatMap L.visitPoints) (List.range_map_iterate _ _ _).symm
  by_contra hne
  have hlt : L.visitCount p < m := lt_of_le_of_ne hle hne
  have hnd := hl' ▸ L.nodup_loop p
  rw [List.nodup_flatMap] at hnd
  have hdis := List.pairwise_iff_getElem.1 hnd.2 0 (L.visitCount p) (by simpa using hm0)
    (by simpa using hlt) hpos
  simp only [List.getElem_iterate, visitCount, Function.iterate_minimalPeriod,
    Function.onFun] at hdis
  have hmem : L.start p ∈ L.visitPoints (L.start p) :=
    List.mem_iterate.2 ⟨0, (L.visitLength_spec (L.start_mid p)).1, rfl⟩
  exact hdis (by simpa using hmem) (by simpa using hmem)

/-- A curve has at least one visit. -/
theorem visitCount_pos (p : P) : 0 < L.visitCount p :=
  (L.visitCount_pos_and_loop_eq p).1

/-- A loop is the concatenation of its visits. -/
theorem loop_eq_flatMap (p : P) :
    L.loop p = ((List.range (L.visitCount p)).map (L.entryPoint p)).flatMap L.visitPoints :=
  (L.visitCount_pos_and_loop_eq p).2

/-- Entry points are on the loop. -/
theorem entryPoint_mem_loop (p : P) : ∀ i, L.entryPoint p i ∈ L.loop p
  | 0 => L.start_mem_loop p
  | i + 1 => by
    rw [entryPoint, Function.iterate_succ_apply']
    exact L.nextEntry_mem_loop (entryPoint_mem_loop p i)

/-- Entry points are on middles of edges. -/
theorem entryPoint_side (p : P) : ∀ i, (L.entryPoint p i).2.1 = false
  | 0 => L.start_mid p
  | i + 1 => by
    rw [entryPoint, Function.iterate_succ_apply']
    exact (L.visitLength_spec (entryPoint_side p i)).2

/-- The entry point after visit number `i`. -/
theorem entryPoint_succ (p : P) (i : ℕ) :
    L.entryPoint p (i + 1) = L.nextEntry (L.entryPoint p i) :=
  Function.iterate_succ_apply' _ _ _

/-- The entry points of one round are distinct. -/
theorem entryPoint_injOn (p : P) {i j : ℕ} (hi : i < L.visitCount p) (hj : j < L.visitCount p)
    (h : L.entryPoint p i = L.entryPoint p j) : i = j :=
  (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h

/-- Every point of a loop belongs to one of its visits. -/
theorem exists_mem_visitPoints {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) :
    ∃ i < L.visitCount p, x ∈ L.visitPoints (L.entryPoint p i) := by
  rw [L.loop_eq_flatMap] at hx
  simpa using hx

/-- Every point of a loop on the middle of an edge is an entry point. -/
theorem exists_entryPoint_eq {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) : ∃ i < L.visitCount p, L.entryPoint p i = x := by
  obtain ⟨i, hi, hxi⟩ := L.exists_mem_visitPoints hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iterate.1 hxi
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact ⟨i, hi, rfl⟩
  · rw [L.side_iterate_of_lt hj0 hj] at hx0
    simp at hx0

/-- A dart at a visited vertex other than those of entry and exit is not on an edge of the
loop. -/
theorem edge_ne_of_dart_ne (hΓ : Γ.IsTrivalent) {p : P} {x y : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hy : y ∈ L.loop p) (hx0 : x.2.1 = false) (hy0 : y.2.1 = false) {d : D}
    (hd : Γ.vert d = Γ.vert x.1) (h1 : d ≠ x.1) (h2 : d ≠ (L.exitPoint x).1) :
    Γ.edge d ≠ Γ.edge y.1 := by
  intro h
  rcases (Γ.edge_eq_iff d y.1).1 h with e | e
  · exact h1 ((e.symm.trans (congrArg (fun z => z.1)
      (L.eq_of_vert_eq hΓ hy hx hy0 hx0 (by rw [e, hd])))))
  · obtain ⟨i, hi, rfl⟩ := L.exists_entryPoint_eq hy hy0
    obtain ⟨z, hz, hz0, hzy⟩ : ∃ z, z ∈ L.loop p ∧ z.2.1 = false ∧
        L.nextEntry z = L.entryPoint p i := by
      cases i with
      | zero =>
        refine ⟨_, L.entryPoint_mem_loop p (L.visitCount p - 1),
          L.entryPoint_side p (L.visitCount p - 1), ?_⟩
        rw [← L.entryPoint_succ, Nat.sub_add_cancel (L.visitCount_pos p),
          L.entryPoint_visitCount]
        rfl
      | succ i => exact ⟨_, L.entryPoint_mem_loop p i, L.entryPoint_side p i,
          (L.entryPoint_succ p i).symm⟩
    rw [← hzy, L.nextEntry_dart hz0] at e
    have hdz : d = (L.exitPoint z).1 := (Γ.flip.injective e).symm
    have hzx : z = x := L.eq_of_vert_eq hΓ hz hx hz0 hx0
      (by rw [← L.vert_exitPoint hz0, ← hdz, hd])
    exact h2 (by rw [hdz, hzx])

end PlaquetteSystem

end CombinatorialMapB
