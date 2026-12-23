import Canon.FockGoncharov.FacePath
import Mathlib.Data.List.Cycle
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Tests for face paths of ribbon graphs

The face paths are the lists of the iterates of the left turn on an oriented edge, over one full
period; each flag of a finite ribbon graph starts exactly one of them; they are the cyclic chains
of left turns without repetition, so reading one from another of its edges gives a face path; and
their oriented edges are the cycles of the left turn, which for a trivalent graph are the holes of
`FockGoncharov.TrivalentRibbonGraph.Hole`.  Examples: the segment (one face), the loop (two faces),
the theta graph in the plane (three faces of length two) and on the torus (one face of length
six).  Non-examples: the empty path, a path run twice, half of a face path, and a closed path that
turns right.
-/

namespace FockGoncharov

namespace FacePathSanity

open Function

variable {E : Type}

/-- The left turn, `a ↦ rot⁻¹ (otherEnd a)`: the oriented edge along which a path that
has run along `a` leaves when it turns left. -/
def leftTurn (rot : Equiv.Perm (E × Bool)) : Equiv.Perm (E × Bool) :=
  rot⁻¹ * otherEnd

theorem turn_iff (rot : Equiv.Perm (E × Bool)) (a b : E × Bool) :
    rot b = otherEnd a ↔ b = leftTurn rot a := by
  rw [leftTurn, Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]

/-- A list is a chain of left turns exactly when it lists the iterates of the left turn
on its first element. -/
theorem isChain_iff_iterate (rot : Equiv.Perm (E × Bool)) (d : E × Bool) (t : List (E × Bool)) :
    (d :: t).IsChain (fun a b => rot b = otherEnd a) ↔
      d :: t = (List.range (t.length + 1)).map fun i => (leftTurn rot)^[i] d := by
  induction t generalizing d with
  | nil => simp
  | cons b t ih =>
    have hr : (List.range (t.length + 1 + 1)).map (fun i => (leftTurn rot)^[i] d) =
        d :: (List.range (t.length + 1)).map (fun i => (leftTurn rot)^[i] (leftTurn rot d)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [List.isChain_cons_cons, ih, turn_iff, List.length_cons, hr, List.cons.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
    · rintro ⟨-, h⟩
      have hb : b = leftTurn rot d := by
        have h' := h
        rw [List.range_succ_eq_map, List.map_cons] at h'
        exact (List.cons.inj h').1
      subst hb
      exact ⟨rfl, h⟩

/-- Characterisation. The face paths are the lists `[d, L d, …, L^(m-1) d]` of the iterates of the
left turn `L` on an oriented edge `d`, where `m ≥ 1` is the least number with `L^m d = d`. -/
theorem isFacePath_iff (rot : Equiv.Perm (E × Bool)) (p : List (E × Bool)) :
    IsFacePath rot p ↔ ∃ d, 0 < minimalPeriod (leftTurn rot) d ∧
      p = (List.range (minimalPeriod (leftTurn rot) d)).map fun i => (leftTurn rot)^[i] d := by
  constructor
  · rintro ⟨hnd, d, hd, hc⟩
    obtain ⟨t, rfl⟩ : ∃ t, p = d :: t := by
      cases p with
      | nil => simp at hd
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hd
        exact ⟨t, by rw [hd]⟩
    rw [List.cons_append, isChain_iff_iterate, List.length_append, List.length_singleton,
      List.range_succ, List.map_append, List.map_singleton, ← List.cons_append] at hc
    have hlen : (d :: t).length = ((List.range (t.length + 1)).map
        fun i => (leftTurn rot)^[i] d).length := by simp
    obtain ⟨hp, hlast⟩ := List.append_inj hc hlen
    have hper : IsPeriodicPt (leftTurn rot) (t.length + 1) d := (List.singleton_inj.1 hlast).symm
    have hpos : 0 < minimalPeriod (leftTurn rot) d := hper.minimalPeriod_pos (Nat.succ_pos _)
    have hle : t.length + 1 ≤ minimalPeriod (leftTurn rot) d := by
      by_contra hlt
      rw [hp] at hnd
      have h0 := (List.nodup_map_iff_inj_on List.nodup_range).1 hnd
        (minimalPeriod (leftTurn rot) d) (List.mem_range.2 (not_le.1 hlt)) 0
        (List.mem_range.2 (Nat.succ_pos _)) (iterate_minimalPeriod (f := leftTurn rot) (x := d))
      exact hpos.ne' h0
    have hm : minimalPeriod (leftTurn rot) d = t.length + 1 :=
      Nat.le_antisymm (Nat.le_of_dvd (Nat.succ_pos _) hper.minimalPeriod_dvd) hle
    exact ⟨d, hpos, by rw [hm]; exact hp⟩
  · rintro ⟨d, hpos, rfl⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    refine ⟨(List.nodup_map_iff_inj_on List.nodup_range).2 fun i hi j hj h =>
      iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hj) h, d, ?_, ?_⟩
    · rw [hk, List.range_succ_eq_map]
      rfl
    · have hd : [d] = List.map (fun i => (leftTurn rot)^[i] d)
          [minimalPeriod (leftTurn rot) d] := by
        rw [List.map_singleton, iterate_minimalPeriod]
      rw [hd, ← List.map_append, ← List.range_succ, List.isChain_map, List.isChain_range_succ]
      intro i _
      rw [turn_iff, Nat.succ_eq_add_one, Function.iterate_succ_apply']

/-- Each flag of a finite ribbon graph determines a face path: exactly one face path starts at a
given oriented edge. -/
theorem existsUnique_isFacePath [Finite E] (rot : Equiv.Perm (E × Bool)) (d : E × Bool) :
    ∃! p, IsFacePath rot p ∧ p.head? = some d := by
  have hpos : 0 < minimalPeriod (leftTurn rot) d :=
    minimalPeriod_pos_of_mem_periodicPts ((leftTurn rot).injective.mem_periodicPts d)
  have hhead : ∀ d' : E × Bool, 0 < minimalPeriod (leftTurn rot) d' →
      ((List.range (minimalPeriod (leftTurn rot) d')).map
        fun i => (leftTurn rot)^[i] d').head? = some d' := by
    intro d' h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hk, List.range_succ_eq_map]
    rfl
  refine ⟨_, ⟨(isFacePath_iff rot _).2 ⟨d, hpos, rfl⟩, hhead d hpos⟩, ?_⟩
  rintro q ⟨hq, hqd⟩
  obtain ⟨d', hpos', rfl⟩ := (isFacePath_iff rot q).1 hq
  rw [hhead d' hpos', Option.some.injEq] at hqd
  rw [hqd]

/-- Characterisation. A face path is a non-empty list without repetition that is a chain of left
turns as a cycle, in the sense of Mathlib's cyclic lists. -/
theorem isFacePath_iff_cycle (rot : Equiv.Perm (E × Bool)) (p : List (E × Bool)) :
    IsFacePath rot p ↔ p ≠ [] ∧ p.Nodup ∧
      Cycle.Chain (fun a b => rot b = otherEnd a) (p : Cycle (E × Bool)) := by
  cases p with
  | nil => simp [IsFacePath]
  | cons a t =>
    rw [Cycle.chain_coe_cons]
    constructor
    · rintro ⟨hnd, d, hd, hc⟩
      rw [List.head?_cons, Option.some.injEq] at hd
      subst hd
      exact ⟨List.cons_ne_nil _ _, hnd, hc⟩
    · rintro ⟨-, hnd, hc⟩
      exact ⟨hnd, a, rfl, hc⟩

/-- Property. A face path read from another of its oriented edges is a face path. -/
theorem isFacePath_rotate {rot : Equiv.Perm (E × Bool)} {p : List (E × Bool)}
    (h : IsFacePath rot p) (n : ℕ) : IsFacePath rot (p.rotate n) := by
  rw [isFacePath_iff_cycle] at h ⊢
  refine ⟨fun h0 => h.1 (List.rotate_eq_nil_iff.1 h0), List.nodup_rotate.2 h.2.1, ?_⟩
  rw [show ((p.rotate n : List (E × Bool)) : Cycle (E × Bool)) = (p : Cycle (E × Bool)) from
    Cycle.coe_eq_coe.2 (List.IsRotated.symm ⟨n, rfl⟩)]
  exact h.2.2

/-- Property. The oriented edges of the face path that starts at `d` are those of the cycle of
`d` under the left turn. -/
theorem mem_iff_sameCycle [Finite E] {rot : Equiv.Perm (E × Bool)} {p : List (E × Bool)}
    (h : IsFacePath rot p) {d : E × Bool} (hd : p.head? = some d) (d' : E × Bool) :
    d' ∈ p ↔ (leftTurn rot).SameCycle d d' := by
  obtain ⟨d₀, hpos, rfl⟩ := (isFacePath_iff rot p).1 h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hd0 : d₀ = d := by
    rw [hk, List.range_succ_eq_map] at hd
    exact Option.some.inj hd
  subst hd0
  rw [List.mem_map]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨(i : ℤ), by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
  · intro hs
    obtain ⟨i, rfl⟩ := hs.exists_nat_pow_eq
    refine ⟨i % minimalPeriod (leftTurn rot) d₀, List.mem_range.2 (Nat.mod_lt _ hpos), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]

/-- Property. Two oriented edges of one face path lie in one cycle of the left turn. -/
theorem sameCycle_of_mem [Finite E] {rot : Equiv.Perm (E × Bool)} {p : List (E × Bool)}
    (h : IsFacePath rot p) {d d' : E × Bool} (hd : d ∈ p) (hd' : d' ∈ p) :
    (leftTurn rot).SameCycle d d' := by
  obtain ⟨a, ha⟩ : ∃ a, p.head? = some a := h.2.imp fun _ ha => ha.1
  exact (((mem_iff_sameCycle h ha d).1 hd).symm).trans ((mem_iff_sameCycle h ha d').1 hd')

/-- Link with the holes of a trivalent ribbon graph with finitely many edges: two oriented edges
have the same hole on their left exactly when they lie on one face path. -/
theorem hole_eq_iff [Finite E] (Γ : TrivalentRibbonGraph E) (d d' : E × Bool) :
    Γ.hole d = Γ.hole d' ↔ ∃ p, IsFacePath Γ.rot p ∧ d ∈ p ∧ d' ∈ p := by
  rw [show (Γ.hole d = Γ.hole d') ↔ (leftTurn Γ.rot).SameCycle d d' from Quotient.eq]
  constructor
  · intro hs
    obtain ⟨p, ⟨hp, hpd⟩, -⟩ := existsUnique_isFacePath Γ.rot d
    exact ⟨p, hp, List.mem_of_mem_head? hpd, (mem_iff_sameCycle hp hpd d').2 hs⟩
  · rintro ⟨p, hp, hd, hd'⟩
    exact sameCycle_of_mem hp hd hd'

/-- Non-example. The empty path is not a face path. -/
theorem not_isFacePath_nil (rot : Equiv.Perm (E × Bool)) : ¬ IsFacePath rot [] := by
  rintro ⟨-, d, hd, -⟩
  simp at hd

/-- Non-example. A path run twice is not a face path: it has not been stopped before repeating
itself. -/
theorem not_isFacePath_append_self (rot : Equiv.Perm (E × Bool)) (p : List (E × Bool)) :
    ¬ IsFacePath rot (p ++ p) := by
  rintro ⟨hnd, d, hd, -⟩
  cases p with
  | nil => simp at hd
  | cons a t =>
    exact (List.nodup_append.1 hnd).2.2 a (List.mem_cons_self) a (List.mem_cons_self) rfl

/-- Example (a segment: one edge between two vertices of valence one, `rot` the identity). The
path that runs along the edge and back is a face path: the ribbon surface is a disc. -/
theorem isFacePath_segment :
    IsFacePath (1 : Equiv.Perm (Unit × Bool)) [((), false), ((), true)] :=
  ⟨by decide, ((), false), rfl, by decide⟩

/-- Non-example (a segment). Running along the edge once does not close up. -/
theorem not_isFacePath_segment_half :
    ¬ IsFacePath (1 : Equiv.Perm (Unit × Bool)) [((), false)] := by
  rintro ⟨-, d, hd, hc⟩
  cases hd
  revert hc
  decide

/-- Example (a loop: one edge with both ends at one vertex of valence two, `rot` exchanging the
two ends). Each of the two oriented edges is a face path by itself: the ribbon surface is an
annulus, with two boundary circles. -/
theorem isFacePath_loop (b : Bool) :
    IsFacePath (otherEnd : Equiv.Perm (Unit × Bool)) [((), b)] :=
  ⟨List.nodup_singleton _, ((), b), rfl, by cases b <;> decide⟩

/-- Non-example (a loop). The two oriented edges of the loop do not form one face path. -/
theorem not_isFacePath_loop_both :
    ¬ IsFacePath (otherEnd : Equiv.Perm (Unit × Bool)) [((), false), ((), true)] := by
  rintro ⟨-, d, hd, hc⟩
  cases hd
  revert hc
  decide

/-- The theta graph drawn in the plane. Three edges `0, 1, 2` join two vertices; the
ends `(i, false)` lie at the first vertex in the cyclic order `0, 1, 2`, the ends `(i, true)` at
the second in the opposite order `0, 2, 1`. -/
def thetaPlanar : Equiv.Perm (Fin 3 × Bool) where
  toFun d := if d.2 then (d.1 - 1, true) else (d.1 + 1, false)
  invFun d := if d.2 then (d.1 + 1, true) else (d.1 - 1, false)
  left_inv := by decide
  right_inv := by decide

/-- The theta graph with the same cyclic order `0, 1, 2` at both vertices, which is the
theta graph drawn on a torus. -/
def thetaTorus : Equiv.Perm (Fin 3 × Bool) where
  toFun d := (d.1 + 1, d.2)
  invFun d := (d.1 - 1, d.2)
  left_inv := by decide
  right_inv := by decide

/-- Example (theta graph in the plane). Out along the edge `i`, back along the edge `i + 1`:
the three faces of the theta graph on the sphere, each bounded by two edges. -/
theorem isFacePath_thetaPlanar (i : Fin 3) :
    IsFacePath thetaPlanar [(i, false), (i + 1, true)] := by
  refine ⟨?_, (i, false), rfl, ?_⟩ <;> revert i <;> decide

/-- Example (theta graph in the plane). Every face path has length two, so there are three
faces, and `2 - 3 + 3 = 2` is the Euler characteristic of the sphere. -/
theorem length_of_isFacePath_thetaPlanar {p : List (Fin 3 × Bool)}
    (h : IsFacePath thetaPlanar p) : p.length = 2 := by
  obtain ⟨d, hd⟩ : ∃ d, p.head? = some d := h.2.imp fun _ ha => ha.1
  have key : ∀ d : Fin 3 × Bool, ∃ i : Fin 3, ∃ k < 2,
      ([(i, false), (i + 1, true)].rotate k).head? = some d := by
    decide
  obtain ⟨i, k, -, hk⟩ := key d
  rw [(existsUnique_isFacePath thetaPlanar d).unique ⟨h, hd⟩
    ⟨isFacePath_rotate (isFacePath_thetaPlanar i) k, hk⟩, List.length_rotate]
  rfl

/-- Non-example (theta graph in the plane). Out along the edge `0` and back along the edge `2`
is a closed path that turns right at both vertices; it is not a face path. -/
theorem not_isFacePath_thetaPlanar_right :
    ¬ IsFacePath thetaPlanar [(0, false), (2, true)] := by
  rintro ⟨-, d, hd, hc⟩
  cases hd
  revert hc
  decide

/-- Example (theta graph on the torus). One face path runs along every edge in both directions:
the complement of the graph in the torus is one disc, and `2 - 3 + 1 = 0`. -/
theorem isFacePath_thetaTorus :
    IsFacePath thetaTorus
      [(0, false), (2, true), (1, false), (0, true), (2, false), (1, true)] :=
  ⟨by decide, (0, false), rfl, by decide⟩

/-- Example (theta graph on the torus). Every face path has length six: there is one face. -/
theorem length_of_isFacePath_thetaTorus {p : List (Fin 3 × Bool)}
    (h : IsFacePath thetaTorus p) : p.length = 6 := by
  obtain ⟨d, hd⟩ : ∃ d, p.head? = some d := h.2.imp fun _ ha => ha.1
  have key : ∀ d : Fin 3 × Bool, ∃ k < 6, ([((0 : Fin 3), false), (2, true), (1, false),
      (0, true), (2, false), (1, true)].rotate k).head? = some d := by
    decide
  obtain ⟨k, -, hk⟩ := key d
  rw [(existsUnique_isFacePath thetaTorus d).unique ⟨h, hd⟩
    ⟨isFacePath_rotate isFacePath_thetaTorus k, hk⟩, List.length_rotate]
  rfl

end FacePathSanity

end FockGoncharov
