import Canon.Lemmas.ToricCode.CodeSpace
import Canon.Quantum.LatticeDist

/-!
# Balls on the discrete torus, and chains in a ball

The vertices of the `L × L` torus have an `ℓ∞` distance, and the two edges that leave a vertex to
the right and upwards belong to that vertex. A ball that is smaller than the torus misses a column
and a row, so the homology of the torus is not seen there: a cocycle in the ball is the sum of the
stars of vertices that lie in the ball, and a cycle in the ball is the sum of the boundaries of
faces that lie in the ball.

The electric charges of the toric code sit at the vertices and are seen by the stars, the magnetic
ones sit at the faces and are seen by their boundaries. To treat both at once, the kind `false` is
the electric and the kind `true` the magnetic one.

## Main definitions

* `ComplementaryLemmas.ToricSectors.steps`: the distance of two vertices.
* `ComplementaryLemmas.ToricSectors.pattern`: the stars and the boundaries of faces.
* `ComplementaryLemmas.ToricSectors.InBall`: the edges of a bit pattern leave vertices of a ball.

## Main results

* `ComplementaryLemmas.ToricSectors.exists_sum_pattern`: cocycles and cycles in a ball.
-/

open ToricCode

namespace ComplementaryLemmas.ToricSectors

variable {L : ℕ}

/-! ### Steps on the torus -/

/-- The number of steps between two vertices of the torus, diagonal steps being allowed. -/
def steps (s t : ZMod L × ZMod L) : ℕ := Quantum.torusDist ![s.1, s.2] ![t.1, t.2]

theorem steps_eq (s t : ZMod L × ZMod L) :
    steps s t = max (s.1 - t.1).valMinAbs.natAbs (s.2 - t.2).valMinAbs.natAbs := by
  simp [steps, Quantum.torusDist, Fin.univ_succ]

/-- Two vertices are at most `k` steps apart when both coordinates are. -/
theorem steps_le_iff {s t : ZMod L × ZMod L} {k : ℕ} : steps s t ≤ k ↔
    (s.1 - t.1).valMinAbs.natAbs ≤ k ∧ (s.2 - t.2).valMinAbs.natAbs ≤ k := by
  rw [steps_eq, max_le_iff]

theorem lt_steps_iff {s t : ZMod L × ZMod L} {k : ℕ} : k < steps s t ↔
    k < (s.1 - t.1).valMinAbs.natAbs ∨ k < (s.2 - t.2).valMinAbs.natAbs := by
  rw [steps_eq, lt_max_iff]

@[simp]
theorem steps_self (s : ZMod L × ZMod L) : steps s s = 0 := by
  simp [steps_eq]

theorem steps_comm (s t : ZMod L × ZMod L) : steps s t = steps t s := by
  rw [steps_eq, steps_eq, ← neg_sub t.1, ← neg_sub t.2, ZMod.natAbs_valMinAbs_neg,
    ZMod.natAbs_valMinAbs_neg]

theorem steps_triangle (s t u : ZMod L × ZMod L) : steps s u ≤ steps s t + steps t u := by
  have h (a b c : ZMod L) : (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
    rw [← sub_add_sub_cancel a b c]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  simp only [steps_eq]
  exact max_le ((h _ t.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h _ t.2 _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The absolute value of one in `ZMod L` is at most one. -/
theorem natAbs_valMinAbs_one_le : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
  rcases L with - | - | L
  · exact le_rfl
  · decide
  · have h := ZMod.valMinAbs_natCast_of_le_half (n := L + 2) (a := 1) (by omega)
    rw [Nat.cast_one] at h
    rw [h]
    exact le_rfl

/-- A ball smaller than the torus misses a value of each coordinate. -/
theorem exists_lt_natAbs {k : ℕ} (hL : 2 * k + 2 ≤ L) (c : ZMod L) :
    ∃ a : ZMod L, k < (a - c).valMinAbs.natAbs := by
  refine ⟨c + (k + 1 : ℕ), ?_⟩
  rw [add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
  exact Nat.lt_succ_self k

/-- A function on the torus that does not change on a step to the right or upwards outside a ball
smaller than the torus is constant there. -/
theorem exists_eq_of_outside [NeZero L] {α : Type*} {k : ℕ} (hL : 2 * k + 2 ≤ L)
    (c : ZMod L × ZMod L) (f : ZMod L × ZMod L → α)
    (hf : ∀ x y, k < steps (x, y) c → (k < steps (x + 1, y) c → f (x + 1, y) = f (x, y)) ∧
      (k < steps (x, y + 1) c → f (x, y + 1) = f (x, y))) :
    ∃ t, ∀ s, k < steps s c → f s = t := by
  obtain ⟨a, ha⟩ := exists_lt_natAbs hL c.1
  obtain ⟨b, hb⟩ := exists_lt_natAbs hL c.2
  have col (x : ZMod L) (hx : k < (x - c.1).valMinAbs.natAbs) (y y' : ZMod L) :
      f (x, y) = f (x, y') :=
    have h (y) := eq_of_shift_invariant (fun y => f (x, y))
      (fun y => (hf x y (lt_steps_iff.mpr (.inl hx))).2 (lt_steps_iff.mpr (.inl hx))) y
    (h y).trans (h y').symm
  have row (y : ZMod L) (hy : k < (y - c.2).valMinAbs.natAbs) (x x' : ZMod L) :
      f (x, y) = f (x', y) :=
    have h (x) := eq_of_shift_invariant (fun x => f (x, y))
      (fun x => (hf x y (lt_steps_iff.mpr (.inr hy))).1 (lt_steps_iff.mpr (.inr hy))) x
    (h x).trans (h x').symm
  refine ⟨f (a, b), fun s h => ?_⟩
  rcases lt_steps_iff.mp h with h | h
  · exact (col s.1 h s.2 b).trans (row b hb s.1 a)
  · exact (row s.2 h s.1 a).trans (col a ha s.2 b)

/-! ### Stars and boundaries of faces -/

variable (L) in
/-- The pattern that sees the charges of a kind: for the electric kind `false` the star of the
vertex `v`, for the magnetic kind `true` the boundary of the face `v`. -/
def pattern (t : Bool) (v : ZMod L × ZMod L) : ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  bif t then faceVec L v else starVec L v

/-- An edge of the star of `v`, or of the boundary of the face `v`, joins `v` to a neighbour. For
every step to the right and every step upwards there is one edge in the patterns of both places. -/
theorem exists_pattern_eq (t : Bool) (x y : ZMod L) :
    (∃ e, ∀ v, pattern L t v e = (Pi.single (x, y) 1 + Pi.single (x + 1, y) 1 : _ → ZMod 2) v) ∧
      ∃ e, ∀ v, pattern L t v e =
        (Pi.single (x, y) 1 + Pi.single (x, y + 1) 1 : _ → ZMod 2) v := by
  cases t
  · refine ⟨⟨(x, y, 0), fun v => ?_⟩, ⟨(x, y, 1), fun v => ?_⟩⟩
    · simp [pattern, starVec_apply_zero, Pi.single_apply, eq_comm, add_comm]
    · simp [pattern, starVec_apply_one, Pi.single_apply, eq_comm, add_comm]
  · refine ⟨⟨(x + 1, y, 1), fun v => ?_⟩, ⟨(x, y + 1, 0), fun v => ?_⟩⟩
    · simp [pattern, faceVec_apply_one, Pi.single_apply, eq_comm, add_comm]
    · simp [pattern, faceVec_apply_zero, Pi.single_apply, eq_comm, add_comm]

/-- The edges of the star of `v` leave `v` and its left and lower neighbours, those of the boundary
of the face `v` leave `v` and its right and upper neighbours. -/
theorem eq_or_of_pattern {t : Bool} {v : ZMod L × ZMod L} {e : ZMod L × ZMod L × Fin 2}
    (h : pattern L t v e ≠ 0) : ∃ i j : ZMod L, (i, j) ∈ ({(0, 0), (1, 0), (0, 1)} : Set _) ∧
      (e.1, e.2.1) = bif t then (v.1 + i, v.2 + j) else (v.1 - i, v.2 - j) := by
  have h1 : (e.1, e.2.1) = v ∨ (e.1, e.2.1) = (bif t then (v.1 + 1, v.2) else (v.1 - 1, v.2)) ∨
      (e.1, e.2.1) = bif t then (v.1, v.2 + 1) else (v.1, v.2 - 1) := by
    contrapose! h
    cases t <;> simp [pattern, starVec, faceVec, Pi.single_apply, Prod.ext_iff] at h ⊢ <;> grind
  rcases h1 with h | h | h
  · exact ⟨0, 0, by simp, by rw [h]; cases t <;> simp⟩
  · exact ⟨1, 0, by simp, by rw [h]; cases t <;> simp⟩
  · exact ⟨0, 1, by simp, by rw [h]; cases t <;> simp⟩

/-- An edge in the pattern of `v` leaves a vertex at most one step from `v`. -/
theorem steps_le_one_of_pattern {t : Bool} {v : ZMod L × ZMod L} {e : ZMod L × ZMod L × Fin 2}
    (h : pattern L t v e ≠ 0) : steps (e.1, e.2.1) v ≤ 1 := by
  have h1 := natAbs_valMinAbs_one_le (L := L)
  obtain ⟨i, j, hij, h⟩ := eq_or_of_pattern h
  rw [h]
  rcases hij with hij | hij | hij <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij <;> cases t <;>
    simp [steps_le_iff, h1]

/-- The edges at which the bit pattern `b` is not zero leave vertices at most `k` steps from `c`. -/
def InBall (c : ZMod L × ZMod L) (k : ℕ) (b : ZMod L × ZMod L × Fin 2 → ZMod 2) : Prop :=
  ∀ e, b e ≠ 0 → steps (e.1, e.2.1) c ≤ k

theorem InBall.eq_zero {c : ZMod L × ZMod L} {k : ℕ} {b : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (h : InBall c k b) {x y : ZMod L} {d : Fin 2} (hxy : k < steps (x, y) c) : b (x, y, d) = 0 :=
  by_contra fun hne => hxy.not_ge (h _ hne)

/-- The pattern of `v` lies in the ball of one step around each of its edges. -/
theorem inBall_pattern {t : Bool} {v : ZMod L × ZMod L} {e : ZMod L × ZMod L × Fin 2}
    (h : pattern L t v e ≠ 0) : InBall (e.1, e.2.1) 1 (pattern L t v) := fun e' h' => by
  have h1 := natAbs_valMinAbs_one_le (L := L)
  obtain ⟨i, j, hij, h⟩ := eq_or_of_pattern h
  obtain ⟨i', j', hij', h'⟩ := eq_or_of_pattern h'
  rw [h, h']
  rcases hij with hij | hij | hij <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij <;>
    rcases hij' with hij' | hij' | hij' <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij' <;>
      cases t <;> simp [steps_le_iff, h1]

/-! ### Chains in a ball -/

/-- The sum of the stars of the vertices at which a bit pattern is one is its coboundary. -/
theorem sum_starVec_eq_coboundary [NeZero L] (f : ZMod L × ZMod L → ZMod 2) :
    ∑ s with f s = 1, starVec L s = coboundary f := by
  have hadd (T : Finset (ZMod L × ZMod L)) (g : ZMod L × ZMod L → ZMod L × ZMod L → ZMod 2) :
      coboundary (∑ s ∈ T, g s) = ∑ s ∈ T, coboundary (g s) := by
    induction T using Finset.cons_induction with
    | empty => simp [coboundary_zero]
    | cons s T hs ih => rw [Finset.sum_cons, Finset.sum_cons, coboundary_add, ih]
  conv_rhs => rw [← Finset.univ_sum_single f, hadd]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (f s) with h | h <;>
    simp [h, starVec_eq_coboundary, coboundary_zero]

/-- The coboundary of a constant is zero. -/
theorem coboundary_const (t : ZMod 2) : coboundary (fun _ : ZMod L × ZMod L => t) = 0 := by
  funext e
  simp [coboundary, ZModModule.add_self]

/-- The point reflection of the torus, which exchanges horizontal and vertical edges: it carries
the boundary of a face to the star of a vertex. -/
def reflect (e : ZMod L × ZMod L × Fin 2) : ZMod L × ZMod L × Fin 2 :=
  (-e.1, -e.2.1, 1 - e.2.2)

@[simp]
theorem reflect_reflect (e : ZMod L × ZMod L × Fin 2) : reflect (reflect e) = e := by
  simp [reflect]

/-- The reflection exchanges stars and boundaries of faces. -/
theorem pattern_reflect (t : Bool) (v : ZMod L × ZMod L) (e : ZMod L × ZMod L × Fin 2) :
    pattern L t (-v) (reflect e) = pattern L (!t) v e := by
  have key (p : ZMod L × ZMod L) (e : ZMod L × ZMod L × Fin 2) :
      starVec L (-p) (reflect e) = faceVec L p e := by
    have h (a b : ZMod L) : -a + 1 = -b ↔ a - 1 = b := by
      rw [← neg_inj, neg_add_rev, neg_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    obtain ⟨x, y, d⟩ := e
    fin_cases d
    · simp [reflect, starVec_apply_one, faceVec_apply_zero, Prod.ext_iff, h, add_comm]
    · simp [reflect, starVec_apply_zero, faceVec_apply_one, Prod.ext_iff, h, add_comm]
  cases t
  · exact key v e
  · have := key (-v) (reflect e)
    rw [neg_neg, reflect_reflect] at this
    exact this.symm

/-- The reflection of a chain, seen by the patterns of the other kind. -/
theorem pattern_dotProduct_reflect [NeZero L] (t : Bool) (v : ZMod L × ZMod L)
    (b : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    pattern L t v ⬝ᵥ (fun e => b (reflect e)) = pattern L (!t) (-v) ⬝ᵥ b := by
  have h : Function.Involutive (reflect (L := L)) := reflect_reflect
  refine Fintype.sum_equiv h.toPerm _ _ fun e => ?_
  rw [← pattern_reflect, neg_neg, Function.Involutive.coe_toPerm, reflect_reflect]

/-- A chain in a ball smaller than the torus that the patterns of the other kind do not see is the
sum of patterns in the ball. So a cocycle is the sum of stars and a cycle is the sum of boundaries
of faces. -/
theorem exists_sum_pattern [NeZero L] {k : ℕ} (hL : 2 * k + 2 ≤ L) (t : Bool) {c : ZMod L × ZMod L}
    {z : ZMod L × ZMod L × Fin 2 → ZMod 2} (hz : ∀ v, pattern L (!t) v ⬝ᵥ z = 0)
    (h0 : InBall c k z) :
    ∃ T : Finset (ZMod L × ZMod L), (∀ v ∈ T, InBall c k (pattern L t v)) ∧
      z = ∑ v ∈ T, pattern L t v := by
  have key {c : ZMod L × ZMod L} {z : ZMod L × ZMod L × Fin 2 → ZMod 2} (hz : IsCocycle z)
      (h0 : InBall c k z) : ∃ T : Finset (ZMod L × ZMod L),
        (∀ s ∈ T, InBall c k (starVec L s)) ∧ z = ∑ s ∈ T, starVec L s := by
    obtain ⟨a, ha⟩ := exists_lt_natAbs hL c.1
    obtain ⟨b, hb⟩ := exists_lt_natAbs hL c.2
    obtain ⟨f, rfl⟩ := hz.exists_eq_coboundary
      (by rw [← hz.rowSum_eq b]
          exact Finset.sum_eq_zero fun x _ => h0.eq_zero (lt_steps_iff.mpr (.inr hb)))
      (by rw [← hz.colSum_eq a]
          exact Finset.sum_eq_zero fun y _ => h0.eq_zero (lt_steps_iff.mpr (.inl ha)))
    have hf (x y : ZMod L) (h : k < steps (x, y) c) :
        f (x + 1, y) = f (x, y) ∧ f (x, y + 1) = f (x, y) := by
      have h1 := h0.eq_zero (d := 0) h
      have h2 := h0.eq_zero (d := 1) h
      rw [coboundary_apply_zero] at h1
      rw [coboundary_apply_one] at h2
      exact ⟨by rwa [← ZModModule.sub_eq_add, sub_eq_zero] at h1,
        by rwa [← ZModModule.sub_eq_add, sub_eq_zero] at h2⟩
    obtain ⟨t, ht⟩ := exists_eq_of_outside hL c f fun x y h =>
      ⟨fun _ => (hf x y h).1, fun _ => (hf x y h).2⟩
    refine ⟨Finset.univ.filter fun s => f s + t = 1, fun s hs e he => ?_, ?_⟩
    · by_contra h
      have hs' : f s = t := by
        obtain ⟨x, y, d⟩ := e
        rw [not_le] at h
        fin_cases d
        · rw [Fin.zero_eta, starVec_apply_zero] at he
          by_cases h1 : (x, y) = s
          · exact h1 ▸ ht _ h
          · by_cases h2 : (x + 1, y) = s
            · exact h2 ▸ (hf x y h).1.trans (ht _ h)
            · simp [h1, h2] at he
        · rw [Fin.mk_one, starVec_apply_one] at he
          by_cases h1 : (x, y) = s
          · exact h1 ▸ ht _ h
          · by_cases h2 : (x, y + 1) = s
            · exact h2 ▸ (hf x y h).2.trans (ht _ h)
            · simp [h1, h2] at he
      rw [Finset.mem_filter, hs', ZModModule.add_self] at hs
      exact zero_ne_one hs.2
    · have h := sum_starVec_eq_coboundary (L := L) (f + fun _ => t)
      simp only [Pi.add_apply] at h
      rw [h, coboundary_add, coboundary_const, add_zero]
  cases t
  · exact key ((isCocycle_iff_faceVec_dotProduct L z).mpr hz) h0
  · have hneg (s t : ZMod L × ZMod L) : steps (-s) t = steps s (-t) := by
      rw [steps_eq, steps_eq]
      simp only [Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add]
      rw [← ZMod.natAbs_valMinAbs_neg, neg_sub, sub_neg_eq_add, add_comm t.1,
        ← ZMod.natAbs_valMinAbs_neg (-s.2 - t.2), neg_sub, sub_neg_eq_add, add_comm t.2]
    have hsite (e : ZMod L × ZMod L × Fin 2) :
        ((reflect e).1, (reflect e).2.1) = -(e.1, e.2.1) := rfl
    obtain ⟨T, hT, h⟩ := key (c := -c) (z := fun e => z (reflect e))
      ((isCocycle_iff_faceVec_dotProduct L _).mpr fun p =>
        (pattern_dotProduct_reflect true p z).trans (hz (-p)))
      fun e he => by
        have h' := h0 _ he
        rwa [hsite, hneg] at h'
    refine ⟨T.map (Equiv.neg _).toEmbedding, fun p hp e he => ?_, funext fun e => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hp
      have h' := hT s hs (reflect e) (by
        rw [← Bool.not_false, ← pattern_reflect] at he
        simpa [pattern] using he)
      rwa [hsite, hneg, neg_neg] at h'
    · have h' := congrFun h (reflect e)
      simp only [reflect_reflect] at h'
      rw [h', Finset.sum_map, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Bool.not_false, ← pattern_reflect]
      simp [pattern]

end ComplementaryLemmas.ToricSectors
