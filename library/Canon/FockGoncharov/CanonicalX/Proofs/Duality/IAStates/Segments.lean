import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.Strands
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# Strands of an `A`-point as pieces of leaves of its shear point, and their segments

A strand `(d, j)` of the `A`-point with coordinates `a` is the piece `(d, j - bundle d)` of a leaf
of the `X`-point with coordinates `shear a`, and the next strand is the next piece. A segment is
a run of consecutive strands that is entered by a left turn and left by a right turn.

## Main results

* `piece_next`: the strands follow the leaves of the shear point.
* `segments_shear_pos`: the shear has positive weight on every sum of segments that is not zero.
* `period_shear_eq_zero`, `period_nonneg`: the weight of a closed strand.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ)

/-- The weight at `v` of a family of multiplicities of the edges. -/
def edgeWeight (v : E → ℤ) : (E →₀ ℕ) →+ ℤ where
  toFun n := pairing v fun e => (n e : ℤ)
  map_zero' := by simp [pairing]
  map_add' n n' := by simp [pairing, mul_add, Finset.sum_add_distrib]

omit [DecidableEq E] in
/-- The weight of a single edge with a multiplicity. -/
theorem edgeWeight_single (v : E → ℤ) (e : E) (k : ℕ) :
    edgeWeight v (Finsupp.single e k) = v e * k := by
  classical
  show pairing v (fun e' => ((Finsupp.single e k e' : ℕ) : ℤ)) = v e * k
  rw [← pairing_single v e (k : ℤ)]
  congr 1
  funext e'
  by_cases h : e' = e
  · subst h
    simp
  · simp [h]

/-- The piece of a leaf of the shear point along which a strand runs. -/
def piece (s : (E × Bool) × ℕ) : (E × Bool) × ℤ :=
  (s.1, (s.2 : ℤ) - l.bundle s.1)

/-- The piece of a strand is in a negative position exactly when the strand turns left. -/
theorem piece_neg_iff (s : (E × Bool) × ℕ) : (piece l s).2 < 0 ↔ s.2 < l.bundle s.1 := by
  simp [piece]

/-- The shear on the edge reached by a left turn: the difference of the two bundles. -/
theorem shear_left (d : E × Bool) :
    shear Γ l.coord (Γ.left d).1 = (l.bundle d : ℤ) - l.bundle (Γ.left d) := by
  have h : l.loopWeight (Γ.left d) = l.loopWeight d :=
    loopWeight_eq_of_hole_eq l (hole_left_eq Γ d)
  have h1 : Γ.rot (Γ.left d) = otherEnd d := rot_left Γ d
  have h2 : Γ.rot (Γ.rot (Γ.left d)) = Γ.right d := by rw [h1, right_apply]
  have h3 : Γ.rot (otherEnd (Γ.left d)) = Γ.right (Γ.left d) := (right_apply Γ _).symm
  have h4 : Γ.rot (Γ.right (Γ.left d)) = Γ.left (Γ.left d) := by
    rw [← h3, ← rot_left Γ (Γ.left d), Γ.rot_rot_rot]
  have h5 : (otherEnd d).1 = d.1 := rfl
  rw [shear_fst, bundle_eq, bundle_eq, h, h1, ← right_apply Γ d, ← right_apply Γ (Γ.left d),
    h4, h5]
  unfold ATropicalPoint.corner
  ring

/-- The shear on the edge reached by a right turn. -/
theorem shear_right (d : E × Bool) :
    shear Γ l.coord (Γ.right d).1 = (l.width (Γ.right d) : ℤ) - l.width d + l.bundle d -
      l.bundle (Γ.right d) := by
  have h := shear_left l (otherEnd (Γ.right (Γ.right d)))
  rw [left_otherEnd_right] at h
  have h5 : (otherEnd (Γ.right d)).1 = (Γ.right d).1 := rfl
  rw [h5] at h
  rw [h]
  unfold ATropicalPoint.width
  push_cast
  ring

/-- **The strands follow the leaves of the shear point.** -/
theorem piece_next (s : (E × Bool) × ℕ) :
    leafNext Γ (shear Γ l.coord) (piece l s) = piece l (l.next s) := by
  unfold leafNext XTropicalPoint.next ATropicalPoint.next
  by_cases h : s.2 < l.bundle s.1
  · rw [if_pos ((piece_neg_iff l s).2 h), if_pos h]
    refine Prod.ext rfl ?_
    show (s.2 : ℤ) - l.bundle s.1 + shear Γ l.coord (Γ.left s.1).1 =
      (s.2 : ℤ) - l.bundle (Γ.left s.1)
    rw [shear_left]
    ring
  · rw [if_neg (mt (piece_neg_iff l s).1 h), if_neg h]
    refine Prod.ext rfl ?_
    have h1 := width_right l s.1
    have h2 : l.width s.1 = l.bundle s.1 + l.bundle (otherEnd (Γ.right s.1)) := rfl
    show (s.2 : ℤ) - l.bundle s.1 + shear Γ l.coord (Γ.right s.1).1 =
      ((l.width (Γ.right s.1) + s.2 - l.width s.1 : ℕ) : ℤ) - l.bundle (Γ.right s.1)
    rw [shear_right, Nat.cast_sub (by omega)]
    push_cast
    ring

/-- The iterated pieces are the pieces of the iterated strands. -/
theorem piece_iterate (s : (E × Bool) × ℕ) (n : ℕ) :
    (leafNext Γ (shear Γ l.coord))^[n] (piece l s) = piece l (l.next^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      piece_next]

/-- The position of the next piece is the position of the piece plus the shear on the next
edge. -/
theorem piece_next_snd (s : (E × Bool) × ℕ) :
    (piece l (l.next s)).2 = (piece l s).2 + shear Γ l.coord (l.next s).1.1 := by
  have h := piece_next l s
  have h1 : (leafNext Γ (shear Γ l.coord) (piece l s)).1 = (l.next s).1 := by rw [h]; rfl
  rw [← h, ← h1]
  unfold leafNext XTropicalPoint.next
  split_ifs <;> rfl

/-- A strand is entered by a left turn: its piece fills a position below the shear. -/
def IsEntryLeft (s : (E × Bool) × ℕ) : Prop :=
  (piece l s).2 < shear Γ l.coord s.1.1

/-- The next strand is entered by a left turn exactly when the strand turns left. -/
theorem isEntryLeft_next_iff (s : (E × Bool) × ℕ) :
    IsEntryLeft l (l.next s) ↔ (piece l s).2 < 0 := by
  unfold IsEntryLeft
  rw [piece_next_snd]
  omega

/-- The multiplicities of the edges on the `n` consecutive strands from `s` on. -/
noncomputable def strandCount (s : (E × Bool) × ℕ) (n : ℕ) : E →₀ ℕ :=
  ∑ i ∈ Finset.range n, Finsupp.single (l.next^[i] s).1.1 1

/-- There is nothing on no strands. -/
theorem strandCount_zero (s : (E × Bool) × ℕ) : strandCount l s 0 = 0 := by
  simp [strandCount]

/-- One more strand at the end. -/
theorem strandCount_succ (s : (E × Bool) × ℕ) (n : ℕ) :
    strandCount l s (n + 1) = strandCount l s n + Finsupp.single (l.next^[n] s).1.1 1 :=
  Finset.sum_range_succ _ n

/-- The strands from `s` on are cut into two runs. -/
theorem strandCount_add (s : (E × Bool) × ℕ) (m n : ℕ) :
    strandCount l s (m + n) = strandCount l s m + strandCount l (l.next^[m] s) n := by
  unfold strandCount
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Function.iterate_add_apply, add_comm i m]

/-- The weight of a run of strands. -/
theorem edgeWeight_strandCount (v : E → ℤ) (s : (E × Bool) × ℕ) (n : ℕ) :
    edgeWeight v (strandCount l s n) = ∑ i ∈ Finset.range n, v (l.next^[i] s).1.1 := by
  rw [strandCount, map_sum]
  simp [edgeWeight_single]

/-- The weight of a run of strands is the sum along the pieces of the leaf. -/
theorem edgeWeight_strandCount_succ (v : E → ℤ) (s : (E × Bool) × ℕ)
    (n : ℕ) : edgeWeight v (strandCount l s (n + 1)) =
      segmentSum Γ (shear Γ l.coord) v (piece l s) n := by
  rw [edgeWeight_strandCount, segmentSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece_iterate]
  rfl

/-- The runs of strands that are entered by a left turn and left by a right turn. -/
def segmentGens : Set (E →₀ ℕ) :=
  {g | ∃ s ∈ l.strands, ∃ m, IsEntryLeft l s ∧ 0 ≤ (piece l (l.next^[m] s)).2 ∧
    g = strandCount l s (m + 1)}

/-- The sums of segments. -/
noncomputable def segments : AddSubmonoid (E →₀ ℕ) :=
  AddSubmonoid.closure (segmentGens l)

/-- The sum of the shear after the first strand telescopes. -/
theorem shear_sum_next (s : (E × Bool) × ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range m, shear Γ l.coord (l.next^[i + 1] s).1.1 =
      (piece l (l.next^[m] s)).2 - (piece l s).2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply',
      piece_next_snd]
    ring

/-- **The shear is positive on every segment.** -/
theorem edgeWeight_shear_pos_of_mem_segmentGens {g : E →₀ ℕ} (hg : g ∈ segmentGens l) :
    0 < edgeWeight (shear Γ l.coord) g := by
  obtain ⟨s, hs, m, hL, hR, rfl⟩ := hg
  rw [edgeWeight_strandCount, Finset.sum_range_succ', shear_sum_next l s]
  unfold IsEntryLeft at hL
  simp only [Function.iterate_zero_apply]
  omega

/-- **Velocity.** The shear is positive on every sum of segments that is not zero. -/
theorem segments_shear_pos {g : E →₀ ℕ} (hg : g ∈ segments l) :
    0 ≤ edgeWeight (shear Γ l.coord) g ∧ (edgeWeight (shear Γ l.coord) g = 0 → g = 0) := by
  induction hg using AddSubmonoid.closure_induction with
  | mem g hg =>
    have h := edgeWeight_shear_pos_of_mem_segmentGens l hg
    exact ⟨h.le, fun h0 => absurd h0 h.ne'⟩
  | zero => exact ⟨by simp, fun _ => rfl⟩
  | add g g' _ _ ih ih' =>
    rw [map_add]
    refine ⟨by omega, fun h0 => ?_⟩
    rw [ih.2 (by omega), ih'.2 (by omega), add_zero]

/-- A weight that is non-negative on every segment is non-negative on their sums. -/
theorem segments_nonneg {v : E → ℤ} (hv : LeftRightNonneg Γ (shear Γ l.coord) v) {g : E →₀ ℕ}
    (hg : g ∈ segments l) : 0 ≤ edgeWeight v g := by
  induction hg using AddSubmonoid.closure_induction with
  | mem g hg =>
    obtain ⟨s, hs, m, hL, hR, rfl⟩ := hg
    rw [edgeWeight_strandCount_succ l v s]
    refine hv _ hL m ?_
    rw [piece_iterate]
    exact hR
  | zero => simp
  | add g g' _ _ ih ih' =>
    rw [map_add]
    omega

section Periods

variable {s : (E × Bool) × ℕ} {N : ℕ}

/-- A periodic strand returns after every multiple of the period. -/
theorem iterate_mul_eq_self (h : l.next^[N] s = s) (q : ℕ) : l.next^[q * N] s = s :=
  Function.IsPeriodicPt.const_mul (show Function.IsPeriodicPt l.next N s from h) q

/-- The weight of several turns around a closed strand. -/
theorem strandCount_mul (h : l.next^[N] s = s) (q : ℕ) :
    strandCount l s (q * N) = q • strandCount l s N := by
  induction q with
  | zero => simp [strandCount_zero]
  | succ q ih => rw [Nat.succ_mul, strandCount_add, ih, iterate_mul_eq_self l h, succ_nsmul]

/-- A closed strand has the same edges from each of its strands. -/
theorem strandCount_iterate (h : l.next^[N] s = s) (j : ℕ) :
    strandCount l (l.next^[j] s) N = strandCount l s N := by
  have h1 := strandCount_add l s j N
  have h2 := strandCount_add l s N j
  rw [h, add_comm N j, h1, add_comm (strandCount l s N)] at h2
  exact add_left_cancel h2

/-- **The shear has weight zero on a closed strand.** -/
theorem period_shear_eq_zero (h : l.next^[N] s = s) :
    edgeWeight (shear Γ l.coord) (strandCount l s N) = 0 := by
  rw [← strandCount_iterate l h 1, edgeWeight_strandCount]
  simp only [← Function.iterate_add_apply]
  rw [shear_sum_next l s, h, sub_self]

/-- No strand turns left for ever: it would surround a hole. -/
theorem exists_right_turn (s : (E × Bool) × ℕ) : ∃ k, 0 ≤ (piece l (l.next^[k] s)).2 := by
  by_contra hall
  push Not at hall
  have key : ∀ k, l.next^[k] s = ((Γ.left ^ k) s.1, s.2) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := (piece_neg_iff l _).1 (hall k)
      rw [Function.iterate_succ_apply', ATropicalPoint.next, if_pos h, ih, pow_succ']
      rfl
  obtain ⟨d', hd', h0⟩ : ∃ d', Γ.hole d' = Γ.hole s.1 ∧ l.bundle d' = 0 := by
    obtain ⟨d', hd', h⟩ := Finset.exists_mem_eq_inf'
      (⟨s.1, by simp⟩ : (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole s.1).Nonempty) l.corner
    have hd : Γ.hole d' = Γ.hole s.1 := (Finset.mem_filter.1 hd').2
    refine ⟨d', hd, ?_⟩
    have h5 : l.loopWeight d' = l.corner d' := by
      rw [loopWeight_eq_of_hole_eq l hd]
      exact h
    unfold ATropicalPoint.bundle
    rw [h5, sub_self]
    rfl
  obtain ⟨k, hk⟩ := (Quotient.exact hd'.symm : Γ.left.SameCycle s.1 d').exists_nat_pow_eq
  have h := (piece_neg_iff l _).1 (hall k)
  rw [key k] at h
  simp only [hk, h0] at h
  omega

/-- No strand turns right for ever: read backwards it would surround a hole. -/
theorem exists_left_turn (hs : s ∈ l.strands) : ∃ k, (piece l (l.next^[k] s)).2 < 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨P, -, hP, -⟩ := exists_period l hs
  have hper : ∀ q, l.next^[q * (P + 1)] s = s := fun q => iterate_mul_eq_self l hP q
  obtain ⟨k, hk⟩ := exists_right_turn l (srev l s)
  obtain ⟨t, ht, htR, hkt⟩ : ∃ t, t ∈ l.strands ∧ 0 ≤ (piece l t).2 ∧
      l.next^[k] (srev l s) = srev l (l.next t) := by
    have hle : k + 1 ≤ (k + 1) * (P + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
    refine ⟨l.next^[(k + 1) * (P + 1) - (k + 1)] s, iterate_mem_strands l _ hs, hall _, ?_⟩
    rw [← Function.iterate_succ_apply' l.next ((k + 1) * (P + 1) - (k + 1)) s]
    set w := l.next^[(k + 1) * (P + 1) - (k + 1) + 1] s with hw
    have hsw : l.next^[k] w = s := by
      rw [hw, ← Function.iterate_add_apply,
        show k + ((k + 1) * (P + 1) - (k + 1) + 1) = (k + 1) * (P + 1) by omega, hper]
    rw [← hsw]
    exact next_iterate_srev l k (iterate_mem_strands l _ hs)
  rw [hkt] at hk
  have hj : ¬ t.2 < l.bundle t.1 := fun h => absurd ((piece_neg_iff l t).2 h) (by omega)
  have h2 : l.next t = (Γ.right t.1, l.width (Γ.right t.1) + t.2 - l.width t.1) := if_neg hj
  have h3 : ¬ (srev l (l.next t)).2 < l.bundle (srev l (l.next t)).1 :=
    fun h => absurd ((piece_neg_iff l _).2 h) (by omega)
  rw [mem_strands] at ht
  have h4 := width_right l t.1
  have h5 : l.width t.1 = l.bundle t.1 + l.bundle (otherEnd (Γ.right t.1)) := rfl
  apply h3
  rw [h2]
  show l.width (Γ.right t.1) - 1 - (l.width (Γ.right t.1) + t.2 - l.width t.1) <
    l.bundle (otherEnd (Γ.right t.1))
  omega

/-- **A weight that is non-negative on every segment is non-negative on every closed strand.** -/
theorem period_nonneg {v : E → ℤ} (hv : LeftRightNonneg Γ (shear Γ l.coord) v) (hs : s ∈ l.strands)
    (h : l.next^[N] s = s) : 0 ≤ edgeWeight v (strandCount l s N) := by
  obtain ⟨k, hk⟩ := exists_left_turn l hs
  set t := l.next^[k + 1] s with ht
  have hts : t ∈ l.strands := iterate_mem_strands l _ hs
  have hL : IsEntryLeft l t := by
    rw [ht, Function.iterate_succ_apply', isEntryLeft_next_iff]
    exact hk
  obtain ⟨m, hm⟩ := exists_right_turn l t
  have htN : l.next^[N] t = t := by
    rw [ht, ← Function.iterate_add_apply, add_comm N, Function.iterate_add_apply, h]
  rw [← strandCount_iterate l h (k + 1), ← ht]
  by_contra hneg
  set A := edgeWeight v (strandCount l t (m + 1)) with hA
  set q := A.toNat + 1 with hq
  have hmem : strandCount l t (q * N + m + 1) ∈ segments l := by
    refine AddSubmonoid.subset_closure ⟨t, hts, q * N + m, hL, ?_, rfl⟩
    rw [add_comm (q * N) m, Function.iterate_add_apply, iterate_mul_eq_self l htN]
    exact hm
  have h0 := segments_nonneg l hv hmem
  rw [add_assoc, strandCount_add, map_add, iterate_mul_eq_self l htN, strandCount_mul l htN,
    map_nsmul, nsmul_eq_mul] at h0
  have h1 : edgeWeight v (strandCount l t N) ≤ -1 := by omega
  have h2 : (q : ℤ) * edgeWeight v (strandCount l t N) ≤ (q : ℤ) * (-1) :=
    mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg q)
  rw [mul_neg_one] at h2
  omega

end Periods

end ConjectureProofs.FGDuality.IA
