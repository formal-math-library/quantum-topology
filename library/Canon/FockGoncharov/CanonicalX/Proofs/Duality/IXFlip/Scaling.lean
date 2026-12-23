import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.LeafClasses
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Flips
import Canon.Lemmas.FockGoncharov.HoleRescaling
import Canon.Lemmas.FockGoncharov.MatrixValue
import Canon.Lemmas.FockGoncharov.RunningSum
import Mathlib.Tactic.LinearCombination

/-!
# The function of the curves in rescaled decorations

Rescaling the decoration at every hole multiplies the function of the curves of an `X`-point by
the factors of the holes to the powers of the numbers of ends there, which are the absolute
values of the sums of the coordinates around the holes. So the value of the point is the
function of its curves times powers of horocycle lengths. In one chart both are sums of Laurent
monomials of the coordinates.

## Main statements

* `curveValue_scaled`, `value_eq_curveValue_mul`, `curveValue_mem_closure`.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint

section Turns

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- Two oriented edges have the same hole on their left exactly when a path of left turns leads
from one to the other. -/
theorem hole_eq_iff (d d' : E × Bool) : Γ.hole d = Γ.hole d' ↔ Γ.left.SameCycle d d' :=
  Quotient.eq

/-- Running along an edge and back, turning right, gives back the rotation: the right turn is
the left turn of the mirror image. -/
theorem right_eq_inv_left_conj : Γ.right = otherEnd * Γ.left⁻¹ * otherEnd := by
  ext d : 1
  simp [TrivalentRibbonGraph.right, TrivalentRibbonGraph.left, otherEnd]

end Turns

section Bound

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- One step of a leaf of the lamination `l` that turns the way of the permutation `σ` of the
oriented edges: the next oriented edge is `σ d`, and the position changes by the coordinate of
the new edge. -/
def walk (σ : Equiv.Perm (E × Bool)) (p : (E × Bool) × ℤ) : (E × Bool) × ℤ :=
  (σ p.1, p.2 + l.coord (σ p.1).1)

/-- A piece in a negative position is followed by the piece reached by a left turn. -/
theorem next_of_neg {p : (E × Bool) × ℤ} (h : p.2 < 0) : l.next p = walk l Γ.left p := by
  unfold XTropicalPoint.next
  rw [if_pos h]
  rfl

/-- A piece in a non-negative position is followed by the piece reached by a right turn. -/
theorem next_of_nonneg {p : (E × Bool) × ℤ} (h : 0 ≤ p.2) : l.next p = walk l Γ.right p := by
  unfold XTropicalPoint.next
  rw [if_neg (not_lt.2 h)]
  rfl

/-- After a left turn, the piece reached is diagonal exactly when its position is not negative.
-/
theorem isSwitch_walk_left {p : (E × Bool) × ℤ} (h : p.2 < 0) :
    l.IsSwitch (walk l Γ.left p) ↔ 0 ≤ (walk l Γ.left p).2 := by
  unfold XTropicalPoint.IsSwitch walk
  simp only
  omega

/-- After a right turn, the piece reached is diagonal exactly when its position is negative. -/
theorem isSwitch_walk_right {p : (E × Bool) × ℤ} (h : 0 ≤ p.2) :
    l.IsSwitch (walk l Γ.right p) ↔ (walk l Γ.right p).2 < 0 := by
  unfold XTropicalPoint.IsSwitch walk
  simp only
  omega

/-- As long as the positions stay negative, a leaf follows the walk that always turns left. -/
theorem next_iterate_left {p : (E × Bool) × ℤ} (T : ℕ)
    (h : ∀ t < T, ((walk l Γ.left)^[t] p).2 < 0) :
    ∀ t ≤ T, l.next^[t] p = (walk l Γ.left)^[t] p := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      next_of_neg l (h t (by omega))]

/-- As long as the positions stay non-negative, a leaf follows the walk that always turns right.
-/
theorem next_iterate_right {p : (E × Bool) × ℤ} (T : ℕ)
    (h : ∀ t < T, 0 ≤ ((walk l Γ.right)^[t] p).2) :
    ∀ t ≤ T, l.next^[t] p = (walk l Γ.right)^[t] p := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      next_of_nonneg l (h t (by omega))]

end Bound

section Equivariance

variable {E K : Type*} [DecidableEq E] [Field K] {Γ : TrivalentRibbonGraph E}
  (l : XTropicalPoint Γ) (a : E → K)

omit [Field K] in
/-- The hole around which a leaf turns when it leaves a piece: the one on the left before a left
turn, the one on the right before a right turn. -/
def pivot (v : (E × Bool) × ℤ) : Γ.Hole :=
  if v.2 < 0 then Γ.hole v.1 else Γ.hole (otherEnd v.1)

omit [DecidableEq E] in
/-- The frame at a hole whose decoration is rescaled by `x`. -/
def holeFrame (x : K) : Matrix (Fin 2) (Fin 2) K :=
  !![x, 0; 0, x⁻¹]

/-- A leaf run backwards from the next piece turns round the same hole. -/
theorem pivot_rev_next (v : (E × Bool) × ℤ) :
    pivot (Γ := Γ) (l.rev (l.next v)) = pivot (Γ := Γ) v := by
  obtain ⟨d, j⟩ := v
  by_cases hj : j < 0
  · have h2 : ¬ (l.coord (Γ.left d).1 - 1 - (j + l.coord (Γ.left d).1) < 0) := by omega
    simp only [pivot, XTropicalPoint.next, XTropicalPoint.rev, if_pos hj, if_neg h2,
      otherEnd_otherEnd_eq, hole_left_eq]
  · have h2 : l.coord (Γ.right d).1 - 1 - (j + l.coord (Γ.right d).1) < 0 := by omega
    simp only [pivot, XTropicalPoint.next, XTropicalPoint.rev, if_neg hj, if_pos h2,
      hole_otherEnd_right]

variable (g : Γ.Hole → K) (hg : ∀ p, g p ≠ 0) (a' : E → K)
  (ha' : ∀ d : E × Bool, a' d.1 = a d.1 * g (Γ.hole d) * g (Γ.hole (otherEnd d)))

include hg ha'

/-- A crossing in rescaled decorations. -/
theorem crossIf_scaled (v : (E × Bool) × ℤ) :
    crossIf l a' v * holeFrame (g (pivot v)) =
      holeFrame (g (pivot (l.rev v))) * crossIf l a v := by
  obtain ⟨d, j⟩ := v
  have h1 := hg (Γ.hole d)
  have h2 := hg (Γ.hole (otherEnd d))
  have hr : pivot (Γ := Γ) (l.rev (d, j)) =
      if l.coord d.1 ≤ j then Γ.hole (otherEnd d) else Γ.hole d := by
    simp only [pivot, XTropicalPoint.rev, otherEnd_otherEnd_eq]
    split_ifs <;> first | rfl | omega
  unfold crossIf
  by_cases hs : l.IsSwitch (d, j)
  · rw [if_pos hs, if_pos hs, hr]
    have hs' := hs
    simp only [XTropicalPoint.IsSwitch] at hs'
    by_cases hj : j < 0
    · rw [if_pos (by omega), pivot, if_pos hj]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCross, holeFrame, ha' d, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · rw [if_neg (by omega), pivot, if_neg hj]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCross, holeFrame, ha' d, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · rw [if_neg hs, if_neg hs, hr, one_mul, mul_one]
    have hs' := hs
    simp only [XTropicalPoint.IsSwitch] at hs'
    unfold pivot
    congr 2
    split_ifs <;> first | rfl | omega

/-- A piece with its corner in rescaled decorations. -/
theorem stepMatrix_scaled (v : (E × Bool) × ℤ) :
    l.stepMatrix a' v * holeFrame (g (pivot v)) =
      holeFrame (g (pivot (l.rev v))) * l.stepMatrix a v := by
  have key : aCorner (cornerTerm Γ a' v) * holeFrame (g (pivot v)) =
      holeFrame (g (pivot v)) * aCorner (cornerTerm Γ a v) := by
    obtain ⟨d, j⟩ := v
    have h1 := hg (Γ.hole d)
    have h2 := hg (Γ.hole (otherEnd d))
    have h3 := hg (Γ.hole (Γ.right d))
    have e1 : a' (Γ.left d).1 = a (Γ.left d).1 * g (Γ.hole d) * g (Γ.hole (Γ.right d)) := by
      rw [ha' (Γ.left d), hole_left_eq, hole_otherEnd_left]
    have e2 : a' (Γ.right d).1 =
        a (Γ.right d).1 * g (Γ.hole (Γ.right d)) * g (Γ.hole (otherEnd d)) := by
      rw [ha' (Γ.right d), hole_otherEnd_right]
    have e0 : a' d.1 = a d.1 * g (Γ.hole d) * g (Γ.hole (otherEnd d)) := ha' d
    unfold pivot cornerTerm
    dsimp only
    by_cases hj : j < 0
    · rw [if_pos hj, if_pos hj, if_pos hj, e0, e1, e2, corner_ratio _ _ _ _ _ _ h2 h3]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCorner, holeFrame, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
    · rw [if_neg hj, if_neg hj, if_neg hj, e0, e1, e2]
      rw [show a (Γ.left d).1 * g (Γ.hole d) * g (Γ.hole (Γ.right d)) /
          (a d.1 * g (Γ.hole d) * g (Γ.hole (otherEnd d)) *
            (a (Γ.right d).1 * g (Γ.hole (Γ.right d)) * g (Γ.hole (otherEnd d)))) =
          a (Γ.left d).1 * g (Γ.hole (Γ.right d)) * g (Γ.hole d) /
            (a d.1 * g (Γ.hole (otherEnd d)) * g (Γ.hole d) *
              (a (Γ.right d).1 * g (Γ.hole (otherEnd d)) * g (Γ.hole (Γ.right d)))) by ring,
        corner_ratio _ _ _ _ _ _ h1 h3]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCorner, holeFrame, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
  calc l.stepMatrix a' v * holeFrame (g (pivot v))
      = crossIf l a' v * (aCorner (cornerTerm Γ a' v) * holeFrame (g (pivot v))) := mul_assoc _ _ _
    _ = crossIf l a' v * holeFrame (g (pivot v)) * aCorner (cornerTerm Γ a v) := by
      rw [key, mul_assoc]
    _ = _ := by
      rw [crossIf_scaled l a g hg a' ha', mul_assoc]
      rfl

/-- The transport along a leaf in rescaled decorations. -/
theorem transport_scaled (s : (E × Bool) × ℤ) (n : ℕ) :
    l.transport a' s n * holeFrame (g (pivot (l.rev (l.next^[n] s)))) =
      holeFrame (g (pivot (l.rev s))) * l.transport a s n := by
  induction n with
  | zero => simp [transport_zero]
  | succ n ih =>
    rw [transport_succ, transport_succ, Function.iterate_succ_apply', pivot_rev_next, mul_assoc,
      stepMatrix_scaled l a g hg a' ha', ← mul_assoc, ih, mul_assoc]

variable [Fintype E]

/-- The monodromy around a closed leaf does not feel the decorations. -/
theorem trace_transport_scaled {s : (E × Bool) × ℤ} (hs : s ∈ l.closed) (n : ℕ) :
    Matrix.trace (l.transport a' s (Function.minimalPeriod l.next s) ^ n) =
      Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ n) := by
  obtain ⟨P, h, -, hm, -⟩ := exists_period_of_mem_closed l hs
  have h1 := transport_scaled l a g hg a' ha' s (P + 1)
  rw [h] at h1
  have hu : holeFrame (g (pivot (l.rev s))) * holeFrame (g (pivot (l.rev s)))⁻¹ = 1 ∧
      holeFrame (g (pivot (l.rev s)))⁻¹ * holeFrame (g (pivot (l.rev s))) = 1 := by
    have := hg (pivot (l.rev s))
    constructor <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [holeFrame, Matrix.mul_apply, Fin.sum_univ_two, this]
  let u : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨_, _, hu.1, hu.2⟩
  have h2 : l.transport a' s (P + 1) = (u : Matrix (Fin 2) (Fin 2) K) * l.transport a s (P + 1) *
      ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
    rw [← h1, mul_assoc]
    exact (Units.mul_inv_cancel_right _ u).symm.trans (mul_assoc _ _ _)
  rw [hm, h2, Units.conj_pow, Matrix.trace_units_conj]

/-- The `λ`-length of a leaf that joins two holes is multiplied by the factors of its two
holes. -/
theorem arc_scaled {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    (l.transport a' s (l.lastTime s) * aCross a' (l.lastSwitch s).1.1) 0 1 =
      (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1 *
        (g (pivot (l.rev s)) * g (pivot (l.rev (l.rev (l.lastSwitch s))))) := by
  rw [rev_rev]
  have hz := (lastTime_spec l hs).1
  have h1 : crossIf l a' (l.lastSwitch s) = aCross a' (l.lastSwitch s).1.1 := if_pos hz
  have h2 : crossIf l a (l.lastSwitch s) = aCross a (l.lastSwitch s).1.1 := if_pos hz
  have h3 : (l.transport a' s (l.lastTime s) * crossIf l a' (l.lastSwitch s)) *
      holeFrame (g (pivot (l.lastSwitch s))) =
      holeFrame (g (pivot (l.rev s))) *
        (l.transport a s (l.lastTime s) * crossIf l a (l.lastSwitch s)) := by
    rw [mul_assoc, crossIf_scaled l a g hg a' ha', ← mul_assoc]
    unfold XTropicalPoint.lastSwitch
    rw [transport_scaled l a g hg a' ha', mul_assoc]
  rw [h1, h2] at h3
  have h4 := congrFun (congrFun h3 0) 1
  simp [holeFrame, Matrix.mul_apply, Fin.sum_univ_two] at h4
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  have := hg (pivot (l.lastSwitch s))
  field_simp at h4
  linear_combination h4

omit hg ha'

/-- The number of ends of curves at the hole `p`: the first diagonal pieces of the leaves that
come out of a winding around `p`, each leaf being read in both directions. -/
noncomputable def endsAt (p : Γ.Hole) : ℕ :=
  (l.initial.filter fun s => pivot (l.rev s) = p).card

/-- **The weight of the ends at a hole is the absolute value of the sum of the coordinates around
it**, as the source states after Theorem 12.1. -/
theorem endsAt_eq_natAbs_holeSum (p : Γ.Hole) : endsAt l p = (l.holeSum p).natAbs := by
  classical
  let T : Finset ((E × Bool) × ℤ) :=
    l.switches.filter fun t => (∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] t)) ∧ pivot t = p
  have hT : endsAt l p = T.card := by
    refine Finset.card_nbij' l.rev l.rev ?_ ?_ (fun s _ => rev_rev l s) (fun s _ => rev_rev l s)
    · intro s hs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_initial_iff] at hs
      simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, mem_switches]
      exact ⟨(isSwitch_rev l s).2 hs.1.1, hs.1.2, hs.2⟩
    · intro t ht
      simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, mem_switches] at ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_initial_iff, rev_rev]
      exact ⟨⟨(isSwitch_rev l t).2 ht.1, ht.2.1⟩, ht.2.2⟩
  have hwalk : ∀ (σ : Equiv.Perm (E × Bool)) (t : ℕ) (d : E × Bool) (j : ℤ),
      ((walk l σ)^[t] (d, j)).2 = j + runningSum σ (fun d => l.coord d.1) d t := by
    intro σ t
    induction t with
    | zero => intro d j; simp [runningSum]
    | succ t ih =>
      intro d j
      rw [Function.iterate_succ_apply, show walk l σ (d, j) = (σ d, j + l.coord (σ d).1) from rfl,
        ih, runningSum_succ']
      ring
  have hleft : ∀ (d : E × Bool) (j : ℤ), j < 0 →
      ((∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] (d, j))) ↔
        ∀ t, j + runningSum Γ.left (fun d => l.coord d.1) d t < 0) := by
    intro d j hj
    simp only [← hwalk]
    constructor
    · intro h t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        rcases t with - | t
        · exact hj
        · have h1 := h t
          rw [next_iterate_left l (t + 1) (fun u hu => ih u hu) (t + 1) le_rfl,
            Function.iterate_succ_apply', isSwitch_walk_left l (ih t (Nat.lt_succ_self t)),
            ← Function.iterate_succ_apply' (walk l Γ.left)] at h1
          exact not_le.1 h1
    · intro h n
      rw [next_iterate_left l (n + 1) (fun u _ => h u) (n + 1) le_rfl,
        Function.iterate_succ_apply', isSwitch_walk_left l (h n),
        ← Function.iterate_succ_apply' (walk l Γ.left)]
      exact not_le.2 (h (n + 1))
  have hneg : ∀ (σ : Equiv.Perm (E × Bool)) (d : E × Bool) (t : ℕ),
      runningSum σ (fun d => -l.coord d.1) d t = -runningSum σ (fun d => l.coord d.1) d t := by
    intro σ d t
    simp [runningSum]
  have hright : ∀ (d : E × Bool) (j : ℤ), 0 ≤ j →
      ((∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] (d, j))) ↔
        ∀ t, -1 - j + runningSum Γ.right (fun d => -l.coord d.1) d t < 0) := by
    intro d j hj
    have e : (∀ t, -1 - j + runningSum Γ.right (fun d => -l.coord d.1) d t < 0) ↔
        ∀ t, 0 ≤ ((walk l Γ.right)^[t] (d, j)).2 := by
      simp only [hwalk, hneg]
      exact forall_congr' fun t => by omega
    rw [e]
    constructor
    · intro h t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        rcases t with - | t
        · exact hj
        · have h1 := h t
          rw [next_iterate_right l (t + 1) (fun u hu => ih u hu) (t + 1) le_rfl,
            Function.iterate_succ_apply', isSwitch_walk_right l (ih t (Nat.lt_succ_self t)),
            ← Function.iterate_succ_apply' (walk l Γ.right)] at h1
          exact not_lt.1 h1
    · intro h n
      rw [next_iterate_right l (n + 1) (fun u _ => h u) (n + 1) le_rfl,
        Function.iterate_succ_apply', isSwitch_walk_right l (h n),
        ← Function.iterate_succ_apply' (walk l Γ.right)]
      exact not_lt.2 (h (n + 1))
  let F : Finset (E × Bool) := Finset.univ.filter fun d => Γ.hole d = p
  let F' : Finset (E × Bool) := Finset.univ.filter fun d => Γ.hole (otherEnd d) = p
  have hL := card_escape Γ.left (fun d => l.coord d.1) F (fun d => by simp [F, hole_left_eq])
    (fun d hd d' hd' => (hole_eq_iff Γ d d').1 (by
      simp only [F, Finset.mem_filter] at hd hd'
      rw [hd.2, hd'.2]))
    (T.filter fun t => t.2 < 0) (fun x => by
      obtain ⟨d, j⟩ := x
      simp only [T, F, Finset.mem_filter, Finset.mem_univ, true_and, mem_switches]
      constructor
      · rintro ⟨⟨hsw, hend, hp⟩, hj⟩
        dsimp only [XTropicalPoint.IsSwitch] at hsw
        rw [pivot, if_pos hj] at hp
        exact ⟨hp, by omega, hj, (hleft d j hj).1 hend⟩
      · rintro ⟨hp, hc, hj, hend⟩
        exact ⟨⟨Or.inr ⟨hc, hj⟩, (hleft d j hj).2 hend, by rw [pivot, if_pos hj]; exact hp⟩, hj⟩)
  have hR := card_escape Γ.right (fun d => -l.coord d.1) F'
    (fun d => by simp [F', hole_otherEnd_right])
    (fun d hd d' hd' => by
      simp only [F', Finset.mem_filter] at hd hd'
      have h1 := (hole_eq_iff Γ (otherEnd d) (otherEnd d')).1 (by rw [hd.2, hd'.2])
      have h2 := h1.inv.conj (g := otherEnd)
      rw [otherEnd_otherEnd_eq, otherEnd_otherEnd_eq,
        show otherEnd⁻¹ = (otherEnd : Equiv.Perm (E × Bool))
        from Equiv.ext fun d => otherEnd.injective (by simp [otherEnd_otherEnd_eq]),
        ← right_eq_inv_left_conj] at h2
      exact h2)
    ((T.filter fun t => ¬ t.2 < 0).image fun t => (t.1, -1 - t.2)) (fun x => by
      obtain ⟨d, j⟩ := x
      simp only [T, F', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_switches, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨d', j'⟩, ⟨⟨hsw, hend, hp⟩, hj'⟩, rfl, rfl⟩
        simp only [XTropicalPoint.IsSwitch] at hsw
        dsimp only at hsw hj' ⊢
        rw [pivot, if_neg hj'] at hp
        exact ⟨hp, by omega, by omega, (hright d' j' (by omega)).1 hend⟩
      · rintro ⟨hp, hc, hj, hend⟩
        refine ⟨(d, -1 - j), ⟨⟨Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
          (hright d (-1 - j) (by omega)).2 ?_, ?_⟩, by omega⟩,
          rfl, by omega⟩
        · simpa using hend
        · rw [pivot, if_neg (by omega)]
          exact hp)
  rw [Finset.card_image_of_injective _ (fun u v h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (by omega))] at hR
  have hsumL : ∑ d ∈ F, l.coord d.1 = l.holeSum p := by
    rw [Finset.sum_filter]
    rfl
  have hsumR : ∑ d ∈ F', -l.coord d.1 = -l.holeSum p := by
    rw [← hsumL, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_equiv otherEnd (fun d => by simp [F, F']) (fun d _ => rfl)
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun t => t.2 < 0)
  rw [hsumL] at hL
  rw [hsumR, neg_neg] at hR
  omega

include hg ha'

/-- **The function of the curves in rescaled decorations.** It is multiplied, for each hole, by
the factor of the hole to the power of the number of ends at the hole. -/
theorem curveValue_scaled (ha : ∀ e, a e ≠ 0) :
    l.curveValue a' = l.curveValue a * ∏ p, g p ^ (l.holeSum p).natAbs := by
  classical
  have ha'0 : ∀ e, a' e ≠ 0 := fun e => by
    rw [ha' (e, false)]
    exact mul_ne_zero (mul_ne_zero (ha e) (hg _)) (hg _)
  obtain ⟨w, hw, hwinj, hwimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun s => s(s, l.rev (l.lastSwitch s))) (l.initial : Set ((E × Bool) × ℤ))
    (l.initial.image fun s => s(s, l.rev (l.lastSwitch s))) (by
      rw [Finset.coe_image]
      exact Set.surjOn_image _ _)
  have hw' : w ⊆ l.initial := fun s hs => hw hs
  have c := fun (dec : DecidableEq _) (b : E → K) =>
    prod_image_pair dec (s := l.initial) (u := w) (fun s => s(s, l.rev (l.lastSwitch s)))
      (fun s => (l.transport b s (l.lastTime s) * aCross b (l.lastSwitch s).1.1) 0 1)
      (fun _ _ _ hy hxy => arc_eq_of_name_eq l b hy hxy) hw' hwinj hwimg
  have hclosed : ∀ dec : DecidableEq (Sym2 (Cycle (E × Bool)) × K),
      @Finset.image _ _ dec (fun s => (routeClass (l.route s),
        Matrix.trace (l.transport a' s (Function.minimalPeriod l.next s) ^ l.mult s))) l.closed =
      @Finset.image _ _ dec (fun s => (routeClass (l.route s),
        Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ l.mult s))) l.closed :=
    fun dec => Finset.image_congr fun s hs => by
      rw [trace_transport_scaled l a g hg a' ha' (Finset.mem_coe.1 hs)]
  let τ : (E × Bool) × ℤ → (E × Bool) × ℤ := fun s => l.rev (l.lastSwitch s)
  have hτ : ∀ s ∈ l.initial, τ s ∈ l.initial ∧ τ (τ s) = s := fun s hs =>
    ⟨(rev_lastSwitch_mem_initial l hs).1, (rev_lastSwitch_mem_initial l hs).2.2⟩
  have hname : ∀ s ∈ l.initial, s(τ s, τ (τ s)) = s(s, τ s) := fun s hs => by
    rw [(hτ s hs).2, Sym2.eq_swap]
  have hdisj : Disjoint w (w.image τ) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu'
    exact rev_lastSwitch_ne l (hwinj (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv)
      (hname v (hw' hv)))
  have hunion : w ∪ w.image τ = l.initial := by
    refine Finset.Subset.antisymm (Finset.union_subset hw' ?_) fun s hs => ?_
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact (hτ v (hw' hv)).1
    · have h1 : s(s, τ s) ∈ w.image fun s => s(s, l.rev (l.lastSwitch s)) := by
        rw [hwimg]
        exact Finset.mem_image_of_mem _ hs
      obtain ⟨v, hv, hvs⟩ := Finset.mem_image.1 h1
      rcases Sym2.eq_iff.1 hvs with ⟨rfl, -⟩ | ⟨-, h2⟩
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, hv, h2⟩)
  have hG : ∏ s ∈ w, (g (pivot (l.rev s)) * g (pivot (l.rev (τ s)))) =
      ∏ p, g p ^ (l.holeSum p).natAbs := by
    rw [Finset.prod_mul_distrib, ← Finset.prod_image (f := fun s => g (pivot (l.rev s)))
        (g := τ) (fun x hx y hy hxy => ?_),
      ← Finset.prod_union hdisj, hunion, ← Finset.prod_fiberwise _ fun s => pivot (l.rev s)]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [← endsAt_eq_natAbs_holeSum, endsAt]
      exact Finset.prod_eq_pow_card fun s hs => by rw [(Finset.mem_filter.1 hs).2]
    · rw [← (hτ x (hw' hx)).2, hxy, (hτ y (hw' hy)).2]
  unfold XTropicalPoint.curveValue
  rw [c, c, hclosed, mul_assoc, ← hG, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun s hs => arc_scaled l a g hg a' ha' (hw' hs)

omit hg ha'

/-- **The reversed orientations.** The value of the canonical function is the function of the
curves times, for each hole with a negative sum of coordinates, the horocycle length of the hole
to the power of the number of ends there, which is the opposite of that sum. -/
theorem value_eq_curveValue_mul (ha : ∀ e, a e ≠ 0)
    (hh : ∀ p, horocycleLength Γ a p ≠ 0) :
    l.value a = l.curveValue a * ∏ p, horocycleLength Γ a p ^ (-l.holeSum p).toNat := by
  obtain ⟨g, hg⟩ : ∃ g : Γ.Hole → K,
      ∀ p, g p = if p ∈ l.reversedHoles then horocycleLength Γ a p else 1 := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ p, g p ≠ 0 := fun p => by
    rw [hg]
    split_ifs
    · exact hh p
    · exact one_ne_zero
  unfold XTropicalPoint.value
  rw [curveValue_scaled l a g hg0 _ (fun d => by rw [twist_fst, hg, hg]) ha]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hg]
  simp only [XTropicalPoint.reversedHoles, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · congr 1
    omega
  · rw [one_pow, show (-l.holeSum p).toNat = 0 by omega, pow_zero]

end Equivariance

section Closure

variable {E K : Type*} [DecidableEq E] [Field K] {Γ : TrivalentRibbonGraph E}

omit [DecidableEq E] in
/-- The term of a corner is a Laurent monomial in the coordinates. -/
theorem cornerTerm_mem_closure (a : E → K) (s : (E × Bool) × ℤ) :
    cornerTerm Γ a s ∈ Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹) := by
  have h : ∀ e f g : E, a e / (a f * a g) ∈
      Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹) := fun e f g => by
    rw [div_eq_mul_inv, mul_inv]
    exact mul_mem (Subsemiring.subset_closure (Or.inl ⟨e, rfl⟩))
      (mul_mem (Subsemiring.subset_closure (Or.inr ⟨f, rfl⟩))
        (Subsemiring.subset_closure (Or.inr ⟨g, rfl⟩)))
  unfold cornerTerm
  split_ifs
  · exact h _ _ _
  · exact h _ _ _

/-- The transport along the pieces of a leaf has its entries in the semiring generated by the
coordinates and their inverses, and so has a crossing. -/
theorem transport_mem (l : XTropicalPoint Γ) (a : E → K) (s : (E × Bool) × ℤ) (n : ℕ) :
    l.transport a s n ∈
        (Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹)).matrix ∧
      ∀ e, aCross a e ∈
        (Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹)).matrix := by
  have hX : ∀ e : E, aCross a e ∈
      (Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹)).matrix := fun e =>
    mem_matrix_of _ (zero_mem _) (Subsemiring.subset_closure (Or.inl ⟨e, rfl⟩))
      (Subsemiring.subset_closure (Or.inr ⟨e, rfl⟩)) (zero_mem _)
  refine ⟨list_prod_mem fun M hM => ?_, hX⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hM
  refine mul_mem ?_ (mem_matrix_of _ (one_mem _) (zero_mem _) (cornerTerm_mem_closure a _)
    (one_mem _))
  split_ifs
  · exact hX _
  · exact one_mem _

variable [Fintype E]

/-- The horocycle length of a hole is a Laurent polynomial with natural coefficients in the
coordinates in which it is computed. -/
theorem horocycleLength_mem_closure (T : E → K) (q : Γ.Hole) :
    horocycleLength Γ T q ∈ Subsemiring.closure (Set.range T ∪ Set.range fun e => (T e)⁻¹) := by
  refine sum_mem fun d _ => ?_
  split_ifs
  · rw [div_eq_mul_inv, mul_inv]
    exact mul_mem (Subsemiring.subset_closure (Or.inl ⟨_, rfl⟩))
      (mul_mem (Subsemiring.subset_closure (Or.inr ⟨_, rfl⟩))
        (Subsemiring.subset_closure (Or.inr ⟨_, rfl⟩)))
  · exact zero_mem _

/-- The function of the curves of a tropical point is a sum of Laurent monomials in the
coordinates of the point of the `A`-space at which it is taken. -/
theorem curveValue_mem_closure (l : XTropicalPoint Γ) (a : E → K) :
    l.curveValue a ∈ Subsemiring.closure (Set.range a ∪ Set.range fun e => (a e)⁻¹) := by
  classical
  refine mul_mem (prod_mem fun p hp => ?_) (prod_mem fun p hp => ?_)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
    exact trace_mem _ (pow_mem (transport_mem l a _ _).1 _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
    exact mul_mem (transport_mem l a _ _).1 ((transport_mem l a s 0).2 _) 0 1

end Closure

end ConjectureProofs.FGDuality.IXFlip
