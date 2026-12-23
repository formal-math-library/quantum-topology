/-
Curves in the cube that leave it at given points.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Heights
import Canon.Lemmas.FieldTheoryResults.FramedCurves.MovingCurves

/-!
# Curves in the cube with given ends

Finitely many arcs and circles in the cube, of which the arcs leave it vertically at given points of
the bottom and of the top.  Corresponding points of two such systems of curves are joined by
straight lines through such systems.

## Main definitions

* `FieldTheoryResults.FramedCurves.HasEnds e P A`: the curves `A` leave the cube at the points `P`, as `e`
  tells.

## Main results

* `FieldTheoryResults.FramedCurves.HasEnds.interpolate`
* `FieldTheoryResults.FramedCurves.HasEnds.eq_of_eq`: outside the cube the arcs are disjoint.
* `FieldTheoryResults.FramedCurves.HasEnds.exists_deriv_beyond`: there the velocities are vertical.
-/

open Set Filter Topology Function
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {α β : Type*}

/-- The direction out of the cube at an end: downwards at the bottom, upwards at the top. -/
def outward (z : Fin a.length ⊕ Fin b.length) : EuclideanSpace ℝ (Fin (k + 2)) :=
  z.elim (fun _ => -up k) fun _ => up k

/-- The parameter at the distance `u` beyond one of the ends `0`, `1` of the unit interval. -/
def beyond (ε : Bool) (u : ℝ) : ℝ := bif ε then 1 + u else -u

@[simp]
theorem beyond_false (u : ℝ) : beyond false u = -u := rfl

@[simp]
theorem beyond_true (u : ℝ) : beyond true u = 1 + u := rfl

theorem injective_beyond_zero : Injective fun ε => beyond ε 0 := by
  rintro (_ | _) (_ | _) h <;> simp at h ⊢

/-- A parameter outside the open unit interval lies beyond an end. -/
theorem exists_beyond_eq {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : ∃ ε u, 0 ≤ u ∧ beyond ε u = t := by
  by_cases h : t ≤ 0
  · exact ⟨false, -t, by linarith, by simp [beyond]⟩
  · have h1 : 1 ≤ t := not_lt.1 fun h1 => ht ⟨not_le.1 h, h1⟩
    exact ⟨true, t - 1, by linarith, by simp [beyond]⟩

/-- The parameters beyond an end lie outside the open unit interval. -/
theorem beyond_notMem (ε : Bool) {u : ℝ} (hu : 0 ≤ u) : beyond ε u ∉ Ioo (0 : ℝ) 1 := by
  cases ε
  · exact fun h => (neg_nonpos.2 hu).not_gt h.1
  · exact fun h => (le_add_of_nonneg_right hu).not_gt h.2

/-- The arcs, numbered by `α`, and the circles, numbered by `β`, lie in the cube, and the arcs are
continued vertically from the points `P` on, as `e` tells. -/
structure HasEnds (e : α × Bool ≃ Fin a.length ⊕ Fin b.length)
    (P : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2)))
    (A : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  bottom r : P (.inl r) height ∈ Ico (0 : ℝ) (1 / 2)
  top r : P (.inr r) height ∈ Ioc (1 / 2 : ℝ) 1
  depth_eq z j : P z (depth j) = 1 / 2
  strictMono_bottom : StrictMono fun r => P (.inl r) row
  strictMono_top : StrictMono fun r => P (.inr r) row
  beyond_eq i ε : ∃ c > 0, ∀ u, 0 ≤ u →
    A (.inl i) (beyond ε u) = P (e (i, ε)) + (c * u) • outward (e (i, ε))
  arc_inside i : ∀ t ∈ Ioo (0 : ℝ) 1, A (.inl i) t height ∈ Ioo (0 : ℝ) 1
  circle_inside j t : A (.inr j) t height ∈ Ioo (0 : ℝ) 1
  mem_Ioo i t (l : Fin (k + 1)) : A i t l.castSucc ∈ Ioo (0 : ℝ) 1

namespace HasEnds

variable {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
  {P Q : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))}
  {A B : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}

/-- Straight lines join two systems of curves with the same ends through such systems. -/
theorem interpolate (hA : HasEnds e P A) (hB : HasEnds e Q B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasEnds e (fun z => P z + r • (Q z - P z)) fun i t => A i t + r • (B i t - A i t) := by
  have key : ∀ {s : Set ℝ} {x y : ℝ}, Convex ℝ s → x ∈ s → y ∈ s → x + r * (y - x) ∈ s :=
    fun hs hx hy => hs.add_smul_sub_mem hx hy hr
  have hm : ∀ {ι : Type} [Preorder ι] {f g : ι → ℝ}, StrictMono f → StrictMono g →
      StrictMono fun i => f i + r * (g i - f i) := fun hf hg i j hij => by
    have h1 := hf hij
    have h2 := hg hij
    rcases hr.1.eq_or_lt with h | h
    · simpa [← h] using h1
    · nlinarith [hr.2]
  refine
    { bottom := fun r => key (convex_Ico _ _) (hA.bottom r) (hB.bottom r)
      top := fun r => key (convex_Ioc _ _) (hA.top r) (hB.top r)
      depth_eq := fun z j => by simp [hA.depth_eq, hB.depth_eq]
      strictMono_bottom := hm hA.strictMono_bottom hB.strictMono_bottom
      strictMono_top := hm hA.strictMono_top hB.strictMono_top
      beyond_eq := fun i ε => ?_
      arc_inside := fun i t ht => key (convex_Ioo _ _) (hA.arc_inside i t ht) (hB.arc_inside i t ht)
      circle_inside := fun j t => key (convex_Ioo _ _) (hA.circle_inside j t) (hB.circle_inside j t)
      mem_Ioo := fun i t l => key (convex_Ioo _ _) (hA.mem_Ioo i t l) (hB.mem_Ioo i t l) }
  obtain ⟨c, hc, h⟩ := hA.beyond_eq i ε
  obtain ⟨d, hd, h'⟩ := hB.beyond_eq i ε
  refine ⟨c + r * (d - c), key (convex_Ioi 0) (show c ∈ Ioi 0 from hc) hd, fun u hu => ?_⟩
  rw [h u hu, h' u hu]
  module

/-- Beyond the ends only the height changes. -/
theorem outward_apply_of_ne (z : Fin a.length ⊕ Fin b.length) {l : Fin (k + 2)} (hl : l ≠ height) :
    outward z l = 0 := by
  rcases z with r | r <;> simp [outward, up, hl]

/-- The curve at the bottom goes down, the one at the top goes up. -/
theorem outward_apply_height (z : Fin a.length ⊕ Fin b.length) :
    (outward z : EuclideanSpace ℝ (Fin (k + 2))) height = z.elim (fun _ => -1) fun _ => 1 := by
  rcases z with r | r <;> simp [outward, up]

/-- Outside the cube the arcs are disjoint and injective. -/
theorem eq_of_eq (h : HasEnds e P A) {i i' : α} {t t' : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1)
    (ht' : t' ∉ Ioo (0 : ℝ) 1) (heq : A (.inl i) t = A (.inl i') t') : i = i' ∧ t = t' := by
  obtain ⟨ε, u, hu, rfl⟩ := exists_beyond_eq ht
  obtain ⟨ε', u', hu', rfl⟩ := exists_beyond_eq ht'
  obtain ⟨c, hc, h1⟩ := h.beyond_eq i ε
  obtain ⟨c', hc', h2⟩ := h.beyond_eq i' ε'
  have hrow : (row : Fin (k + 2)) ≠ height := (Fin.castSucc_lt_last _).ne
  have h3 : P (e (i, ε)) row = P (e (i', ε')) row := by
    have := congrArg (fun x => x row) heq
    simpa [h1 u hu, h2 u' hu', outward_apply_of_ne _ hrow] using this
  have h4 : P (e (i, ε)) height + c * u * (e (i, ε)).elim (fun _ => -1) (fun _ => 1) =
      P (e (i', ε')) height + c' * u' * (e (i', ε')).elim (fun _ => -1) fun _ => 1 := by
    have := congrArg (fun x => x height) heq
    simpa [h1 u hu, h2 u' hu', outward_apply_height] using this
  have hz : e (i, ε) = e (i', ε') := by
    have h5 : 0 ≤ c * u := by positivity
    have h6 : 0 ≤ c' * u' := by positivity
    rcases hz : e (i, ε) with r | r <;> rcases hz' : e (i', ε') with r' | r'
    · exact congrArg _ (h.strictMono_bottom.injective (by simpa [hz, hz'] using h3))
    · have h7 := (h.bottom r).2
      have h8 := (h.top r').1
      simp only [hz, hz', Sum.elim_inl, Sum.elim_inr] at h4
      linarith
    · have h7 := (h.bottom r').2
      have h8 := (h.top r).1
      simp only [hz, hz', Sum.elim_inl, Sum.elim_inr] at h4
      linarith
    · exact congrArg _ (h.strictMono_top.injective (by simpa [hz, hz'] using h3))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.injective hz)
  have h5 : c * u = c * u' := by
    have := congrArg (fun x => x height) (heq.trans (h1 u' hu'))
    rw [h1 u hu] at this
    rcases hz' : e (i, ε) with r | r <;> simpa [hz', outward, up] using this
  exact ⟨rfl, by rw [mul_left_cancel₀ hc.ne' h5]⟩

/-- Beyond an end the velocity is constant and vertical. -/
theorem exists_deriv_beyond (h : HasEnds e P A) {i : α} (hA : Differentiable ℝ (A (.inl i)))
    (ε : Bool) : ∃ c : ℝ, 0 < c ∧ ∀ u, 0 ≤ u →
      deriv (A (.inl i)) (beyond ε u) = c • (bif ε then (1 : ℝ) else -1) • outward (e (i, ε)) := by
  obtain ⟨c, hc, h1⟩ := h.beyond_eq i ε
  refine ⟨c, hc, fun u hu => ?_⟩
  cases ε
  · have hd : HasDerivWithinAt (A (.inl i)) (c • (-1 : ℝ) • outward (e (i, false)))
        (Iic 0) (-u) := by
      have h2 : HasDerivAt (fun t : ℝ => P (e (i, false)) + (c * -t) • outward (e (i, false)))
          ((c * -1) • outward (e (i, false))) (-u) :=
        (((hasDerivAt_id (-u)).neg.const_mul c).smul_const _).const_add _
      rw [smul_smul]
      refine h2.hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · simpa [beyond] using h1 (-t) (neg_nonneg.2 ht)
      · simpa [beyond] using h1 u hu
    exact (uniqueDiffOn_Iic 0 (-u) (neg_nonpos.2 hu)).eq_deriv _
      (hA (-u)).hasDerivAt.hasDerivWithinAt hd
  · have hd : HasDerivWithinAt (A (.inl i)) (c • (1 : ℝ) • outward (e (i, true)))
        (Ici 1) (1 + u) := by
      have h2 : HasDerivAt (fun t : ℝ => P (e (i, true)) + (c * (t - 1)) • outward (e (i, true)))
          ((c * 1) • outward (e (i, true))) (1 + u) :=
        ((((hasDerivAt_id (1 + u)).sub_const 1).const_mul c).smul_const _).const_add _
      rw [smul_smul]
      refine h2.hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · simpa [beyond] using h1 (t - 1) (sub_nonneg.2 ht)
      · simpa [beyond] using h1 u hu
    exact (uniqueDiffOn_Ici 1 (1 + u) (by simpa using hu)).eq_deriv _
      (hA (1 + u)).hasDerivAt.hasDerivWithinAt hd

end HasEnds

end FieldTheoryResults.FramedCurves
