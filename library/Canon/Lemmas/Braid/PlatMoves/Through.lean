import Canon.Lemmas.Braid.PlatWalk
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# The walk of a plat closure that passes straight through some crossings

When the strands through some crossings of a link diagram are pulled straight, the new arcs are
found by following the old arcs and passing straight through these crossings
(`Diagram.PD.Exits`, `Diagram.PD.straightened_eq_of_exits`). For the plat closure of a braid word
this is again a walk through the half-edges of the picture. This file defines that walk and
compares it with the walk of another word, of a different length: the case of a word from which
two letters have been removed.

## Main definitions and statements

* `Braid.PlatModel.walk_sim`: if a relation between the points of two walks is kept by the
  steps, where each step of the first walk is answered by any number of steps of the second one,
  then the first marked points that the two walks meet correspond.
* `Braid.PlatModel.throughStep`, `Braid.PlatModel.isOuterDart`: the walk that passes straight
  through the crossings, and the ends of the crossings away from a list where it stops.
* `Braid.PlatModel.exits_of_walk`: such a walk gives a path `Diagram.PD.Exits`.
* `Braid.PlatModel.exits_conj`: a relation between the half-edges of two words that is kept by
  the walk of the first and the walk of the second that passes through the crossings of a list
  carries the arcs of the first plat closure to such paths of the second.
-/

namespace Braid

namespace PlatModel

/-- A relation `R` between the points of two walks `f` and `f'`, which stop at the points marked
by `D` and `D'`. Suppose that whenever `y` and `y'` are related and `y` is marked, the second walk
started at `y'` meets its first marked point at a point in the relation `T` to `y`, and whenever
`y` is not marked, some iterate of `y'` under `f'`, with no marked point before it, is related to
`f y`. Then the first marked points that the two walks meet from related points are in the
relation `T`. -/
theorem walk_sim {H H' : Type*} (f : H → H) (f' : H' → H') (D : H → Bool) (D' : H' → Bool)
    (R T : H → H' → Prop)
    (hdart : ∀ y y', R y y' → D y = true →
      ∃ m, D' (f'^[m] y') = true ∧ (∀ j < m, D' (f'^[j] y') = false) ∧ T y (f'^[m] y'))
    (hstep : ∀ y y', R y y' → D y = false →
      ∃ m, (∀ j < m, D' (f'^[j] y') = false) ∧ R (f y) (f'^[m] y'))
    (k : ℕ) (y : H) (y' : H') (hR : R y y') (hk : D (f^[k] y) = true)
    (hmin : ∀ j < k, D (f^[j] y) = false) :
    ∃ k', D' (f'^[k'] y') = true ∧ (∀ j < k', D' (f'^[j] y') = false) ∧
      T (f^[k] y) (f'^[k'] y') := by
  induction k generalizing y y' with
  | zero => exact hdart y y' hR hk
  | succ k ih =>
    have h0 : D y = false := hmin 0 (Nat.succ_pos k)
    obtain ⟨m, hm, hR'⟩ := hstep y y' hR h0
    have hk' : D (f^[k] (f y)) = true := by
      rwa [Function.iterate_succ_apply] at hk
    have hmin' : ∀ j < k, D (f^[j] (f y)) = false := fun j hj => by
      have := hmin (j + 1) (Nat.succ_lt_succ hj)
      rwa [Function.iterate_succ_apply] at this
    obtain ⟨k'', h1, h2, h3⟩ := ih (f y) (f'^[m] y') hR' hk' hmin'
    refine ⟨k'' + m, ?_, ?_, ?_⟩
    · rwa [Function.iterate_add_apply]
    · intro j hj
      by_cases hjm : j < m
      · exact hm j hjm
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hjm)
        rw [Nat.add_comm, Function.iterate_add_apply]
        exact h2 i (by omega)
    · have e1 : f^[k + 1] y = f^[k] (f y) := Function.iterate_succ_apply f k y
      have e2 : f'^[k'' + m] y' = f'^[k''] (f'^[m] y') := Function.iterate_add_apply f' k'' m y'
      rw [e1, e2]
      exact h3

section Through

variable {n : ℕ} (W : List (Fin (2 * n - 1) × Bool))

/-- The arc of the plat closure at the end `d` of a crossing ends at the first end of a crossing
that the walk started behind `d` meets. -/
theorem platDart_edge (d : Fin W.length × ZMod 4) {k : ℕ}
    (hk : platIsDart W ((platStep W)^[k] (platFlip (platDart W d))) = true)
    (hmin : ∀ j < k, platIsDart W ((platStep W)^[j] (platFlip (platDart W d))) = false) :
    platDart W ((platClosure n W).edge d) = (platStep W)^[k] (platFlip (platDart W d)) :=
  (reach_edge W d).unique ⟨k, rfl, hk, hmin⟩

/-- Whether a half-edge is an end of a crossing that does not belong to the list `cs`. -/
def isOuterDart (cs : List (Fin W.length)) (y : ℕ × ℕ × Bool) : Bool :=
  platIsDart W y && decide (∀ c ∈ cs, c.val ≠ (platSlot W y).1)

/-- One step of the walk that passes straight through the crossings: from an end of a crossing
to the half-edge behind the opposite end of that crossing, and from any other half-edge along its
piece of strand to the half-edge on the other side of the point reached. -/
def throughStep (y : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  if h : platIsDart W y = true then
    platFlip (platDart W (⟨(platSlot W y).1, (exists_platDart_platSlot W h).fst⟩,
      (platSlot W y).2 + 2))
  else platStep W y

/-- At a half-edge that is not an end of a crossing, the walk that passes straight through the
crossings takes the same step as the walk along the strands. -/
theorem throughStep_of_not_isDart {y : ℕ × ℕ × Bool} (h : platIsDart W y = false) :
    throughStep W y = platStep W y := by
  unfold throughStep
  rw [dif_neg (by simp [h])]

/-- From the end `e.2` of the crossing at level `e.1`, the walk that passes straight through the
crossings goes to the half-edge on the other side of the line from the opposite end `e.2 + 2` of the
same crossing. -/
theorem throughStep_platDart (e : Fin W.length × ZMod 4) :
    throughStep W (platDart W e) = platFlip (platDart W (e.1, e.2 + 2)) := by
  have hd := (platDart_spec W e).2.1
  have hs := (platDart_spec W e).2.2
  unfold throughStep
  rw [dif_pos hd]
  congr 2
  exact Prod.ext (Fin.ext (congrArg Prod.fst hs)) (congrArg (fun x : ℕ × ZMod 4 => x.2 + 2) hs)

/-- The end `e.2` of the crossing `e.1` is an end of a crossing that does not belong to the list
`cs` exactly when `e.1` is not in `cs`. -/
theorem isOuterDart_platDart {cs : List (Fin W.length)} (e : Fin W.length × ZMod 4) :
    isOuterDart W cs (platDart W e) = true ↔ e.1 ∉ cs := by
  have hd := (platDart_spec W e).2.1
  have hs := (platDart_spec W e).2.2
  unfold isOuterDart
  rw [hd, hs, Bool.true_and, decide_eq_true_iff]
  constructor
  · exact fun h he => h e.1 he rfl
  · exact fun h c hc hce => h (by rwa [← Fin.ext hce])

/-- A half-edge that is not an end of a crossing is not, for any list `cs`, an end of a crossing
that does not belong to `cs`. -/
theorem isOuterDart_of_not_isDart {cs : List (Fin W.length)} {y : ℕ × ℕ × Bool}
    (h : platIsDart W y = false) : isOuterDart W cs y = false := by
  unfold isOuterDart
  rw [h, Bool.false_and]

/-- **The path through the crossings of a list.** If the walk that passes straight through the
crossings, started behind the end `d₁` of a crossing, arrives at the end `d₂` of a crossing away
from the list `cs`, and meets no end of a crossing away from the list before, then `d₂` is
reached from the other end of the arc of `d₁` by passing straight through the crossings of
`cs`. -/
theorem exits_of_walk (cs : List (Fin W.length)) (k : ℕ) :
    ∀ d₁ d₂ : Fin W.length × ZMod 4, d₂.1 ∉ cs →
      (throughStep W)^[k] (platFlip (platDart W d₁)) = platDart W d₂ →
      (∀ j < k, isOuterDart W cs ((throughStep W)^[j] (platFlip (platDart W d₁))) = false) →
      (platClosure n W).Exits cs ((platClosure n W).edge d₁) d₂ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d₁ d₂ hd₂ hk hmin
    have hex : ∃ j, platIsDart W ((throughStep W)^[j] (platFlip (platDart W d₁))) = true :=
      ⟨k, by rw [hk]; exact (platDart_spec W d₂).2.1⟩
    classical
    let k₀ := Nat.find hex
    have hk₀ : platIsDart W ((throughStep W)^[k₀] (platFlip (platDart W d₁))) = true :=
      Nat.find_spec hex
    have hk₀min : ∀ j < k₀,
        platIsDart W ((throughStep W)^[j] (platFlip (platDart W d₁))) = false := fun j hj => by
      have := Nat.find_min hex hj
      simpa using this
    have hk₀le : k₀ ≤ k := Nat.find_min' hex (by rw [hk]; exact (platDart_spec W d₂).2.1)
    -- up to the first end of a crossing the walk is the walk of the word
    have hsame : ∀ j ≤ k₀, (throughStep W)^[j] (platFlip (platDart W d₁)) =
        (platStep W)^[j] (platFlip (platDart W d₁)) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihj (by omega)]
        exact throughStep_of_not_isDart W (hk₀min j (by omega))
    have hedge : platDart W ((platClosure n W).edge d₁) =
        (throughStep W)^[k₀] (platFlip (platDart W d₁)) := by
      rw [hsame k₀ le_rfl]
      apply platDart_edge
      · rw [← hsame k₀ le_rfl]; exact hk₀
      · intro j hj
        rw [← hsame j hj.le]; exact hk₀min j hj
    rcases Nat.lt_or_ge k₀ k with hlt | hge
    · -- the first end of a crossing belongs to the list: pass through
      have hin : ((platClosure n W).edge d₁).1 ∈ cs := by
        by_contra hnot
        have := (isOuterDart_platDart W (cs := cs) ((platClosure n W).edge d₁)).2 hnot
        rw [hedge, hmin k₀ hlt] at this
        exact Bool.noConfusion this
      refine Diagram.PD.Exits.step hin ?_
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + (k₀ + 1) := ⟨k - (k₀ + 1), by omega⟩
      have hnext : (throughStep W)^[k₀ + 1] (platFlip (platDart W d₁)) =
          platFlip (platDart W ((platClosure n W).opp ((platClosure n W).edge d₁))) := by
        rw [Function.iterate_succ_apply', ← hedge]
        exact throughStep_platDart W ((platClosure n W).edge d₁)
      apply ih k' (by omega) _ d₂ hd₂
      · rw [← hnext, ← Function.iterate_add_apply]; exact hk
      · intro j hj
        rw [← hnext, ← Function.iterate_add_apply]
        exact hmin _ (by omega)
    · have hkk : k₀ = k := le_antisymm hk₀le hge
      have : (platClosure n W).edge d₁ = d₂ := by
        apply platDart_injective W
        rw [hedge, hkk, hk]
      rw [this]
      exact Diagram.PD.Exits.done hd₂

end Through

/-- **Comparison of a plat closure with another one pulled straight.** Let `cs` be a list of
crossings of the word `W`, let `σ` send the ends of the crossings of the word `w` to ends of
crossings of `W` away from `cs`, and let `R` be a relation between the half-edges of the two
pictures such that

* the half-edges behind the ends `d` and `σ d` are related;
* if `y` and `y'` are related and `y` is an end of a crossing of `w`, then the walk of `W` that
  passes straight through the crossings, started at `y'`, arrives at the end that `σ` assigns to
  `y` and meets no end of a crossing away from `cs` before;
* if `y` and `y'` are related and `y` is not an end of a crossing of `w`, then the next half-edge
  of the walk of `w` is related to some half-edge of that walk of `W` started at `y'`, before
  which it meets no end of a crossing away from `cs`.

Then the end `σ (e d)`, where `e d` is the other end of the arc of `d` in the plat closure of
`w`, is reached from the other end of the arc of `σ d` in the plat closure of `W` by passing
straight through the crossings of `cs`. -/
theorem exits_conj {n : ℕ} {w W : List (Fin (2 * n - 1) × Bool)} (cs : List (Fin W.length))
    (σ : Fin w.length × ZMod 4 → Fin W.length × ZMod 4) (hσ : ∀ d, (σ d).1 ∉ cs)
    (R : ℕ × ℕ × Bool → ℕ × ℕ × Bool → Prop)
    (hstart : ∀ d, R (platFlip (platDart w d)) (platFlip (platDart W (σ d))))
    (hdart : ∀ y y', R y y' → platIsDart w y = true →
      ∃ m, (∀ j < m, isOuterDart W cs ((throughStep W)^[j] y') = false) ∧
        ∀ d, platDart w d = y → platDart W (σ d) = (throughStep W)^[m] y')
    (hstep : ∀ y y', R y y' → platIsDart w y = false →
      ∃ m, (∀ j < m, isOuterDart W cs ((throughStep W)^[j] y') = false) ∧
        R (platStep w y) ((throughStep W)^[m] y'))
    (d : Fin w.length × ZMod 4) :
    (platClosure n W).Exits cs ((platClosure n W).edge (σ d))
      (σ ((platClosure n w).edge d)) := by
  obtain ⟨k, h1, h2, h3⟩ := reach_edge w d
  have hdart' : ∀ y y', R y y' → platIsDart w y = true →
      ∃ m, isOuterDart W cs ((throughStep W)^[m] y') = true ∧
        (∀ j < m, isOuterDart W cs ((throughStep W)^[j] y') = false) ∧
        ∀ d, platDart w d = y → platDart W (σ d) = (throughStep W)^[m] y' := by
    intro y y' hR hy
    obtain ⟨m, hm, hT⟩ := hdart y y' hR hy
    obtain ⟨hlt, hds⟩ := exists_platDart_platSlot w hy
    refine ⟨m, ?_, hm, hT⟩
    rw [← hT _ hds]
    exact (isOuterDart_platDart W _).2 (hσ _)
  obtain ⟨k', -, hmin', hT⟩ := walk_sim (platStep w) (throughStep W) (platIsDart w)
    (isOuterDart W cs) R (fun y y' => ∀ d, platDart w d = y → platDart W (σ d) = y')
    hdart' hstep k _ _ (hstart d) (by rw [h1]; exact h2) h3
  exact exits_of_walk W cs k' (σ d) _ (hσ _) (hT _ h1.symm).symm hmin'

end PlatModel

end Braid
