import Canon.Braid.Plat

/-!
# Walks along the strands of a plat closure

The arcs of the plat closure of a braid word are found by following the strands through the
half-edges of the picture (`Braid.platStrand`). This file states that rule as a relation between
half-edges, which is convenient when the plat closures of two words are compared: a walk of one
word is carried, step by step, to a walk of the other.

## Main definitions and statements

* `Braid.PlatModel.platStep`: one step of the walk, along a piece of strand and across the line
  at its other end.
* `Braid.PlatModel.Reach`: the walk from a half-edge first meets an end of a crossing at a given
  half-edge.
* `Braid.PlatModel.Reach.induction`: induction along a walk.
* `Braid.PlatModel.Reach.transfer`: the walks of two words of the same length that differ in a
  region of the picture.
* `Braid.PlatModel.edge_eq_of_reach`, `Braid.PlatModel.reach_edge`: the arc of the plat closure at
  an end `d` of a crossing ends at `d'` exactly if the walk from the other side of `d` first
  meets an end of a crossing at `d'`.
-/

namespace Braid.PlatModel

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- One step of the walk along a strand: from a half-edge to the other end of the piece of
strand that it begins, and then to the other side of the line reached. -/
def platStep (x : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  platFlip (platAcross w x)

/-- The step from the half-edge below the line `l` at the position `p` leads to the half-edge below
the line `l + 1` at the same position if `l < w.length`, and otherwise to the half-edge above the
line `l` at the partner position `platMate p`. -/
theorem platStep_true (l p : ℕ) :
    platStep w (l, p, true) =
      if l < w.length then (l + 1, p, true) else (l, platMate p, false) := by
  simp only [platStep, platAcross]
  split_ifs <;> simp [platFlip]

/-- The step from the half-edge above the line `l` at the position `p` leads to the half-edge above
the line `l - 1` at the same position if `0 < l`, and otherwise to the half-edge below the line `l`
at the partner position `platMate p`. -/
theorem platStep_false (l p : ℕ) :
    platStep w (l, p, false) = if 0 < l then (l - 1, p, false) else (l, platMate p, true) := by
  simp only [platStep, platAcross]
  split_ifs <;> simp [platFlip]

/-- The half-edge below the line `l` at the position `p` is an end of a crossing exactly if the
letter at the level `l` crosses the position `p`. -/
theorem platIsDart_true (l p : ℕ) : platIsDart w (l, p, true) = platTouches w l p := rfl

/-- The half-edge above the line `l` at the position `p` is an end of a crossing exactly if `l ≠ 0`
and the letter at the level `l - 1` crosses the position `p`. -/
theorem platIsDart_false (l p : ℕ) :
    platIsDart w (l, p, false) = (l != 0 && platTouches w (l - 1) p) := rfl

/-- The half-edge above the line `l + 1` at the position `p` is an end of a crossing exactly if the
letter at the level `l` crosses the position `p`. -/
theorem platIsDart_succ_false (l p : ℕ) : platIsDart w (l + 1, p, false) = platTouches w l p := by
  rw [platIsDart_false]
  simp

/-- For `l < w.length` the step from the half-edge below the line `l` leads to the half-edge below
the line `l + 1` at the same position. -/
theorem platStep_of_lt {l : ℕ} (h : l < w.length) (p : ℕ) :
    platStep w (l, p, true) = (l + 1, p, true) := by
  rw [platStep_true, if_pos h]

/-- The step from the half-edge above the line `l + 1` leads to the half-edge above the line `l` at
the same position. -/
theorem platStep_succ_false (l p : ℕ) : platStep w (l + 1, p, false) = (l, p, false) := by
  rw [platStep_false, if_pos (Nat.succ_pos l)]
  rfl

/-- The letters of a word that is put together from two words. -/
theorem platTouches_append (u v : List (Fin (2 * n - 1) × Bool)) (l p : ℕ) :
    platTouches (u ++ v) l p =
      if l < u.length then platTouches u l p else platTouches v (l - u.length) p := by
  unfold platTouches
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega)]

/-- The letter at the level `0` of the word `x :: v` crosses the position `p` exactly if `p` is
`x.1` or `x.1 + 1`. -/
theorem platTouches_cons_zero (x : Fin (2 * n - 1) × Bool) (v : List (Fin (2 * n - 1) × Bool))
    (p : ℕ) : platTouches (x :: v) 0 p = (p == x.1.val || p == x.1.val + 1) := rfl

/-- The letter at the level `l + 1` of the word `x :: v` crosses the position `p` exactly if the
letter at the level `l` of the word `v` does. -/
theorem platTouches_cons_succ (x : Fin (2 * n - 1) × Bool) (v : List (Fin (2 * n - 1) × Bool))
    (l p : ℕ) : platTouches (x :: v) (l + 1) p = platTouches v l p := by
  simp [platTouches]

/-- The walk from the half-edge `x` first meets an end of a crossing at the half-edge `y`. -/
def Reach (x y : ℕ × ℕ × Bool) : Prop :=
  ∃ k, (platStep w)^[k] x = y ∧ platIsDart w y = true ∧
    ∀ j < k, platIsDart w ((platStep w)^[j] x) = false

variable {w}

/-- The walk from a half-edge that is an end of a crossing first meets an end of a crossing at that
half-edge. -/
theorem Reach.refl {x : ℕ × ℕ × Bool} (hx : platIsDart w x = true) : Reach w x x :=
  ⟨0, rfl, hx, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- If the half-edge `x` is not an end of a crossing and the walk from the half-edge `platStep w x`
first meets an end of a crossing at `y`, then so does the walk from `x`. -/
theorem Reach.step {x y : ℕ × ℕ × Bool} (hx : platIsDart w x = false)
    (h : Reach w (platStep w x) y) : Reach w x y := by
  obtain ⟨k, h1, h2, h3⟩ := h
  refine ⟨k + 1, by rw [Function.iterate_succ_apply]; exact h1, h2, fun j hj => ?_⟩
  cases j with
  | zero => exact hx
  | succ j =>
    rw [Function.iterate_succ_apply]
    exact h3 j (by omega)

/-- The half-edge at which a walk first meets an end of a crossing is an end of a crossing. -/
theorem Reach.isDart {x y : ℕ × ℕ × Bool} (h : Reach w x y) : platIsDart w y = true :=
  h.elim fun _ hk => hk.2.1

/-- The walk from a half-edge meets its first end of a crossing at one half-edge only. -/
theorem Reach.unique {x y y' : ℕ × ℕ × Bool} (h : Reach w x y) (h' : Reach w x y') : y = y' := by
  obtain ⟨k, h1, h2, h3⟩ := h
  obtain ⟨k', h1', h2', h3'⟩ := h'
  have e : k = k' := platWalk_hit_unique w (x := x) (k := k) (k' := k')
    (by rw [← h1] at h2; exact h2) h3 (by rw [← h1'] at h2'; exact h2') h3'
  subst e
  rw [← h1, ← h1']

/-- A walk that has not yet met an end of a crossing goes on. -/
theorem Reach.of_step {x y : ℕ × ℕ × Bool} (hx : platIsDart w x = false) (h : Reach w x y) :
    Reach w (platStep w x) y := by
  obtain ⟨k, h1, h2, h3⟩ := h
  cases k with
  | zero =>
    rw [Function.iterate_zero, id] at h1
    rw [h1, h2] at hx
    exact Bool.noConfusion hx
  | succ k =>
    refine ⟨k, by rw [← Function.iterate_succ_apply]; exact h1, h2, fun j hj => ?_⟩
    rw [← Function.iterate_succ_apply]
    exact h3 (j + 1) (by omega)

/-- **Induction along a walk.** A property of half-edges that holds at the end of a crossing
where a walk stops, and that passes from the next half-edge of a walk to the one before it,
holds at the start of the walk. -/
theorem Reach.induction {motive : ℕ × ℕ × Bool → Prop} {x y : ℕ × ℕ × Bool} (h : Reach w x y)
    (stop : motive y)
    (step : ∀ z, platIsDart w z = false → Reach w (platStep w z) y → motive (platStep w z) →
      motive z) : motive x := by
  obtain ⟨k, h1, h2, h3⟩ := h
  induction k generalizing x with
  | zero =>
    rw [Function.iterate_zero, id] at h1
    rw [h1]
    exact stop
  | succ k ih =>
    have hr : Reach w (platStep w x) y :=
      ⟨k, by rw [← Function.iterate_succ_apply]; exact h1, h2, fun j hj => by
        rw [← Function.iterate_succ_apply]
        exact h3 (j + 1) (by omega)⟩
    exact step x (h3 0 (by omega)) hr
      (ih (by rw [← Function.iterate_succ_apply]; exact h1) fun j hj => by
        rw [← Function.iterate_succ_apply]
        exact h3 (j + 1) (by omega))

/-- The steps of the walks of two words of the same length are the same: only the ends of the
crossings depend on the letters. -/
theorem platStep_congr {w' : List (Fin (2 * n - 1) × Bool)} (h : w.length = w'.length) :
    platStep w = platStep w' := by
  funext x
  obtain ⟨l, p, s⟩ := x
  cases s
  · rw [platStep_false, platStep_false]
  · rw [platStep_true, platStep_true, h]

/-- **Walks of two words that differ in a region.** Let `w` and `w'` be words of the same length
whose ends of crossings agree outside a set `S` of half-edges, and let `R` relate each end of a
crossing of `w` outside `S` to itself. If every walk of `w` that has just entered `S`, and stops
at `y`, is matched by a walk of `w'` from the same half-edge that stops at a half-edge related to
`y`, then the same holds for every walk of `w` that starts outside `S`. -/
theorem Reach.transfer {w' : List (Fin (2 * n - 1) × Bool)} (hlen : w.length = w'.length)
    (S : ℕ × ℕ × Bool → Prop) (R : ℕ × ℕ × Bool → ℕ × ℕ × Bool → Prop)
    (hdart : ∀ x, ¬ S x → platIsDart w' x = platIsDart w x)
    (hrefl : ∀ y, ¬ S y → platIsDart w y = true → R y y)
    (hentry : ∀ x₀ y, ¬ S x₀ → platIsDart w x₀ = false → S (platStep w x₀) →
      Reach w (platStep w x₀) y → ∃ y', Reach w' (platStep w x₀) y' ∧ R y y')
    {x y : ℕ × ℕ × Bool} (hx : ¬ S x) (h : Reach w x y) : ∃ y', Reach w' x y' ∧ R y y' := by
  revert hx
  refine h.induction (motive := fun x => ¬ S x → ∃ y', Reach w' x y' ∧ R y y') ?_ ?_
  · intro hy
    exact ⟨y, Reach.refl (by rw [hdart y hy]; exact h.isDart), hrefl y hy h.isDart⟩
  · intro z hz hr ih hzS
    have hz' : platIsDart w' z = false := by rw [hdart z hzS]; exact hz
    by_cases hS : S (platStep w z)
    · obtain ⟨y', h1, h2⟩ := hentry z y hzS hz hS hr
      exact ⟨y', Reach.step hz' (by rw [← platStep_congr hlen]; exact h1), h2⟩
    · obtain ⟨y', h1, h2⟩ := ih hS
      exact ⟨y', Reach.step hz' (by rw [← platStep_congr hlen]; exact h1), h2⟩

variable (w)

/-- The condition tested in `Braid.platEdge` holds for every word. -/
theorem platStrand_spec (e : Fin w.length × ZMod 4) :
    ∃ h : (Braid.platStrand w e).1 < w.length,
      Braid.platStrand w (⟨(Braid.platStrand w e).1, h⟩, (Braid.platStrand w e).2) =
        (e.1.val, e.2) ∧ Braid.platStrand w e ≠ (e.1.val, e.2) := by
  have h := platStrand_pairs w e
  simp only [← Braid.platStrand_eq_model] at h
  exact h

/-- The arc of the plat closure at the end `d` of a crossing ends where the rule
`Braid.platStrand` says. -/
theorem platClosure_edge_eq (d : Fin w.length × ZMod 4) :
    ((platClosure n w).edge d).1.val = (platStrand w d).1 ∧
      ((platClosure n w).edge d).2 = (platStrand w d).2 := by
  have h : (platClosure n w).edge d =
      (⟨(Braid.platStrand w d).1, (platStrand_spec w d).elim fun hlt _ => hlt⟩,
        (Braid.platStrand w d).2) :=
    dif_pos (platStrand_spec w)
  rw [h]
  exact ⟨congrArg Prod.fst (Braid.platStrand_eq_model w d),
    congrArg Prod.snd (Braid.platStrand_eq_model w d)⟩

/-- The ends of the crossings are different half-edges. -/
theorem platDart_injective : Function.Injective (platDart w) := by
  intro d d' h
  have e := (platDart_spec w d).2.2
  rw [h, (platDart_spec w d').2.2] at e
  exact Prod.ext (Fin.ext (congrArg Prod.fst e).symm) (congrArg Prod.snd e).symm

variable {w}

/-- If the walk from the other side of the end `d` of a crossing first meets an end of a
crossing at the end `d'`, then the arc of the plat closure at `d` ends at `d'`. -/
theorem edge_eq_of_reach {d d' : Fin w.length × ZMod 4}
    (h : Reach w (platFlip (platDart w d)) (platDart w d')) : (platClosure n w).edge d = d' := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have e := platStrand_eq w d (k := k) (by rw [← h1] at h2; exact h2) h3
  have e' : platStrand w d = (d'.1.val, d'.2) := by
    rw [e]
    have : (fun y => platFlip (platAcross w y))^[k] (platFlip (platDart w d)) = platDart w d' := h1
    rw [this]
    exact (platDart_spec w d').2.2
  have h0 := platClosure_edge_eq w d
  rw [e'] at h0
  exact Prod.ext (Fin.ext h0.1) h0.2

variable (w)

/-- The walk from the other side of an end of a crossing first meets an end of a crossing at the
other end of its arc in the plat closure. -/
theorem reach_edge (d : Fin w.length × ZMod 4) :
    Reach w (platFlip (platDart w d)) (platDart w ((platClosure n w).edge d)) := by
  obtain ⟨k, -, h1, h2⟩ := exists_platWalk_hit w d
  obtain ⟨hlt, hd⟩ := exists_platDart_platSlot w h1
  have hr : Reach w (platFlip (platDart w d))
      (platDart w (⟨(platSlot w ((fun y => platFlip (platAcross w y))^[k]
        (platFlip (platDart w d)))).1, hlt⟩,
        (platSlot w ((fun y => platFlip (platAcross w y))^[k] (platFlip (platDart w d)))).2)) :=
    ⟨k, hd.symm, by rw [hd]; exact h1, h2⟩
  rw [edge_eq_of_reach hr]
  exact hr

end Braid.PlatModel
