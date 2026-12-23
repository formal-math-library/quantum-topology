/-
Gates and betweenness in a halfspace system.
-/
import Canon.Lemmas.CubeComplex.Filling.Chain
import Canon.Lemmas.CubeComplex.Filling.Rotation

/-!
# Gates and betweenness

Elementary properties of gates on convex sets of a halfspace system, and their consequences
under the four-point condition: a vertex between two others is near an interval to any third one.

## Main results

* `CubeComplex.HalfspaceSystem.IsGate.between_gates`: gates preserve betweenness.
* `CubeComplex.HalfspaceSystem.IsGate.dist_le`: gates do not increase distances.
* `CubeComplex.HalfspaceSystem.exists_between_dist_le`: thin triangles of intervals.
-/

namespace CubeComplex.HalfspaceSystem

variable {V P : Type*} {X : HalfspaceSystem V P}

/-- What is between a vertex and itself is that vertex. -/
theorem Between.eq_of_self {a u : V} (h : X.Between a u a) : u = a :=
  X.ext_side u a fun p => h p rfl

/-- A vertex between `m` and `m'` has `m` between it and any `a` that has `m` between itself
and `m'`. -/
theorem Between.trans_left {a m m' u : V} (h : X.Between a m m') (h' : X.Between m u m') :
    X.Between a m u := fun p hp => by
  have h₁ := h p
  have h₂ := h' p
  revert hp h₁ h₂
  cases X.side p a <;> cases X.side p m <;> cases X.side p m' <;> cases X.side p u <;> simp

/-- A point of a set between a vertex and each point of it is the gate. -/
theorem isGate_of_forall_between {C : Set V} {v g : V} (hg : g ∈ C)
    (h : ∀ c ∈ C, X.Between v g c) : X.IsGate C v g :=
  ⟨hg, fun p hp c hc => by
    have := h c hc p
    revert hp this
    cases X.side p v <;> cases X.side p g <;> cases X.side p c <;> simp⟩

/-- A point of the set is its own gate. -/
theorem isGate_self {C : Set V} {v : V} (hv : v ∈ C) : X.IsGate C v v :=
  ⟨hv, fun _ hp => absurd rfl hp⟩

/-- A gate is on the side of its vertex of each hyperplane cutting the set. -/
theorem IsGate.side_eq_of_cuts {C : Set V} {v g : V} (h : X.IsGate C v g) {p : P} {a b : V}
    (ha : a ∈ C) (hb : b ∈ C) (hab : X.side p a ≠ X.side p b) : X.side p g = X.side p v :=
  by_contra fun hne => hab ((h.2 p (Ne.symm hne) a ha).trans (h.2 p (Ne.symm hne) b hb).symm)

/-- Gates preserve betweenness. -/
theorem IsGate.between_gates {C : Set V} {v z w g gz g' : V} (h : X.IsGate C v g)
    (hz : X.IsGate C z gz) (h' : X.IsGate C w g') (hb : X.Between v z w) :
    X.Between g gz g' := fun p hp => by
  by_contra hne
  obtain ⟨h₁, h₂⟩ := h.side_eq_of_ne hz (Ne.symm hne)
  obtain ⟨h₃, -⟩ := h'.side_eq_of_ne hz (hp ▸ Ne.symm hne)
  exact hne (h₂.symm.trans ((hb p (h₁.trans (hp.trans h₃.symm))).trans h₁))

/-- Gates do not increase distances. -/
theorem IsGate.dist_le {C : Set V} {v w g g' : V} (h : X.IsGate C v g) (h' : X.IsGate C w g') :
    X.graph.dist g g' ≤ X.graph.dist v w := by
  rw [dist_eq_ncard, dist_eq_ncard]
  refine Set.ncard_le_ncard (fun p hp => ?_) (X.finite_separating v w)
  obtain ⟨h₁, h₂⟩ := h.side_eq_of_ne h' hp
  exact fun e => hp (h₁.symm.trans (e.trans h₂))

/-- A vertex between another and its gate has the same gate. -/
theorem IsGate.of_between {C : Set V} {v z g : V} (h : X.IsGate C v g)
    (hz : X.Between v z g) : X.IsGate C z g :=
  isGate_of_forall_between h.1 fun c hc p hp => by
    have h₁ := h.between hc p
    have h₂ := hz p
    revert hp h₁ h₂
    cases X.side p z <;> cases X.side p g <;> cases X.side p v <;> cases X.side p c <;> simp

/-- A vertex almost between two others is near one that is between them. -/
theorem exists_between_of_dist_add_le {a b u : V} {η : ℕ}
    (h : X.graph.dist a u + X.graph.dist u b ≤ X.graph.dist a b + η) :
    ∃ m, X.Between a m b ∧ 2 * X.graph.dist u m ≤ η := by
  obtain ⟨m, hm⟩ := (isConvex_interval (X := X) a b).exists_isGate ⟨a, between_self_left a b⟩ u
  refine ⟨m, hm.1, ?_⟩
  have h₁ := hm.dist_eq (between_self_left a b)
  have h₂ := hm.dist_eq (between_self_right a b)
  have h₃ := hm.1.dist_add
  rw [X.graph.dist_comm (u := m) (v := a), X.graph.dist_comm (u := u) (v := a)] at h₁
  omega

/-- Thin triangles: a vertex between `a` and `b` is within `δ` of one between `a` and `c` or
between `c` and `b`. -/
theorem exists_between_dist_le {δ : ℕ}
    (hδ : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
      max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ)
    {a b u : V} (h : X.Between a u b) (c : V) :
    ∃ m, X.graph.dist u m ≤ δ ∧ (X.Between a m c ∨ X.Between c m b) := by
  have h₁ := h.dist_add
  have h₂ := hδ a u b c
  rw [X.graph.dist_comm (u := b) (v := c)] at h₂
  have : X.graph.dist a u + X.graph.dist u c ≤ X.graph.dist a c + δ ∨
      X.graph.dist c u + X.graph.dist u b ≤ X.graph.dist c b + δ := by
    rw [X.graph.dist_comm (u := c) (v := u)]
    omega
  rcases this with h₃ | h₃
  · obtain ⟨m, hm, hum⟩ := exists_between_of_dist_add_le h₃
    exact ⟨m, by omega, Or.inl hm⟩
  · obtain ⟨m, hm, hum⟩ := exists_between_of_dist_add_le h₃
    exact ⟨m, by omega, Or.inr hm⟩

/-- Two vertices of a long interval on opposite sides of a hyperplane are joined through a step
across it. -/
theorem exists_step_between {a b : V} {p : P} (h : X.side p a ≠ X.side p b) :
    ∃ z z', X.Step z p z' ∧ X.Between a z b ∧ X.Between a z' b := by
  obtain ⟨z, hz, z', hz', hs⟩ := exists_step_mem (i := ())
    (C := fun _ : Unit => {u | X.Between a u b}) (isConvex_interval a b)
    ⟨a, between_self_left a b, b, between_self_right a b, h⟩
  exact ⟨z, z', hs, hz, hz'⟩

end CubeComplex.HalfspaceSystem
