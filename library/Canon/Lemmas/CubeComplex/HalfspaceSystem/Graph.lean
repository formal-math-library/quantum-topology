/-
The graph of a halfspace system.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The graph of a halfspace system

The steps of a halfspace system are the edges of a connected graph. Its distance counts the
separating hyperplanes, and its geodesic walks are the paths that cross each hyperplane once.
-/

namespace CubeComplex.HalfspaceSystem

variable {V P : Type*} (X : HalfspaceSystem V P)

/-- The graph whose edges are the steps. -/
def graph : SimpleGraph V where
  Adj v w := ∃ p, X.Step v p w
  symm := ⟨fun _ _ ⟨p, h⟩ => ⟨p, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h.ne rfl⟩

variable {X}

/-- A path gives a walk of the same length. -/
theorem IsPath.exists_walk {v w : V} {l : List P} (h : X.IsPath v l w) :
    ∃ p : X.graph.Walk v w, p.length = l.length := by
  induction h with
  | nil v => exact ⟨.nil, rfl⟩
  | @cons u v w p l hs _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.cons (show X.graph.Adj u v from ⟨p, hs⟩) q, by rw [SimpleGraph.Walk.length_cons, hq, List.length_cons]⟩

/-- A walk gives a path of the same length through all its vertices. -/
theorem exists_isPath_of_walk {v w : V} (p : X.graph.Walk v w) :
    ∃ l, X.IsPath v l w ∧ l.length = p.length ∧
      ∀ u ∈ p.support, ∃ l₁ l₂, l = l₁ ++ l₂ ∧ X.IsPath v l₁ u ∧ X.IsPath u l₂ w := by
  induction p with
  | @nil v =>
    exact ⟨[], IsPath.nil v, rfl, fun u hu => ⟨[], [], rfl, by simp_all [IsPath.nil], by
      simp_all [IsPath.nil]⟩⟩
  | @cons u v w h p ih =>
    obtain ⟨r, hr⟩ := id h
    obtain ⟨l, hl, hlen, hsupp⟩ := ih
    refine ⟨r :: l, IsPath.cons hr hl, by simp [hlen], fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨[], r :: l, rfl, IsPath.nil _, IsPath.cons hr hl⟩
    · obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hsupp x hx
      exact ⟨r :: l₁, l₂, rfl, IsPath.cons hr h₁, h₂⟩

/-- The graph is connected. -/
theorem connected_graph [Nonempty V] : X.graph.Connected :=
  ⟨fun v w => by
    obtain ⟨l, hl, -⟩ := exists_geodesic (X := X) v w
    obtain ⟨p, -⟩ := hl.exists_walk
    exact ⟨p⟩⟩

/-- A path contains every separating hyperplane. -/
theorem IsPath.mem_of_side_ne {v w : V} {l : List P} (h : X.IsPath v l w) {q : P}
    (hq : X.side q v ≠ X.side q w) : q ∈ l :=
  by_contra fun hl => hq (h.side_eq_of_notMem hl)

/-- The distance is the length of a path without repetitions. -/
theorem IsPath.dist_eq {v w : V} {l : List P} (h : X.IsPath v l w) (hnd : l.Nodup) :
    X.graph.dist v w = l.length := by
  classical
  have : Nonempty V := ⟨v⟩
  obtain ⟨p, hp⟩ := h.exists_walk
  refine le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_
  obtain ⟨q, hq⟩ := (connected_graph (X := X)).exists_walk_length_eq_dist v w
  obtain ⟨m, hm, hlen, -⟩ := exists_isPath_of_walk q
  rw [← hq, ← hlen]
  exact (hnd.subperm fun r hr => hm.mem_of_side_ne (h.side_ne_of_mem hnd hr)).length_le

/-- The labels along a geodesic walk do not repeat. -/
theorem exists_nodup_isPath_of_geodesic {v w : V} (p : X.graph.Walk v w)
    (hp : p.length = X.graph.dist v w) :
    ∃ l, X.IsPath v l w ∧ l.Nodup ∧
      ∀ u ∈ p.support, ∃ l₁ l₂, l = l₁ ++ l₂ ∧ X.IsPath v l₁ u ∧ X.IsPath u l₂ w := by
  classical
  obtain ⟨l, hl, hlen, hsupp⟩ := exists_isPath_of_walk p
  obtain ⟨m, hm, hnd⟩ := exists_geodesic (X := X) v w
  have hsub : m.Subperm l :=
    hnd.subperm fun r hr => hl.mem_of_side_ne (hm.side_ne_of_mem hnd hr)
  have hperm : m.Perm l := hsub.perm_of_length_le (by rw [hlen, hp, hm.dist_eq hnd])
  exact ⟨l, hl, hperm.nodup_iff.1 hnd, hsupp⟩

/-- A finite number of hyperplanes next to each vertex gives finite balls. -/
theorem finite_setOf_dist_le [Nonempty V] (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) (v : V)
    (n : ℕ) : {w | X.graph.dist v w ≤ n}.Finite := by
  induction n generalizing v with
  | zero =>
    refine (Set.finite_singleton v).subset fun w hw => ?_
    exact ((connected_graph (X := X)).dist_eq_zero_iff.1 (Nat.le_zero.1 hw)).symm
  | succ n ih =>
    have hnb : {w | X.graph.Adj v w}.Finite := by
      refine ((hnext v).biUnion fun p _ => (show {w | X.Step v p w}.Subsingleton from
        fun a ha b hb => ha.right_unique hb).finite).subset ?_
      rintro w ⟨p, hp⟩
      exact Set.mem_iUnion₂.2 ⟨p, ⟨w, hp⟩, hp⟩
    refine ((Set.finite_singleton v).union (hnb.biUnion fun w _ => ih w)).subset fun x hx => ?_
    rcases eq_or_ne v x with rfl | hne
    · exact Or.inl rfl
    obtain ⟨p, hp⟩ := (connected_graph (X := X)).exists_walk_length_eq_dist v x
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ y _ hadj p =>
      refine Or.inr (Set.mem_iUnion₂.2 ⟨y, hadj, ?_⟩)
      rw [SimpleGraph.Walk.length_cons] at hp
      rw [Set.mem_ofPred_eq] at hx ⊢
      have := SimpleGraph.dist_le p
      omega

end CubeComplex.HalfspaceSystem
