/-
Paths of hyperplanes linked through convex sets of a halfspace system.
-/
import Canon.Lemmas.CubeComplex.ExactCover.Basic
import Canon.Lemmas.CubeComplex.Filling.PrepareCores
import Canon.Lemmas.GroupTheory.Quasiconvex.BrokenLine

/-!
# Linked paths

A linked path alternates hyperplanes and convex sets cut by both their neighbours, with
neighbouring sets different and neighbouring hyperplanes far apart. When the sets overlap one
another and the hyperplanes missing them boundedly, the gates in the sets are the corners of a
broken line with small turns and long segments. So a linked path does not close up, what lies
between its ends is near its carriers and sets, and the only linked path between two hyperplanes
cutting one of the sets runs through that set.

## Main definitions

* `CubeComplex.HalfspaceSystem.HasBoundedOverlaps`: the hypothesis on the sets.
* `CubeComplex.HalfspaceSystem.IsLinkedPath`: linked paths.

## Main results

* `CubeComplex.HalfspaceSystem.IsLinkedPath.exists_corners`: the broken line.
* `CubeComplex.HalfspaceSystem.IsLinkedPath.exists_near_of_between`: the shadowing.
* `CubeComplex.HalfspaceSystem.IsLinkedPath.le_one_of_cuts_ends`: paths between two hyperplanes
  cutting one set.
-/

namespace CubeComplex.HalfspaceSystem

variable {V P ι : Type*} {X : HalfspaceSystem V P}

/-- A vertex through which the distance of two others splits is between them. -/
theorem between_of_dist_add {a u b : V}
    (h : X.graph.dist a u + X.graph.dist u b = X.graph.dist a b) : X.Between a u b := by
  intro p hp
  by_contra hne
  rw [dist_eq_ncard, dist_eq_ncard, dist_eq_ncard] at h
  have hfin := (X.finite_separating a u).union (X.finite_separating u b)
  have hlt : {q | X.side q a ≠ X.side q b}.ncard <
      ({q | X.side q a ≠ X.side q u} ∪ {q | X.side q u ≠ X.side q b}).ncard :=
    Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset fun q hq => ?_).2
      ⟨p, Or.inl (Ne.symm hne), fun hq => hq hp⟩) hfin
  · have := Set.ncard_union_le {q | X.side q a ≠ X.side q u} {q | X.side q u ≠ X.side q b}
    omega
  · by_cases hu : X.side q a = X.side q u
    · exact Or.inr fun e => hq (hu.trans e)
    · exact Or.inl hu

/-- A geodesic walk between points of a convex set stays in it. -/
theorem IsConvex.mem_of_mem_support {C : Set V} (hC : X.IsConvex C) {a b : V} (ha : a ∈ C)
    (hb : b ∈ C) (q : X.graph.Walk a b) (hq : q.length = X.graph.dist a b) {z : V}
    (hz : z ∈ q.support) : z ∈ C := by
  obtain ⟨l, hl, hnd, hsupp⟩ := exists_nodup_isPath_of_geodesic q hq
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hsupp z hz
  exact hC a ha b hb z (between_of_isPath h₁ h₂ hnd)

variable (X) in
/-- Convex sets with bounded projections on one another and of the carriers of the hyperplanes
missing them, in a system whose graph satisfies the four-point condition with `δ`. -/
structure HasBoundedOverlaps (C : ι → Set V) (δ B : ℕ) : Prop where
  /-- The graph satisfies the four-point condition. -/
  fourPoint : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
    max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ
  /-- The sets are convex. -/
  convex : ∀ i, X.IsConvex (C i)
  /-- The sets are not empty. -/
  nonempty : ∀ i, (C i).Nonempty
  /-- Different sets project boundedly on one another. -/
  overlap : ∀ i j, i ≠ j → ∀ v ∈ C j, ∀ w ∈ C j, ∀ g g',
    X.IsGate (C i) v g → X.IsGate (C i) w g' → X.graph.dist g g' ≤ B
  /-- The carrier of a hyperplane missing a set projects boundedly on it. -/
  overlap_carrier : ∀ i p, ¬X.CutsSet (C i) p → ∀ v v' w w', X.Step v p v' → X.Step w p w' →
    ∀ g g', X.IsGate (C i) v g → X.IsGate (C i) w g' → X.graph.dist g g' ≤ B

variable (X) in
/-- A linked path of `s` sets: the set with index `k` is cut by the `k`-th and the next
hyperplane, whose carriers are more than `R` apart, and neighbouring sets differ. -/
structure IsLinkedPath (C : ι → Set V) (R : ℕ) (p : ℕ → P) (i : ℕ → ι) (s : ℕ) : Prop where
  /-- A set is cut by the hyperplane before it. -/
  cuts : ∀ k < s, X.CutsSet (C (i k)) (p k)
  /-- A set is cut by the hyperplane after it. -/
  cuts_succ : ∀ k < s, X.CutsSet (C (i k)) (p (k + 1))
  /-- Neighbouring sets differ. -/
  core_ne : ∀ k, k + 1 < s → i k ≠ i (k + 1)
  /-- Neighbouring hyperplanes are far apart. -/
  far : ∀ k < s, ∀ v v' w w', X.Step v (p k) v' → X.Step w (p (k + 1)) w' →
    R < X.graph.dist v w

variable {C : ι → Set V} {δ B R s : ℕ} {p : ℕ → P} {i : ℕ → ι}

/-- A hyperplane cutting a convex set has a vertex of the set in its carrier. -/
theorem CutsSet.exists_mem_carrier {Y : Set V} {q : P} (h : X.CutsSet Y q) (hY : X.IsConvex Y) :
    ∃ a ∈ Y, ∃ a', X.Step a q a' :=
  let ⟨a, ha, a', _, hs⟩ := h.exists_step hY
  ⟨a, ha, a', hs⟩

/-- The long middle segments of the broken line of a linked path. -/
private theorem long_segments {y : ℕ → V} (hR : 1000 * (δ + B + 1) ≤ R)
    (h : ∀ k < s, R < X.graph.dist (y k) (y (k + 1))) :
    ∀ k, k + 3 ≤ s + 1 → 2 * B + δ + 2 * δ < X.graph.dist (y (k + 1)) (y (k + 2)) :=
  fun k hk => by
    have : R < X.graph.dist (y (k + 1)) (y (k + 2)) := h (k + 1) (by omega)
    omega

/-- A linked path is turned into a broken line with small turns and long middle segments: its
corners are gates in the cores, lying in the carriers of the hyperplanes. -/
theorem IsLinkedPath.exists_corners (h : X.IsLinkedPath C R p i s) (hP : X.HasBoundedOverlaps C δ B)
    (hR : 1000 * (δ + B + 1) ≤ R) {v v' w w' : V} (hv : X.Step v (p 0) v')
    (hw : X.Step w (p s) w') :
    ∃ y : ℕ → V, y 0 = v ∧ y (s + 1) = w ∧
      (∀ k ≤ s, ∃ u, X.Step (y k) (p k) u) ∧ (∀ k < s, y (k + 1) ∈ C (i k)) ∧
      (∀ k, k + 2 ≤ s + 1 → X.graph.dist (y k) (y (k + 1)) +
          X.graph.dist (y (k + 1)) (y (k + 2)) ≤
        X.graph.dist (y k) (y (k + 2)) + (2 * B + δ)) ∧
      (∀ k ≤ s + 1, X.graph.dist v (y k) + X.graph.dist (y k) w ≤
        X.graph.dist v w + (2 * B + 3 * δ)) ∧
      ∀ k < s, R < X.graph.dist (y k) (y (k + 1)) := by
  classical
  have hgate : ∀ j x, ∃ g, X.IsGate (C j) x g := fun j x =>
    (hP.convex j).exists_isGate (hP.nonempty j) x
  choose gate hgate using hgate
  have ha : ∀ k, ∃ a, k < s → (∃ a', X.Step a (p (k + 1)) a') ∧
      ((k + 1 < s ∧ a ∈ C (i (k + 1))) ∨ (k + 1 = s ∧ a = w)) := fun k => by
    by_cases hk : k + 1 < s
    · obtain ⟨a, hac, a', hs⟩ := (h.cuts _ hk).exists_mem_carrier (hP.convex _)
      exact ⟨a, fun _ => ⟨⟨a', hs⟩, Or.inl ⟨hk, hac⟩⟩⟩
    · refine ⟨w, fun hks => ?_⟩
      have e : k + 1 = s := by omega
      exact ⟨⟨w', e ▸ hw⟩, Or.inr ⟨e, rfl⟩⟩
  choose a ha using ha
  let y : ℕ → V := fun k =>
    if k = 0 then v else if k ≤ s then gate (i (k - 1)) (a (k - 1)) else w
  have hy : ∀ k < s, y (k + 1) = gate (i k) (a k) := fun k hk => by
    simp [y, Nat.succ_le_of_lt hk]
  have hend : y (s + 1) = w := by simp [y]
  have hcar : ∀ k ≤ s, ∃ u, X.Step (y k) (p k) u := by
    rintro (_ | k) hk
    · exact ⟨v', hv⟩
    · obtain ⟨c, hc, hc'⟩ := (h.cuts_succ k hk).exists_mem_carrier (hP.convex _)
      rw [hy k hk]
      exact (hgate (i k) (a k)).mem_of_mem (isConvex_carrier _) (ha k hk).1 hc hc'
  have hcore : ∀ k < s, y (k + 1) ∈ C (i k) := fun k hk => hy k hk ▸ (hgate _ _).1
  have hfar : ∀ k < s, R < X.graph.dist (y k) (y (k + 1)) := fun k hk => by
    obtain ⟨u, hu⟩ := hcar k hk.le
    obtain ⟨u', hu'⟩ := hcar (k + 1) hk
    exact h.far k hk _ _ _ _ hu hu'
  have hy0 : y 0 = v := by simp [y]
  suffices hturn : ∀ k, k + 2 ≤ s + 1 → X.graph.dist (y k) (y (k + 1)) +
      X.graph.dist (y (k + 1)) (y (k + 2)) ≤
        X.graph.dist (y k) (y (k + 2)) + (2 * B + δ) by
    refine ⟨y, hy0, hend, hcar, hcore, hturn, fun k hk => ?_, hfar⟩
    have := SimpleGraph.dist_corner_le_of_turn hP.fourPoint hturn (long_segments hR hfar) hk
    rw [hy0, hend] at this
    omega
  intro k hk
  replace hk : k < s := by omega
  set x := gate (i k) (y k)
  set z := y (k + 1)
  have hz : z ∈ C (i k) := hcore k hk
  have hex : X.graph.dist (y k) x + X.graph.dist x z = X.graph.dist (y k) z :=
    (hgate (i k) (y k)).dist_eq hz
  -- the part of the segment in the core is long
  have hxz : R < X.graph.dist x z := by
    obtain ⟨c, hc, hc'⟩ := (h.cuts k hk).exists_mem_carrier (hP.convex _)
    obtain ⟨u, hu⟩ := (hgate (i k) (y k)).mem_of_mem (isConvex_carrier _) (hcar k hk.le) hc hc'
    obtain ⟨u', hu'⟩ := hcar (k + 1) hk
    exact h.far k hk _ _ _ _ hu hu'
  -- the turn at its end
  have hturn : X.graph.dist x z + X.graph.dist z (y (k + 2)) ≤
      X.graph.dist x (y (k + 2)) + 2 * B := by
    have hx : x ∈ C (i k) := (hgate _ _).1
    rcases (ha k hk).2 with ⟨hk', hak⟩ | ⟨hk', hak⟩
    · have hg := hgate (i k) (y (k + 2))
      have hB := hP.overlap (i k) (i (k + 1)) (h.core_ne k hk') (a k) hak (y (k + 2))
        (hcore (k + 1) hk') _ _ (hgate (i k) (a k)) hg
      rw [← hy k hk] at hB
      change X.graph.dist z _ ≤ B at hB
      have h1 := hg.dist_eq hx
      have : Nonempty V := ⟨v⟩
      have hc := connected_graph (X := X)
      have h2 := hc.dist_triangle (u := x) (v := gate (i k) (y (k + 2))) (w := z)
      have h3 := hc.dist_triangle (u := z) (v := gate (i k) (y (k + 2))) (w := y (k + 2))
      rw [SimpleGraph.dist_comm (u := gate (i k) (y (k + 2))) (v := z)] at h2
      rw [SimpleGraph.dist_comm (u := y (k + 2)) (v := gate (i k) (y (k + 2))),
        SimpleGraph.dist_comm (u := gate (i k) (y (k + 2))) (v := x),
        SimpleGraph.dist_comm (u := y (k + 2)) (v := x)] at h1
      omega
    · have hw' : y (k + 2) = w := by rw [show k + 2 = s + 1 by omega, hend]
      have h1 := (hgate (i k) w).dist_eq hx
      rw [← hak, ← hy k hk] at h1
      change X.graph.dist (a k) z + X.graph.dist z x = _ at h1
      have c1 := SimpleGraph.dist_comm (G := X.graph) (u := z) (v := x)
      have c2 := SimpleGraph.dist_comm (G := X.graph) (u := z) (v := a k)
      have c3 := SimpleGraph.dist_comm (G := X.graph) (u := x) (v := a k)
      rw [hw', ← hak]
      omega
  have h4 := hP.fourPoint (y k) x z (y (k + 2))
  omega

/-- The ends of a linked path differ. -/
theorem IsLinkedPath.ne (h : X.IsLinkedPath C R p i s) (hP : X.HasBoundedOverlaps C δ B)
    (hR : 1000 * (δ + B + 1) ≤ R)
    (hs : 0 < s) : p 0 ≠ p s := fun he => by
  obtain ⟨v, -, v', hv⟩ := (h.cuts 0 hs).exists_mem_carrier (hP.convex _)
  obtain ⟨y, hy0, -, -, -, -, hmid, hlong⟩ := h.exists_corners hP hR hv (he ▸ hv)
  have h1 := hmid 1 (by omega)
  have h2 := hlong 0 hs
  rw [SimpleGraph.dist_self] at h1
  rw [hy0] at h2
  simp only [Nat.zero_add] at h1 h2
  omega

/-- What lies between the ends of a linked path is near one of its carriers or sets. -/
theorem IsLinkedPath.exists_near_of_between (h : X.IsLinkedPath C R p i s) (hP : X.HasBoundedOverlaps C δ B)
    (hR : 1000 * (δ + B + 1) ≤ R) {v v' w w' u : V} (hv : X.Step v (p 0) v')
    (hw : X.Step w (p s) w') (hu : X.Between v u w) :
    ∃ z, X.graph.dist u z ≤ 4 * B + 9 * δ ∧
      ((∃ k ≤ s, ∃ z', X.Step z (p k) z') ∨ ∃ k < s, z ∈ C (i k)) := by
  have : Nonempty V := ⟨v⟩
  have hc := connected_graph (X := X)
  obtain ⟨y, hy0, hy1, hcar, hcore, hturn, -, hlong⟩ := h.exists_corners hP hR hv hw
  obtain ⟨k, hk, hnear⟩ := SimpleGraph.exists_near_segment_of_turn (n := s + 1) hc hP.fourPoint
    hturn (long_segments hR hlong) (by omega) (v := u) (by rw [hy0, hy1, hu.dist_add])
  rcases Nat.lt_or_ge k s with hks | hks
  · -- through the gate in the core
    obtain ⟨c, hcc, hc'⟩ := (h.cuts k hks).exists_mem_carrier (hP.convex _)
    obtain ⟨g, hg⟩ := (hP.convex (i k)).exists_isGate ⟨c, hcc⟩ (y k)
    obtain ⟨q₁, hq₁⟩ := hc.exists_walk_length_eq_dist (y k) g
    obtain ⟨q₂, hq₂⟩ := hc.exists_walk_length_eq_dist g (y (k + 1))
    obtain ⟨z, hz, huz⟩ := hnear (q₁.append q₂)
      (by rw [SimpleGraph.Walk.length_append, hq₁, hq₂, hg.dist_eq (hcore k hks)])
    refine ⟨z, by omega, ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hz with hz | hz
    · exact Or.inl ⟨k, hks.le, (isConvex_carrier (X := X) (p k)).mem_of_mem_support
        (hcar k hks.le) (hg.mem_of_mem (isConvex_carrier _) (hcar k hks.le) hcc hc')
          q₁ hq₁ hz⟩
    · exact Or.inr ⟨k, hks,
        (hP.convex (i k)).mem_of_mem_support hg.1 (hcore k hks) q₂ hq₂ hz⟩
  · obtain rfl : k = s := by omega
    obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist (y k) (y (k + 1))
    obtain ⟨z, hz, huz⟩ := hnear q hq
    exact ⟨z, by omega, Or.inl ⟨k, le_rfl,
      (isConvex_carrier (X := X) (p k)).mem_of_mem_support
      (hcar k le_rfl) (hy1 ▸ ⟨w', hw⟩) q hq hz⟩⟩

/-- A linked path without its first set. -/
theorem IsLinkedPath.tail (h : X.IsLinkedPath C R p i (s + 1)) :
    X.IsLinkedPath C R (fun k => p (k + 1)) (fun k => i (k + 1)) s where
  cuts k hk := h.cuts (k + 1) (by omega)
  cuts_succ k hk := h.cuts_succ (k + 1) (by omega)
  core_ne k hk := h.core_ne (k + 1) (by omega)
  far k hk := h.far (k + 1) (by omega)

/-- A linked path between two hyperplanes cutting one of the sets starts with that set. -/
theorem IsLinkedPath.head_eq_of_cuts_ends (h : X.IsLinkedPath C R p i s)
    (hP : X.HasBoundedOverlaps C δ B) (hR : 1000 * (δ + B + 1) ≤ R) (hs : 0 < s) {j : ι}
    (h0 : X.CutsSet (C j) (p 0)) (h1 : X.CutsSet (C j) (p s)) : i 0 = j := by
  by_contra hne
  obtain ⟨a, ha, a', haa⟩ := h0.exists_mem_carrier (hP.convex j)
  obtain ⟨b, hb, b', hbb⟩ := h1.exists_mem_carrier (hP.convex j)
  have : Nonempty V := ⟨a⟩
  have hc := connected_graph (X := X)
  obtain ⟨y, hy0, -, hcar, hyi, -, hmid, -⟩ := h.exists_corners hP hR haa hbb
  obtain ⟨c, hc₀, c', hcc⟩ := (h.cuts 0 hs).exists_mem_carrier (hP.convex _)
  obtain ⟨x, hx⟩ := (hP.convex (i 0)).exists_isGate ⟨c, hc₀⟩ a
  obtain ⟨x', hx'⟩ := hx.mem_of_mem (isConvex_carrier _) ⟨a', haa⟩ hc₀ ⟨c', hcc⟩
  obtain ⟨u, hu⟩ := hcar 1 hs
  have hlong := h.far 0 hs _ _ _ _ hx' hu
  have hy := hyi 0 hs
  simp only [Nat.zero_add] at hy
  have e1 := hmid 1 (by omega)
  have e2 := hx.dist_eq hy
  have e3 := hc.dist_triangle (u := x) (v := y 1) (w := b)
  obtain ⟨z, hz, hyz⟩ := (hP.convex j).exists_dist_le hP.fourPoint ha hb (z := y 1)
    (η := 2 * B + 3 * δ) e1
  obtain ⟨z', hz', hxz⟩ := (hP.convex j).exists_dist_le hP.fourPoint ha hb (z := x)
    (η := 2 * B + 3 * δ) (by omega)
  obtain ⟨g, hg⟩ := (hP.convex j).exists_isGate (hP.nonempty j) x
  obtain ⟨g', hg'⟩ := (hP.convex j).exists_isGate (hP.nonempty j) (y 1)
  have e4 := hP.overlap j (i 0) (Ne.symm hne) x hx.1 (y 1) hy g g' hg hg'
  have e5 := hg.dist_eq hz'
  have e6 := hg'.dist_eq hz
  have e7 := hc.dist_triangle (u := x) (v := g) (w := y 1)
  have e8 := hc.dist_triangle (u := g) (v := g') (w := y 1)
  rw [SimpleGraph.dist_comm (u := g') (v := y 1)] at e8
  omega

/-- A linked path between two hyperplanes cutting one of the sets has at most one set. -/
theorem IsLinkedPath.le_one_of_cuts_ends (h : X.IsLinkedPath C R p i s)
    (hP : X.HasBoundedOverlaps C δ B) (hR : 1000 * (δ + B + 1) ≤ R) {j : ι}
    (h0 : X.CutsSet (C j) (p 0)) (h1 : X.CutsSet (C j) (p s)) : s ≤ 1 := by
  rcases s with _ | _ | s
  · omega
  · omega
  have e0 := h.head_eq_of_cuts_ends hP hR (by omega) h0 h1
  have e1 := h.tail.head_eq_of_cuts_ends hP hR (by omega) (e0 ▸ h.cuts_succ 0 (by omega)) h1
  exact absurd (e0.trans e1.symm) (h.core_ne 0 (by omega))

end CubeComplex.HalfspaceSystem
