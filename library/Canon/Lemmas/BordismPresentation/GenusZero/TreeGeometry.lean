/-
How the nodes of a bracketing lie in the model disc.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.NodeMap
import Canon.Lemmas.Surface.PantsModel

/-!
# The nodes of a bracketing in the model disc

Of two nodes of a bracketing one lies below a block of the other or their intervals are disjoint.
So the closed node of one misses the open node of the other, their circles are disjoint, and the
open nodes fill the open model off the circles.

## Main results

* `BordismPresentation.GenusZero.disjoint_nodeClosure_nodeRegion`.
* `BordismPresentation.GenusZero.exists_mem_nodeRegion`: the open nodes cover.
* `BordismPresentation.GenusZero.treeSeam_subset`, `treeCircle_subset`, `treePoints_subset`: the
  seams, curves and points of a bracketing lie in the model.
-/

open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {k s : ℕ} {t : Bracketing Unit} {x y : ℕ × ℕ × ℕ}

/-- The interval of `x` lies in one of the two blocks of `y`. -/
def IsBelow (x y : ℕ × ℕ × ℕ) : Prop :=
  y.1 ≤ x.1 ∧ x.1 + x.2.1 + x.2.2 ≤ y.1 + y.2.1 + y.2.2 ∧
    (x.1 + x.2.1 + x.2.2 ≤ y.1 + y.2.1 ∨ y.1 + y.2.1 ≤ x.1)

/-- Two nodes of a bracketing are equal, below one another, or apart. -/
theorem pieces_laminar (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) :
    x = y ∨ IsBelow x y ∨ IsBelow y x ∨ x.1 + x.2.1 + x.2.2 ≤ y.1 ∨
      y.1 + y.2.1 + y.2.2 ≤ x.1 := by
  induction t generalizing s with
  | leaf a => simp [pieces] at hx
  | join l r hl hr =>
    simp only [pieces, List.mem_cons, List.mem_append] at hx hy
    rcases hx with rfl | hx | hx <;> rcases hy with rfl | hy | hy
    all_goals try exact Or.inl rfl
    all_goals try exact hl hx hy
    all_goals try exact hr hx hy
    all_goals try have := mem_pieces hx
    all_goals try have := mem_pieces hy
    all_goals
      right
      simp only [IsBelow] at *
      omega

/-- A node of a bracketing is its root or in the tail of its list of nodes. -/
theorem eq_root_or_mem_tail (hx : x ∈ pieces s t) :
    x.1 = s ∧ x.2.1 + x.2.2 = size t ∨ x ∈ (pieces s t).tail := by
  cases t with
  | leaf a => simp [pieces] at hx
  | join l r =>
    simp only [pieces, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl ⟨rfl, (size_join l r).symm⟩
    · exact Or.inr (by simpa [pieces] using hx)

/-- The root of a bracketing is a node on its interval. -/
theorem exists_root (t : Bracketing Unit) (s : ℕ) :
    size t = 1 ∨ ∃ y ∈ pieces s t, y.1 = s ∧ y.2.1 + y.2.2 = size t := by
  cases t with
  | leaf a => exact Or.inl rfl
  | join l r => exact Or.inr ⟨_, List.mem_cons_self, rfl, (size_join l r).symm⟩

/-- A block of a node is one letter or the interval of a further node. -/
theorem exists_child (hx : x ∈ pieces s t) :
    (x.2.1 = 1 ∨ ∃ y ∈ (pieces s t).tail, y.1 = x.1 ∧ y.2.1 + y.2.2 = x.2.1) ∧
      (x.2.2 = 1 ∨ ∃ y ∈ (pieces s t).tail, y.1 = x.1 + x.2.1 ∧ y.2.1 + y.2.2 = x.2.2) := by
  induction t generalizing s with
  | leaf a => simp [pieces] at hx
  | join l r hl hr =>
    simp only [pieces, List.tail_cons, List.mem_append]
    simp only [pieces, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨(exists_root l s).imp_right fun ⟨y, h, h'⟩ => ⟨y, Or.inl h, h'⟩,
        (exists_root r _).imp_right fun ⟨y, h, h'⟩ => ⟨y, Or.inr h, h'⟩⟩
    · exact (hl hx).imp (Or.imp_right fun ⟨y, h, h'⟩ => ⟨y, Or.inl (List.mem_of_mem_tail h), h'⟩)
        (Or.imp_right fun ⟨y, h, h'⟩ => ⟨y, Or.inl (List.mem_of_mem_tail h), h'⟩)
    · exact (hr hx).imp (Or.imp_right fun ⟨y, h, h'⟩ => ⟨y, Or.inr (List.mem_of_mem_tail h), h'⟩)
        (Or.imp_right fun ⟨y, h, h'⟩ => ⟨y, Or.inr (List.mem_of_mem_tail h), h'⟩)

/-! ### The discs of intervals -/

/-- A subinterval gives a smaller disc. -/
theorem dist_nodeCentre_add_le {s m s' m' : ℕ} (hm' : 1 ≤ m') (hs : s ≤ s')
    (he : s' + m' ≤ s + m) :
    nodeRadius m' + dist (nodeCentre k s' m') (nodeCentre k s m) ≤ nodeRadius m := by
  rw [dist_eq_norm, add_comm]
  rcases (show m' ≤ m by omega).lt_or_eq with h | rfl
  · exact (norm_nodeCentre_sub_add_lt hm' h hs he).le
  · obtain rfl : s' = s := by omega
    simp

theorem closedBall_node_subset {s m s' m' : ℕ} (hm' : 1 ≤ m') (hs : s ≤ s')
    (he : s' + m' ≤ s + m) :
    closedBall (nodeCentre k s' m') (nodeRadius m') ⊆
      closedBall (nodeCentre k s m) (nodeRadius m) :=
  closedBall_subset_closedBall' (dist_nodeCentre_add_le hm' hs he)

theorem ball_node_subset {s m s' m' : ℕ} (hm' : 1 ≤ m') (hs : s ≤ s') (he : s' + m' ≤ s + m) :
    ball (nodeCentre k s' m') (nodeRadius m') ⊆ ball (nodeCentre k s m) (nodeRadius m) :=
  ball_subset_ball' (dist_nodeCentre_add_le hm' hs he)

/-- A proper subinterval gives a disc inside. -/
theorem closedBall_node_subset_ball {s m s' m' : ℕ} (hm' : 1 ≤ m') (hlt : m' < m) (hs : s ≤ s')
    (he : s' + m' ≤ s + m) :
    closedBall (nodeCentre k s' m') (nodeRadius m') ⊆ ball (nodeCentre k s m) (nodeRadius m) :=
  closedBall_subset_ball' (by
    rw [dist_eq_norm, add_comm]
    exact norm_nodeCentre_sub_add_lt hm' hlt hs he)

/-- Disjoint intervals give disjoint discs. -/
theorem disjoint_closedBall_node {s m s' m' : ℕ} (hm : 1 ≤ m)
    (he : s + m ≤ s') :
    Disjoint (closedBall (nodeCentre k s m) (nodeRadius m))
      (closedBall (nodeCentre k s' m') (nodeRadius m')) := by
  refine closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]
  have h := nodeRadius_add_le (k := k) (m := m) (m' := m') he
  have h1 : 0 < 1 / (2 * (m : ℝ)) := by positivity
  have h2 : 0 ≤ 1 / (2 * (m' : ℝ)) := by positivity
  linarith

/-- Intervals which are apart give disjoint discs. -/
theorem disjoint_closedBall_node_or {s m s' m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (he : s + m ≤ s' ∨ s' + m' ≤ s) :
    Disjoint (closedBall (nodeCentre k s m) (nodeRadius m))
      (closedBall (nodeCentre k s' m') (nodeRadius m')) :=
  he.elim (disjoint_closedBall_node hm) fun h => (disjoint_closedBall_node hm' h).symm

theorem nodeRegion_subset_ball :
    nodeRegion k x ⊆ ball (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) :=
  sdiff_subset

theorem nodeClosure_subset_closedBall :
    nodeClosure k x ⊆
      closedBall (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) :=
  sdiff_subset

theorem nodeRegion_subset_nodeClosure : nodeRegion k x ⊆ nodeClosure k x :=
  sdiff_subset_sdiff ball_subset_closedBall
    (union_subset_union ball_subset_closedBall ball_subset_closedBall)

/-- The circle of a node is part of the closed node. -/
theorem nodeCircle_subset_nodeClosure (hp : 1 ≤ x.2.1) (hq : 1 ≤ x.2.2) :
    nodeCircle k x ⊆ nodeClosure k x := fun z hz => by
  refine ⟨sphere_subset_closedBall hz, ?_⟩
  have hn : z ∉ ball (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) := fun h =>
    (mem_ball.1 h).ne hz
  rintro (h | h)
  · exact hn (ball_node_subset hp le_rfl (by omega) h)
  · exact hn (ball_node_subset hq (by omega) (by omega) h)

/-- The disc of a node below a block of another lies in the disc of that block. -/
theorem IsBelow.subset_child (h : IsBelow x y) (hp : 1 ≤ x.2.1) :
    closedBall (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) ⊆
        closedBall (nodeCentre k y.1 y.2.1) (nodeRadius y.2.1) ∧
      ball (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) ⊆
        ball (nodeCentre k y.1 y.2.1) (nodeRadius y.2.1) ∨
    closedBall (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) ⊆
        closedBall (nodeCentre k (y.1 + y.2.1) y.2.2) (nodeRadius y.2.2) ∧
      ball (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) ⊆
        ball (nodeCentre k (y.1 + y.2.1) y.2.2) (nodeRadius y.2.2) := by
  obtain ⟨h1, h2, h3 | h3⟩ := h
  · exact Or.inl ⟨closedBall_node_subset (by omega) h1 (by omega),
      ball_node_subset (by omega) h1 (by omega)⟩
  · exact Or.inr ⟨closedBall_node_subset (by omega) h3 (by omega),
      ball_node_subset (by omega) h3 (by omega)⟩

/-- The closed node of one node misses the open node of another. -/
theorem disjoint_nodeClosure_nodeRegion (hx : x ∈ pieces s t) (hy : y ∈ pieces s t)
    (hne : x ≠ y) : Disjoint (nodeClosure k x) (nodeRegion k y) := by
  obtain ⟨hxp, hxq, -, -⟩ := mem_pieces hx
  obtain ⟨hyp, hyq, -, -⟩ := mem_pieces hy
  refine disjoint_left.2 fun z hzx hzy => ?_
  rcases pieces_laminar hx hy with h | h | h | h
  · exact hne h
  · rcases h.subset_child (k := k) hxp with ⟨h', -⟩ | ⟨h', -⟩
    · exact hzy.2 (Or.inl (h' (nodeClosure_subset_closedBall hzx)))
    · exact hzy.2 (Or.inr (h' (nodeClosure_subset_closedBall hzx)))
  · rcases h.subset_child (k := k) hyp with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact hzx.2 (Or.inl (h' (nodeRegion_subset_ball hzy)))
    · exact hzx.2 (Or.inr (h' (nodeRegion_subset_ball hzy)))
  · exact disjoint_left.1 (disjoint_closedBall_node_or (k := k) (by omega) (by omega)
      (h.imp (fun e => by omega) fun e => by omega)) (nodeClosure_subset_closedBall hzx)
      (ball_subset_closedBall (nodeRegion_subset_ball hzy))

/-- Different nodes have disjoint open nodes. -/
theorem eq_of_mem_nodeRegion (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) {z : ℂ}
    (hzx : z ∈ nodeRegion k x) (hzy : z ∈ nodeRegion k y) : x = y :=
  by_contra fun h => disjoint_left.1 (disjoint_nodeClosure_nodeRegion hx hy h)
    (nodeRegion_subset_nodeClosure hzx) hzy

/-- No open node meets the circle of a node. -/
theorem disjoint_nodeCircle_nodeRegion (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) :
    Disjoint (nodeCircle k x) (nodeRegion k y) := by
  obtain ⟨hxp, hxq, -, -⟩ := mem_pieces hx
  rcases eq_or_ne x y with rfl | h
  · exact disjoint_left.2 fun z hz hz' => (mem_ball.1 hz'.1).ne hz
  · exact (disjoint_nodeClosure_nodeRegion hx hy h).mono_left
      (nodeCircle_subset_nodeClosure hxp hxq)

/-- Different nodes have disjoint circles. -/
theorem disjoint_nodeCircle (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) (hne : x ≠ y) :
    Disjoint (nodeCircle k x) (nodeCircle k y) := by
  obtain ⟨hxp, hxq, -, -⟩ := mem_pieces hx
  obtain ⟨hyp, hyq, -, -⟩ := mem_pieces hy
  have key : ∀ {x y : ℕ × ℕ × ℕ}, 1 ≤ x.2.1 → 1 ≤ y.2.1 → 1 ≤ y.2.2 → IsBelow x y →
      Disjoint (nodeCircle k x) (nodeCircle k y) := fun {x y} hx1 hy1 hy2 h => by
    refine disjoint_left.2 fun z hzx hzy => ?_
    have hlt : x.2.1 + x.2.2 < y.2.1 + y.2.2 := by
      obtain ⟨h1, h2, h3⟩ := h
      omega
    exact (mem_ball.1 (closedBall_node_subset_ball (by omega) hlt h.1
      (by have := h.2.1; omega) (sphere_subset_closedBall hzx))).ne hzy
  rcases pieces_laminar hx hy with h | h | h | h
  · exact absurd h hne
  · exact key hxp hyp hyq h
  · exact (key hyp hxp hxq h).symm
  · exact (disjoint_closedBall_node_or (k := k) (by omega) (by omega)
      (h.imp (fun e => by omega) fun e => by omega)).mono
        sphere_subset_closedBall sphere_subset_closedBall

/-- The closed disc of a hole lies in one block of a node or is apart from its disc. -/
theorem hole_subset_child_or_disjoint (hp : 1 ≤ x.2.1) (hq : 1 ≤ x.2.2) (i : ℕ) :
    closedBall (nodeCentre k i 1) (nodeRadius 1) ⊆
        closedBall (nodeCentre k x.1 x.2.1) (nodeRadius x.2.1) ∧
      ball (nodeCentre k i 1) (nodeRadius 1) ⊆ ball (nodeCentre k x.1 x.2.1) (nodeRadius x.2.1) ∨
    closedBall (nodeCentre k i 1) (nodeRadius 1) ⊆
        closedBall (nodeCentre k (x.1 + x.2.1) x.2.2) (nodeRadius x.2.2) ∧
      ball (nodeCentre k i 1) (nodeRadius 1) ⊆
        ball (nodeCentre k (x.1 + x.2.1) x.2.2) (nodeRadius x.2.2) ∨
    Disjoint (closedBall (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)))
      (closedBall (nodeCentre k i 1) (nodeRadius 1)) := by
  by_cases hi : x.1 ≤ i ∧ i < x.1 + x.2.1
  · exact Or.inl ⟨closedBall_node_subset le_rfl hi.1 (by omega),
      ball_node_subset le_rfl hi.1 (by omega)⟩
  by_cases hi' : x.1 + x.2.1 ≤ i ∧ i < x.1 + x.2.1 + x.2.2
  · exact Or.inr (Or.inl ⟨closedBall_node_subset le_rfl hi'.1 (by omega),
      ball_node_subset le_rfl hi'.1 (by omega)⟩)
  exact Or.inr (Or.inr (disjoint_closedBall_node_or (by omega) le_rfl (by omega)))

/-! ### Nodes inside the model -/

/-- An open node lies in the open model. -/
theorem nodeRegion_subset_modelRegion (ht : size t = k) (hx : x ∈ pieces 0 t) :
    nodeRegion k x ⊆ modelRegion k := fun z hz => by
  obtain ⟨hp, hq, -, he⟩ := mem_pieces hx
  refine ⟨nodeCentre_self k ▸
    ball_node_subset (by omega) (Nat.zero_le _) (by omega) (nodeRegion_subset_ball hz), fun h => ?_⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
  obtain ⟨i, -, rfl⟩ := mem_holeCentres.1 ha
  rw [holeCentre_eq_nodeCentre, ← nodeRadius_one] at hza
  rcases hole_subset_child_or_disjoint (k := k) hp hq i with ⟨h', -⟩ | ⟨h', -⟩ | h'
  · exact hz.2 (Or.inl (h' hza))
  · exact hz.2 (Or.inr (h' hza))
  · exact disjoint_left.1 h' (ball_subset_closedBall (nodeRegion_subset_ball hz)) hza

/-- A closed node lies in the closed model. -/
theorem nodeClosure_subset_modelDisc (ht : size t = k) (hx : x ∈ pieces 0 t) :
    nodeClosure k x ⊆ modelDisc k := fun z hz => by
  obtain ⟨hp, hq, -, he⟩ := mem_pieces hx
  refine ⟨nodeCentre_self k ▸ closedBall_node_subset (by omega) (Nat.zero_le _) (by omega)
    (nodeClosure_subset_closedBall hz), fun h => ?_⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
  obtain ⟨i, -, rfl⟩ := mem_holeCentres.1 ha
  rw [holeCentre_eq_nodeCentre, ← nodeRadius_one] at hza
  rcases hole_subset_child_or_disjoint (k := k) hp hq i with ⟨-, h'⟩ | ⟨-, h'⟩ | h'
  · exact hz.2 (Or.inl (h' hza))
  · exact hz.2 (Or.inr (h' hza))
  · exact disjoint_left.1 h' (nodeClosure_subset_closedBall hz) (ball_subset_closedBall hza)

/-- The circle of a node other than the root lies in the open model. -/
theorem nodeCircle_subset_modelRegion (ht : size t = k) (hx : x ∈ (pieces 0 t).tail) :
    nodeCircle k x ⊆ modelRegion k := fun z hz => by
  have hlt := mem_pieces_tail hx
  obtain ⟨hp, hq, -, he⟩ := mem_pieces (List.mem_of_mem_tail hx)
  refine ⟨nodeCentre_self k ▸ closedBall_node_subset_ball (by omega) (by omega) (Nat.zero_le _)
    (by omega) (sphere_subset_closedBall hz), fun h => ?_⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
  obtain ⟨i, -, rfl⟩ := mem_holeCentres.1 ha
  rw [holeCentre_eq_nodeCentre, ← nodeRadius_one] at hza
  rcases hole_subset_child_or_disjoint (k := k) hp hq i with ⟨h', -⟩ | ⟨h', -⟩ | h'
  · exact (mem_ball.1 (closedBall_node_subset_ball hp (by omega) le_rfl (by omega) (h' hza))).ne hz
  · exact (mem_ball.1
      (closedBall_node_subset_ball hq (by omega) (by omega) (by omega) (h' hza))).ne hz
  · exact disjoint_left.1 h' (sphere_subset_closedBall hz) hza

/-- The lowest point of a node lies on its circle. -/
theorem nodePoint_mem_nodeCircle (h : 1 ≤ x.2.1 + x.2.2) : nodePoint k x ∈ nodeCircle k x := by
  rw [nodePoint, nodeCircle, mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (nodeRadius_pos h).le]

/-- A point of the disc of a bracketing off its holes and off the circles of its nodes other than
the root lies in an open node. -/
theorem exists_mem_nodeRegion {z : ℂ}
    (hz : z ∈ ball (nodeCentre k s (size t)) (nodeRadius (size t)))
    (hholes : ∀ i, s ≤ i → i < s + size t → z ∉ closedBall (nodeCentre k i 1) (nodeRadius 1))
    (hcirc : ∀ x ∈ (pieces s t).tail, z ∉ nodeCircle k x) :
    ∃ x ∈ pieces s t, z ∈ nodeRegion k x := by
  induction t generalizing s with
  | leaf a => exact absurd (ball_subset_closedBall hz) (hholes s le_rfl (by simp [size_leaf]))
  | join l r hl hr =>
    have hsz := size_join l r
    have := one_le_size l
    have := one_le_size r
    simp only [pieces, List.tail_cons, List.mem_append] at hcirc
    have descend : ∀ (u : Bracketing Unit) (s' : ℕ), s ≤ s' → s' + size u ≤ s + size (.join l r) →
        z ∈ closedBall (nodeCentre k s' (size u)) (nodeRadius (size u)) →
        (∀ x ∈ pieces s' u, z ∉ nodeCircle k x) →
        z ∈ ball (nodeCentre k s' (size u)) (nodeRadius (size u)) := by
      intro u s' h1 h2 hu hc
      rcases (mem_closedBall.1 hu).lt_or_eq with h | h
      · exact h
      rcases exists_root u s' with h' | ⟨y, hy, hy1, hy2⟩
      · exact absurd (h' ▸ hu) (hholes s' h1 (by omega))
      · exact absurd (by rw [nodeCircle, hy1, hy2]; exact h) (hc y hy)
    by_cases hL : z ∈ closedBall (nodeCentre k s (size l)) (nodeRadius (size l))
    · obtain ⟨x, hx, hzx⟩ := hl (descend l s le_rfl (by omega) hL fun x hx => hcirc x (Or.inl hx))
        (fun i h1 h2 => hholes i h1 (by omega))
        fun x hx => hcirc x (Or.inl (List.mem_of_mem_tail hx))
      exact ⟨x, by simp [pieces, hx], hzx⟩
    by_cases hR : z ∈ closedBall (nodeCentre k (s + size l) (size r)) (nodeRadius (size r))
    · obtain ⟨x, hx, hzx⟩ := hr (descend r _ (by omega) (by omega) hR
          fun x hx => hcirc x (Or.inr hx))
        (fun i h1 h2 => hholes i (by omega) (by omega))
        fun x hx => hcirc x (Or.inr (List.mem_of_mem_tail hx))
      exact ⟨x, by simp [pieces, hx], hzx⟩
    exact ⟨_, List.mem_cons_self, hsz ▸ hz, fun h => h.elim hL hR⟩

/-- The seams of a node lie in the closed node. -/
theorem nodeSeam_subset (hp : 1 ≤ x.2.1) (hq : 1 ≤ x.2.2) {A : Set ℂ} (hA : A ∈ nodeSeams k x) :
    A ⊆ nodeClosure k x := by
  obtain ⟨B, hB, rfl⟩ := hA
  exact (image_mono (PantsModel.carrier_eq ▸
    (PantsModel.seams_subset Planar.isPantsSeams_standardSeams hB).1)).trans
      (image_nodeMap_closed hp hq).subset

/-- The seams of a bracketing lie in the model. -/
theorem treeSeam_subset {A : Set ℂ} (hA : A ∈ treeSeams t) : A ⊆ modelDisc (size t) := by
  obtain ⟨x, hx, hA⟩ := mem_iUnion₂.1 hA
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hx
  exact (nodeSeam_subset hp hq hA).trans (nodeClosure_subset_modelDisc rfl hx)

/-- The circles of a bracketing lie in the open model. -/
theorem treeCircle_subset {C : Set ℂ} (hC : C ∈ treeCircles t) : C ⊆ modelRegion (size t) := by
  obtain ⟨x, hx, rfl⟩ := hC
  exact nodeCircle_subset_modelRegion rfl hx

/-- The points of a bracketing lie on its circles. -/
theorem treePoints_subset : treePoints t ⊆ ⋃₀ treeCircles t := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hp, -, -, -⟩ := mem_pieces (List.mem_of_mem_tail hx)
  exact ⟨_, mem_image_of_mem _ hx, nodePoint_mem_nodeCircle (by omega)⟩

end BordismPresentation.GenusZero
