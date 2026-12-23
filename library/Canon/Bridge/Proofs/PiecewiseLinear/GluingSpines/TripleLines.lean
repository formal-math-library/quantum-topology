/-
The triple lines of a triangulated special polyhedron as paths between nodes.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LocalKinds
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SingularBlocks
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Skeleton

/-!
# Triple lines

From a node along a singular edge there is a way on at every inner point of a triple line, so a
path of edges leads to a node; it passes no inner point twice and is known by any of its directed
edges.  A wing at its start is linked to one wing on each of its edges and to no other.  In a
special polyhedron every singular edge lies on such a path, as a component of the singular set
without the cone points is no circle.

## Main definitions and results

* `Canon.GluingSpines.IsTripleLine`: a path between nodes.
* `Canon.GluingSpines.exists_tripleLine`, `IsTripleLine.eq_of_dir`: existence and uniqueness.
* `Canon.GluingSpines.IsTripleLine.wingLinked_iff`: the wings linked to one at the start.
* `Canon.GluingSpines.exists_tripleLine_through`: every singular edge is on a line.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- A pair of a vertex and its neighbour determines the neighbour. -/
theorem eq_of_pair_eq {u x y : E} (h : ({u, x} : Finset E) = {u, y}) : x = y := by
  have h1 : x ∈ ({u, y} : Finset E) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
  have h2 : y ∈ ({u, x} : Finset E) :=
    h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl
  · exact (h2.elim id id).symm
  · rfl

/-- The two ends of a singular edge differ. -/
theorem IsSingularEdge.ne {hK : L.faces.Finite} {u w : E} (h : IsSingularEdge hK {u, w}) :
    u ≠ w := by
  rintro rfl
  simpa using h.2.1

/-- A singular edge with one of its triangles is a wing. -/
theorem isWing_iff {hK : L.faces.Finite} {p : Finset E × Finset E} :
    IsWing hK p ↔ IsSingularEdge hK p.1 ∧ p.2 ∈ trianglesAt hK p.1 :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- A path of singular edges between nodes, with inner points on triple lines only. -/
structure IsTripleLine (hK : L.faces.Finite) (k : ℕ) (v : ℕ → E) : Prop where
  /-- There is an edge. -/
  pos : 0 < k
  /-- It starts at a node. -/
  first : v 0 ∈ nodes hK
  /-- It ends at a node. -/
  last : v k ∈ nodes hK
  /-- It passes no node in between. -/
  inner : ∀ i, 0 < i → i < k → v i ∉ nodes hK
  /-- Its edges are singular. -/
  edge : ∀ i, i < k → IsSingularEdge hK {v i, v (i + 1)}
  /-- It does not turn back. -/
  turn : ∀ i, i + 2 ≤ k → v i ≠ v (i + 2)

variable (hL : IsSpineComplex L)

/-- An inner point of a triple line has two singular edges, and two branch vertices. -/
theorem exists_next {u w : E} (he : IsSingularEdge hL.finite {u, w}) (hw : w ∉ nodes hL.finite) :
    ∃ x, x ≠ u ∧ IsSingularEdge hL.finite {w, x} ∧
      (∀ y, IsSingularEdge hL.finite {w, y} → y = u ∨ y = x) ∧
      IsSpineLink (linkEdges hL.finite w) 2 := by
  have hwL : {w} ∈ L.faces := L.down_closed he.1 (by simp) (Finset.singleton_nonempty w)
  obtain ⟨n, hn⟩ := hL.link w hwL
  have hu : u ∈ branchVertices (linkEdges hL.finite w) :=
    (mem_branchVertices_iff hL hwL).2 ⟨he.ne, Finset.pair_comm u w ▸ he⟩
  have hpos := Finset.card_pos.2 ⟨u, hu⟩
  rw [hn.card_branch] at hpos
  obtain rfl : n = 2 := by
    rcases hn.count with h | h | h
    · omega
    · exact h
    · exact absurd ⟨hwL, hn.card_branch.trans h⟩ hw
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1
    (show ((branchVertices (linkEdges hL.finite w)).erase u).card = 1 by
      rw [Finset.card_erase_of_mem hu, hn.card_branch])
  obtain ⟨hxu, hxb⟩ := Finset.mem_erase.1 (hx ▸ Finset.mem_singleton_self x)
  refine ⟨x, hxu, ((mem_branchVertices_iff hL hwL).1 hxb).2, fun y hy ↦ ?_, hn⟩
  by_cases hyu : y = u
  · exact .inl hyu
  · exact .inr (Finset.mem_singleton.1 (hx ▸ Finset.mem_erase.2
      ⟨hyu, (mem_branchVertices_iff hL hwL).2 ⟨hy.ne.symm, hy⟩⟩))

/-- The neighbour of an inner point that differs from a given one is unique. -/
theorem eq_of_ne_neighbour {u w x y : E} (he : IsSingularEdge hL.finite {u, w})
    (hw : w ∉ nodes hL.finite) (hx : IsSingularEdge hL.finite {w, x})
    (hy : IsSingularEdge hL.finite {w, y}) (hxu : x ≠ u) (hyu : y ≠ u) : x = y := by
  obtain ⟨z, -, -, hz, -⟩ := exists_next hL he hw
  rw [(hz x hx).resolve_left hxu, (hz y hy).resolve_left hyu]

/-- At an inner point a wing on one edge has one partner on the other. -/
theorem existsUnique_wing_step {u w x : E} (he : IsSingularEdge hL.finite {u, w})
    (hx : IsSingularEdge hL.finite {w, x}) (hw : w ∉ nodes hL.finite) {τ : Finset E}
    (hτ : τ ∈ trianglesAt hL.finite {u, w}) :
    ∃! τ', τ' ∈ trianglesAt hL.finite {w, x} ∧
      ArcLinked (linkEdges hL.finite w) (τ.erase w) (τ'.erase w) := by
  obtain ⟨-, -, -, -, hn⟩ := exists_next hL he hw
  obtain ⟨hτL, hτ3, hτe⟩ := (mem_trianglesAt_iff hL.finite).1 hτ
  have hwτ : w ∈ τ := hτe (by simp)
  have hwL : {w} ∈ L.faces := L.down_closed hτL (Finset.singleton_subset_iff.2 hwτ)
    (Finset.singleton_nonempty w)
  obtain ⟨f, ⟨hxf, hf⟩, huniq⟩ := hn.existsUnique_edge_at rfl
    ((mem_branchVertices_iff hL hwL).2 ⟨hx.ne.symm, hx⟩)
    (erase_mem_linkEdges hL.finite hτL hτ3 hwτ)
  obtain ⟨τ', hτ'L, hτ'3, hwτ', rfl⟩ := (mem_linkEdges_iff hL.finite).1
    (ArcLinked.mem hf (erase_mem_linkEdges hL.finite hτL hτ3 hwτ))
  refine ⟨τ', ⟨(mem_trianglesAt_iff hL.finite).2 ⟨hτ'L, hτ'3, ?_⟩, hf⟩, fun ρ ⟨hρ, hρf⟩ ↦ ?_⟩
  · simp [Finset.insert_subset_iff, hwτ', Finset.mem_of_mem_erase hxf]
  · obtain ⟨-, -, hρe⟩ := (mem_trianglesAt_iff hL.finite).1 hρ
    rw [← Finset.insert_erase (hρe (Finset.mem_insert_self w {x})),
      huniq _ ⟨Finset.mem_erase.2 ⟨hx.ne.symm, hρe (by simp)⟩, hρf⟩, Finset.insert_erase hwτ']

namespace IsTripleLine

variable {k l : ℕ} {v w : ℕ → E} (h : IsTripleLine hL.finite k v)
include h

/-- A line runs backwards as well. -/
theorem rev : IsTripleLine hL.finite k fun i ↦ v (k - i) := by
  refine ⟨h.pos, by simpa using h.last, by simpa using h.first,
    fun i h0 hi ↦ h.inner _ (by omega) (by omega), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have := h.edge (k - (i + 1)) (by omega)
    rwa [show k - (i + 1) + 1 = k - i by omega, Finset.pair_comm] at this
  · rw [show k - i = k - (i + 2) + 2 by omega]
    exact (h.turn _ (by omega)).symm

/-- Two lines with the same first edge agree. -/
theorem eq_of_start (h' : IsTripleLine hL.finite l w) (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    k = l ∧ ∀ m, m ≤ k → v m = w m := by
  have key : ∀ m, m + 1 ≤ k → m + 1 ≤ l ∧ v m = w m ∧ v (m + 1) = w (m + 1) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨h'.pos, h0, h1⟩
    | succ m ih =>
      intro hm
      obtain ⟨hl, e0, e1⟩ := ih (by omega)
      have hin := h.inner (m + 1) (by omega) (by omega)
      have hl' : m + 1 < l := lt_of_le_of_ne hl fun he ↦ hin (e1 ▸ he ▸ h'.last)
      refine ⟨hl', e1, eq_of_ne_neighbour hL (h.edge m (by omega)) hin (h.edge (m + 1) (by omega))
        (e1 ▸ h'.edge (m + 1) hl') (h.turn m (by omega)).symm ?_⟩
      rw [e0]
      exact (h'.turn m (by omega)).symm
  obtain ⟨hkl, -, hk⟩ := key (k - 1) (by have := h.pos; omega)
  rw [Nat.sub_add_cancel h.pos] at hkl hk
  refine ⟨by_contra fun hne ↦ h'.inner k h.pos (lt_of_le_of_ne hkl hne) (hk ▸ h.last),
    fun m hm ↦ ?_⟩
  rcases hm.eq_or_lt with rfl | hm
  exacts [hk, (key m hm).2.1]

/-- A line is known by any of its directed edges. -/
theorem eq_of_dir (h' : IsTripleLine hL.finite l w) {i j : ℕ} (hi : i < k) (hj : j < l)
    (e0 : v i = w j) (e1 : v (i + 1) = w (j + 1)) :
    i = j ∧ k = l ∧ ∀ m, m ≤ k → v m = w m := by
  induction i generalizing j with
  | zero =>
    obtain rfl : j = 0 := by
      by_contra hne
      exact h'.inner j (Nat.pos_of_ne_zero hne) hj (e0 ▸ h.first)
    exact ⟨rfl, h.eq_of_start hL h' e0 e1⟩
  | succ i ih =>
    have hin := h.inner (i + 1) (by omega) hi
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero fun hne ↦
      hin (e0 ▸ hne ▸ h'.first)
    have e0' : v i = w j := by
      refine eq_of_ne_neighbour hL (u := v (i + 1 + 1)) (w := v (i + 1))
        (Finset.pair_comm (v (i + 1)) _ ▸ h.edge (i + 1) hi) hin
        (Finset.pair_comm (v i) _ ▸ h.edge i (by omega)) ?_ (h.turn i (by omega)) ?_
      · rw [e0, Finset.pair_comm]
        exact h'.edge j (by omega)
      · rw [e1]
        exact h'.turn j (by omega)
    obtain ⟨hij, hrest⟩ := ih (by omega) (by omega) e0' e0
    exact ⟨by rw [hij], hrest⟩

/-- No line is its own reverse. -/
theorem not_rev (hr : ∀ m, m ≤ k → v m = v (k - m)) : False := by
  obtain ⟨l, hl | hl⟩ : ∃ l, k = 2 * l ∨ k = 2 * l + 1 := ⟨k / 2, by omega⟩
  · have := h.pos
    refine h.turn (l - 1) (by omega) ?_
    rw [hr (l - 1) (by omega)]
    exact congrArg v (by omega)
  · refine (h.edge l (by omega)).ne ?_
    rw [hr l (by omega)]
    exact congrArg v (by omega)

/-- The edges of a line are different. -/
theorem edge_inj {i j : ℕ} (hi : i < k) (hj : j < k)
    (he : ({v i, v (i + 1)} : Finset E) = {v j, v (j + 1)}) : i = j := by
  have hv : v i = v j ∨ v i = v (j + 1) := by
    have : v i ∈ ({v j, v (j + 1)} : Finset E) := he ▸ Finset.mem_insert_self _ _
    simpa using this
  rcases hv with e0 | e0
  · rw [e0] at he
    exact (h.eq_of_dir hL h hi hj e0 (eq_of_pair_eq he)).1
  · rw [e0, Finset.pair_comm (v j)] at he
    have e1 := eq_of_pair_eq he
    obtain ⟨-, -, hall⟩ := h.eq_of_dir hL (h.rev hL) (j := k - (j + 1)) hi (by omega)
      (by rw [e0]; exact congrArg v (by omega)) (by rw [e1]; exact congrArg v (by omega))
    exact (h.not_rev hL hall).elim

/-- The edge of a line at an inner point is the one before it or the one after. -/
theorem eq_neighbour {i : ℕ} (h0 : 0 < i) (hi : i < k) {y : E}
    (hy : IsSingularEdge hL.finite {v i, y}) : y = v (i - 1) ∨ y = v (i + 1) := by
  have he := h.edge (i - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at he
  by_cases hyu : y = v (i - 1)
  · exact .inl hyu
  · refine .inr (eq_of_ne_neighbour hL he (h.inner i h0 hi) hy (h.edge i hi) hyu ?_)
    have := h.turn (i - 1) (by omega)
    rwa [show i - 1 + 2 = i + 1 by omega, ne_comm] at this

/-- A node on an edge of a line is one of its ends. -/
theorem eq_end_of_mem {i : ℕ} (hi : i < k) {q : E} (hq : q ∈ nodes hL.finite)
    (hqe : q ∈ ({v i, v (i + 1)} : Finset E)) :
    i = 0 ∧ q = v 0 ∨ i + 1 = k ∧ q = v k := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqe
  rcases hqe with rfl | rfl
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact .inl ⟨rfl, rfl⟩
    · exact absurd hq (h.inner i h0 hi)
  · rcases (Nat.succ_le_of_lt hi).eq_or_lt with hk | hk
    · exact .inr ⟨hk, congrArg v hk⟩
    · exact absurd hq (h.inner (i + 1) (by omega) hk)

/-- A wing at the start is carried to one on each edge. -/
theorem exists_wings {τ : Finset E} (hτ : τ ∈ trianglesAt hL.finite {v 0, v 1}) :
    ∃ T : ℕ → Finset E, T 0 = τ ∧ (∀ i, i < k → T i ∈ trianglesAt hL.finite {v i, v (i + 1)}) ∧
      ∀ i, i + 1 < k →
        ArcLinked (linkEdges hL.finite (v (i + 1))) ((T i).erase (v (i + 1)))
          ((T (i + 1)).erase (v (i + 1))) := by
  have hstep : ∀ (i : ℕ) (ρ : Finset E), ∃ ρ', i + 1 < k →
      ρ ∈ trianglesAt hL.finite {v i, v (i + 1)} →
      ρ' ∈ trianglesAt hL.finite {v (i + 1), v (i + 1 + 1)} ∧
        ArcLinked (linkEdges hL.finite (v (i + 1))) (ρ.erase (v (i + 1)))
          (ρ'.erase (v (i + 1))) := by
    intro i ρ
    by_cases hc : i + 1 < k ∧ ρ ∈ trianglesAt hL.finite {v i, v (i + 1)}
    · obtain ⟨ρ', hρ', -⟩ := existsUnique_wing_step hL (h.edge i (by omega)) (h.edge (i + 1) hc.1)
        (h.inner (i + 1) (by omega) hc.1) hc.2
      exact ⟨ρ', fun _ _ ↦ hρ'⟩
    · exact ⟨∅, fun a b ↦ absurd ⟨a, b⟩ hc⟩
  choose f hf using hstep
  let T : ℕ → Finset E := fun i ↦ Nat.rec τ (fun j ρ ↦ f j ρ) i
  have hmem : ∀ i, i < k → T i ∈ trianglesAt hL.finite {v i, v (i + 1)} := by
    intro i
    induction i with
    | zero => exact fun _ ↦ hτ
    | succ i ih => exact fun hi ↦ (hf i (T i) hi (ih (by omega))).1
  exact ⟨T, rfl, hmem, fun i hi ↦ (hf i (T i) hi (hmem i (by omega))).2⟩

/-- The wings linked to one at the start are those carried from it. -/
theorem wingLinked_iff {T : ℕ → Finset E}
    (hT : ∀ i, i < k → T i ∈ trianglesAt hL.finite {v i, v (i + 1)})
    (hstep : ∀ i, i + 1 < k →
      ArcLinked (linkEdges hL.finite (v (i + 1))) ((T i).erase (v (i + 1)))
        ((T (i + 1)).erase (v (i + 1))))
    {p : Finset E × Finset E} :
    WingLinked hL.finite ({v 0, v 1}, T 0) p ↔ ∃ i, i < k ∧ p = ({v i, v (i + 1)}, T i) := by
  constructor
  · intro hp
    induction hp with
    | refl => exact ⟨0, h.pos, rfl⟩
    | @tail p p' _ hs ih =>
      obtain ⟨i, hi, rfl⟩ := ih
      obtain ⟨-, hp', hne, x, hx, hx', h2, harc⟩ := hs
      obtain ⟨he', hρ⟩ := isWing_iff.1 hp'
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show (p'.1.erase x).card = 1 by
        rw [Finset.card_erase_of_mem hx', he'.2.1])
      have hd : p'.1 = {x, y} := by rw [← Finset.insert_erase hx', hy]
      have hxn : x ∉ nodes hL.finite := fun hn ↦ by
        rw [hn.2] at h2
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have h0 : 0 < i := Nat.pos_of_ne_zero fun e ↦ hxn (e ▸ h.first)
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (Nat.sub_add_cancel h0).symm⟩
        rcases h.eq_neighbour hL h0 hi (hd ▸ he') with rfl | rfl
        · rw [Nat.add_sub_cancel, Finset.pair_comm] at hd
          refine ⟨j, by omega, Prod.ext hd ?_⟩
          obtain ⟨ρ₀, -, hun⟩ := existsUnique_wing_step hL
            (Finset.pair_comm (v (j + 1)) _ ▸ h.edge (j + 1) hi)
            (Finset.pair_comm (v j) _ ▸ h.edge j (by omega)) hxn
            (Finset.pair_comm (v (j + 1)) _ ▸ hT (j + 1) hi)
          exact (hun _ ⟨Finset.pair_comm (v j) _ ▸ hd ▸ hρ, harc⟩).trans
            (hun _ ⟨Finset.pair_comm (v j) _ ▸ hT j (by omega), (hstep j hi).symm⟩).symm
        · exact absurd hd.symm hne
      · have hi' : i + 1 < k := lt_of_le_of_ne hi fun e ↦ hxn (e ▸ h.last)
        rcases h.eq_neighbour hL (show 0 < i + 1 by omega) hi' (hd ▸ he') with rfl | rfl
        · rw [Nat.add_sub_cancel, Finset.pair_comm] at hd
          exact absurd hd.symm hne
        · refine ⟨i + 1, hi', Prod.ext hd ?_⟩
          obtain ⟨ρ₀, -, hun⟩ := existsUnique_wing_step hL (h.edge i hi) (h.edge (i + 1) hi')
            hxn (hT i hi)
          exact (hun _ ⟨hd ▸ hρ, harc⟩).trans (hun _ ⟨hT (i + 1) hi', hstep i hi'⟩).symm
  · rintro ⟨i, hi, rfl⟩
    induction i with
    | zero => exact .refl
    | succ i ih =>
      refine (ih (by omega)).tail ⟨isWing_iff.2 ⟨h.edge i (by omega), hT i (by omega)⟩,
        isWing_iff.2 ⟨h.edge (i + 1) hi, hT (i + 1) hi⟩,
        fun e ↦ absurd (h.edge_inj hL (by omega) hi e) (by omega), v (i + 1), by simp, by simp, ?_,
        hstep i hi⟩
      obtain ⟨-, -, -, -, hn⟩ := exists_next hL (h.edge i (by omega))
        (h.inner (i + 1) (by omega) hi)
      exact hn.card_branch

/-- At most one wing on an edge is linked to a given wing at the start. -/
theorem eq_of_linked {τ ρ ρ' d : Finset E} (hτ : τ ∈ trianglesAt hL.finite {v 0, v 1})
    (h₁ : WingLinked hL.finite ({v 0, v 1}, τ) (d, ρ))
    (h₂ : WingLinked hL.finite ({v 0, v 1}, τ) (d, ρ')) : ρ = ρ' := by
  obtain ⟨T, rfl, hT, hstep⟩ := h.exists_wings hL hτ
  obtain ⟨i, hi, hp⟩ := (h.wingLinked_iff hL hT hstep).1 h₁
  obtain ⟨j, hj, hp'⟩ := (h.wingLinked_iff hL hT hstep).1 h₂
  obtain rfl := h.edge_inj hL hi hj ((congrArg Prod.fst hp).symm.trans (congrArg Prod.fst hp'))
  exact (congrArg Prod.snd hp).trans (congrArg Prod.snd hp').symm

/-- Every wing on an edge of a line is linked to one at the start, and only one. -/
theorem existsUnique_start {i : ℕ} (hi : i < k) {ρ : Finset E}
    (hρ : ρ ∈ trianglesAt hL.finite {v i, v (i + 1)}) :
    ∃! τ, τ ∈ trianglesAt hL.finite {v 0, v 1} ∧
      WingLinked hL.finite ({v 0, v 1}, τ) ({v i, v (i + 1)}, ρ) := by
  have huniq : ∀ {σ} τ τ', τ ∈ trianglesAt hL.finite {v 0, v 1} →
      WingLinked hL.finite ({v 0, v 1}, τ) ({v i, v (i + 1)}, σ) →
      WingLinked hL.finite ({v 0, v 1}, τ') ({v i, v (i + 1)}, σ) → τ = τ' :=
    fun {σ} τ τ' hτ h₁ h₂ ↦ h.eq_of_linked hL hτ .refl (h₁.trans (WingLinked.symm h₂))
  choose T hT0 hT hstep using fun τ (hτ : τ ∈ trianglesAt hL.finite {v 0, v 1}) ↦
    h.exists_wings hL hτ
  have hlink : ∀ τ hτ,
      WingLinked hL.finite ({v 0, v 1}, τ) ({v i, v (i + 1)}, T τ hτ i) := fun τ hτ ↦ by
    have := (h.wingLinked_iff hL (hT τ hτ) (hstep τ hτ)).2 ⟨i, hi, rfl⟩
    rwa [hT0 τ hτ] at this
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ hτ, T τ hτ i = ρ := by
    obtain ⟨⟨τ, hτ⟩, -, he⟩ := Finset.surj_on_of_inj_on_of_card_le
      (s := (trianglesAt hL.finite {v 0, v 1}).attach)
      (t := trianglesAt hL.finite {v i, v (i + 1)}) (fun a _ ↦ T a.1 a.2 i)
      (fun a _ ↦ hT a.1 a.2 i hi)
      (fun a b _ _ e ↦ Subtype.ext (huniq _ _ a.2 (hlink a.1 a.2) (e ▸ hlink b.1 b.2)))
      (by rw [Finset.card_attach, (h.edge i hi).2.2, (h.edge 0 h.pos).2.2]) ρ hρ
    exact ⟨τ, hτ, he.symm⟩
  exact ⟨τ, ⟨hτ, hlink τ hτ⟩, fun τ' ⟨hτ', h'⟩ ↦ huniq τ' τ hτ' h' (hlink τ hτ)⟩

/-- A wing at a node that is linked to one at the start is that one or lies on the last edge. -/
theorem eq_or_last {τ ρ d : Finset E} {q : E} (hτ : τ ∈ trianglesAt hL.finite {v 0, v 1})
    (hq : q ∈ nodes hL.finite) (hqd : q ∈ d)
    (hlink : WingLinked hL.finite ({v 0, v 1}, τ) (d, ρ)) :
    d = {v 0, v 1} ∧ ρ = τ ∧ q = v 0 ∨ d = {v (k - 1), v k} ∧ q = v k := by
  obtain ⟨T, rfl, hT, hstep⟩ := h.exists_wings hL hτ
  obtain ⟨i, hi, hp⟩ := (h.wingLinked_iff hL hT hstep).1 hlink
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
  rcases h.eq_end_of_mem hL hi hq hqd with ⟨rfl, hq0⟩ | ⟨hk, hqk⟩
  · exact .inl ⟨rfl, rfl, hq0⟩
  · exact .inr ⟨by rw [← hk, Nat.add_sub_cancel], hqk⟩

end IsTripleLine

/-- A node and a singular edge at it start a line. -/
theorem exists_tripleLine {q a : E} (hq : q ∈ nodes hL.finite)
    (ha : IsSingularEdge hL.finite {q, a}) :
    ∃ k v, IsTripleLine hL.finite k v ∧ v 0 = q ∧ v 1 = a := by
  classical
  choose! nx hne hedge _huniq _hlink using
    fun (u w : E) (h : IsSingularEdge hL.finite {u, w} ∧ w ∉ nodes hL.finite) ↦
      exists_next hL h.1 h.2
  let f : E × E → E × E := fun p ↦ (p.2, nx p.1 p.2)
  obtain ⟨v, h0, h1, hnext⟩ : ∃ v : ℕ → E, v 0 = q ∧ v 1 = a ∧
      ∀ i, v (i + 2) = nx (v i) (v (i + 1)) :=
    ⟨fun i ↦ (f^[i] (q, a)).1, rfl, rfl, fun i ↦ by simp [f, Function.iterate_succ_apply']⟩
  have hgood : ∀ i, (∀ j, 1 ≤ j → j ≤ i → v j ∉ nodes hL.finite) →
      IsSingularEdge hL.finite {v i, v (i + 1)} := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa [h0, h1] using ha
    | succ i ih =>
      intro hno
      rw [show i + 1 + 1 = i + 2 from rfl, hnext i]
      exact hedge _ _ ⟨ih fun j h1 h2 ↦ hno j h1 (by omega), hno (i + 1) (by omega) le_rfl⟩
  -- some later point is a node
  have hstop : ∃ i, 0 < i ∧ v i ∈ nodes hL.finite := by
    by_contra! hno
    have he : ∀ i, IsSingularEdge hL.finite {v i, v (i + 1)} := fun i ↦
      hgood i fun j h1 _ ↦ hno j h1
    have hfin : (range v).Finite := (hL.finite.toFinset.biUnion id).finite_toSet.subset
      fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hx
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨{v i, v (i + 1)}, hL.finite.mem_toFinset.2 (he i).1, Finset.mem_insert_self _ _⟩)
    obtain ⟨i, -, j, -, hne', hij⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun i ↦ (v i, v (i + 1))) (fun i _ ↦ mk_mem_prod (mem_range_self i) (mem_range_self _))
      (hfin.prod hfin)
    have back : ∀ i j, (v (i + 1), v (i + 2)) = (v (j + 1), v (j + 2)) → v i = v j := by
      intro i j h
      have e1 : v (i + 1) = v (j + 1) := congrArg Prod.fst h
      have e2 : v (i + 2) = v (j + 2) := congrArg Prod.snd h
      refine eq_of_ne_neighbour hL (u := v (i + 2)) (w := v (i + 1))
        (Finset.pair_comm (v (i + 1)) _ ▸ he (i + 1)) (hno (i + 1) (by omega))
        (Finset.pair_comm (v i) _ ▸ he i) (e1 ▸ Finset.pair_comm (v j) _ ▸ he j) ?_ ?_
      · rw [hnext i]
        exact (hne _ _ ⟨he i, hno (i + 1) (by omega)⟩).symm
      · rw [e2, hnext j]
        exact (hne _ _ ⟨he j, hno (j + 1) (by omega)⟩).symm
    have main : ∀ i d, (v i, v (i + 1)) = (v (i + d), v (i + d + 1)) → v 0 = v d := by
      intro i
      induction i with
      | zero => exact fun d h ↦ by simpa using congrArg Prod.fst h
      | succ i ih =>
        intro d h
        rw [show i + 1 + d = i + d + 1 by omega] at h
        have e1 : v (i + 1) = v (i + d + 1) := congrArg Prod.fst h
        exact ih d (Prod.ext (back i (i + d) h) e1)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · refine hno (j - i) (by omega) (main i (j - i) ?_ ▸ h0 ▸ hq)
      rw [show i + (j - i) = j by omega]
      exact hij
    · refine hno (i - j) (by omega) (main j (i - j) ?_ ▸ h0 ▸ hq)
      rw [show j + (i - j) = i by omega]
      exact hij.symm
  obtain ⟨hkpos, hk⟩ := Nat.find_spec hstop
  have hmin : ∀ j, 0 < j → j < Nat.find hstop → v j ∉ nodes hL.finite := fun j h1 h2 h3 ↦
    Nat.find_min hstop h2 ⟨h1, h3⟩
  refine ⟨Nat.find hstop, v, ⟨hkpos, by rwa [h0], hk, hmin,
    fun i hi ↦ hgood i fun j h1 h2 ↦ hmin j h1 (by omega), fun i hi ↦ ?_⟩, h0, h1⟩
  rw [hnext i]
  exact (hne _ _ ⟨hgood i fun j h1 h2 ↦ hmin j h1 (by omega),
    hmin (i + 1) (by omega) (by omega)⟩).symm

/-- A special polyhedron has no closed triple line without a node. -/
theorem false_of_closed [FiniteDimensional ℝ E] (hspec : IsSpecialPolyhedron L.space)
    {Z : Set (Finset E)} (hZ : ∀ d ∈ Z, IsSingularEdge hL.finite d) (hne : Z.Nonempty)
    (hnode : ∀ d ∈ Z, ∀ x ∈ d, x ∉ nodes hL.finite)
    (hclosed : ∀ d ∈ Z, ∀ d', IsSingularEdge hL.finite d' → ∀ x ∈ d, x ∈ d' → d' ∈ Z) : False := by
  have h := hspec.1
  have := h.2.1
  have := h.2.2.1
  set X := L.space
  have hZfin : Z.Finite := hL.finite.subset fun d hd ↦ (hZ d hd).1
  set U : Set E := ⋃ d ∈ Z, convexHull ℝ (d : Set E)
  set R : Set E := ⋃ d ∈ {d | IsSingularEdge hL.finite d ∧ d ∉ Z}, convexHull ℝ (d : Set E)
  have hU : IsClosed U := hZfin.isClosed_biUnion fun d _ ↦ d.finite_toSet.isClosed_convexHull ℝ
  have hR : IsClosed R := (hL.finite.subset fun d hd ↦ (hd.1 : IsSingularEdge hL.finite d).1)
    |>.isClosed_biUnion fun d _ ↦ d.finite_toSet.isClosed_convexHull ℝ
  have hdisj : ∀ y, y ∈ U → y ∈ R → False := fun y hy hy' ↦ by
    obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 hy
    obtain ⟨d', ⟨hd', hd'Z⟩, hyd'⟩ := mem_iUnion₂.1 hy'
    obtain ⟨x, hx, hx'⟩ := convexHull_nonempty_iff.1
      ⟨y, L.inter_subset_convexHull (hZ d hd).1 hd'.1 ⟨hyd, hyd'⟩⟩
    exact hd'Z (hclosed d hd d' hd' x hx hx')
  set S := spineSingularSet X \ spineVertices X
  have hsingmem : ∀ x : X, x ∈ spineSingularSet X ↔ x.1 ∈ singularSet hL.finite :=
    mem_spineSingularSet_iff hL.finite h
  have hUS : Subtype.val ⁻¹' U ⊆ S := fun x hx ↦ by
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
    refine ⟨(hsingmem x).2 (mem_biUnion (show d ∈ {e ∈ L.faces | _} from hZ d hd) hxd), fun hv ↦ ?_⟩
    obtain ⟨q, hq, hqL, hqn⟩ := (mem_spineVertices_iff hL.finite h x).1 hv
    have hqd : q ∈ d := Finset.singleton_subset_iff.1 (face_subset_of_mem hqL (hZ d hd).1
      (show q ∈ openFace {q} by rw [openFace_singleton]; rfl) (hq ▸ hxd))
    exact hnode d hd q hqd ⟨hqL, hqn.card_branch⟩
  obtain ⟨d, hd⟩ := hne
  obtain ⟨y, hyd⟩ := Finset.card_pos.1 (show 0 < d.card by rw [(hZ d hd).2.1]; norm_num)
  have hyd' := subset_convexHull ℝ (d : Set E) hyd
  set x₀ : X := ⟨y, L.convexHull_subset_space (hZ d hd).1 hyd'⟩
  have hx₀ : x₀ ∈ S := hUS (mem_biUnion hd hyd')
  obtain ⟨ψ⟩ := hspec.2.2 x₀ hx₀
  set C := connectedComponentIn S x₀
  have hx₀C : x₀ ∈ C := mem_connectedComponentIn hx₀
  have hCU : C ⊆ Subtype.val ⁻¹' U := by
    have hsub : C ⊆ Subtype.val ⁻¹' U ∪ Subtype.val ⁻¹' R := fun x hx ↦ by
      obtain ⟨d', hd', hxd'⟩ := mem_iUnion₂.1
        ((hsingmem x).1 (connectedComponentIn_subset S x₀ hx).1)
      by_cases hdZ : d' ∈ Z
      · exact .inl (mem_biUnion hdZ hxd')
      · exact .inr (mem_biUnion (show d' ∈ {d | IsSingularEdge hL.finite d ∧ d ∉ Z} from
          ⟨hd', hdZ⟩) hxd')
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (hU.preimage continuous_subtype_val) (hR.preimage continuous_subtype_val) hsub
      (eq_empty_of_forall_notMem fun x hx ↦ hdisj x.1 hx.2.1 hx.2.2) with h' | h'
    · exact h'
    · exact (hdisj y (mem_biUnion hd hyd') (h' hx₀C)).elim
  have hC : IsClosed C := closure_eq_iff_isClosed.1 (Subset.antisymm
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hx₀C)
      ((closure_minimal hCU (hU.preimage continuous_subtype_val)).trans hUS)) subset_closure)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  exact not_compactSpace_iff.2 inferInstance ψ.compactSpace

/-- In a special polyhedron every singular edge lies on a line. -/
theorem exists_tripleLine_through [FiniteDimensional ℝ E] (hspec : IsSpecialPolyhedron L.space)
    {d : Finset E} (hd : IsSingularEdge hL.finite d) :
    ∃ k v i, IsTripleLine hL.finite k v ∧ i < k ∧ d = {v i, v (i + 1)} := by
  classical
  by_contra hno
  -- edges which lie on no line
  set Z : Set (Finset E) := {e | IsSingularEdge hL.finite e ∧
    ¬ ∃ k v i, IsTripleLine hL.finite k v ∧ i < k ∧ e = {v i, v (i + 1)}}
  have hpair : ∀ {e : Finset E} {x : E}, IsSingularEdge hL.finite e → x ∈ e →
      ∃ y, e = {x, y} := fun {e x} he hx ↦ by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show (e.erase x).card = 1 by
      rw [Finset.card_erase_of_mem hx, he.2.1])
    exact ⟨y, by rw [← Finset.insert_erase hx, hy]⟩
  refine false_of_closed hL hspec (Z := Z) (fun e he ↦ he.1) ⟨d, hd, hno⟩ (fun e he x hx hn ↦ ?_)
    fun e he e' he' x hx hx' ↦ ⟨he', fun ⟨k, v, i, hv, hi, hev⟩ ↦ he.2 ?_⟩
  · obtain ⟨y, rfl⟩ := hpair he.1 hx
    obtain ⟨k, v, hv, h0, h1⟩ := exists_tripleLine hL hn he.1
    exact he.2 ⟨k, v, 0, hv, hv.pos, by rw [h0, h1]⟩
  · obtain ⟨y, rfl⟩ := hpair he.1 hx
    have hxn : x ∉ nodes hL.finite := fun hn ↦ by
      obtain ⟨l, w, hw, h0, h1⟩ := exists_tripleLine hL hn he.1
      exact he.2 ⟨l, w, 0, hw, hw.pos, by rw [h0, h1]⟩
    rw [hev] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · have h0 : 0 < i := Nat.pos_of_ne_zero fun e0 ↦ hxn (e0 ▸ hv.first)
      rcases hv.eq_neighbour hL h0 hi he.1 with rfl | rfl
      · exact ⟨k, v, i - 1, hv, by omega, by rw [Nat.sub_add_cancel h0, Finset.pair_comm]⟩
      · exact ⟨k, v, i, hv, hi, rfl⟩
    · have hi' : i + 1 < k := lt_of_le_of_ne hi fun e0 ↦ hxn (e0 ▸ hv.last)
      rcases hv.eq_neighbour hL (show 0 < i + 1 by omega) hi' he.1 with rfl | rfl
      · exact ⟨k, v, i, hv, hi, by rw [Nat.add_sub_cancel, Finset.pair_comm]⟩
      · exact ⟨k, v, i + 1, hv, hi', rfl⟩

end Canon.GluingSpines
