/-
The neighbours of a boundary vertex of a combinatorial surface.
-/
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceSubdivision
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Fans at the boundary

In a graph whose triangles make a surface with induced boundary the neighbours of a boundary
vertex form one path from its predecessor to its successor, the fan.  Its inner members are off
the boundary, and as there is only one such path it is natural for symmetries.

## Main definitions and results

* `FinePattern.Fan`: the path of the neighbours.
* `FinePattern.nonempty_fan`: it exists.
* `FinePattern.Fan.len_eq`, `FinePattern.Fan.vertex_eq`: it is unique.
-/

universe u w

open Set

namespace FinePattern

variable {V : Type u} {X : Type w}

/-- The neighbours of the boundary vertex at `x`, as a path from the vertex before it to the
vertex after it. -/
structure Fan (G : SimpleGraph V) (b : X → V) (σ : Equiv.Perm X) (x : X) where
  /-- The number of steps. -/
  len : ℕ
  /-- The neighbour after some steps. -/
  vertex : ℕ → V
  /-- It starts at the vertex before. -/
  first : vertex 0 = b (σ.symm x)
  /-- It ends at the vertex after. -/
  last : vertex len = b (σ x)
  /-- It does not come back. -/
  injOn : InjOn vertex (Iic len)
  /-- Each step is an edge. -/
  adj : ∀ i < len, G.Adj (vertex i) (vertex (i + 1))
  /-- It runs through all neighbours. -/
  mem_iff : ∀ v, G.Adj (b x) v ↔ ∃ i ≤ len, vertex i = v
  /-- It has no chord. -/
  adj_imp : ∀ i ≤ len, ∀ j ≤ len, G.Adj (vertex i) (vertex j) → j = i + 1 ∨ i = j + 1

namespace Fan

variable {G : SimpleGraph V} {b : X → V} {σ : Equiv.Perm X} {x : X} (F : Fan G b σ x)

theorem adj_center {i : ℕ} (hi : i ≤ F.len) : G.Adj (b x) (F.vertex i) :=
  (F.mem_iff _).2 ⟨i, hi, rfl⟩

variable (hI : IsInducedBoundary G b σ)
include hI

/-- It has at least two steps. -/
theorem two_le_len : 2 ≤ F.len := by
  by_contra h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ (not_le.1 h)) with h0 | h1
  · have e := hI.injective (F.first.symm.trans ((congrArg F.vertex h0.symm).trans F.last))
    exact hI.apply_apply_ne (σ.symm x) (by rw [σ.apply_symm_apply]; exact e.symm)
  · have e := F.adj 0 (by omega)
    rw [F.first, show 0 + 1 = F.len by omega, F.last, hI.adj_iff, σ.apply_symm_apply] at e
    rcases e with e | e
    · exact hI.apply_ne x e
    · exact hI.apply_apply_apply_ne (σ.symm x) (by
        rw [σ.apply_symm_apply]; exact e.symm)

/-- Its inner members are off the boundary. -/
theorem notMem_range {i : ℕ} (h0 : 0 < i) (hi : i < F.len) : F.vertex i ∉ range b := by
  rintro ⟨y, hy⟩
  have h := F.adj_center hi.le
  rw [← hy, hI.adj_iff] at h
  rcases h with rfl | rfl
  · exact hi.ne (F.injOn (mem_Iic.2 hi.le) (mem_Iic.2 le_rfl) (hy.symm.trans F.last.symm))
  · exact h0.ne' (F.injOn (mem_Iic.2 hi.le) (mem_Iic.2 (Nat.zero_le _))
      (hy.symm.trans (by rw [F.first, σ.symm_apply_apply])))

omit hI in
/-- A neighbour off the boundary is an inner member. -/
theorem exists_inner {v : V} (h : G.Adj (b x) v) (hv : v ∉ range b) :
    ∃ i, 0 < i ∧ i < F.len ∧ F.vertex i = v := by
  obtain ⟨i, hi, rfl⟩ := (F.mem_iff v).1 h
  refine ⟨i, Nat.pos_of_ne_zero ?_, lt_of_le_of_ne hi ?_, rfl⟩
  · rintro rfl
    exact hv ⟨_, F.first.symm⟩
  · rintro rfl
    exact hv ⟨_, F.last.symm⟩

omit hI in
/-- **There is only one fan**, vertex by vertex. -/
theorem vertex_eq (F' : Fan G b σ x) :
    ∀ i ≤ F.len, i ≤ F'.len ∧ F'.vertex i = F.vertex i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · exact ⟨Nat.zero_le _, by rw [F.first, F'.first]⟩
    obtain ⟨hi', hvi⟩ := ih i (by omega) (by omega)
    obtain ⟨j, hj, hvj⟩ := (F'.mem_iff _).1 (F.adj_center hi)
    have hadj := F.adj i (by omega)
    rw [← hvi, ← hvj] at hadj
    rcases F'.adj_imp i hi' j hj hadj with rfl | rfl
    · exact ⟨hj, hvj⟩
    · obtain ⟨-, hvj'⟩ := ih j (by omega) (by omega)
      exact absurd (F.injOn (mem_Iic.2 hi) (mem_Iic.2 (by omega)) (hvj.symm.trans hvj'))
        (by omega)

omit hI in
/-- **There is only one fan**: it has one length. -/
theorem len_eq (F' : Fan G b σ x) : F'.len = F.len := by
  obtain ⟨h, e⟩ := F.vertex_eq F' F.len le_rfl
  exact F'.injOn (mem_Iic.2 le_rfl) (mem_Iic.2 h) (by rw [e, F'.last, F.last])

end Fan

variable {G : SimpleGraph V} [DecidableEq V] {b : X → V} {σ : Equiv.Perm X}
  (hI : IsInducedBoundary G b σ) (hS : IsSurfaceComplex (cliques G) b σ)
include hI hS

omit hI in
/-- An edge has one or two triangles. -/
theorem encard_common_le_two {p q : V} (h : G.Adj p q) :
    {r | G.Adj p r ∧ G.Adj q r}.encard ≤ 2 := by
  rw [← trianglesAt_cliques h]
  by_cases hb : ∀ y, ({p, q} : Finset V) ≠ {b y, b (σ y)}
  · exact (hS.interior p q h.ne (pair_mem_cliques h) hb).le
  · simp only [not_forall, not_not] at hb
    obtain ⟨y, hy⟩ := hb
    have hcomm : trianglesAt (cliques G) p q = trianglesAt (cliques G) (b y) (b (σ y)) := by
      rcases Sym2.eq_iff.1 (Sym2.ext fun z => by simpa using congrArg (z ∈ ·) hy :
        s(p, q) = s(b y, b (σ y))) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact trianglesAt_comm _ _ _
    rw [hcomm, hS.boundary y]
    exact one_le_two

/-- An edge of the boundary has one triangle. -/
theorem encard_common_boundary (y : X) :
    {r | G.Adj (b y) r ∧ G.Adj (b (σ y)) r}.encard = 1 := by
  rw [← trianglesAt_cliques ((hI.adj_iff _ _).2 (.inl rfl))]
  exact hS.boundary y

/-- **The fan exists.** -/
theorem nonempty_fan (x : X) : Nonempty (Fan G b σ x) := by
  classical
  let L := G.induce (G.neighborSet (b x))
  have hsucc : G.Adj (b x) (b (σ x)) := (hI.adj_iff _ _).2 (.inl rfl)
  have hpred : G.Adj (b x) (b (σ.symm x)) :=
    (hI.adj_iff _ _).2 (.inr (σ.apply_symm_apply x).symm)
  have hL : L.Preconnected := by
    intro c d
    let f : linkGraph (cliques G) (b x) →g L :=
      { toFun := fun c => ⟨c.1, adj_of_pair_mem_cliques c.2.2 c.2.1⟩
        map_rel' := fun {c d} h => h.2.2 (by simp) (by simp) fun e => h.1 (Subtype.ext e) }
    exact (hS.link (b x) ⟨c.1, c.2.ne, pair_mem_cliques c.2⟩
      ⟨d.1, d.2.ne, pair_mem_cliques d.2⟩).map f
  have hdeg : ∀ c : G.neighborSet (b x),
      Subtype.val '' L.neighborSet c = {r | G.Adj (b x) r ∧ G.Adj c.1 r} := fun c => by
    ext r
    exact ⟨fun ⟨d, hd, e⟩ => e ▸ ⟨d.2, hd⟩, fun ⟨h₁, h₂⟩ => ⟨⟨r, h₁⟩, h₂, rfl⟩⟩
  have hcard : ∀ c : G.neighborSet (b x), (L.neighborSet c).encard =
      {r | G.Adj (b x) r ∧ G.Adj c.1 r}.encard := fun c => by
    rw [← hdeg, Subtype.val_injective.encard_image]
  have hone : ∀ c : G.neighborSet (b x), c.1 = b (σ x) ∨ c.1 = b (σ.symm x) →
      (L.neighborSet c).Subsingleton := fun c hc => by
    rw [← encard_le_one_iff_subsingleton, hcard]
    rcases hc with hc | hc
    · rw [hc, encard_common_boundary hI hS x]
    · have h := encard_common_boundary hI hS (σ.symm x)
      rw [σ.apply_symm_apply] at h
      refine Eq.le ((congrArg Set.encard (Set.ext fun r => ?_)).trans h)
      rw [mem_ofPred_eq, mem_ofPred_eq, hc, and_comm]
  obtain ⟨w, hw⟩ := (hL ⟨_, hpred⟩ ⟨_, hsucc⟩).exists_isPath
  have hinj : ∀ {i j : ℕ}, i ≤ w.length → j ≤ w.length → w.getVert i = w.getVert j → i = j :=
    fun hi hj h => hw.getVert_injOn hi hj h
  -- the neighbours of a member are the members beside it
  have hnbr : ∀ i ≤ w.length, ∀ d, L.Adj (w.getVert i) d →
      ∃ j ≤ w.length, w.getVert j = d ∧ (j = i + 1 ∨ i = j + 1) := by
    intro i hi d hd
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hlen : 0 < w.length := by
        by_contra h
        have e := (w.getVert_zero).symm.trans
          ((congrArg w.getVert (show 0 = w.length by omega)).trans w.getVert_length)
        exact hI.apply_apply_ne (σ.symm x) (by
          rw [σ.apply_symm_apply]; exact (hI.injective (congrArg Subtype.val e)).symm)
      refine ⟨1, hlen, ?_, .inl rfl⟩
      exact hone _ (.inr (congrArg Subtype.val w.getVert_zero))
        (w.adj_getVert_succ hlen) hd
    rcases hi.eq_or_lt with rfl | hlt
    · refine ⟨w.length - 1, by omega, ?_, .inr (by omega)⟩
      have h := w.adj_getVert_succ (show w.length - 1 < w.length by omega)
      rw [show w.length - 1 + 1 = w.length by omega] at h
      exact hone _ (.inl (congrArg Subtype.val w.getVert_length)) h.symm hd
    · have h₁ := w.adj_getVert_succ hlt
      have h₂ := w.adj_getVert_succ (show i - 1 < w.length by omega)
      rw [show i - 1 + 1 = i by omega] at h₂
      have hne : w.getVert (i + 1) ≠ w.getVert (i - 1) := fun h =>
        absurd (hinj hlt (by omega) h) (by omega)
      by_cases hd₁ : w.getVert (i + 1) = d
      · exact ⟨i + 1, hlt, hd₁, .inl rfl⟩
      refine ⟨i - 1, by omega, by_contra fun hd₂ => ?_, .inr (by omega)⟩
      have hle : (L.neighborSet (w.getVert i)).encard ≤ 2 := by
        rw [hcard]
        exact encard_common_le_two hS (w.getVert i).2
      have hsub : ({w.getVert (i + 1), w.getVert (i - 1), d} : Set _) ⊆
          L.neighborSet (w.getVert i) := by
        simp [insert_subset_iff, h₁, h₂.symm, hd]
      have h3 : ({w.getVert (i + 1), w.getVert (i - 1), d} : Set _).encard = 3 :=
        encard_eq_three.2 ⟨_, _, _, hne, hd₁, hd₂, rfl⟩
      exact absurd (h3 ▸ (encard_le_encard hsub).trans hle) (by norm_num)
  have hall : ∀ c : G.neighborSet (b x), ∃ i ≤ w.length, w.getVert i = c := by
    intro c
    obtain ⟨v⟩ := hL ⟨_, hpred⟩ c
    have key : ∀ {a e} (v : L.Walk a e), (∃ i ≤ w.length, w.getVert i = a) →
        ∃ i ≤ w.length, w.getVert i = e := fun v => by
      induction v with
      | nil => exact id
      | cons h _ ih =>
        rintro ⟨i, hi, rfl⟩
        exact ih ((hnbr i hi _ h).imp fun j hj => ⟨hj.1, hj.2.1⟩)
    exact key v ⟨0, Nat.zero_le _, w.getVert_zero⟩
  exact ⟨{
    len := w.length
    vertex := fun i => (w.getVert i).1
    first := congrArg Subtype.val w.getVert_zero
    last := congrArg Subtype.val w.getVert_length
    injOn := fun i hi j hj h => hinj hi hj (Subtype.ext h)
    adj := fun i hi => w.adj_getVert_succ hi
    mem_iff := fun v => ⟨fun h => (hall ⟨v, h⟩).imp fun i hi => ⟨hi.1, congrArg Subtype.val hi.2⟩,
      fun ⟨i, _, e⟩ => e ▸ (w.getVert i).2⟩
    adj_imp := fun i hi j hj h => by
      obtain ⟨k, hk, e, h'⟩ := hnbr i hi (w.getVert j) h
      obtain rfl := hinj hk hj e
      exact h' }⟩

end FinePattern
