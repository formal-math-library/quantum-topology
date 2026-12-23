/-
The loop of two edges between two vertices of BF theory.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Canon.FieldTheory.BVBFV.Interaction

/-!
# The loop of two edges between two vertices of BF theory

Two cubic vertices of BF theory joined by two edges leave one external `A` at each vertex.  The
sign of such a subgraph changes when the two vertices exchange their roles.

## Main definitions

* `BVBFV.bfSlot`: an insertion at a vertex.
* `BVBFV.bfVertex`: the vertex of an insertion.
* `BVBFV.bfLoop a`: the two joins that use the slots `a v + 1`.

## Main results

* `BVBFV.exists_eq_bfLoop`: the joinings with two edges on two vertices.
* `BVBFV.sortingSign_bfLoop_rev`: **the sign changes with the roles.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {b : Module.Basis ι ℝ 𝔤} {G : GaugeData n M N} {k : ℕ}

/-- The insertion at the place `p` of the vertex `v`. -/
def bfSlot {τ : Fin k → (Interaction.bf n M b).Monomial} (v : Fin k) (p : Fin 3) :
    HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point) :=
  Sum.inl ⟨v, p⟩

/-- The vertex of an insertion. -/
def bfVertex {τ : Fin k → (Interaction.bf n M b).Monomial} :
    HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point) → Fin k :=
  Sum.elim (fun g => g.1) fun g => g.1.elim0

/-- Every insertion is at some place of a vertex. -/
theorem exists_eq_bfSlot {τ : Fin k → (Interaction.bf n M b).Monomial}
    (h : HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point)) :
    ∃ v p, h = bfSlot v p := by
  rcases h with ⟨v, p⟩ | ⟨c, _⟩
  · exact ⟨v, p, rfl⟩
  · exact c.elim0

/-- Two places are equal when vertex and place are. -/
theorem bfSlot_inj {τ : Fin k → (Interaction.bf n M b).Monomial} {v v' : Fin k} {p p' : Fin 3} :
    bfSlot (b := b) (G := G) (τ := τ) v p = bfSlot v' p' ↔ v = v' ∧ p = p' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj h)
    exact ⟨h1, eq_of_heq h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The first place carries a `B`, the others an `A`. -/
theorem exists_field_bfSlot (τ : Fin k → (Interaction.bf n M b).Monomial) (v : Fin k)
    (p : Fin 3) :
    ∃ i, (bfSlot (b := b) (G := G) (τ := τ) v p).field =
      if p = 0 then Sum.inr i else Sum.inl i := by
  fin_cases p
  exacts [⟨(τ v).1, rfl⟩, ⟨(τ v).2.1, rfl⟩, ⟨(τ v).2.2, rfl⟩]

/-- Joined insertions lie at different vertices, exactly one of them at a first place. -/
theorem joined_bfSlot {τ : Fin k → (Interaction.bf n M b).Monomial}
    {Q : HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining (Interaction.bf n M b) G τ [] Q) {v v' : Fin k} {p p' : Fin 3}
    (h : Q (bfSlot v p) = some (bfSlot v' p')) :
    Q (bfSlot v' p') = some (bfSlot v p) ∧ v ≠ v' ∧ (p = 0 ↔ p' ≠ 0) := by
  obtain ⟨h', hc, hne⟩ := hQ _ _ h
  refine ⟨h', hne _ _ rfl rfl, ?_⟩
  obtain ⟨i, hi⟩ := exists_field_bfSlot (G := G) τ v p
  obtain ⟨i', hi'⟩ := exists_field_bfSlot (G := G) τ v' p'
  rw [hi, hi'] at hc
  by_cases hp : p = 0 <;> by_cases hp' : p' = 0 <;> simp_all

variable (τ : Fin 2 → (Interaction.bf n M b).Monomial)

/-- The two edges between two vertices that use the `A`-places `a v + 1`. -/
def bfLoop (a : Fin 2 → Fin 2) :
    HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point)) :=
  Sum.elim
    (fun g => if g.2.1 = 0 then some (bfSlot g.1.rev (a g.1.rev).succ)
      else if g.2.1 = (a g.1).1 + 1 then some (bfSlot g.1.rev 0) else none)
    fun g => g.1.elim0

/-- The external insertion at each vertex. -/
theorem bfLoop_eq_none_iff (a : Fin 2 → Fin 2)
    (h : HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point)) :
    bfLoop τ a h = none ↔ ∃ v, h = bfSlot v (a v).rev.succ := by
  obtain ⟨v, p, rfl⟩ := exists_eq_bfSlot h
  simp only [bfSlot_inj]
  constructor
  · intro h
    refine ⟨v, rfl, ?_⟩
    fin_cases p <;> rcases Fin.exists_fin_two.1 ⟨a v, rfl⟩ with hv | hv <;>
      simp [bfLoop, bfSlot, hv] at h ⊢
  · rintro ⟨v', rfl, rfl⟩
    rcases Fin.exists_fin_two.1 ⟨a v, rfl⟩ with hv | hv <;> simp [bfLoop, bfSlot, hv]

/-- Two vertices carry at most two edges. -/
theorem internalEdgeCount_bfLoop (a : Fin 2 → Fin 2) :
    internalEdgeCount (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point) (bfLoop τ a)
      = 2 := by
  classical
  have h : (Finset.univ.filter fun h => (bfLoop (G := G) τ a h).isSome) =
      (Finset.univ : Finset (Fin 2 × Fin 2)).map
        ⟨fun c => bfSlot c.1 (if c.2 = 0 then 0 else (a c.1).succ), fun c c' h => by
          obtain ⟨h1, h2⟩ := bfSlot_inj.1 h
          refine Prod.ext h1 ?_
          rcases Fin.exists_fin_two.1 ⟨c.2, rfl⟩ with hc | hc <;>
            rcases Fin.exists_fin_two.1 ⟨c'.2, rfl⟩ with hc' | hc' <;>
              simp [hc, hc', h1, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm] at h2 ⊢⟩ := by
    ext h
    obtain ⟨v, p, rfl⟩ := exists_eq_bfSlot h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      refine ⟨(v, if p = 0 then 0 else 1), bfSlot_inj.2 ⟨rfl, ?_⟩⟩
      fin_cases p <;> rcases Fin.exists_fin_two.1 ⟨a v, rfl⟩ with hv | hv <;>
        simp [bfLoop, bfSlot, hv] at h ⊢
    · rintro ⟨⟨v', c⟩, h⟩
      obtain ⟨rfl, rfl⟩ := bfSlot_inj.1 h
      rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with hc | hc <;>
        rcases Fin.exists_fin_two.1 ⟨a v', rfl⟩ with hv | hv <;> simp [bfLoop, bfSlot, hc, hv]
  rw [internalEdgeCount, h, Finset.card_map]
  rfl

/-- **The joinings with two edges** on two vertices. -/
theorem exists_eq_bfLoop
    {Q : HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining (Interaction.bf n M b) G τ [] Q)
    (h2 : 2 ≤ internalEdgeCount (Interaction.bf n M b) G τ [] Q) :
    ∃ a, Q = bfLoop τ a := by
  classical
  have hrev : ∀ v w : Fin 2, v ≠ w → w = v.rev := by decide
  have hext : ∀ (p : Fin 3) (c : Fin 2), p ≠ 0 → p ≠ c.succ → p = c.rev.succ := by decide
  have hsome : ∀ v, ∃ q : Fin 2, Q (bfSlot v 0) = some (bfSlot v.rev q.succ) := by
    intro v
    rcases hv : Q (bfSlot v 0) with _ | h'
    · exfalso
      have hsub : (Finset.univ.filter fun h => (Q h).isSome) ⊆
          {bfSlot v.rev 0, (Q (bfSlot v.rev 0)).getD (bfSlot v 0)} := by
        intro h hh
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hh).2
        obtain ⟨w, p, rfl⟩ := exists_eq_bfSlot h
        obtain ⟨w', p', rfl⟩ := exists_eq_bfSlot g
        obtain ⟨hs, hne, hp⟩ := joined_bfSlot hQ hg
        by_cases hp0 : p = 0
        · subst hp0
          rcases eq_or_ne w v with rfl | hw
          · rw [hv] at hg; simp at hg
          · rw [hrev v w hw.symm]
            simp
        · have hp0' : p' = 0 := by by_contra h'; exact hp0 (hp.2 h')
          subst hp0'
          rcases eq_or_ne w' v with rfl | hw'
          · rw [hv] at hs; simp at hs
          · rw [hrev v w' hw'.symm] at hs
            simp [hs]
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      unfold internalEdgeCount at h2
      omega
    · obtain ⟨w, p, rfl⟩ := exists_eq_bfSlot h'
      obtain ⟨-, hne, hp⟩ := joined_bfSlot hQ hv
      obtain ⟨q, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (hp.1 rfl)
      exact ⟨q, by rw [hrev v w hne]⟩
  choose q hq using hsome
  refine ⟨fun v => q v.rev, funext fun h => ?_⟩
  obtain ⟨v, p, rfl⟩ := exists_eq_bfSlot h
  have hb : Q (bfSlot v (q v.rev).succ) = some (bfSlot v.rev 0) := by
    have := (joined_bfSlot hQ (hq v.rev)).1
    rwa [Fin.rev_rev] at this
  by_cases hp : p = 0
  · subst hp
    rw [hq v]
    simp [bfLoop, bfSlot]
  by_cases hpa : p = (q v.rev).succ
  · subst hpa
    rw [hb]
    simp [bfLoop, bfSlot]
  have hn : Q (bfSlot v p) = none := by
    rcases hv : Q (bfSlot v p) with _ | h'
    · rfl
    exfalso
    obtain ⟨w, p', rfl⟩ := exists_eq_bfSlot h'
    obtain ⟨hs, hne, hp'⟩ := joined_bfSlot hQ hv
    have hp0 : p' = 0 := by by_contra h'; exact hp (hp'.2 h')
    subst hp0
    rw [hrev v w hne, hq v.rev, Option.some.injEq, bfSlot_inj]
      at hs
    exact hpa hs.2.symm
  rw [hn, eq_comm, bfLoop_eq_none_iff]
  refine ⟨v, bfSlot_inj.2 ⟨rfl, ?_⟩⟩
  exact hext p _ hp hpa

/-- The list of degree and rank of a loop whose external insertion at `v` has key `s v`. -/
def bfLoopOrder (n : ℕ) (a : Fin 2 → Fin 2) (s : Fin 2 → ℕ) : List (ℤ × ℕ) :=
  (List.finRange 2).flatMap fun v => ((0 : ℤ), v.1) ::
    (List.finRange 3).map fun p =>
      (if p = 0 then (n : ℤ) - 1 else 1,
        if p = 0 then 2 + (2 * (3 * v.rev.1 + (a v.rev).1 + 1) + 1)
        else if p.1 = (a v).1 + 1 then 2 + 2 * (3 * v.1 + p.1) else 14 + s v)

/-- Degrees and ranks of the insertions of a loop. -/
theorem actionOrder_bfLoop (a : Fin 2 → Fin 2)
    (key : HalfEdge (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point) → ℕ) :
    actionOrder (Interaction.bf n M b) G τ ([] : List (G.variables ι).Point)
        (collapsedRank (Interaction.bf n M b) G τ [] (bfLoop τ a) key) =
      bfLoopOrder n a fun v => key (bfSlot v (a v).rev.succ) := by
  have hc : boundaryCount G ([] : List (G.variables ι).Point) = 0 := rfl
  have hf : ∀ v p, fieldDegree n (bfSlot (b := b) (G := G) (τ := τ) v p).field =
      if p = 0 then (n : ℤ) - 1 else 1 := fun v p => by
    obtain ⟨i, hi⟩ := exists_field_bfSlot (G := G) τ v p
    rw [hi]
    split_ifs <;> rfl
  have hsum : ∑ w : Fin 2, (Interaction.bf n M b).arity (τ w) = 6 := rfl
  have hpos : ∀ v p, (bfSlot (b := b) (G := G) (τ := τ) v p).position = 3 * v.1 + p.1 := by
    intro v p
    show (∑ w : Fin 2, if w < v then 3 else 0) + p.1 = _
    rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with hv | hv <;> simp [hv]
  have hrank : ∀ v p, collapsedRank (Interaction.bf n M b) G τ [] (bfLoop τ a) key (bfSlot v p) =
      if p = 0 then 2 + (2 * (3 * v.rev.1 + (a v.rev).1 + 1) + 1)
      else if p.1 = (a v).1 + 1 then 2 + 2 * (3 * v.1 + p.1)
      else 14 + key (bfSlot v (a v).rev.succ) := by
    intro v p
    obtain ⟨i, hi⟩ := exists_field_bfSlot (G := G) τ v p
    by_cases hp : p = 0
    · subst hp
      have hl : bfLoop (G := G) τ a (bfSlot v 0) = some (bfSlot v.rev (a v.rev).succ) := by
        simp [bfLoop, bfSlot]
      rw [if_pos rfl] at hi
      simp [collapsedRank, hl, hi, hpos, hc, add_assoc]
    by_cases hpa : p.1 = (a v).1 + 1
    · have hl : bfLoop (G := G) τ a (bfSlot v p) = some (bfSlot v.rev 0) := by
        have : p.1 ≠ 0 := fun h => hp (Fin.ext h)
        simp [bfLoop, bfSlot, hpa]
      rw [if_neg hp] at hi
      simp [collapsedRank, hl, hi, hpos, hc, hp, hpa]
    · have hl : bfLoop (G := G) τ a (bfSlot v p) = none := by
        have : p.1 ≠ 0 := fun h => hp (Fin.ext h)
        simp [bfLoop, bfSlot, hpa, this]
      obtain ⟨v', hv'⟩ := (bfLoop_eq_none_iff τ a _).1 hl
      obtain ⟨rfl, rfl⟩ := bfSlot_inj.1 hv'
      rw [if_neg hp, if_neg hpa]
      have h0 : (∑ c : Fin (boundaryCount G ([] : List (G.variables ι).Point)),
          (blockAt G ([] : List (G.variables ι).Point) c).2.length) = 0 := rfl
      simp only [collapsedRank, hl, hc, hsum, h0]
      exact Nat.add_left_comm 2 12 _ |>.trans (by ring)
  have hblock : ∀ v, (bulkInsertions (Interaction.bf n M b) G τ
        ([] : List (G.variables ι).Point) v).map (fun h => (fieldDegree n h.field,
          collapsedRank (Interaction.bf n M b) G τ [] (bfLoop τ a) key h)) =
      (List.finRange 3).map fun p => (if p = 0 then (n : ℤ) - 1 else 1,
        if p = 0 then 2 + (2 * (3 * v.rev.1 + (a v.rev).1 + 1) + 1)
        else if p.1 = (a v).1 + 1 then 2 + 2 * (3 * v.1 + p.1)
        else 14 + key (bfSlot v (a v).rev.succ)) := fun v => by
    show ((List.finRange 3).map fun p => bfSlot v p).map _ = _
    rw [List.map_map]
    exact List.map_congr_left fun p _ => by simp only [Function.comp_apply, hf, hrank]
  unfold actionOrder bfLoopOrder
  simp only [hblock]
  exact List.append_nil _

/-- **Exchanging the roles of the two vertices changes the sign.** -/
theorem sortingSign_bfLoop_rev (n : ℕ) (a : Fin 2 → Fin 2) {s : Fin 2 → ℕ} (hs : s 0 ≠ s 1) :
    sortingSign (bfLoopOrder n (a ∘ Fin.rev) (s ∘ Fin.rev)) =
      -sortingSign (bfLoopOrder n a s) := by
  have hstep : ∀ (c : ℕ) (x : ℤ × ℕ) (l : List (ℤ × ℕ)),
      (((x :: l).filter fun y => y.2 < c).map Prod.fst).sum =
        (if x.2 < c then x.1 else 0) + ((l.filter fun y => y.2 < c).map Prod.fst).sum :=
    fun c x l => by by_cases h : x.2 < c <;> simp [h]
  simp only [sortingSign]
  rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]
  rcases Fin.exists_fin_two.1 ⟨a 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.1 ⟨a 1, rfl⟩ with h1 | h1 <;>
      rcases lt_or_gt_of_ne hs with hlt | hlt <;>
        simp only [bfLoopOrder, sortingParity, List.finRange, List.ofFn_succ, List.ofFn_zero,
          List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.append_nil, Function.comp_apply, hstep, List.filter_nil,
          List.sum_nil] <;>
        simp [h0, h1] <;>
        simp (disch := omega) only [if_pos, if_neg] <;>
        simp [parity_simps, Int.odd_mul, Int.even_mul] <;>
        rcases Nat.even_or_odd n with hn | hn <;>
        simp [hn, parity_simps]

end BVBFV
