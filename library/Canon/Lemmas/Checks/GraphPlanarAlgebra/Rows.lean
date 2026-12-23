/-
The sum over the rows of a tangle in the graph planar algebra.
-/
import Canon.Lemmas.Checks.GraphPlanarAlgebra.Edges
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphBridge

/-!
# Sequences of rows

The state sums of `BipartiteMultigraph.planarAlgebra` go from one row of strands to the next.  Here
the recursion is unfolded: the value at a row is the sum, over the sequences of rows which end with
it, of the products of the factors of the slices.

## Main definitions

* `Checks.GraphStates.IsBelow`: the rows which can stand below and above a slice.
* `Checks.GraphStates.rows`: the sequences of rows between the slices of a list.

## Main results

* `Checks.GraphStates.foldl_sliceStep_eq_sum`: the sum over the sequences of rows.
-/

open ShadedPlanar BipartiteMultigraph DartWalk Checks.GraphEdges
open PlanarEmbedding.DartGraph (exists_split exists_split₃)

namespace Checks.GraphStates

universe u

variable {V : Type u} {G : BipartiteMultigraph V} {ι : Type} (X : ι → Colour)

/-- A slice with the edges `m'` on its strands below and the edges `m` on its strands above, in the
region of the vertex `u`: the two strands of a minimum or of a maximum carry one edge, and those of
a disc a loop. -/
def Changes (u : V) (m' m : List G.Dart) : Slice ι → Prop
  | Slice.min _ => m' = [] ∧ ∃ d : G.Dart, d.src = u ∧ m = [d, d.rev]
  | Slice.max _ => m = [] ∧ ∃ d : G.Dart, d.src = u ∧ m' = [d, d.rev]
  | Slice.disc _ i => m' = [] ∧ G.IsLoop (X i) (u, m)

/-- The row `r'` can be below the slice `g` when `r` is above it. -/
def IsBelow (g : Slice ι) (r' r : G.Row) : Prop :=
  ∃ a m' m b, r' = (r.1, a ++ (m' ++ b)) ∧ r.2 = a ++ (m ++ b) ∧ a.length = g.pos ∧
    Changes X (endV Dart.dst r.1 a) m' m g

variable {X}

/-- The edges below and above a slice are as many as its strands there. -/
theorem Changes.length_eq {u : V} {m' m : List G.Dart} {g : Slice ι} (h : Changes X u m' m g) :
    m'.length = g.inp ∧ m.length = g.out X := by
  cases g with
  | min p => obtain ⟨rfl, d, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | max p => obtain ⟨rfl, d, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | disc p i => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h.2.1⟩

/-- The edges below and above a slice return to the vertex of its region. -/
theorem Changes.isPath {u : V} {m' m : List G.Dart} {g : Slice ι} (h : Changes X u m' m g) :
    IsPath u m' u ∧ IsPath u m u := by
  cases g with
  | min p => obtain ⟨rfl, d, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | max p => obtain ⟨rfl, d, rfl, rfl⟩ := h; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  | disc p i => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h.2.2⟩

variable (G) in
/-- The rows of `a` strands with the far-left shading `s`: closed paths. -/
def IsRow (s : Bool) (a : ℕ) (r : G.Row) : Prop :=
  G.side r.1 = s ∧ r.2.length = a ∧ IsPath r.1 r.2 r.1

/-- The side of a vertex of a row is the shading of its region. -/
theorem IsRow.side_vertexAt {s : Bool} {a k : ℕ} {r : G.Row} (h : IsRow G s a r) (hk : k ≤ a) :
    G.side (vertexAt r k) = shade s k := by
  obtain ⟨v, l⟩ := r
  obtain ⟨rfl, rfl, h3⟩ := h
  have h4 : ∀ (v : V) (l : List G.Dart), IsWalk Dart.src Dart.dst v l →
      G.side (endV Dart.dst v l) = shade (G.side v) l.length := by
    intro v l hl
    induction l generalizing v with
    | nil => simp [shade]
    | cons d l ih =>
      rw [endV_cons, ih _ hl.2, side_dst, hl.1]
      simp [shade, Nat.bodd_succ]
  have h5 := (isPath_iff.1 h3).1
  dsimp only at hk h5 ⊢
  rw [← List.take_append_drop k l, isWalk_append] at h5
  rw [vertexAt_eq, h4 v _ h5.1, List.length_take_of_le hk]

/-- An edge of a row joins the vertices of the regions on its left and on its right. -/
theorem IsRow.dart_eq {s : Bool} {a k : ℕ} {r : G.Row} (h : IsRow G s a r) {d : G.Dart}
    (hd : r.2[k]? = some d) : d.src = vertexAt r k ∧ d.dst = vertexAt r (k + 1) := by
  obtain ⟨v, l⟩ := r
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hd
  have h5 := (isPath_iff.1 h.2.2).1
  dsimp only at hk h5 ⊢
  rw [← List.take_append_drop k l, isWalk_append, List.drop_eq_getElem_cons hk] at h5
  rw [vertexAt_eq, vertexAt_eq, ← List.take_append_getElem hk, endV_append]
  exact ⟨h5.2.1, rfl⟩

/-- A row below a closed path is a closed path. -/
theorem IsBelow.isRow {s : Bool} {a : ℕ} {g : Slice ι} {r' r : G.Row} (hg : g.Fits X s a)
    (h : IsBelow X g r' r) (hr : IsRow G s (a - g.inp + g.out X) r) : IsRow G s a r' := by
  obtain ⟨v, l⟩ := r
  obtain ⟨u, m', m, b, rfl, rfl, hu, hm⟩ := h
  obtain ⟨h1, h2⟩ := hm.length_eq
  obtain ⟨h3, h4⟩ := hm.isPath
  obtain ⟨h5, h6, h7⟩ := hr
  have := hg.inp_le
  simp only [List.length_append, isPath_iff, isWalk_append, endV_append] at h3 h4 h6 h7 ⊢
  refine ⟨h5, by simp; omega, ?_⟩
  simp only [isPath_iff, isWalk_append, endV_append]
  rw [h4.2] at h7
  rw [h3.2]
  exact ⟨⟨h7.1.1, h3.1, h7.1.2.2⟩, h7.2⟩

/-- The vertices on the left of a slice do not change. -/
theorem IsBelow.vertexAt_left {g : Slice ι} {r' r : G.Row} (h : IsBelow X g r' r) {k : ℕ}
    (hk : k ≤ g.pos) : vertexAt r' k = vertexAt r k := by
  obtain ⟨v, l⟩ := r
  obtain ⟨u, m', m, b, rfl, rfl, hu, hm⟩ := h
  rw [vertexAt_eq, vertexAt_eq, List.take_append_of_le_length (hu ▸ hk),
    List.take_append_of_le_length (hu ▸ hk)]

/-- The vertices on the right of a slice do not change. -/
theorem IsBelow.vertexAt_right {g : Slice ι} {r' r : G.Row} (h : IsBelow X g r' r) (j : ℕ) :
    vertexAt r' (g.pos + g.inp + j) = vertexAt r (g.pos + g.out X + j) := by
  obtain ⟨v, l⟩ := r
  obtain ⟨u, m', m, b, rfl, rfl, hu, hm⟩ := h
  obtain ⟨h1, h2⟩ := hm.isPath
  rw [vertexAt_eq, vertexAt_eq, ← hm.length_eq.1, ← hm.length_eq.2, ← hu, Nat.add_assoc,
    Nat.add_assoc, List.take_length_add_append, List.take_length_add_append,
    List.take_length_add_append, List.take_length_add_append, endV_append, endV_append,
    endV_append, endV_append, (isPath_iff.1 h1).2, (isPath_iff.1 h2).2]

/-- The edges on the left of a slice do not change. -/
theorem IsBelow.getElem?_left {g : Slice ι} {r' r : G.Row} (h : IsBelow X g r' r) {k : ℕ}
    (hk : k < g.pos) : r'.2[k]? = r.2[k]? := by
  obtain ⟨v, l⟩ := r
  obtain ⟨u, m', m, b, rfl, rfl, hu, hm⟩ := h
  rw [List.getElem?_append_left (hu ▸ hk), List.getElem?_append_left (hu ▸ hk)]

/-- The edges on the right of a slice do not change. -/
theorem IsBelow.getElem?_right {g : Slice ι} {r' r : G.Row} (h : IsBelow X g r' r) (j : ℕ) :
    r'.2[g.pos + g.inp + j]? = r.2[g.pos + g.out X + j]? := by
  obtain ⟨v, l⟩ := r
  obtain ⟨u, m', m, b, rfl, rfl, hu, hm⟩ := h
  rw [← hm.length_eq.1, ← hm.length_eq.2, ← hu, ← List.append_assoc, ← List.append_assoc,
    ← List.length_append, ← List.length_append, List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp

/-- The two strands of a minimum carry one edge, run through back and forth. -/
theorem IsBelow.getElem?_min {p : ℕ} {r' r : G.Row} (h : IsBelow X (Slice.min p) r' r) :
    ∃ d, r.2[p]? = some d ∧ r.2[p + 1]? = some d.rev := by
  obtain ⟨v, l⟩ := r
  obtain ⟨u, m', m, b, rfl, rfl, rfl, -, d, -, rfl⟩ := h
  exact ⟨d, by simp, by simp⟩

/-- The two strands of a maximum carry one edge, run through back and forth. -/
theorem IsBelow.getElem?_max {p : ℕ} {r' r : G.Row} (h : IsBelow X (Slice.max p) r' r) :
    ∃ d, r'.2[p]? = some d ∧ r'.2[p + 1]? = some d.rev := by
  obtain ⟨v, l⟩ := r
  obtain ⟨u, m', m, b, rfl, rfl, rfl, -, d, -, rfl⟩ := h
  exact ⟨d, by simp, by simp⟩

variable [Fintype V]

variable (X) in
open Classical in
/-- The rows which can be below a slice with a given row above it. -/
noncomputable def below (g : Slice ι) (r : G.Row) : Finset G.Row :=
  (Finset.univ.image fun o : Option G.Dart => (r.1, r.2.take g.pos ++
    (o.elim [] (fun d => [d, d.rev]) ++ r.2.drop (g.pos + g.out X)))).filter (IsBelow X g · r)

/-- These are the rows which can stand below the slice. -/
theorem mem_below {g : Slice ι} {r' r : G.Row} : r' ∈ below X g r ↔ IsBelow X g r' r := by
  classical
  rw [below, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨v, l⟩ := r
  obtain ⟨u, m', m, b, rfl, rfl, hu, hm⟩ := h
  rw [Finset.mem_image]
  have h1 : ∃ o : Option G.Dart, o.elim [] (fun d => [d, d.rev]) = m' := by
    cases g with
    | min p => exact ⟨none, hm.1.symm⟩
    | max p => exact ⟨some hm.2.choose, hm.2.choose_spec.2.symm⟩
    | disc p i => exact ⟨none, hm.1.symm⟩
  obtain ⟨o, ho⟩ := h1
  refine ⟨o, Finset.mem_univ o, ?_⟩
  simp only [ho, ← hu, ← hm.length_eq.2, List.take_left, ← List.drop_drop, List.drop_left]

/-- The factor of a slice between two rows: the square root of the weight of the vertex inside over
that outside for a minimum and a maximum, and the value of the argument at the loop around a
disc. -/
noncomputable def factor (lam : V → ℝ) (x : ∀ i, G.Loop (X i) → ℂ) (r' r : G.Row) : Slice ι → ℂ
  | Slice.min p => √(lam (vertexAt r (p + 1)) / lam (vertexAt r p))
  | Slice.max p => √(lam (vertexAt r' (p + 1)) / lam (vertexAt r' p))
  | Slice.disc p i => extend (x i) (vertexAt r p, (r.2.drop p).take (2 * (X i).2))

/-- One step of the recursion is a sum over the rows below the slice. -/
theorem sliceStep_eq_sum (lam : V → ℝ) (x : ∀ i, G.Loop (X i) → ℂ) (g : Slice ι) (Ψ : G.Row → ℂ)
    {s : Bool} {a : ℕ} {r : G.Row} (hg : g.Fits X s a)
    (hr : IsRow G s (a - g.inp + g.out X) r) :
    sliceStep lam x g Ψ r = ∑ r' ∈ below X g r, factor lam x r' r g * Ψ r' := by
  classical
  obtain ⟨v, l⟩ := r
  obtain ⟨-, hl, hp⟩ := hr
  cases g with
  | min p =>
    change p ≤ a at hg
    obtain ⟨u, b, rfl, hu, hb⟩ := exists_split
      (show l.length = p + (a - p + 2) by simp [Slice.inp, Slice.out] at hl; omega)
    rcases b with _ | ⟨d, _ | ⟨e, b⟩⟩
    · simp at hb
    · simp at hb
    have hd : d.src = endV Dart.dst v u := by
      simp only [isPath_iff, isWalk_append, isWalk_cons] at hp
      exact hp.1.2.1
    subst hu
    have h1 : ∀ r', IsBelow X (Slice.min u.length) r' (v, u ++ d :: e :: b) ↔
        e = d.rev ∧ r' = (v, u ++ b) := by
      intro r'
      constructor
      · rintro ⟨u', m', m, b', rfl, h, hu', rfl, d', -, rfl⟩
        obtain ⟨rfl, h2⟩ := List.append_inj h hu'.symm
        simp at h2
        obtain ⟨rfl, rfl, rfl⟩ := h2
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨u, [], [d, d.rev], b, rfl, rfl, rfl, rfl, d, hd, rfl⟩
    by_cases he : e = d.rev
    · rw [Finset.sum_eq_single (v, u ++ b)
        (fun r' hr' h => absurd ((h1 r').1 (mem_below.1 hr')).2 h)
        fun h => absurd (mem_below.2 ((h1 _).2 ⟨he, rfl⟩)) h]
      simp [sliceStep, he, factor, vertexAt_eq, ← hd, List.take_append]
    · rw [Finset.sum_eq_zero fun r' hr' => absurd ((h1 r').1 (mem_below.1 hr')).1 he]
      simp [sliceStep, he]
  | max p =>
    change p + 2 ≤ a at hg
    obtain ⟨u, b, rfl, hu, hb⟩ := exists_split
      (show l.length = p + (a - 2 - p) by simp [Slice.inp, Slice.out] at hl; omega)
    subst hu
    have key : ∀ z, z = endV Dart.dst v u → ∑ e : Σ w : V, Fin (G.adj z w),
        (√(lam e.1 / lam z) : ℂ) *
          Ψ (v, u ++ [⟨z, e.1, e.2⟩, Dart.rev ⟨z, e.1, e.2⟩] ++ b) =
        ∑ r' ∈ below X (Slice.max u.length) (v, u ++ b),
          factor lam x r' (v, u ++ b) (Slice.max u.length) * Ψ r' := by
      rintro _ rfl
      refine Finset.sum_bij (fun e _ => (v, u ++ ([⟨_, e.1, e.2⟩, Dart.rev ⟨_, e.1, e.2⟩] ++ b)))
        (fun e _ => mem_below.2 ⟨u, _, [], b, rfl, rfl, rfl, rfl, ⟨_, e.1, e.2⟩, rfl, rfl⟩)
        (fun e _ e' _ h => ?_) (fun r' hr' => ?_) fun e _ => ?_
      · simp at h
        exact Sigma.ext h.1.1 h.1.2
      · obtain ⟨u', m', m, b', rfl, h, hu', rfl, d, hd, rfl⟩ := mem_below.1 hr'
        obtain ⟨rfl, rfl⟩ := List.append_inj h hu'.symm
        obtain ⟨s, t, i⟩ := d
        cases hd
        exact ⟨⟨t, i⟩, Finset.mem_univ _, rfl⟩
      · simp [factor, vertexAt_eq, List.take_append]
    simp only [sliceStep, List.take_left, List.drop_left]
    exact key _ (by rw [vertexAt_eq, List.take_left])
  | disc p i =>
    obtain ⟨hp', hs⟩ := hg
    obtain ⟨u, m, b, rfl, hu, hm, hb⟩ := exists_split₃
      (show l.length = p + 2 * (X i).2 + (a - p) by simp [Slice.inp, Slice.out] at hl; omega)
    subst hu
    have h1 : ∀ r', IsBelow X (Slice.disc u.length i) r' (v, u ++ (m ++ b)) ↔
        G.IsLoop (X i) (endV Dart.dst v u, m) ∧ r' = (v, u ++ b) := by
      intro r'
      constructor
      · rintro ⟨u', m', m₁, b', rfl, h, hu', rfl, h2⟩
        obtain ⟨rfl, h3⟩ := List.append_inj h hu'.symm
        obtain ⟨rfl, rfl⟩ := List.append_inj h3 (hm.trans h2.2.1.symm)
        exact ⟨h2, rfl⟩
      · rintro ⟨h, rfl⟩
        exact ⟨u, [], m, b, rfl, rfl, rfl, rfl, h⟩
    have h2 : sliceStep lam x (Slice.disc u.length i) Ψ (v, u ++ (m ++ b)) =
        extend (x i) (endV Dart.dst v u, m) * Ψ (v, u ++ b) := by
      simp only [sliceStep, vertexAt_eq, List.take_left, List.drop_left, ← hm, ← List.drop_drop]
    rw [h2]
    by_cases he : G.IsLoop (X i) (endV Dart.dst v u, m)
    · rw [Finset.sum_eq_single (v, u ++ b)
        (fun r' hr' h => absurd ((h1 r').1 (mem_below.1 hr')).2 h)
        fun h => absurd (mem_below.2 ((h1 _).2 ⟨he, rfl⟩)) h]
      simp only [factor, vertexAt_eq, List.take_left, List.drop_left, ← hm]
    · rw [Finset.sum_eq_zero fun r' hr' => absurd ((h1 r').1 (mem_below.1 hr')).1 he]
      simp [extend, he]

variable (X) in
open Classical in
/-- The sequences of rows between the slices of a list which end with a given row. -/
noncomputable def rows : (w : List (Slice ι)) → G.Row → Finset (Fin (w.length + 1) → G.Row)
  | [], r => {fun _ => r}
  | g :: w, r => (rows w r).biUnion fun ρ => (below X g (ρ 0)).image fun r' => Fin.cons r' ρ

/-- A sequence of rows ends with the given one, and each two neighbours can stand below and above
the slice between them. -/
theorem mem_rows {w : List (Slice ι)} {r : G.Row} {ρ : Fin (w.length + 1) → G.Row} :
    ρ ∈ rows X w r ↔
      ρ (Fin.last _) = r ∧ ∀ t, IsBelow X (w.get t) (ρ t.castSucc) (ρ t.succ) := by
  induction w with
  | nil =>
    rw [rows, Finset.mem_singleton]
    refine ⟨fun h => ⟨congrFun h _, fun t => t.elim0⟩, fun h => funext fun t => ?_⟩
    rw [← h.1, Subsingleton.elim (α := Fin 1) t (Fin.last 0)]
    rfl
  | cons g w ih =>
    simp only [rows, Finset.mem_biUnion, Finset.mem_image, mem_below, ih]
    constructor
    · rintro ⟨ρ, ⟨h1, h2⟩, r', h3, rfl⟩
      exact ⟨h1, Fin.cases h3 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Fin.tail ρ, ⟨h1, fun t => h2 t.succ⟩, ρ 0, h2 0, Fin.cons_self_tail ρ⟩

/-- All rows of a sequence which ends with a closed path are closed paths, with as many edges as
there are strands. -/
theorem isRow_of_mem_rows {s : Bool} {a b : ℕ} {w : List (Slice ι)} (hw : Valid X s a w b)
    {r : G.Row} (hr : IsRow G s b r) {ρ : Fin (w.length + 1) → G.Row} (h : ρ ∈ rows X w r)
    (t : Fin (w.length + 1)) :
    IsRow G s ((w.take t).foldl (fun c g => c - g.inp + g.out X) a) (ρ t) := by
  induction w generalizing a with
  | nil =>
    cases hw
    rw [Subsingleton.elim (α := Fin 1) t (Fin.last 0)]
    exact (mem_rows.1 h).1 ▸ hr
  | cons g w ih =>
    obtain ⟨h1, h2⟩ := mem_rows.1 h
    have h3 := ih hw.2 (ρ := Fin.tail ρ) (mem_rows.2 ⟨h1, fun t => h2 t.succ⟩)
    exact Fin.cases ((h2 0).isRow hw.1 (h3 0)) h3 t

/-- **The recursion over the slices is the sum over the sequences of rows** of the products of the
factors of the slices. -/
theorem foldl_sliceStep_eq_sum (lam : V → ℝ) (x : ∀ i, G.Loop (X i) → ℂ) {s : Bool} {a b : ℕ}
    {w : List (Slice ι)} (hw : Valid X s a w b) (Ψ : G.Row → ℂ) {r : G.Row}
    (hr : IsRow G s b r) :
    w.foldl (fun Ψ g => sliceStep lam x g Ψ) Ψ r = ∑ ρ ∈ rows X w r,
      (∏ t, factor lam x (ρ t.castSucc) (ρ t.succ) (w.get t)) * Ψ (ρ 0) := by
  classical
  induction w generalizing a Ψ with
  | nil => simp [rows]
  | cons g w ih =>
    rw [List.foldl_cons, ih hw.2, rows, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [sliceStep_eq_sum lam x g Ψ hw.1 (isRow_of_mem_rows hw.2 hr hρ 0),
        Finset.sum_image fun _ _ _ _ h => congrFun h 0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      refine Eq.trans ?_ (congrArg (· * Ψ r') (Fin.prod_univ_succ _).symm)
      show _ = factor lam x r' (ρ 0) g * (∏ t, factor lam x (ρ t.castSucc) (ρ t.succ) (w.get t)) * _
      ring
    · intro ρ _ ρ' _ h
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro _ ⟨r₁, -, rfl⟩ ⟨r₂, -, h2⟩
      exact h (congrArg Fin.tail h2).symm

end Checks.GraphStates
