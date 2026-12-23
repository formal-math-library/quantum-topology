/-
What the moves of marked diagrams leave unchanged.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Diagram.MarkedChart

/-!
# What the moves of marked diagrams leave unchanged

A move of marked diagrams changes a diagram inside a disc only.  This file draws the
consequences which do not mention the disc:

* a first and a second move keep every vertex of the diagram without the kink (without the two
  new vertices), with its marks (`Diagram.MarkedDiagram.AddsKink.eq_of_vertex`,
  `Diagram.MarkedDiagram.AddsBigon.eq_of_vertex`);
* a third move keeps every vertex other than the three vertices of its triangle, with its marks
  (`Diagram.MarkedDiagram.IsMove3.exists_forall_vertex`), and at a vertex where it keeps the two
  branches it keeps the marked corner or replaces it by the opposite corner
  (`Diagram.MarkedDiagram.IsMove3.isAhead_iff_iff_of_eventuallyEq`);
* `Diagram.MarkedDiagram.flipMark`: the diagram with one mark changed, that is with the marked
  corner of a vertex replaced by an adjacent corner, and the fact that this never turns the
  result of a third move into the result of a third move
  (`Diagram.MarkedDiagram.IsMove3.not_isMove3_of_switched`).
-/

open scoped Manifold ContDiff Topology

namespace Diagram

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-! ### Parameters of the same point of a circle -/

/-- Parameters of different points of a circle stay different when multiples of `2π` are
added. -/
theorem ne_of_not_sameParam {k l : Fin n} {u w : ℝ} (hne : ¬ SameParam k l u w) (hkl : k = l)
    (m m' : ℤ) : u + m * (2 * Real.pi) ≠ w + m' * (2 * Real.pi) := by
  intro h
  refine hne ⟨hkl, m' - m, ?_⟩
  push_cast
  linarith

/-- Two diagrams whose `k`-th curves agree near the parameter `u` agree near every parameter of
the same point of the circle. -/
theorem eventually_eq_add_int_mul {D D' : MarkedDiagram J F n} {k : Fin n} {u : ℝ}
    (h : ∀ᶠ v in 𝓝 u, D' k v = D k v) (m : ℤ) :
    ∀ᶠ v in 𝓝 (u + m * (2 * Real.pi)), D' k v = D k v := by
  have ht : Filter.Tendsto (fun v : ℝ => v - m * (2 * Real.pi)) (𝓝 (u + m * (2 * Real.pi)))
      (𝓝 u) := by
    have := (continuous_sub_right ((m : ℝ) * (2 * Real.pi))).tendsto (u + m * (2 * Real.pi))
    simpa using this
  filter_upwards [ht.eventually h] with v hv
  have h1 := (D.periodic k).int_mul m (v - m * (2 * Real.pi))
  have h2 := (D'.periodic k).int_mul m (v - m * (2 * Real.pi))
  rw [sub_add_cancel] at h1 h2
  rw [h1, h2, hv]

/-! ### The first and the second move -/

/-- A first move keeps the vertices of the diagram without the kink: a vertex of `D` is passed at
the same parameters in `D'`, with the same marks. -/
theorem AddsKink.eq_of_vertex {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) {k l : Fin n} {u w : ℝ} (hv : D k u = D l w)
    (hne : ¬ SameParam k l u w) : D' k u = D k u ∧ (D'.IsAhead k u ↔ D.IsAhead k u) := by
  obtain ⟨-, hout, hdisc, -, h0, -⟩ := h
  refine hout k u fun hin => ?_
  obtain ⟨rfl, m, hm⟩ := hin
  have hmem : D k u ∈ disc e := (hdisc k u).2 ⟨rfl, m, Set.Ioo_subset_Icc_self hm⟩
  rw [hv] at hmem
  obtain ⟨rfl, m', hm'⟩ := (hdisc l w).1 hmem
  have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D.arcSelfMeet l a b :=
    ⟨Set.Ioo_subset_Icc_self hm, hm', ne_of_not_sameParam hne rfl m m', by
      rw [(D.periodic l).int_mul m u, (D.periodic l).int_mul m' w, hv]⟩
  rw [h0] at this
  exact this

/-- A second move keeps the vertices of the diagram in which the two arcs are disjoint: a vertex
of `D` is passed at the same parameters in `D'`, with the same marks. -/
theorem AddsBigon.eq_of_vertex {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsBigon D' e i j a b a' b' p q) {k l : Fin n} {u w : ℝ}
    (hv : D k u = D l w) (hne : ¬ SameParam k l u w) :
    D' k u = D k u ∧ (D'.IsAhead k u ↔ D.IsAhead k u) := by
  obtain ⟨-, hout, hdisc, -, h0, h0', h0'', -⟩ := h
  have key : ∀ (c : Fin n) (v : ℝ), D c v ∈ disc e → ∀ (c' : Fin n) (v' : ℝ), D c v = D c' v' →
      ¬ SameParam c c' v v' → False := by
    intro c v hmem c' v' hvv hne'
    have hmem' : D c' v' ∈ disc e := hvv ▸ hmem
    rcases (hdisc c v).1 hmem with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ <;>
      rcases (hdisc c' v').1 hmem' with ⟨rfl, m', hm'⟩ | ⟨rfl, m', hm'⟩
    · have : (v + m * (2 * Real.pi), v' + m' * (2 * Real.pi)) ∈ D.arcSelfMeet c' a b :=
        ⟨hm, hm', ne_of_not_sameParam hne' rfl m m', by
          rw [(D.periodic c').int_mul m v, (D.periodic c').int_mul m' v', hvv]⟩
      rw [h0] at this
      exact this
    · have : (v + m * (2 * Real.pi), v' + m' * (2 * Real.pi)) ∈ D.arcMeet c a b c' a' b' :=
        ⟨hm, hm', by rw [(D.periodic c).int_mul m v, (D.periodic c').int_mul m' v', hvv]⟩
      rw [h0''] at this
      exact this
    · have : (v' + m' * (2 * Real.pi), v + m * (2 * Real.pi)) ∈ D.arcMeet c' a b c a' b' :=
        ⟨hm', hm, by rw [(D.periodic c).int_mul m v, (D.periodic c').int_mul m' v', hvv]⟩
      rw [h0''] at this
      exact this
    · have : (v + m * (2 * Real.pi), v' + m' * (2 * Real.pi)) ∈ D.arcSelfMeet c' a' b' :=
        ⟨hm, hm', ne_of_not_sameParam hne' rfl m m', by
          rw [(D.periodic c').int_mul m v, (D.periodic c').int_mul m' v', hvv]⟩
      rw [h0'] at this
      exact this
  refine hout k u (fun hin => ?_) fun hin => ?_
  · obtain ⟨rfl, m, hm⟩ := hin
    exact key k u ((hdisc k u).2 (Or.inl ⟨rfl, m, Set.Ioo_subset_Icc_self hm⟩)) l w hv hne
  · obtain ⟨rfl, m, hm⟩ := hin
    exact key k u ((hdisc k u).2 (Or.inr ⟨rfl, m, Set.Ioo_subset_Icc_self hm⟩)) l w hv hne

/-! ### The third move -/

/-- If, read in one chart, the branch at `s` passes over the branch at `t` in two diagrams which
have the same velocities there, then the two marks are both the same in the two diagrams or both
different: the marked corner is the same or the opposite one. -/
theorem isAhead_iff_iff_of_overIn {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {p q : Fin n} {s t : ℝ}
    (h : D.OverIn e p s q t) (h' : D'.OverIn e p s q t)
    (hs : deriv (fun v => e (D' p v)) s = deriv (fun v => e (D p v)) s)
    (ht : deriv (fun v => e (D' q v)) t = deriv (fun v => e (D q v)) t) :
    (D'.IsAhead p s ↔ D.IsAhead p s) ↔ (D'.IsAhead q t ↔ D.IsAhead q t) := by
  unfold OverIn markedDir at h h'
  rw [hs, ht] at h'
  rw [planeDet_smul_smul] at h h'
  unfold aheadSign at h h'
  by_cases h1 : D.IsAhead p s <;> by_cases h2 : D.IsAhead q t <;>
    by_cases h3 : D'.IsAhead p s <;> by_cases h4 : D'.IsAhead q t <;>
    simp only [h1, h2, h3, h4, if_true, if_false] at h h' ⊢ <;>
    first | trivial | linarith

/-- At the common point of two arcs which meet in one point only, in two diagrams whose curves
agree nearby and in both of which the first arc passes over the second, read in one chart, the
marked corner is the same or the opposite one. -/
theorem isAhead_iff_iff_of_arcMeet {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {p q : Fin n} {c d c' d' : ℝ}
    {X X' : ℝ × ℝ} (hX : D.arcMeet p c d q c' d' = {X}) (hX' : D'.arcMeet p c d q c' d' = {X'})
    (hO : D.OverIn e p X.1 q X.2) (hO' : D'.OverIn e p X'.1 q X'.2) {k l : Fin n} {u w : ℝ}
    (hk : PlaneDiagram.OnArc p c d k u) (hl : PlaneDiagram.OnArc q c' d' l w)
    (hv : D k u = D l w) (hku : ∀ᶠ v in 𝓝 u, D' k v = D k v)
    (hlw : ∀ᶠ v in 𝓝 w, D' l v = D l v) :
    (D'.IsAhead k u ↔ D.IsAhead k u) ↔ (D'.IsAhead l w ↔ D.IsAhead l w) := by
  obtain ⟨rfl, m, hm⟩ := hk
  obtain ⟨rfl, m', hm'⟩ := hl
  have e1 : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) = X := by
    have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D.arcMeet k c d l c' d' :=
      ⟨hm, hm', by rw [(D.periodic k).int_mul m u, (D.periodic l).int_mul m' w, hv]⟩
    rw [hX] at this
    exact this
  have e2 : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) = X' := by
    have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D'.arcMeet k c d l c' d' :=
      ⟨hm, hm', by
        rw [(D'.periodic k).int_mul m u, (D'.periodic l).int_mul m' w, hku.self_of_nhds,
          hlw.self_of_nhds, hv]⟩
    rw [hX'] at this
    exact this
  subst e1 e2
  have key := isAhead_iff_iff_of_overIn hO hO'
    (Filter.EventuallyEq.deriv_eq
      ((eventually_eq_add_int_mul hku m).mono fun v hv => congrArg e hv))
    (Filter.EventuallyEq.deriv_eq
      ((eventually_eq_add_int_mul hlw m').mono fun v hv => congrArg e hv))
  have su : SameParam k k (u + m * (2 * Real.pi)) u := ⟨rfl, m, by ring⟩
  have sw : SameParam l l (w + m' * (2 * Real.pi)) w := ⟨rfl, m', by ring⟩
  rwa [D.isAhead_iff_of_sameParam su, D'.isAhead_iff_of_sameParam su,
    D.isAhead_iff_of_sameParam sw, D'.isAhead_iff_of_sameParam sw] at key

/-- The vertices of a diagram in the disc of a triangle are the three vertices of the
triangle. -/
theorem IsTriangle.eq_of_vertex {D : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j k' : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (hT : D.IsTriangle e i j k' a b a' b' a'' b'' x y z) {k l : Fin n} {u w : ℝ}
    (hv : D k u = D l w) (hne : ¬ SameParam k l u w) (hmem : D k u ∈ disc e) :
    D k u = D i x.1 ∨ D k u = D i y.1 ∨ D k u = D j z.1 := by
  obtain ⟨hdisc, s1, s2, s3, mx, my, mz, -⟩ := hT
  have hmem' : D l w ∈ disc e := hv ▸ hmem
  have hself : ∀ (c : Fin n) (α β : ℝ), D.arcSelfMeet c α β = ∅ →
      PlaneDiagram.OnArc c α β k u → PlaneDiagram.OnArc c α β l w → False := by
    rintro c α β h0 ⟨rfl, m, hm⟩ ⟨rfl, m', hm'⟩
    have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D.arcSelfMeet l α β :=
      ⟨hm, hm', ne_of_not_sameParam hne rfl m m', by
        rw [(D.periodic l).int_mul m u, (D.periodic l).int_mul m' w, hv]⟩
    rw [h0] at this
    exact this
  have hmeet : ∀ (p q : Fin n) (c d c' d' : ℝ) (X : ℝ × ℝ), D.arcMeet p c d q c' d' = {X} →
      ∀ (k l : Fin n) (u w : ℝ), PlaneDiagram.OnArc p c d k u → PlaneDiagram.OnArc q c' d' l w →
      D k u = D l w → D k u = D p X.1 := by
    rintro p q c d c' d' X hX k l u w ⟨rfl, m, hm⟩ ⟨rfl, m', hm'⟩ hv
    have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D.arcMeet k c d l c' d' :=
      ⟨hm, hm', by rw [(D.periodic k).int_mul m u, (D.periodic l).int_mul m' w, hv]⟩
    rw [hX] at this
    rw [← this]
    exact ((D.periodic k).int_mul m u).symm
  rcases (hdisc k u).1 hmem with h1 | h1 | h1 <;> rcases (hdisc l w).1 hmem' with h2 | h2 | h2
  · exact (hself i a b s1 h1 h2).elim
  · exact Or.inl (hmeet _ _ _ _ _ _ _ mx k l u w h1 h2 hv)
  · exact Or.inr (Or.inl (hmeet _ _ _ _ _ _ _ my k l u w h1 h2 hv))
  · exact Or.inl (hv.trans (hmeet _ _ _ _ _ _ _ mx l k w u h2 h1 hv.symm))
  · exact (hself j a' b' s2 h1 h2).elim
  · exact Or.inr (Or.inr (hmeet _ _ _ _ _ _ _ mz k l u w h1 h2 hv))
  · exact Or.inr (Or.inl (hv.trans (hmeet _ _ _ _ _ _ _ my l k w u h2 h1 hv.symm)))
  · exact Or.inr (Or.inr (hv.trans (hmeet _ _ _ _ _ _ _ mz l k w u h2 h1 hv.symm)))
  · exact (hself k' a'' b'' s3 h1 h2).elim

/-- Apart from three vertices, a third move keeps the vertices of a diagram, with their marks:
there are three points of the surface such that every vertex of `D` at another point is passed
at the same parameters in `D'`, with the same marks. -/
theorem IsMove3.exists_forall_vertex {D D' : MarkedDiagram J F n} (h : D.IsMove3 D') :
    ∃ P₁ P₂ P₃ : F, ∀ (k l : Fin n) (u w : ℝ), D k u = D l w → ¬ SameParam k l u w →
      D k u ≠ P₁ → D k u ≠ P₂ → D k u ≠ P₃ →
      D' k u = D k u ∧ (D'.IsAhead k u ↔ D.IsAhead k u) := by
  obtain ⟨e, i, j, k', a, b, a', b', a'', b'', x, y, z, x', y', z', -, hout, hT, -⟩ := h
  refine ⟨D i x.1, D i y.1, D j z.1, fun k l u w hv hne n1 n2 n3 => ?_⟩
  have hmem : D k u ∉ disc e := fun hmem => by
    rcases hT.eq_of_vertex hv hne hmem with h1 | h1 | h1
    · exact n1 h1
    · exact n2 h1
    · exact n3 h1
  have hon := fun hin => hmem ((hT.1 k u).2 hin)
  exact hout k u
    (fun hin => hon (Or.inl ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩))
    (fun hin => hon (Or.inr (Or.inl ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))
    (fun hin => hon (Or.inr (Or.inr ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))

/-- A third move does not switch a crossing at which it keeps the two branches: at a vertex of
`D` near whose two parameters `u` and `w` the curves of `D'` are those of `D`, the marks at `u`
and at `w` are both the same in `D'` as in `D`, or both different.  So the marked corner is the
same or the opposite one, never an adjacent one. -/
theorem IsMove3.isAhead_iff_iff_of_eventuallyEq {D D' : MarkedDiagram J F n} (h : D.IsMove3 D')
    {k l : Fin n} {u w : ℝ} (hv : D k u = D l w) (hne : ¬ SameParam k l u w)
    (hku : ∀ᶠ v in 𝓝 u, D' k v = D k v) (hlw : ∀ᶠ v in 𝓝 w, D' l v = D l v) :
    (D'.IsAhead k u ↔ D.IsAhead k u) ↔ (D'.IsAhead l w ↔ D.IsAhead l w) := by
  obtain ⟨e, i, j, k', a, b, a', b', a'', b'', x, y, z, x', y', z', -, hout, hT, hT', -⟩ := h
  by_cases hmem : D k u ∈ disc e
  · obtain ⟨hdisc, s1, s2, s3, mx, my, mz, ox, oy, oz⟩ := hT
    obtain ⟨-, -, -, -, mx', my', mz', ox', oy', oz'⟩ := hT'
    have hmem' : D l w ∈ disc e := hv ▸ hmem
    have hself : ∀ (c : Fin n) (α β : ℝ), D.arcSelfMeet c α β = ∅ →
        PlaneDiagram.OnArc c α β k u → PlaneDiagram.OnArc c α β l w → False := by
      rintro c α β h0 ⟨rfl, m, hm⟩ ⟨rfl, m', hm'⟩
      have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D.arcSelfMeet l α β :=
        ⟨hm, hm', ne_of_not_sameParam hne rfl m m', by
          rw [(D.periodic l).int_mul m u, (D.periodic l).int_mul m' w, hv]⟩
      rw [h0] at this
      exact this
    rcases (hdisc k u).1 hmem with h1 | h1 | h1 <;> rcases (hdisc l w).1 hmem' with h2 | h2 | h2
    · exact (hself i a b s1 h1 h2).elim
    · exact isAhead_iff_iff_of_arcMeet mx mx' ox ox' h1 h2 hv hku hlw
    · exact isAhead_iff_iff_of_arcMeet my my' oy oy' h1 h2 hv hku hlw
    · exact (isAhead_iff_iff_of_arcMeet mx mx' ox ox' h2 h1 hv.symm hlw hku).symm
    · exact (hself j a' b' s2 h1 h2).elim
    · exact isAhead_iff_iff_of_arcMeet mz mz' oz oz' h1 h2 hv hku hlw
    · exact (isAhead_iff_iff_of_arcMeet my my' oy oy' h2 h1 hv.symm hlw hku).symm
    · exact (isAhead_iff_iff_of_arcMeet mz mz' oz oz' h2 h1 hv.symm hlw hku).symm
    · exact (hself k' a'' b'' s3 h1 h2).elim
  · have hmem' : D l w ∉ disc e := hv ▸ hmem
    have hout' : ∀ c v, D c v ∉ disc e → (D'.IsAhead c v ↔ D.IsAhead c v) := by
      intro c v hcv
      have hon := fun hin => hcv ((hT.1 c v).2 hin)
      exact (hout c v
        (fun hin => hon (Or.inl ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩))
        (fun hin => hon (Or.inr (Or.inl
          ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))
        (fun hin => hon (Or.inr (Or.inr
          ⟨hin.1, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)))).2
    exact ⟨fun _ => hout' l w hmem', fun _ => hout' k u hmem⟩

/-! ### Changing one mark -/

/-- The marked diagram `D` with the mark changed at the parameter `u` of the `k`-th circle, at
which a vertex is passed: the curves are those of `D`, and the marked corner at the vertex is
replaced by the adjacent corner on the other side of the other branch. -/
def flipMark (D : MarkedDiagram J F n) (k : Fin n) (u : ℝ)
    (hv : ∃ l w, D k u = D l w ∧ ¬ SameParam k l u w) : MarkedDiagram J F n :=
  { D with
    IsAhead := fun i s =>
      (SameParam i k s u ∧ ¬ D.IsAhead i s) ∨ (¬ SameParam i k s u ∧ D.IsAhead i s)
    isAhead_periodic' := fun i t => by
      have hs : SameParam i k (t + 2 * Real.pi) u ↔ SameParam i k t u := by
        constructor
        · rintro ⟨rfl, m, hm⟩
          exact ⟨rfl, m - 1, by push_cast; linarith⟩
        · rintro ⟨rfl, m, hm⟩
          exact ⟨rfl, m + 1, by push_cast; linarith⟩
      rw [hs, D.isAhead_periodic]
    isAhead_crossing' := fun i s h => by
      rcases h with ⟨⟨rfl, m, hm⟩, -⟩ | ⟨-, h⟩
      · obtain ⟨l, w, h1, h2⟩ := hv
        have hs : s = u + m * (2 * Real.pi) := by linarith
        refine ⟨l, w, ?_, fun h3 => h2 ?_⟩
        · rw [hs]
          exact ((D.periodic i).int_mul m u).trans h1
        · obtain ⟨rfl, m', hm'⟩ := h3
          exact ⟨rfl, m' - m, by push_cast; linarith⟩
      · exact D.isAhead_crossing h }

/-- Changing a mark does not change the curves. -/
theorem flipMark_apply (D : MarkedDiagram J F n) (k : Fin n) (u : ℝ)
    (hv : ∃ l w, D k u = D l w ∧ ¬ SameParam k l u w) (i : Fin n) (s : ℝ) :
    D.flipMark k u hv i s = D i s := rfl

/-- The changed mark is the other one. -/
theorem flipMark_isAhead_self (D : MarkedDiagram J F n) (k : Fin n) (u : ℝ)
    (hv : ∃ l w, D k u = D l w ∧ ¬ SameParam k l u w) :
    (D.flipMark k u hv).IsAhead k u ↔ ¬ D.IsAhead k u := by
  have hs : SameParam k k u u := ⟨rfl, 0, by simp⟩
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact (h hs).elim
  · exact fun h => Or.inl ⟨hs, h⟩

/-- The marks at the other points of the circles are not changed. -/
theorem flipMark_isAhead_of_not_sameParam (D : MarkedDiagram J F n) (k : Fin n) (u : ℝ)
    (hv : ∃ l w, D k u = D l w ∧ ¬ SameParam k l u w) {i : Fin n} {s : ℝ}
    (h : ¬ SameParam i k s u) : (D.flipMark k u hv).IsAhead i s ↔ D.IsAhead i s := by
  constructor
  · rintro (⟨h', -⟩ | ⟨-, h'⟩)
    · exact (h h').elim
    · exact h'
  · exact fun h' => Or.inr ⟨h, h'⟩

/-- After a third move, switching a crossing at which the move keeps the two branches never
gives a third move.  Let `D` and `D'` differ by a third move, let `u` and `w` be the parameters
of a vertex of `D` near which the curves of `D'` are those of `D`, and let `D''` have the curves
of `D'`, the other mark at `u` and the same mark at `w`.  Then `D` and `D''` do not differ by a
third move. -/
theorem IsMove3.not_isMove3_of_switched {D D' D'' : MarkedDiagram J F n} (h : D.IsMove3 D')
    {k l : Fin n} {u w : ℝ} (hv : D k u = D l w) (hne : ¬ SameParam k l u w)
    (hku : ∀ᶠ v in 𝓝 u, D' k v = D k v) (hlw : ∀ᶠ v in 𝓝 w, D' l v = D l v)
    (hc : ∀ i v, D'' i v = D' i v) (hu : D''.IsAhead k u ↔ ¬ D'.IsAhead k u)
    (hw : D''.IsAhead l w ↔ D'.IsAhead l w) : ¬ D.IsMove3 D'' := by
  intro h''
  have h1 := h.isAhead_iff_iff_of_eventuallyEq hv hne hku hlw
  have h2 := h''.isAhead_iff_iff_of_eventuallyEq hv hne (hku.mono fun v hv => (hc k v).trans hv)
    (hlw.mono fun v hv => (hc l v).trans hv)
  rw [hu, hw] at h2
  tauto

end MarkedDiagram

end Diagram
