/-
The number of vertices of a marked diagram under isotopies and under the first and second move.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Diagram.MarkedMoveFrame
import Canon.Lemmas.Diagram.MarkedMoveVertices
import Canon.Lemmas.Diagram.SurfaceDoublePoints

/-!
# Counting the vertices of a marked diagram

A marked diagram on a Hausdorff surface has finitely many vertices.  Their number is the same
for isotopic diagrams; a kink adds one vertex and a strand pushed over another adds two.

## Main statements

* `Diagram.MarkedDiagram.IsotopicVia.ncard_vertices_eq`: isotopic diagrams have the same number
  of vertices.
* `Diagram.MarkedDiagram.AddsKink.vertices_eq`, `Diagram.MarkedDiagram.AddsKink.ncard_vertices`:
  the vertices of a diagram with a kink added are the old ones and the vertex of the kink;
  `Diagram.MarkedDiagram.AddsKink.apply_right_eq`: the two diagrams agree at the end of the arc.
* `Diagram.MarkedDiagram.AddsBigon.vertices_eq`,
  `Diagram.MarkedDiagram.AddsBigon.ncard_vertices`: the vertices of a diagram with one strand
  pushed over another are the old ones and the two new ones.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n n' : ℕ}

/-- A marked diagram on a Hausdorff surface has finitely many vertices. -/
theorem finite_vertices' [T2Space F] (D : MarkedDiagram J F n) :
    {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.Finite :=
  finite_doublePoints_of_contMDiff Real.two_pi_pos (fun i => (D.contMDiff i).of_le (by simp))
    D.periodic D.mfderiv_ne_zero' fun _ _ _ _ h hne => D.transversal h hne

/-- A map of the points of the circles of `D` to points of the circles of `D'` which respects
having the same image and being the same point of the circles sends the vertices of `D` to
different vertices of `D'`; so `D'` has at least as many vertices as `D`. -/
theorem ncard_vertices_le_of_param [T2Space F] {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} (g : Fin n → Fin n') (θ : Fin n → ℝ → ℝ)
    (h : ∀ i j s t, (D' (g i) (θ i s) = D' (g j) (θ j t) ↔ D i s = D j t) ∧
      (SameParam (g i) (g j) (θ i s) (θ j t) ↔ SameParam i j s t)) :
    {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard ≤
      {x | ∃ i j s t, D' i s = x ∧ D' j t = x ∧ ¬ SameParam i j s t}.ncard := by
  classical
  let f : F → F := fun x =>
    if hx : ∃ i s, D i s = x then D' (g hx.choose) (θ hx.choose hx.choose_spec.choose) else x
  have hf : ∀ i s, f (D i s) = D' (g i) (θ i s) := by
    intro i s
    have hx : ∃ i' s', D i' s' = D i s := ⟨i, s, rfl⟩
    simp only [f, dif_pos hx]
    exact (h _ _ _ _).1.2 hx.choose_spec.choose_spec
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (finite_vertices' D')
  · rintro x ⟨i, j, s, t, rfl, hj, hne⟩
    refine ⟨g i, g j, θ i s, θ j t, (hf i s).symm, ?_, fun hs => hne ((h i j s t).2.1 hs)⟩
    rw [← hj, hf]
  · rintro x ⟨i, j, s, t, rfl, -, -⟩ y ⟨k, l, u, w, rfl, -, -⟩ hxy
    rw [hf, hf] at hxy
    exact (h i k s u).1.1 hxy

/-- Isotopic marked diagrams on a Hausdorff surface have the same number of vertices. -/
theorem IsotopicVia.ncard_vertices_eq [T2Space F] {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') :
    {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard =
      {x | ∃ i j s t, D' i s = x ∧ D' j t = x ∧ ¬ SameParam i j s t}.ncard := by
  obtain ⟨θ, θ', hθ, hθ'⟩ := h.exists_param
  refine le_antisymm (ncard_vertices_le_of_param e θ hθ)
    (ncard_vertices_le_of_param e.symm (fun i => θ' (e.symm i)) fun i j s t => ?_)
  have h1 := hθ' (e.symm i) (e.symm j) s t
  rw [e.apply_symm_apply, e.apply_symm_apply] at h1
  exact h1

/-- The arc and the vertex of a kink: the arc of the diagram without the kink has no double
point and is shorter than the whole circle, and the two parameters of the new vertex are
different points of the circle with the same image, which lies in the disc. -/
theorem AddsKink.arc_vertex {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) :
    (∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≠ v → D i u ≠ D i v) ∧ b < a + 2 * Real.pi ∧
      D' i s = D' i t ∧ ¬ SameParam i i s t ∧ D' i s ∈ disc e := by
  obtain ⟨-, -, -, hdisc', h0, h1⟩ := h
  have hpi := Real.pi_pos
  have hnone : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≠ v → D i u ≠ D i v :=
    fun u hu v hv huv heq => Set.eq_empty_iff_forall_notMem.1 h0 (u, v) ⟨hu, hv, huv, heq⟩
  have hab : b < a + 2 * Real.pi := by
    by_contra hcon
    exact hnone a ⟨le_rfl, by linarith⟩ (a + 2 * Real.pi) ⟨by linarith, not_lt.1 hcon⟩
      (by linarith) (D.periodic i a).symm
  obtain ⟨hs, ht, hst, heq⟩ : s ∈ Set.Icc a b ∧ t ∈ Set.Icc a b ∧ s ≠ t ∧ D' i s = D' i t := by
    have hmem : (s, t) ∈ D'.arcSelfMeet i a b := by
      rw [h1]
      exact Set.mem_insert _ _
    exact hmem
  refine ⟨hnone, hab, heq, ?_, (hdisc' i s).2 ⟨rfl, 0, by simpa using hs⟩⟩
  rintro ⟨-, k, hk⟩
  have hk1 : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
    rw [← hk, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hk1
  have hk2 : |(k : ℝ)| < 1 := by nlinarith [abs_nonneg (k : ℝ)]
  have hk3 : |k| < 1 := by exact_mod_cast hk2
  rw [Int.abs_lt_one_iff.1 hk3] at hk
  exact hst (by simpa [sub_eq_zero] using hk)

/-- The vertices of a diagram with a kink added are the vertices of the diagram without the
kink together with the vertex of the kink, which is a new point. -/
theorem AddsKink.vertices_eq {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) :
    {x | ∃ k l u w, D' k u = x ∧ D' l w = x ∧ ¬ SameParam k l u w} =
        insert (D' i s) {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w} ∧
      D' i s ∉ {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w} := by
  obtain ⟨hnone, -, hst, hne, hmem⟩ := h.arc_vertex
  have hv := fun {k l : Fin n} {u w : ℝ} => h.eq_of_vertex (k := k) (l := l) (u := u) (w := w)
  obtain ⟨-, hout, hdisc, hdisc', -, h1⟩ := h
  -- no vertex of `D` lies in the disc
  have hfar : ∀ k l u w, D k u = D l w → ¬ SameParam k l u w → D k u ∉ disc e := by
    intro k l u w hkl hkl' hin
    obtain ⟨rfl, m, hm⟩ := (hdisc k u).1 hin
    obtain ⟨rfl, m', hm'⟩ := (hdisc l w).1 (hkl ▸ hin)
    refine hnone _ hm _ hm' (ne_of_not_sameParam hkl' rfl m m') ?_
    rw [(D.periodic l).int_mul m u, (D.periodic l).int_mul m' w, hkl]
  refine ⟨Set.ext fun x => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨k, l, u, w, rfl, hl, hkl⟩
    by_cases hin : D' k u ∈ disc e
    · left
      obtain ⟨rfl, m, hm⟩ := (hdisc' k u).1 hin
      obtain ⟨rfl, m', hm'⟩ := (hdisc' l w).1 (hl ▸ hin)
      have hpair : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D'.arcSelfMeet l a b :=
        ⟨hm, hm', ne_of_not_sameParam hkl rfl m m', by
          rw [(D'.periodic l).int_mul m u, (D'.periodic l).int_mul m' w, hl]⟩
      rw [h1] at hpair
      rcases hpair with hp | hp
      · rw [← (D'.periodic l).int_mul m u, (Prod.mk.inj hp).1]
      · rw [← (D'.periodic l).int_mul m u, (Prod.mk.inj hp).1, hst]
    · right
      have hu : ¬ PlaneDiagram.InArc i a b k u := fun ⟨hk, m, hm⟩ =>
        hin ((hdisc' k u).2 ⟨hk, m, Set.Ioo_subset_Icc_self hm⟩)
      have hw : ¬ PlaneDiagram.InArc i a b l w := fun ⟨hk, m, hm⟩ =>
        hin (hl ▸ (hdisc' l w).2 ⟨hk, m, Set.Ioo_subset_Icc_self hm⟩)
      exact ⟨k, l, u, w, ((hout k u hu).1).symm, by rw [← (hout l w hw).1, hl], hkl⟩
  · rintro (rfl | ⟨k, l, u, w, rfl, hl, hkl⟩)
    · exact ⟨i, i, s, t, rfl, hst.symm, hne⟩
    · have hlk : ¬ SameParam l k w u := fun ⟨e1, m, hm⟩ =>
        hkl ⟨e1.symm, -m, by push_cast; linarith⟩
      exact ⟨k, l, u, w, (hv hl.symm hkl).1, by rw [(hv hl hlk).1, hl], hkl⟩
  · rintro ⟨k, l, u, w, hk, hl, hkl⟩
    exact hfar k l u w (hk.trans hl.symm) hkl (hk ▸ hmem)

/-- A diagram and the diagram with a kink added agree at the end of the arc of the kink: the
arc is shorter than the whole circle, so its end point does not lie on the open arc. -/
theorem AddsKink.apply_right_eq {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) : D' i b = D i b := by
  obtain ⟨-, hab, -⟩ := h.arc_vertex
  have hpi := Real.pi_pos
  refine (h.2.1 i b ?_).1
  rintro ⟨-, k, hk1, hk2⟩
  have hk : (k : ℝ) < 0 := by
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  have hk' : k ≤ -1 := by
    have : k < 0 := by exact_mod_cast hk
    omega
  have hk'' : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
  nlinarith

/-- On a Hausdorff surface, adding a kink adds exactly one vertex. -/
theorem AddsKink.ncard_vertices [T2Space F] {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) :
    {x | ∃ k l u w, D' k u = x ∧ D' l w = x ∧ ¬ SameParam k l u w}.ncard =
      {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w}.ncard + 1 := by
  obtain ⟨h1, h2⟩ := h.vertices_eq
  rw [h1, Set.ncard_insert_of_notMem h2 (finite_vertices' D)]

/-- The vertices of a diagram with one strand pushed over another are the vertices of the
diagram with the two strands apart together with the two points where the strands now meet,
which are two different new points. -/
theorem AddsBigon.vertices_eq {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsBigon D' e i j a b a' b' p q) :
    {x | ∃ k l u w, D' k u = x ∧ D' l w = x ∧ ¬ SameParam k l u w} =
        insert (D' i p.1) (insert (D' i q.1)
          {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w}) ∧
      D' i p.1 ≠ D' i q.1 ∧
      D' i p.1 ∉ {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w} ∧
      D' i q.1 ∉ {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w} := by
  obtain ⟨hp, hq, hpne, hqne, hpq⟩ := h.vertices
  have hv := fun {k l : Fin n} {u w : ℝ} => h.eq_of_vertex (k := k) (l := l) (u := u) (w := w)
  obtain ⟨-, hout, hdisc, hdisc', h0, h0', h0'', h1, h1', h2, -, -, -⟩ := h
  have hpmem : p ∈ D'.arcMeet i a b j a' b' := h2 ▸ Set.mem_insert p {q}
  have hqmem : q ∈ D'.arcMeet i a b j a' b' :=
    h2 ▸ Set.mem_insert_of_mem p (Set.mem_singleton q)
  have hpin : D' i p.1 ∈ disc e := (hdisc' i p.1).2 (Or.inl ⟨rfl, 0, by simpa using hpmem.1⟩)
  have hqin : D' i q.1 ∈ disc e := (hdisc' i q.1).2 (Or.inl ⟨rfl, 0, by simpa using hqmem.1⟩)
  -- no vertex of `D` lies in the disc
  have hfar : ∀ k l u w, D k u = D l w → ¬ SameParam k l u w → D k u ∉ disc e := by
    intro k l u w hkl hkl' hin
    rcases (hdisc k u).1 hin with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ <;>
      rcases (hdisc l w).1 (hkl ▸ hin) with ⟨rfl, m', hm'⟩ | ⟨rfl, m', hm'⟩
    · have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D.arcSelfMeet l a b :=
        ⟨hm, hm', ne_of_not_sameParam hkl' rfl m m', by
          rw [(D.periodic l).int_mul m u, (D.periodic l).int_mul m' w, hkl]⟩
      rw [h0] at this
      exact this
    · have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D.arcMeet k a b l a' b' :=
        ⟨hm, hm', by rw [(D.periodic k).int_mul m u, (D.periodic l).int_mul m' w, hkl]⟩
      rw [h0''] at this
      exact this
    · have : (w + m' * (2 * Real.pi), u + m * (2 * Real.pi)) ∈ D.arcMeet l a b k a' b' :=
        ⟨hm', hm, by rw [(D.periodic k).int_mul m u, (D.periodic l).int_mul m' w, hkl]⟩
      rw [h0''] at this
      exact this
    · have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D.arcSelfMeet l a' b' :=
        ⟨hm, hm', ne_of_not_sameParam hkl' rfl m m', by
          rw [(D.periodic l).int_mul m u, (D.periodic l).int_mul m' w, hkl]⟩
      rw [h0'] at this
      exact this
  -- a vertex of `D'` in the disc is one of the two new points
  have hnear : ∀ k l u w, D' k u = D' l w → ¬ SameParam k l u w → D' k u ∈ disc e →
      D' k u = D' i p.1 ∨ D' k u = D' i q.1 := by
    intro k l u w hkl hkl' hin
    rcases (hdisc' k u).1 hin with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ <;>
      rcases (hdisc' l w).1 (hkl ▸ hin) with ⟨rfl, m', hm'⟩ | ⟨rfl, m', hm'⟩
    · have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D'.arcSelfMeet l a b :=
        ⟨hm, hm', ne_of_not_sameParam hkl' rfl m m', by
          rw [(D'.periodic l).int_mul m u, (D'.periodic l).int_mul m' w, hkl]⟩
      rw [h1] at this
      exact absurd this (Set.notMem_empty _)
    · have hpair : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈
          D'.arcMeet k a b l a' b' :=
        ⟨hm, hm', by rw [(D'.periodic k).int_mul m u, (D'.periodic l).int_mul m' w, hkl]⟩
      rw [h2] at hpair
      rcases hpair with hpair | hpair
      · left
        rw [← (D'.periodic k).int_mul m u, ← hpair]
      · right
        rw [← (D'.periodic k).int_mul m u, ← Set.mem_singleton_iff.1 hpair]
    · have hpair : (w + m' * (2 * Real.pi), u + m * (2 * Real.pi)) ∈
          D'.arcMeet l a b k a' b' :=
        ⟨hm', hm, by rw [(D'.periodic k).int_mul m u, (D'.periodic l).int_mul m' w, hkl]⟩
      rw [h2] at hpair
      rcases hpair with hpair | hpair
      · left
        rw [hkl, ← (D'.periodic l).int_mul m' w, ← hpair]
      · right
        rw [hkl, ← (D'.periodic l).int_mul m' w, ← Set.mem_singleton_iff.1 hpair]
    · have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D'.arcSelfMeet l a' b' :=
        ⟨hm, hm', ne_of_not_sameParam hkl' rfl m m', by
          rw [(D'.periodic l).int_mul m u, (D'.periodic l).int_mul m' w, hkl]⟩
      rw [h1'] at this
      exact absurd this (Set.notMem_empty _)
  refine ⟨Set.ext fun x => ⟨?_, ?_⟩, hpq, ?_, ?_⟩
  · rintro ⟨k, l, u, w, rfl, hl, hkl⟩
    by_cases hin : D' k u ∈ disc e
    · rcases hnear k l u w hl.symm hkl hin with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
    · right
      right
      have hu : ∀ (c : Fin n) (v : ℝ), D' c v = D' k u → D' c v = D c v := by
        intro c v hcv
        refine (hout c v (fun ⟨hk, m, hm⟩ => hin ?_) fun ⟨hk, m, hm⟩ => hin ?_).1
        · exact hcv ▸ (hdisc' c v).2 (Or.inl ⟨hk, m, Set.Ioo_subset_Icc_self hm⟩)
        · exact hcv ▸ (hdisc' c v).2 (Or.inr ⟨hk, m, Set.Ioo_subset_Icc_self hm⟩)
      exact ⟨k, l, u, w, (hu k u rfl).symm, by rw [← hu l w hl, hl], hkl⟩
  · rintro (rfl | rfl | ⟨k, l, u, w, rfl, hl, hkl⟩)
    · exact ⟨i, j, p.1, p.2, rfl, hp.symm, hpne⟩
    · exact ⟨i, j, q.1, q.2, rfl, hq.symm, hqne⟩
    · have hlk : ¬ SameParam l k w u := fun ⟨e1, m, hm⟩ =>
        hkl ⟨e1.symm, -m, by push_cast; linarith⟩
      exact ⟨k, l, u, w, (hv hl.symm hkl).1, by rw [(hv hl hlk).1, hl], hkl⟩
  · rintro ⟨k, l, u, w, hk, hl, hkl⟩
    exact hfar k l u w (hk.trans hl.symm) hkl (hk ▸ hpin)
  · rintro ⟨k, l, u, w, hk, hl, hkl⟩
    exact hfar k l u w (hk.trans hl.symm) hkl (hk ▸ hqin)

/-- On a Hausdorff surface, pushing one strand over another adds exactly two vertices. -/
theorem AddsBigon.ncard_vertices [T2Space F] {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsBigon D' e i j a b a' b' p q) :
    {x | ∃ k l u w, D' k u = x ∧ D' l w = x ∧ ¬ SameParam k l u w}.ncard =
      {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w}.ncard + 2 := by
  obtain ⟨h1, hne, hp, hq⟩ := h.vertices_eq
  have hfin := finite_vertices' D
  rw [h1, Set.ncard_insert_of_notMem _ (hfin.insert _), Set.ncard_insert_of_notMem hq hfin]
  rintro (h' | h')
  · exact hne h'
  · exact hp h'

end MarkedDiagram

end Diagram
