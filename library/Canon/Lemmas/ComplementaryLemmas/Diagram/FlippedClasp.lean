/-
The clasp with the opposite corner marked at one vertex is not one first, second or third move
away from the clasp without the kink.
-/
import Canon.Lemmas.Diagram.ClaspKink
import Canon.Lemmas.Diagram.MarkedVertexCount
import Canon.Lemmas.Skein.MarkedReidemeister.Basic

/-!
# A clasp with a flipped corner

Replacing the marked corner of a vertex by the opposite corner does not change which branch is
the upper one.  So the clasp with a separate circle with a kink, `claspKink true`, and the same
diagram with the opposite corner marked at the upper vertex of the clasp, `flippedClasp`, show
the same link, with the same framing.  The diagram `claspKink false` without the kink differs
from the first one by a single first move.  It does not differ from the second one by a single
move, not even up to isotopies of the plane before and after the move.

The proof counts vertices, which excludes the second and the third move, and compares the marks
along each curve at the vertices with the other curves: whether they are all ahead or all behind
is the same before and after an isotopy and before and after a first move.

## Main statements

* `ComplementaryLemmas.EvenlyMarked`: along each curve, the marks at the vertices with the other curves
  are all ahead or all behind; `ComplementaryLemmas.evenlyMarked_iff_of_isotopicVia`,
  `ComplementaryLemmas.evenlyMarked_iff_of_isMove1`: isotopies and first moves keep this.
* `ComplementaryLemmas.ncard_vertices_eq_of_isMove3`: a third move keeps the number of vertices.
* `ComplementaryLemmas.flippedClasp`, `ComplementaryLemmas.flipEquivalent_flippedClasp`: the clasp with the
  opposite corner marked at its upper vertex.
* `ComplementaryLemmas.not_isMove_claspKink_flippedClasp`,
  `ComplementaryLemmas.not_isMove_flippedClasp_claspKink`: it is not one move away from the clasp
  without the kink, in either order.
-/

open scoped Manifold ContDiff

open Diagram Diagram.MarkedDiagram Diagram.Witness

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n n' : ℕ}

/-! ### Marks at the vertices with other curves -/

/-- At the parameter `s` the `i`-th curve of the marked diagram `D` meets another curve. -/
def MeetsOther (D : MarkedDiagram J F n) (i : Fin n) (s : ℝ) : Prop :=
  ∃ j u, j ≠ i ∧ D i s = D j u

/-- Along each curve of the marked diagram `D`, the marked corners at the vertices with the other
curves are all bounded by the half-branch ahead of the vertex, or all by the half-branch behind
it. -/
def EvenlyMarked (D : MarkedDiagram J F n) : Prop :=
  ∀ i s t, MeetsOther D i s → MeetsOther D i t → (D.IsAhead i s ↔ D.IsAhead i t)

/-- Of two isotopic marked diagrams both are evenly marked or none is: reversing the direction of
a curve changes all its marks. -/
theorem evenlyMarked_iff_of_isotopicVia {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') : EvenlyMarked D ↔ EvenlyMarked D' := by
  obtain ⟨ε, φ, hφ, hiso, hmark⟩ := h
  have hflip : ∀ (b : Bool) (s : ℝ),
      PlaneDiagram.flipParam b (PlaneDiagram.flipParam b s) = s := by
    intro b s
    cases b <;> simp [PlaneDiagram.flipParam]
  have key : ∀ (i j : Fin n) (s t : ℝ), D' (e i) (PlaneDiagram.flipParam (ε i) s) =
      D' (e j) (PlaneDiagram.flipParam (ε j) t) ↔ D i (φ i s) = D j (φ j t) :=
    fun i j s t => hiso.apply_eq_iff (x := (i, s)) (y := (j, t))
  have hmeet : ∀ i s, MeetsOther D' (e i) (PlaneDiagram.flipParam (ε i) s) ↔
      MeetsOther D i (φ i s) := by
    intro i s
    constructor
    · rintro ⟨j, u, hj, hu⟩
      obtain ⟨j, rfl⟩ := e.surjective j
      refine ⟨j, φ j (PlaneDiagram.flipParam (ε j) u), fun hh => hj (congrArg e hh),
        (key _ _ _ _).1 ?_⟩
      rw [hflip]
      exact hu
    · rintro ⟨j, u, hj, hu⟩
      refine ⟨e j, PlaneDiagram.flipParam (ε j) (Function.invFun (φ j) u),
        fun hh => hj (e.injective hh), (key _ _ _ _).2 ?_⟩
      rw [(hφ j).apply_invFun]
      exact hu
  have hahead : ∀ i s, MeetsOther D i (φ i s) →
      (D.IsAhead i (φ i s) ↔
        (D'.IsAhead (e i) (PlaneDiagram.flipParam (ε i) s) ↔ ε i = false)) := by
    intro i s hs
    obtain ⟨j, u, hj, hu⟩ := (hmeet i s).2 hs
    obtain ⟨j, rfl⟩ := e.surjective j
    exact (hmark i s).symm.trans
      (and_iff_right ⟨j, u, hu, fun hh => hj (congrArg e hh.1.symm)⟩)
  constructor
  · intro h i s t hs ht
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [← hflip (ε i) s] at hs ⊢
    rw [← hflip (ε i) t] at ht ⊢
    have hs' := (hmeet i _).1 hs
    have ht' := (hmeet i _).1 ht
    have := h i _ _ hs' ht'
    rw [hahead i _ hs', hahead i _ ht'] at this
    tauto
  · intro h i s t hs ht
    rw [← (hφ i).apply_invFun s] at hs ⊢
    rw [← (hφ i).apply_invFun t] at ht ⊢
    rw [hahead i _ hs, hahead i _ ht, h (e i) _ _ ((hmeet i _).2 hs) ((hmeet i _).2 ht)]

/-- A diagram with a kink added is evenly marked exactly if the diagram without the kink is. -/
theorem evenlyMarked_iff_of_addsKink {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) : EvenlyMarked D ↔ EvenlyMarked D' := by
  obtain ⟨-, hout, hdisc, hdisc', -, -⟩ := h
  -- a point where two curves meet does not lie on the open arc
  have hoff : ∀ X : MarkedDiagram J F n, (∀ j u, X j u ∈ disc e ↔ PlaneDiagram.OnArc i a b j u) →
      ∀ k l u v, l ≠ k → X k u = X l v → ¬ PlaneDiagram.InArc i a b k u := by
    rintro X hX k l u v hlk huv ⟨rfl, m, hm⟩
    have hk : X k u ∈ disc e := (hX k u).2 ⟨rfl, m, Set.Ioo_subset_Icc_self hm⟩
    exact hlk ((hX l v).1 (huv ▸ hk)).1
  have hmeet : ∀ k u, MeetsOther D k u ↔ MeetsOther D' k u := by
    intro k u
    constructor
    · rintro ⟨l, v, hl, hv⟩
      exact ⟨l, v, hl, by rw [(hout k u (hoff D hdisc k l u v hl hv)).1,
        (hout l v (hoff D hdisc l k v u hl.symm hv.symm)).1, hv]⟩
    · rintro ⟨l, v, hl, hv⟩
      exact ⟨l, v, hl, by rw [← (hout k u (hoff D' hdisc' k l u v hl hv)).1,
        ← (hout l v (hoff D' hdisc' l k v u hl.symm hv.symm)).1, hv]⟩
  have hahead : ∀ k u, MeetsOther D k u → (D'.IsAhead k u ↔ D.IsAhead k u) := by
    rintro k u ⟨l, v, hl, hv⟩
    exact (hout k u (hoff D hdisc k l u v hl hv)).2
  refine forall_congr' fun k => forall_congr' fun u => forall_congr' fun v => ?_
  rw [← hmeet, ← hmeet]
  refine imp_congr_right fun hu => imp_congr_right fun hv => ?_
  rw [hahead k u hu, hahead k v hv]

/-- Of two marked diagrams which differ by a first move both are evenly marked or none is. -/
theorem evenlyMarked_iff_of_isMove1 {D D' : MarkedDiagram J F n} (h : D.IsMove1 D') :
    EvenlyMarked D ↔ EvenlyMarked D' := by
  rcases h with ⟨e, i, a, b, s, t, h⟩ | ⟨e, i, a, b, s, t, h⟩
  · exact evenlyMarked_iff_of_addsKink h
  · exact (evenlyMarked_iff_of_addsKink h).symm

/-! ### The number of vertices under a third move -/

/-- The three vertices of a triangle are different points of the surface. -/
theorem isTriangle_vertices_ne {D : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j k : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (h : D.IsTriangle e i j k a b a' b' a'' b'' x y z) :
    D i x.1 ≠ D i y.1 ∧ D i x.1 ≠ D j z.1 ∧ D i y.1 ≠ D j z.1 := by
  obtain ⟨-, s1, s2, s3, mx, my, mz, ox, oy, oz⟩ := h
  obtain ⟨x1, x2, ex⟩ : x ∈ D.arcMeet i a b j a' b' := mx ▸ Set.mem_singleton x
  obtain ⟨y1, y2, ey⟩ : y ∈ D.arcMeet i a b k a'' b'' := my ▸ Set.mem_singleton y
  obtain ⟨z1, z2, ez⟩ : z ∈ D.arcMeet j a' b' k a'' b'' := mz ▸ Set.mem_singleton z
  have hself : ∀ (c : Fin n) (α β u v : ℝ), D.arcSelfMeet c α β = ∅ → u ∈ Set.Icc α β →
      v ∈ Set.Icc α β → D c u = D c v → u = v := fun c α β u v h0 hu hv huv => by
    by_contra hne
    exact Set.eq_empty_iff_forall_notMem.1 h0 (u, v) ⟨hu, hv, hne, huv⟩
  -- no point of the surface lies on all three arcs
  have key : ∀ u v w : ℝ, x = (u, v) → y = (u, w) → z = (v, w) → False := by
    rintro u v w rfl rfl rfl
    rcases D.no_triple ex ez with h | h | h
    · exact ox.not_sameParam h
    · exact oz.not_sameParam h
    · exact oy.not_sameParam h
  refine ⟨fun hxy => ?_, fun hxz => ?_, fun hyz => ?_⟩
  · have h1 := hself i a b _ _ s1 x1 y1 hxy
    have hz : (x.2, y.2) ∈ D.arcMeet j a' b' k a'' b'' := ⟨x2, y2, by rw [← ex, ← ey, hxy]⟩
    rw [mz] at hz
    exact key x.1 x.2 y.2 rfl (Prod.ext h1.symm rfl) hz.symm
  · have h1 := hself j a' b' _ _ s2 x2 z1 (by rw [← ex, hxz])
    have hy : (x.1, z.2) ∈ D.arcMeet i a b k a'' b'' := ⟨x1, z2, by rw [hxz, ez]⟩
    rw [my] at hy
    exact key x.1 x.2 z.2 rfl hy.symm (Prod.ext h1.symm rfl)
  · have h1 := hself k a'' b'' _ _ s3 y2 z2 (by rw [← ey, ← ez, hyz])
    have hx : (y.1, z.1) ∈ D.arcMeet i a b j a' b' := ⟨y1, z1, hyz⟩
    rw [mx] at hx
    exact key y.1 z.1 z.2 hx.symm (Prod.ext rfl h1) rfl

/-- The vertices of a diagram in the disc of a triangle are three different points. -/
theorem ncard_vertices_inter_disc_of_isTriangle {D : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j k : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (h : D.IsTriangle e i j k a b a' b' a'' b'' x y z) :
    ({p | ∃ l m u w, D l u = p ∧ D m w = p ∧ ¬ SameParam l m u w} ∩ disc e).ncard = 3 := by
  obtain ⟨hxy, hxz, hyz⟩ := isTriangle_vertices_ne h
  have heq : {p | ∃ l m u w, D l u = p ∧ D m w = p ∧ ¬ SameParam l m u w} ∩ disc e =
      {D i x.1, D i y.1, D j z.1} := by
    ext p
    constructor
    · rintro ⟨⟨l, m, u, w, rfl, hm, hne⟩, hp⟩
      exact h.eq_of_vertex hm.symm hne hp
    · obtain ⟨hdisc, -, -, -, mx, my, mz, ox, oy, oz⟩ := h
      obtain ⟨x1, x2, ex⟩ : x ∈ D.arcMeet i a b j a' b' := mx ▸ Set.mem_singleton x
      obtain ⟨y1, y2, ey⟩ : y ∈ D.arcMeet i a b k a'' b'' := my ▸ Set.mem_singleton y
      obtain ⟨z1, z2, ez⟩ : z ∈ D.arcMeet j a' b' k a'' b'' := mz ▸ Set.mem_singleton z
      rintro (rfl | rfl | rfl)
      · exact ⟨⟨i, j, x.1, x.2, rfl, ex.symm, ox.not_sameParam⟩,
          (hdisc i x.1).2 (Or.inl ⟨rfl, 0, by simpa using x1⟩)⟩
      · exact ⟨⟨i, k, y.1, y.2, rfl, ey.symm, oy.not_sameParam⟩,
          (hdisc i y.1).2 (Or.inl ⟨rfl, 0, by simpa using y1⟩)⟩
      · exact ⟨⟨j, k, z.1, z.2, rfl, ez.symm, oz.not_sameParam⟩,
          (hdisc j z.1).2 (Or.inr (Or.inl ⟨rfl, 0, by simpa using z1⟩))⟩
  rw [heq, Set.ncard_eq_three]
  exact ⟨_, _, _, hxy, hxz, hyz, rfl⟩

/-- On a Hausdorff surface, marked diagrams which differ by a third move have the same number of
vertices. -/
theorem ncard_vertices_eq_of_isMove3 [T2Space F] {D D' : MarkedDiagram J F n}
    (h : D.IsMove3 D') :
    {p | ∃ l m u w, D l u = p ∧ D m w = p ∧ ¬ SameParam l m u w}.ncard =
      {p | ∃ l m u w, D' l u = p ∧ D' m w = p ∧ ¬ SameParam l m u w}.ncard := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', -, hout, hT, hT', -⟩ := h
  have hoff : ∀ X : MarkedDiagram J F n, (∀ l u, X l u ∈ disc e ↔ PlaneDiagram.OnArc i a b l u ∨
      PlaneDiagram.OnArc j a' b' l u ∨ PlaneDiagram.OnArc k a'' b'' l u) →
      ∀ l u, X l u ∉ disc e → D' l u = D l u := by
    intro X hX l u hu
    refine (hout l u (fun h => hu ((hX l u).2 ?_)) (fun h => hu ((hX l u).2 ?_))
      fun h => hu ((hX l u).2 ?_)).1
    · exact Or.inl ⟨h.1, h.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)
    · exact Or.inr (Or.inr ⟨h.1, h.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)
  have hdiff : {p | ∃ l m u w, D l u = p ∧ D m w = p ∧ ¬ SameParam l m u w} \ disc e =
      {p | ∃ l m u w, D' l u = p ∧ D' m w = p ∧ ¬ SameParam l m u w} \ disc e := by
    ext p
    constructor
    · rintro ⟨⟨l, m, u, w, rfl, hm, hne⟩, hp⟩
      exact ⟨⟨l, m, u, w, hoff D hT.1 l u hp, (hoff D hT.1 m w (hm ▸ hp)).trans hm, hne⟩, hp⟩
    · rintro ⟨⟨l, m, u, w, rfl, hm, hne⟩, hp⟩
      exact ⟨⟨l, m, u, w, (hoff D' hT'.1 l u hp).symm,
        (hoff D' hT'.1 m w (hm ▸ hp)).symm.trans hm, hne⟩, hp⟩
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard _ (disc e) (finite_vertices' D),
    ← Set.ncard_inter_add_ncard_sdiff_eq_ncard _ (disc e) (finite_vertices' D'), hdiff,
    ncard_vertices_inter_disc_of_isTriangle hT, ncard_vertices_inter_disc_of_isTriangle hT']

/-! ### The marks of the clasp -/

/-- The upper vertex of the clasp, as a point of the finger and of the round circle. -/
theorem claspKink_upper (a : Bool) :
    claspKink a 0 (2 * Real.pi / 3) = claspKink a 1 (Real.pi / 3) := by
  rw [claspKink_zero_apply, claspKink_one_apply, bigonDiagram_one_upper, Real.cos_pi_div_three,
    Real.sin_pi_div_three]

/-- The lower vertex of the clasp, as a point of the finger and of the round circle. -/
theorem claspKink_lower (a : Bool) :
    claspKink a 0 (4 * Real.pi / 3) = claspKink a 1 (-(Real.pi / 3)) := by
  rw [claspKink_zero_apply, claspKink_one_apply, bigonDiagram_one_lower, cos_neg_pi_div_three,
    sin_neg_pi_div_three]

/-- The finger of the clasp meets other curves at the two vertices of the clasp only. -/
theorem meetsOther_claspKink_zero {a : Bool} {s : ℝ} (h : MeetsOther (claspKink a) 0 s) :
    SameParam (0 : Fin 3) 0 s (2 * Real.pi / 3) ∨ SameParam (0 : Fin 3) 0 s (4 * Real.pi / 3) := by
  obtain ⟨j, u, hj, hu⟩ := h
  obtain rfl : j = 1 := by
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · exact absurd hu.symm (claspKink_two_ne a (by decide) u s)
  rw [claspKink_zero_apply, claspKink_one_apply] at hu
  obtain ⟨-, -, -, hs⟩ := (bigonDiagram_zero_eq_one_iff true true false u s).1 hu.symm
  rw [sameParam_iff_sin_cos, sameParam_iff_sin_cos, hs, cos_two_pi_div_three,
    cos_four_pi_div_three, sin_two_pi_div_three, sin_four_pi_div_three]
  rcases sin_eq_of_cos_sq_eq (t := s) (by rw [hs]; norm_num) with h | h
  · exact Or.inl ⟨rfl, h, rfl⟩
  · exact Or.inr ⟨rfl, h, rfl⟩

/-- The round circle of the clasp meets other curves at the two vertices of the clasp only. -/
theorem meetsOther_claspKink_one {a : Bool} {s : ℝ} (h : MeetsOther (claspKink a) 1 s) :
    SameParam (1 : Fin 3) 1 s (Real.pi / 3) ∨ SameParam (1 : Fin 3) 1 s (-(Real.pi / 3)) := by
  obtain ⟨j, u, hj, hu⟩ := h
  obtain rfl : j = 0 := by
    fin_cases j
    · rfl
    · exact absurd rfl hj
    · exact absurd hu.symm (claspKink_two_ne a (by decide) u s)
  rw [claspKink_zero_apply, claspKink_one_apply] at hu
  obtain ⟨-, -, hs, -⟩ := (bigonDiagram_zero_eq_one_iff true true false s u).1 hu
  rw [sameParam_iff_sin_cos, sameParam_iff_sin_cos, hs, Real.cos_pi_div_three,
    cos_neg_pi_div_three, Real.sin_pi_div_three, sin_neg_pi_div_three]
  rcases sin_eq_of_cos_sq_eq (t := s) (by rw [hs]; norm_num) with h | h
  · exact Or.inl ⟨rfl, h, rfl⟩
  · exact Or.inr ⟨rfl, h, rfl⟩

/-- The kink of the separate circle beside the clasp has the sign `-1`. -/
theorem selfSign_claspKink :
    (claspKink true).selfSign 2 (claspKink true 2 (Real.pi / 6)) = -1 := by
  obtain ⟨-, -, hst, hne, -⟩ := addsKink_claspKink.arc_vertex
  have h0 : ∀ t, claspKink true 2 t = claspKinkPlane true 0 t := fun t => by
    show claspKinkPlane true (Equiv.swap (0 : Fin 3) 2 2) t = _
    rw [Equiv.swap_apply_right]
  have hw : (claspKinkPlane true).localWrithe (claspKinkPlane true 0 (Real.pi / 6)) = -1 := by
    rw [← h0, claspKink_two_apply, kinkDiagram_pi_div_six]
    unfold claspKinkPlane
    rw [PlaneDiagram.localWrithe_consKnot_add, localWrithe_kinkDiagram_top]
    · rfl
    · rw [crossings_kinkDiagram_true_false]
      rfl
  have hs : ∀ s t : ℝ, SameParam (2 : Fin 3) 2 s t ↔ SameParam (0 : Fin 3) 0 s t := fun _ _ =>
    and_congr (iff_of_true rfl rfl) Iff.rfl
  have ha : ∀ t, (claspKink true).IsAhead 2 t ↔ (ofPlane (claspKinkPlane true)).IsAhead 0 t :=
    fun t => by
      show (ofPlane (claspKinkPlane true)).IsAhead (Equiv.swap (0 : Fin 3) 2 2) t ↔ _
      rw [Equiv.swap_apply_right]
  rw [h0, h0] at hst
  rw [hs] at hne
  rw [h0, ← hw, ← selfSign_ofPlane hst hne]
  classical
  unfold selfSign
  simp only [h0, hs, ha]
  rfl

/-- The marks of the clasp: at the upper vertex the marked corner lies ahead on the finger and
behind on the round circle, and at the lower vertex behind on the finger and ahead on the round
circle. -/
theorem claspKink_isAhead (a : Bool) :
    (claspKink a).IsAhead 0 (2 * Real.pi / 3) ∧ ¬ (claspKink a).IsAhead 0 (4 * Real.pi / 3) ∧
      ¬ (claspKink a).IsAhead 1 (Real.pi / 3) ∧ (claspKink a).IsAhead 1 (-(Real.pi / 3)) := by
  have e2 : claspKinkPlane a 2 = bigonDiagram true true false 1 := funext fun u => by
    show claspKinkPlane a (1 : Fin 2).succ u = _
    unfold claspKinkPlane
    rw [PlaneDiagram.consKnot_succ]
  have e1 : claspKinkPlane a 1 = bigonDiagram true true false 0 := funext fun u => by
    show claspKinkPlane a (0 : Fin 2).succ u = _
    unfold claspKinkPlane
    rw [PlaneDiagram.consKnot_succ]
  have o2 : ∀ u, (claspKinkPlane a).IsOver 2 u ↔ (bigonDiagram true true false).IsOver 1 u :=
    fun u => by
      show (claspKinkPlane a).IsOver (1 : Fin 2).succ u ↔ _
      unfold claspKinkPlane
      rw [PlaneDiagram.consKnot_isOver_succ]
  have o1 : ∀ u, (claspKinkPlane a).IsOver 1 u ↔ (bigonDiagram true true false).IsOver 0 u :=
    fun u => by
      show (claspKinkPlane a).IsOver (0 : Fin 2).succ u ↔ _
      unfold claspKinkPlane
      rw [PlaneDiagram.consKnot_isOver_succ]
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h0 : ∀ u, (claspKink a).IsAhead 0 u ↔ (ofPlane (claspKinkPlane a)).IsAhead 2 u :=
    fun u => by
      show (ofPlane (claspKinkPlane a)).IsAhead (Equiv.swap (0 : Fin 3) 2 0) u ↔ _
      rw [Equiv.swap_apply_left]
  have h1 : ∀ u, (claspKink a).IsAhead 1 u ↔ (ofPlane (claspKinkPlane a)).IsAhead 1 u :=
    fun u => by
      show (ofPlane (claspKinkPlane a)).IsAhead (Equiv.swap (0 : Fin 3) 2 1) u ↔ _
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hu : claspKinkPlane a 2 (2 * Real.pi / 3) = claspKinkPlane a 1 (Real.pi / 3) := by
    rw [e2, e1, bigonDiagram_one_upper, bigonDiagram_zero_upper]
  have hl : claspKinkPlane a 2 (4 * Real.pi / 3) = claspKinkPlane a 1 (-(Real.pi / 3)) := by
    rw [e2, e1, bigonDiagram_one_lower, bigonDiagram_zero_lower]
  rw [h0, h0, h1, h1]
  refine ⟨ofPlane_isAhead_of_isOver ((o2 _).2 ((bigonDiagram_isOver_one_upper _ _).2 rfl)), ?_, ?_,
    ofPlane_isAhead_of_isOver ((o1 _).2 ((bigonDiagram_isOver_zero_lower _ _).2 rfl))⟩
  · rw [ofPlane_isAhead_iff_of_not_isOver hl.symm (fun h => absurd h.1 (by decide))
      (fun h => Bool.false_ne_true ((bigonDiagram_isOver_one_lower _ _).1 ((o2 _).1 h))), e1, e2,
      planeDet_swap, planeDet_deriv_bigonDiagram_lower]
    linarith
  · rw [ofPlane_isAhead_iff_of_not_isOver hu (fun h => absurd h.1 (by decide))
      (fun h => Bool.false_ne_true ((bigonDiagram_isOver_zero_upper _ _).1 ((o1 _).1 h)).symm), e1,
      e2, planeDet_deriv_bigonDiagram_upper]
    linarith

/-- The clasp is not evenly marked. -/
theorem not_evenlyMarked_claspKink (a : Bool) : ¬ EvenlyMarked (claspKink a) := by
  intro h
  obtain ⟨h1, h2, -⟩ := claspKink_isAhead a
  exact h2 ((h 0 _ _ ⟨1, _, by decide, claspKink_upper a⟩
    ⟨1, _, by decide, claspKink_lower a⟩).1 h1)

/-! ### The flipped clasp -/

/-- The clasp with a separate circle with a kink, with the marked corner at the upper vertex of
the clasp replaced by the opposite corner: both marks at this vertex are changed. -/
def flippedClasp : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3 :=
  ((claspKink true).flipMark 0 (2 * Real.pi / 3)
    ⟨1, Real.pi / 3, claspKink_upper true, fun h => absurd h.1 (by decide)⟩).flipMark 1
      (Real.pi / 3)
      ⟨0, 2 * Real.pi / 3, (claspKink_upper true).symm, fun h => absurd h.1 (by decide)⟩

/-- The curves of the flipped clasp are those of the clasp. -/
theorem flippedClasp_apply (i : Fin 3) (t : ℝ) : flippedClasp i t = claspKink true i t := rfl

/-- The marks of the flipped clasp are changed at the two parameters of the upper vertex of the
clasp only. -/
theorem flippedClasp_isAhead_iff (i : Fin 3) (s : ℝ) :
    flippedClasp.IsAhead i s ↔ ((claspKink true).IsAhead i s ↔
      ¬ (SameParam i 0 s (2 * Real.pi / 3) ∨ SameParam i 1 s (Real.pi / 3))) := by
  have key : ∀ p q r : Prop, (p → ¬ q) →
      (q ∧ ¬ (p ∧ ¬ r ∨ ¬ p ∧ r) ∨ ¬ q ∧ (p ∧ ¬ r ∨ ¬ p ∧ r) ↔ (r ↔ ¬ (p ∨ q))) := by
    intro p q r
    by_cases p <;> by_cases q <;> by_cases r <;> simp_all
  exact key _ _ _ fun h h' => absurd (h.1.symm.trans h'.1) (by decide)

/-- The flipped clasp has the curves of the clasp, and at every vertex the same marked corner or
the opposite one: it shows the same link with the same framing. -/
theorem flipEquivalent_flippedClasp : (claspKink true).FlipEquivalent flippedClasp := by
  have hu := claspKink_upper true
  have happ : ∀ {i j : Fin 3} {s t : ℝ}, SameParam i j s t →
      claspKink true i s = claspKink true j t := by
    rintro i _ s t ⟨rfl, m, hm⟩
    rw [show s = t + m * (2 * Real.pi) by linarith]
    exact ((claspKink true).periodic i).int_mul m t
  -- the two parameters of the upper vertex are changed together
  have key : ∀ i j s t, claspKink true i s = claspKink true j t → ¬ SameParam i j s t →
      SameParam i 0 s (2 * Real.pi / 3) ∨ SameParam i 1 s (Real.pi / 3) →
      SameParam j 0 t (2 * Real.pi / 3) ∨ SameParam j 1 t (Real.pi / 3) := by
    rintro i j s t h hne (hi | hi)
    · have hi' : claspKink true i s = claspKink true 1 (Real.pi / 3) := by
        rw [← hu]
        exact happ hi
      rcases (claspKink true).no_triple h.symm hi' with h1 | h1 | h1
      · exact absurd h1.symm hne
      · exact absurd (hi.1.symm.trans h1.1) (by decide)
      · exact Or.inr h1
    · have hi' : claspKink true i s = claspKink true 0 (2 * Real.pi / 3) := by
        rw [hu]
        exact happ hi
      rcases (claspKink true).no_triple h.symm hi' with h1 | h1 | h1
      · exact absurd h1.symm hne
      · exact absurd (hi.1.symm.trans h1.1) (by decide)
      · exact Or.inl h1
  refine ⟨fun _ _ => rfl, fun i j s t h hne => ?_⟩
  have h1 : SameParam i 0 s (2 * Real.pi / 3) ∨ SameParam i 1 s (Real.pi / 3) ↔
      SameParam j 0 t (2 * Real.pi / 3) ∨ SameParam j 1 t (Real.pi / 3) :=
    ⟨key i j s t h hne, key j i t s h.symm fun h' => hne h'.symm⟩
  rw [flippedClasp_isAhead_iff, flippedClasp_isAhead_iff, h1]
  by_cases h2 : SameParam j 0 t (2 * Real.pi / 3) ∨ SameParam j 1 t (Real.pi / 3)
  · right
    simp [h2]
  · left
    simp [h2]

/-- The flipped clasp is evenly marked. -/
theorem evenlyMarked_flippedClasp : EvenlyMarked flippedClasp := by
  obtain ⟨h1, h2, h3, h4⟩ := claspKink_isAhead true
  have hlow : ¬ SameParam (0 : Fin 3) 0 (4 * Real.pi / 3) (2 * Real.pi / 3) := by
    rw [sameParam_iff_sin_cos, sin_four_pi_div_three, sin_two_pi_div_three]
    have h : (0 : ℝ) < Real.sqrt 3 := by positivity
    exact fun h' => by linarith [h'.2.1]
  have hlow' : ¬ SameParam (1 : Fin 3) 1 (-(Real.pi / 3)) (Real.pi / 3) := by
    rw [sameParam_iff_sin_cos, sin_neg_pi_div_three, Real.sin_pi_div_three]
    have h : (0 : ℝ) < Real.sqrt 3 := by positivity
    exact fun h' => by linarith [h'.2.1]
  have hrefl : ∀ (i : Fin 3) (s : ℝ), SameParam i i s s := fun i s => ⟨rfl, 0, by simp⟩
  -- all marks of the finger lie behind, all marks of the round circle ahead
  have h0 : ∀ s, MeetsOther flippedClasp 0 s → ¬ flippedClasp.IsAhead 0 s := by
    intro s hs
    rcases meetsOther_claspKink_zero (a := true) hs with h | h
    · rw [flippedClasp.isAhead_iff_of_sameParam h, flippedClasp_isAhead_iff]
      exact fun h' => h'.1 h1 (Or.inl (hrefl _ _))
    · rw [flippedClasp.isAhead_iff_of_sameParam h, flippedClasp_isAhead_iff]
      refine fun h' => h2 (h'.2 ?_)
      rintro (h5 | h5)
      · exact hlow h5
      · exact absurd h5.1 (by decide)
  have h0' : ∀ s, MeetsOther flippedClasp 1 s → flippedClasp.IsAhead 1 s := by
    intro s hs
    rcases meetsOther_claspKink_one (a := true) hs with h | h
    · rw [flippedClasp.isAhead_iff_of_sameParam h, flippedClasp_isAhead_iff]
      exact ⟨fun h' => absurd h' h3, fun h' => absurd (Or.inr (hrefl _ _)) h'⟩
    · rw [flippedClasp.isAhead_iff_of_sameParam h, flippedClasp_isAhead_iff]
      refine ⟨fun _ => ?_, fun _ => h4⟩
      rintro (h5 | h5)
      · exact absurd h5.1 (by decide)
      · exact hlow' h5
  intro i s t hs ht
  fin_cases i
  · exact iff_of_false (h0 s hs) (h0 t ht)
  · exact iff_of_true (h0' s hs) (h0' t ht)
  · obtain ⟨j, u, hj, hu⟩ := hs
    exact absurd hu (claspKink_two_ne true hj s u)

/-! ### The flipped clasp is not one move away from the clasp without the kink -/

/-- Marked diagrams which differ by a first, second or third move, one of them having one vertex
more than the other, are both evenly marked or both not. -/
theorem not_isMove_of_ncard_vertices [T2Space F] {X Y : MarkedDiagram J F n}
    (hcard : {p | ∃ i j s t, Y i s = p ∧ Y j t = p ∧ ¬ SameParam i j s t}.ncard =
      {p | ∃ i j s t, X i s = p ∧ X j t = p ∧ ¬ SameParam i j s t}.ncard + 1)
    (heven : ¬ (EvenlyMarked X ↔ EvenlyMarked Y)) :
    ¬ X.IsMove1 Y ∧ ¬ X.IsMove2 Y ∧ ¬ X.IsMove3 Y ∧ ¬ Y.IsMove3 X := by
  refine ⟨fun h => heven (evenlyMarked_iff_of_isMove1 h), fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩
    · have := h.ncard_vertices
      omega
    · have := h.ncard_vertices
      omega
  · have := ncard_vertices_eq_of_isMove3 h
    omega
  · have := ncard_vertices_eq_of_isMove3 h
    omega

/-- The flipped clasp has one vertex more than the clasp without the kink. -/
theorem ncard_vertices_flippedClasp :
    {p | ∃ i j s t, flippedClasp i s = p ∧ flippedClasp j t = p ∧ ¬ SameParam i j s t}.ncard =
      {p | ∃ i j s t, claspKink false i s = p ∧ claspKink false j t = p ∧
        ¬ SameParam i j s t}.ncard + 1 :=
  addsKink_claspKink.ncard_vertices

/-- Marked diagrams isotopic to the clasp without the kink and to the flipped clasp do not differ
by a first, second or third move. -/
theorem not_isMove_claspKink_flippedClasp {n : ℕ} {e₁ : Fin 3 ≃ Fin n} {e₂ : Fin n ≃ Fin 3}
    {X Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    (h₁ : (claspKink false).IsotopicVia e₁ X) (h₂ : Y.IsotopicVia e₂ flippedClasp) :
    ¬ X.IsMove1 Y ∧ ¬ X.IsMove2 Y ∧ ¬ X.IsMove3 Y ∧ ¬ Y.IsMove3 X := by
  refine not_isMove_of_ncard_vertices ?_ fun h => not_evenlyMarked_claspKink false ?_
  · rw [h₂.ncard_vertices_eq, ncard_vertices_flippedClasp, h₁.ncard_vertices_eq]
  · rw [evenlyMarked_iff_of_isotopicVia h₁, h, evenlyMarked_iff_of_isotopicVia h₂]
    exact evenlyMarked_flippedClasp

/-- Marked diagrams isotopic to the flipped clasp and to the clasp without the kink do not differ
by a first, second or third move. -/
theorem not_isMove_flippedClasp_claspKink {n : ℕ} {e₁ : Fin 3 ≃ Fin n} {e₂ : Fin n ≃ Fin 3}
    {X Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    (h₁ : flippedClasp.IsotopicVia e₁ X) (h₂ : Y.IsotopicVia e₂ (claspKink false)) :
    ¬ X.IsMove1 Y ∧ ¬ X.IsMove2 Y ∧ ¬ X.IsMove3 Y ∧ ¬ Y.IsMove3 X := by
  have hcard : {p | ∃ i j s t, X i s = p ∧ X j t = p ∧ ¬ SameParam i j s t}.ncard =
      {p | ∃ i j s t, Y i s = p ∧ Y j t = p ∧ ¬ SameParam i j s t}.ncard + 1 := by
    rw [← h₁.ncard_vertices_eq, ncard_vertices_flippedClasp, h₂.ncard_vertices_eq]
  obtain ⟨h3, h4, h5, h6⟩ := not_isMove_of_ncard_vertices hcard fun h =>
    not_evenlyMarked_claspKink false (by
      rw [← evenlyMarked_iff_of_isotopicVia h₂, h, ← evenlyMarked_iff_of_isotopicVia h₁]
      exact evenlyMarked_flippedClasp)
  exact ⟨fun h => h3 (Or.symm h), fun h => h4 (Or.symm h), h6, h5⟩

end ComplementaryLemmas
