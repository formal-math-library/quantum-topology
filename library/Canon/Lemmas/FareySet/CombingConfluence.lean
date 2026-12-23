import Canon.Lemmas.FareySet.Combing
import Canon.Lemmas.FareySet.FlipExistence

/-!
# Local confluence of the combing of ideal triangulations

Let two ideal triangulations `T`, `T'` on a Farey set differ by a diagonal exchange in the edge
`i`, and fix a combing towards a base triangulation. This file proves that one of the following
holds:

* one of `T`, `T'` is the step of the other;
* the steps `T₁`, `T₁'` of `T`, `T'` are diagonal exchanges in an edge `k` distant from `i`, and
  `T₁`, `T₁'` differ by a diagonal exchange in `i` (a square of diagonal exchanges);
* the steps `T₁`, `T₁'` are diagonal exchanges in an edge `k` whose lifts form with those of `i`
  a pentagon, and the diagonal exchanges of `T₁` and `T₁'` in `i` differ by the transposition of
  the indices `i` and `k`; one of these two diagonal exchanges is a step.

The file starts with the existence of the steps: a triangulation that misses an edge of the base
of a combing has a step, since the first edge crossed by the chosen lift of the first missing
edge can be exchanged, because that lift crosses none of its translates.

## Main definitions and results

* `FareySet.IdealTriangulation.Combing.exists_step`: existence of the step.
* `FareySet.IdealTriangulation.Combing.IsSquareMove`,
  `FareySet.IdealTriangulation.Combing.IsPentagonMove`: the last two cases.
* `FareySet.IdealTriangulation.Combing.local_confluence`: the case distinction.
-/

namespace FareySet

namespace IdealTriangulation

namespace Combing

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C] {ι : Type*}
variable {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {E' : Type*} [TopologicalSpace E'] [MulAction G E']
  [SimplyConnectedSpace E'] {p' : E' → S'} {cusp' : C → Filter E'}

/-- A triangulation that misses an edge of the base has a step. -/
theorem exists_step (D : Combing G p' cusp' ι) (T : IdealTriangulation G p cusp ι)
    (h : ∃ j, D.Missing T j) : ∃ T', D.Step T T' := by
  obtain ⟨j, hj⟩ := exists_isStage h
  obtain ⟨u, v, hft⟩ := T.exists_isFirstTriangle (D.src_ne_tgt j) hj.1
  obtain ⟨k, hk⟩ := T.isEdge_iff_exists.mp hft.2.2.1
  obtain ⟨w, hq, -⟩ := hft.exists_isLiftedSquare
  obtain ⟨n1, n2, n3, n4⟩ := hft.label_side_ne (fun g => D.not_crosses_smul j j g) hk hq
  obtain ⟨T', hT', -⟩ := hq.exists_isFlip hk n1 n2 n3 n4
  exact ⟨T', j, u, v, k, hj, hft, hk, hT'⟩

end Combing

end IdealTriangulation

end FareySet

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C] {ι : Type*}
variable {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {E' : Type*} [TopologicalSpace E'] [MulAction G E']
  [SimplyConnectedSpace E'] {p' : E' → S'} {cusp' : C → Filter E'}
variable {T T' T₁ T₁' P : IdealTriangulation G p cusp ι} {i j k : ι}

omit [IsFareyAction G C] in
/-- Diagonal exchanges in two edges close up to a square as soon as the two new triangulations
have a common lift of the second edge. -/
theorem isFlip_of_square (hf : T.IsFlip T' i) (h₁ : T.IsFlip T₁ k) (h₁' : T'.IsFlip T₁' k)
    (hki : k ≠ i) {a b : C} (hab : T₁.label s(a, b) = some k)
    (hab' : T₁'.label s(a, b) = some k) : T₁.IsFlip T₁' i := by
  refine ⟨fun heq => ?_, fun s l hl => ?_⟩
  · obtain ⟨f, hf0⟩ := T.exists_label_eq i
    have e1 : T₁.label f = some i := (h₁.2 f i (Ne.symm hki)).mp hf0
    rw [heq] at e1
    have e2 : T'.label f = some i := (h₁'.2 f i (Ne.symm hki)).mpr e1
    rw [hf.label_eq_none hf0] at e2
    exact Option.some_ne_none _ e2.symm
  · by_cases hlk : l = k
    · subst hlk
      rw [label_eq_some_iff_exists_smul hab, label_eq_some_iff_exists_smul hab']
    · rw [← h₁.2 s l hlk, hf.2 s l hl, h₁'.2 s l hlk]

omit [IsFareyAction G C] in
/-- Diagonal exchanges in two edges close up to a pentagon, up to the transposition of the two
indices, as soon as the last two triangulations have a common lift of an edge carrying the two
different indices, and differ on some pair. -/
theorem isFlip_reindex_swap [DecidableEq ι] (hf : T.IsFlip T' i) (h₁ : T.IsFlip T₁ k)
    (h₁' : T'.IsFlip T₁' k) (hki : k ≠ i) (hP : T₁.IsFlip P i) {a b c d : C}
    (hab : P.label s(a, b) = some i) (hab' : T₁'.label s(a, b) = some k)
    (hcd : T₁'.label s(c, d) = some i) (hcd' : P.label s(c, d) ≠ some k) :
    T₁'.IsFlip (P.reindex (Equiv.swap i k)) i := by
  refine ⟨fun heq => ?_, fun s l hl => ?_⟩
  · rw [heq, label_reindex_eq_some_iff, Equiv.swap_apply_left] at hcd
    exact hcd' hcd
  · rw [label_reindex_eq_some_iff]
    by_cases hlk : l = k
    · subst hlk
      rw [Equiv.swap_apply_right, label_eq_some_iff_exists_smul hab',
        label_eq_some_iff_exists_smul hab]
    · rw [Equiv.swap_apply_of_ne_of_ne hl hlk, ← hP.2 s l hl, ← h₁.2 s l hlk, hf.2 s l hl,
        h₁'.2 s l hlk]

namespace Combing

variable {D : Combing G p' cusp' ι}

/-- The triangulations `T` and `T'`, which differ by a diagonal exchange in the edge `i`, and
their steps form a *square*: the steps `T₁` and `T₁'` are diagonal exchanges in an edge `k`
distant from `i`, and they differ by a diagonal exchange in `i`. -/
def IsSquareMove (D : Combing G p' cusp' ι) (T T' : IdealTriangulation G p cusp ι) (i : ι) : Prop :=
  ∃ (k : ι) (T₁ T₁' : IdealTriangulation G p cusp ι), k ≠ i ∧ T.Distant i k ∧ D.Step T T₁ ∧
    D.Step T' T₁' ∧ T.IsFlip T₁ k ∧ T'.IsFlip T₁' k ∧ T₁.IsFlip T₁' i

/-- The triangulations `T` and `T'`, which differ by a diagonal exchange in the edge `i`, and
their steps form a *pentagon*: the steps `T₁` and `T₁'` are diagonal exchanges in an edge `k`
whose lifts are, with those of `i`, the diagonals of pentagons of `T`; the diagonal exchange `P`
of `T₁` in `i` and the diagonal exchange of `T₁'` in `i` differ by the transposition of `i` and
`k`; and one of these two diagonal exchanges is a step. -/
def IsPentagonMove [DecidableEq ι] (D : Combing G p' cusp' ι) (T T' : IdealTriangulation G p cusp ι)
    (i : ι) : Prop :=
  ∃ (k : ι) (T₁ T₁' P : IdealTriangulation G p cusp ι) (p₁ p₂ p₃ p₄ p₅ : C), k ≠ i ∧
    T.IsPentagonOf i k p₁ p₂ p₃ p₄ p₅ ∧ D.Step T T₁ ∧ D.Step T' T₁' ∧ T.IsFlip T₁ k ∧
    T'.IsFlip T₁' k ∧ T₁.IsFlip P i ∧ T₁'.IsFlip (P.reindex (Equiv.swap i k)) i ∧
    (D.Step T₁' (P.reindex (Equiv.swap i k)) ∨ D.Step T₁ P)

/-- If the near side `x u` of the first triangle `x u v` of `T` is a lift of the exchanged edge,
then `T` is the step of the diagonal exchange `T'`. -/
theorem step_of_near_left (hf : T.IsFlip T' i) (hj' : D.IsStage T' j) {u v : C}
    (hft : T.IsFirstTriangle (D.src j) (D.tgt j) u v)
    (hxu : T.label s(D.src j, u) = some i) : D.Step T' T := by
  obtain ⟨h1, h2, e1, e2, e3⟩ := hft
  obtain ⟨v₁, z, hq, hq', hl⟩ := hf.exists_isLiftedSquare hxu
  obtain ⟨-, f2⟩ := hq.sbtw_faces
  have e3' : T.IsEdge s(v, D.src j) := by rwa [Sym2.eq_swap]
  have huvx : sbtw u v (D.src j) := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
    have b1 := hbot u
    have b2 := hbot v
    have b3 := hbot (D.tgt j)
    simp only [hL] at *
    grind
  have hv : v₁ = v := T.face_unique f2 huvx hq.2.2.2.2.2.1 hq.2.2.1 e1 e3'
  subst hv
  obtain ⟨g1, g2, e4, e5, e6, e7, e8⟩ := hq'
  refine ⟨j, z, v₁, i, hj', ⟨?_, h2, e8, e4, ?_⟩, ?_, hf.symm⟩
  · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
    have b1 := hbot u
    have b2 := hbot v₁
    have b3 := hbot (D.tgt j)
    have b4 := hbot z
    simp only [hL] at *
    grind
  · rwa [Sym2.eq_swap]
  · rw [Sym2.eq_swap]
    exact hl

/-- If the near side `x v` of the first triangle `x u v` of `T` is a lift of the exchanged edge,
then `T` is the step of the diagonal exchange `T'`. -/
theorem step_of_near_right (hf : T.IsFlip T' i) (hj' : D.IsStage T' j) {u v : C}
    (hft : T.IsFirstTriangle (D.src j) (D.tgt j) u v)
    (hxv : T.label s(D.src j, v) = some i) : D.Step T' T := by
  obtain ⟨h1, h2, e1, e2, e3⟩ := hft
  obtain ⟨z, v₃, hq, hq', hl⟩ := hf.exists_isLiftedSquare hxv
  obtain ⟨f1, -⟩ := hq.sbtw_faces
  have hxuv : sbtw (D.src j) u v := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
    have b1 := hbot u
    have b2 := hbot v
    have b3 := hbot (D.tgt j)
    simp only [hL] at *
    grind
  have hu : v₃ = u := T.face_unique f1 hxuv hq.2.2.2.1 hq.2.2.2.2.1 e2 e1
  subst hu
  obtain ⟨g1, g2, e4, e5, e6, e7, e8⟩ := hq'
  refine ⟨j, v₃, z, i, hj', ⟨h1, ?_, e8, e4, ?_⟩, ?_, hf.symm⟩
  · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
    have b1 := hbot v₃
    have b2 := hbot v
    have b3 := hbot (D.tgt j)
    have b4 := hbot z
    simp only [hL] at *
    grind
  · rwa [Sym2.eq_swap]
  · rw [Sym2.eq_swap]
    exact hl

/-- The pentagon case, when the far side `u w` of the square `x u w v` around the first crossed
edge `u v` is a lift of the exchanged edge `i`. -/
theorem pentagon_left [DecidableEq ι] (hf : T.IsFlip T' i) (hki : k ≠ i) (hj : D.IsStage T j)
    (hj' : D.IsStage T' j) {u v w : C}
    (hft : T.IsFirstTriangle (D.src j) (D.tgt j) u v) (hk : T.label s(u, v) = some k)
    (hq : T.IsLiftedSquare (D.src j) u w v)
    (hy : sbtw u (D.tgt j) w ∨ D.tgt j = w ∨ sbtw w (D.tgt j) v)
    (hxu : T.label s(D.src j, u) ≠ some i) (hxv : T.label s(D.src j, v) ≠ some i)
    (huw : T.label s(u, w) = some i) (h₁ : T.IsFlip T₁ k) (h₁' : T'.IsFlip T₁' k) :
    ∃ (P : IdealTriangulation G p cusp ι) (p₁ p₂ p₃ p₄ p₅ : C), T.IsPentagonOf i k p₁ p₂ p₃ p₄ p₅ ∧
      T₁.IsFlip P i ∧ T₁'.IsFlip (P.reindex (Equiv.swap i k)) i ∧
      (D.Step T₁' (P.reindex (Equiv.swap i k)) ∨ D.Step T₁ P) := by
  have hik : i ≠ k := Ne.symm hki
  obtain ⟨hxuy, hyvx, e_uv, e_xu, e_xv⟩ := id hft
  -- the square around `u w`
  obtain ⟨v₁, w', hqi, hqi', hl⟩ := hf.exists_isLiftedSquare huw
  have hv : v = v₁ := by
    obtain ⟨-, f2⟩ := hqi.sbtw_faces
    obtain ⟨f1, -⟩ := hq.sbtw_faces
    have e_vu : T.IsEdge s(v, u) := by rwa [Sym2.eq_swap]
    exact (T.face_unique f2 f1.cyclic_left hqi.2.2.2.2.2.1 hqi.2.2.1 hq.2.2.2.2.1 e_vu).symm
  subst hv
  -- the indices of the sides
  obtain ⟨k1, k2, k3, k4⟩ := h₁.label_side_ne hq hk
  obtain ⟨i1, i2, i3, i4⟩ := hf.label_side_ne hqi huw
  obtain ⟨o1, o2, -, e_uw', e_w'w, -, e_uw⟩ := id hqi
  obtain ⟨q1, q2, -, -, e_wv, e_vx, -⟩ := id hq
  have e_wu : T.IsEdge s(w, u) := by rwa [Sym2.eq_swap]
  -- the cyclic order of the five cusps
  have ord : sbtw (D.src j) u w' ∧ sbtw w' v (D.src j) ∧ sbtw w' w (D.src j) ∧
      sbtw (D.src j) w' w ∧ sbtw u w' w ∧ sbtw u w v ∧ sbtw u v (D.src j) ∧ sbtw w' w u := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
    have b1 := hbot u
    have b2 := hbot v
    have b3 := hbot w
    have b4 := hbot w'
    simp only [hL] at q1 q2 o1 o2 ⊢
    grind
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := ord
  -- the sides of the third face are not lifts of `k`
  have k5 : T.label s(w', w) ≠ some k := by
    intro h
    obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := hq.exists_smul_face hk r8 h e_wu e_uw'
    · apply hxv
      have h3 : T.label s(g • v, g • D.src j) = some i := by
        rw [g2, g3]
        exact huw ▸ congrArg T.label Sym2.eq_swap
      rw [T.label_smul_mk, Sym2.eq_swap] at h3
      exact h3
    · exact e_uw.ne (eq_of_smul_eq_of_smul_eq g2 g3)
  have k6 : T.label s(u, w') ≠ some k := by
    intro h
    obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := hq.exists_smul_face hk r5 h e_w'w e_wu
    · apply hxu
      have h3 : T.label s(g • D.src j, g • u) = some i := by
        rw [g1, g3]
        exact huw ▸ congrArg T.label Sym2.eq_swap
      rwa [T.label_smul_mk] at h3
    · apply i3
      have h3 : T.label s(g • u, g • w) = some i := by rw [T.label_smul_mk]; exact huw
      rwa [g2, g3] at h3
  -- the pentagon
  have hpent : T.IsPentagonOf i k u w' w v (D.src j) := by
    refine ⟨⟨r5, r6, r7, e_uw', e_w'w, e_wv, e_vx, e_xu, e_uw, e_uv⟩, Or.inl ⟨huw, hk⟩, ?_⟩
    rintro l (rfl | rfl)
    · exact ⟨i2, i3, i4, fun h => hxv (by rw [Sym2.eq_swap]; exact h), hxu⟩
    · exact ⟨k6, k5, k3, k4, k1⟩
  -- the edges of the other triangulations
  have hk' : T'.label s(u, v) = some k := (hf.2 _ k hki).mp hk
  have e'_xu : T'.IsEdge s(D.src j, u) := hf.isEdge_of_label_ne e_xu hxu
  have e'_vx : T'.IsEdge s(v, D.src j) :=
    hf.isEdge_of_label_ne e_vx (fun h => hxv (by rw [Sym2.eq_swap]; exact h))
  have e'_w'v : T'.IsEdge s(w', v) := by
    rw [Sym2.eq_swap]
    exact T'.isEdge_of_label_eq_some hl
  have hq' : T'.IsLiftedSquare (D.src j) u w' v :=
    ⟨r1, r2, e'_xu, hqi'.2.2.1, e'_w'v, e'_vx, T'.isEdge_of_label_eq_some hk'⟩
  have d1 : T₁.label s(D.src j, w) = some k := h₁.label_diagonal hq hk
  have d1' : T₁'.label s(D.src j, w') = some k := h₁'.label_diagonal hq' hk'
  have l1 : T₁.label s(u, w) = some i := (h₁.2 _ i hik).mp huw
  have l1' : T₁'.label s(v, w') = some i := (h₁'.2 _ i hik).mp hl
  rcases hy with hy | hy
  · -- the end of the geodesic lies behind `u w`: the diagonal exchange of `T₁` is a step
    have hyw : sbtw (D.tgt j) w (D.src j) := by
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
      have b1 := hbot u
      have b2 := hbot v
      have b3 := hbot w
      have b4 := hbot (D.tgt j)
      simp only [hL] at q1 q2 hxuy hyvx hy ⊢
      grind
    have hm : D.Missing T₁ j := fun he =>
      he.not_crosses (T₁.isEdge_of_label_eq_some l1) (crosses_iff.mpr (Or.inl ⟨hxuy, hyw⟩))
    have hst : D.IsStage T₁ j := hj.of_isFlip h₁ hk hft.crosses hm
    obtain ⟨P, hP⟩ := D.exists_step T₁ ⟨j, hm⟩
    have e1_xu : T₁.IsEdge s(D.src j, u) := h₁.isEdge_of_label_ne e_xu k1
    have e1_xw : T₁.IsEdge s(D.src j, w) := T₁.isEdge_of_label_eq_some d1
    have hft₁ : T₁.IsFirstTriangle (D.src j) (D.tgt j) u w :=
      ⟨hxuy, hyw, T₁.isEdge_of_label_eq_some l1, e1_xu, e1_xw⟩
    have hPf : T₁.IsFlip P i := hP.isFlip hst hft₁ l1
    have hq₁ : T₁.IsLiftedSquare (D.src j) u w' w :=
      ⟨r1, r3, e1_xu, h₁.isEdge_of_label_ne e_uw' k6, h₁.isEdge_of_label_ne e_w'w k5,
        by rw [Sym2.eq_swap]; exact e1_xw, T₁.isEdge_of_label_eq_some l1⟩
    have d2 : P.label s(D.src j, w') = some i := hPf.label_diagonal hq₁ l1
    have d3 : P.label s(D.src j, w) = some k := (hPf.2 _ k hki).mp d1
    have hne : P.label s(v, w') ≠ some k := by
      intro h
      refine (P.isEdge_of_label_eq_some d3).not_crosses (P.isEdge_of_label_eq_some h) ?_
      exact crosses_iff.mpr (Or.inr ⟨r4, q2⟩)
    exact ⟨P, u, w', w, v, D.src j, hpent, hPf,
      isFlip_reindex_swap hf h₁ h₁' hki hPf d2 d1' l1' hne, Or.inr hP⟩
  · -- the end of the geodesic is `w` or lies behind `w v`: the diagonal exchange of `T₁'` is
    -- a step
    have hyw : sbtw (D.src j) w' (D.tgt j) := by
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
      have b1 := hbot u
      have b2 := hbot v
      have b3 := hbot w
      have b4 := hbot (D.tgt j)
      have b5 := hbot w'
      rcases hy with rfl | hy
      · exact r4
      · simp only [hL] at q1 q2 hxuy hyvx hy r1 r2 r3 r4 ⊢
        grind
    have e1'_w'v : T₁'.IsEdge s(w', v) := by
      rw [Sym2.eq_swap]
      exact T₁'.isEdge_of_label_eq_some l1'
    have hm : D.Missing T₁' j := fun he =>
      he.not_crosses e1'_w'v (crosses_iff.mpr (Or.inl ⟨hyw, hyvx⟩))
    have hst : D.IsStage T₁' j := hj'.of_isFlip h₁' hk' hft.crosses hm
    obtain ⟨P', hP'⟩ := D.exists_step T₁' ⟨j, hm⟩
    have e1'_xw' : T₁'.IsEdge s(D.src j, w') := T₁'.isEdge_of_label_eq_some d1'
    have k4' : T'.label s(v, D.src j) ≠ some k := fun h => k4 ((hf.2 _ k hki).mpr h)
    have e1'_vx : T₁'.IsEdge s(v, D.src j) := h₁'.isEdge_of_label_ne e'_vx k4'
    have hft₁ : T₁'.IsFirstTriangle (D.src j) (D.tgt j) w' v :=
      ⟨hyw, hyvx, e1'_w'v, e1'_xw', by rw [Sym2.eq_swap]; exact e1'_vx⟩
    have l2' : T₁'.label s(w', v) = some i := by rw [Sym2.eq_swap]; exact l1'
    have hPf : T₁'.IsFlip P' i := hP'.isFlip hst hft₁ l2'
    have e'_w'w : T'.IsEdge s(w', w) := hf.isEdge_of_label_ne e_w'w i3
    have e'_wv : T'.IsEdge s(w, v) := hf.isEdge_of_label_ne e_wv i4
    have k5' : T'.label s(w', w) ≠ some k := fun h => k5 ((hf.2 _ k hki).mpr h)
    have k3' : T'.label s(w, v) ≠ some k := fun h => k3 ((hf.2 _ k hki).mpr h)
    have hq₁ : T₁'.IsLiftedSquare (D.src j) w' w v :=
      ⟨r4, q2, e1'_xw', h₁'.isEdge_of_label_ne e'_w'w k5', h₁'.isEdge_of_label_ne e'_wv k3',
        e1'_vx, e1'_w'v⟩
    have d2 : P'.label s(D.src j, w) = some i := hPf.label_diagonal hq₁ l2'
    have d3 : P'.label s(D.src j, w') = some k := (hPf.2 _ k hki).mp d1'
    have hne : P'.label s(u, w) ≠ some k := by
      intro h
      refine (P'.isEdge_of_label_eq_some d3).not_crosses (P'.isEdge_of_label_eq_some h) ?_
      exact crosses_iff.mpr (Or.inl ⟨r1, r3⟩)
    have hfl := isFlip_reindex_swap hf.symm h₁' h₁ hki hPf d2 d1 l1 hne
    have hPP : (P'.reindex (Equiv.swap i k)).reindex (Equiv.swap i k) = P' := by
      rw [reindex_reindex, Equiv.swap_mul_self, reindex_one]
    refine ⟨P'.reindex (Equiv.swap i k), u, w', w, v, D.src j, hpent, hfl, ?_, Or.inl ?_⟩
    · rw [hPP]
      exact hPf
    · rw [hPP]
      exact hP'

/-- The pentagon case, when the far side `w v` of the square `x u w v` around the first crossed
edge `u v` is a lift of the exchanged edge `i`. -/
theorem pentagon_right [DecidableEq ι] (hf : T.IsFlip T' i) (hki : k ≠ i) (hj : D.IsStage T j)
    (hj' : D.IsStage T' j) {u v w : C}
    (hft : T.IsFirstTriangle (D.src j) (D.tgt j) u v) (hk : T.label s(u, v) = some k)
    (hq : T.IsLiftedSquare (D.src j) u w v)
    (hy : sbtw u (D.tgt j) w ∨ D.tgt j = w ∨ sbtw w (D.tgt j) v)
    (hxu : T.label s(D.src j, u) ≠ some i) (hxv : T.label s(D.src j, v) ≠ some i)
    (hwv : T.label s(w, v) = some i) (h₁ : T.IsFlip T₁ k) (h₁' : T'.IsFlip T₁' k) :
    ∃ (P : IdealTriangulation G p cusp ι) (p₁ p₂ p₃ p₄ p₅ : C), T.IsPentagonOf i k p₁ p₂ p₃ p₄ p₅ ∧
      T₁.IsFlip P i ∧ T₁'.IsFlip (P.reindex (Equiv.swap i k)) i ∧
      (D.Step T₁' (P.reindex (Equiv.swap i k)) ∨ D.Step T₁ P) := by
  have hik : i ≠ k := Ne.symm hki
  obtain ⟨hxuy, hyvx, e_uv, e_xu, e_xv⟩ := id hft
  have e_vu : T.IsEdge s(v, u) := by rwa [Sym2.eq_swap]
  have hvx : T.label s(v, D.src j) ≠ some i := fun h => hxv (by rw [Sym2.eq_swap]; exact h)
  -- the square around `w v`
  obtain ⟨u₁, w', hqi, hqi', hl⟩ := hf.exists_isLiftedSquare hwv
  have hu : u = u₁ := by
    obtain ⟨-, f2⟩ := hqi.sbtw_faces
    obtain ⟨f1, -⟩ := hq.sbtw_faces
    exact (T.face_unique f2 f1.cyclic_right hqi.2.2.2.2.2.1 hqi.2.2.1 e_vu hq.2.2.2.1).symm
  subst hu
  -- the indices of the sides
  obtain ⟨k1, k2, k3, k4⟩ := h₁.label_side_ne hq hk
  obtain ⟨i1, i2, i3, i4⟩ := hf.label_side_ne hqi hwv
  obtain ⟨o1, o2, e_uw, e_ww', e_w'v, -, e_wv⟩ := id hqi
  obtain ⟨q1, q2, -, -, -, e_vx, -⟩ := id hq
  have e_vw : T.IsEdge s(v, w) := by rwa [Sym2.eq_swap]
  have hvw : T.label s(v, w) = some i := by rw [Sym2.eq_swap]; exact hwv
  -- the cyclic order of the five cusps
  have ord : sbtw (D.src j) u w' ∧ sbtw w' v (D.src j) ∧ sbtw (D.src j) w w' ∧
      sbtw w w' (D.src j) ∧ sbtw v (D.src j) u ∧ sbtw v u w ∧ sbtw v w w' ∧ sbtw w w' v ∧
      sbtw w' v w := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
    have b1 := hbot u
    have b2 := hbot v
    have b3 := hbot w
    have b4 := hbot w'
    simp only [hL] at q1 q2 o1 o2 ⊢
    grind
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := ord
  -- the sides of the third face are not lifts of `k`
  have k5 : T.label s(w, w') ≠ some k := by
    intro h
    obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := hq.exists_smul_face hk r8 h e_w'v e_vw
    · apply hxu
      have h3 : T.label s(g • D.src j, g • u) = some i := by
        rw [g1, g3]
        exact hvw
      rwa [T.label_smul_mk] at h3
    · exact e_vw.ne (eq_of_smul_eq_of_smul_eq g1 g3)
  have k6 : T.label s(w', v) ≠ some k := by
    intro h
    obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := hq.exists_smul_face hk r9 h e_vw e_ww'
    · apply hvx
      have h3 : T.label s(g • v, g • D.src j) = some i := by
        rw [g2, g3]
        exact hvw
      rwa [T.label_smul_mk] at h3
    · apply i2
      have h3 : T.label s(g • w, g • v) = some i := by rw [T.label_smul_mk]; exact hwv
      rwa [g1, g3] at h3
  -- the pentagon
  have hpent : T.IsPentagonOf i k v (D.src j) u w w' := by
    refine ⟨⟨r5, r6, r7, e_vx, e_xu, e_uw, e_ww', e_w'v, e_vu, e_vw⟩, Or.inr ⟨?_, hvw⟩, ?_⟩
    · rw [Sym2.eq_swap]
      exact hk
    · rintro l (rfl | rfl)
      · exact ⟨hvx, hxu, i1, i2, i3⟩
      · exact ⟨k4, k1, k2, k5, k6⟩
  -- the edges of the other triangulations
  have hk' : T'.label s(u, v) = some k := (hf.2 _ k hki).mp hk
  have e'_xu : T'.IsEdge s(D.src j, u) := hf.isEdge_of_label_ne e_xu hxu
  have e'_vx : T'.IsEdge s(v, D.src j) := hf.isEdge_of_label_ne e_vx hvx
  have e'_uw' : T'.IsEdge s(u, w') := T'.isEdge_of_label_eq_some hl
  have hq' : T'.IsLiftedSquare (D.src j) u w' v :=
    ⟨r1, r2, e'_xu, e'_uw', hqi'.2.2.2.1, e'_vx, T'.isEdge_of_label_eq_some hk'⟩
  have d1 : T₁.label s(D.src j, w) = some k := h₁.label_diagonal hq hk
  have d1' : T₁'.label s(D.src j, w') = some k := h₁'.label_diagonal hq' hk'
  have l1 : T₁.label s(w, v) = some i := (h₁.2 _ i hik).mp hwv
  have l1' : T₁'.label s(u, w') = some i := (h₁'.2 _ i hik).mp hl
  have hy' : sbtw w (D.tgt j) v ∨ (sbtw u (D.tgt j) w ∨ D.tgt j = w) := by
    rcases hy with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  rcases hy' with hy | hy
  · -- the end of the geodesic lies behind `w v`: the diagonal exchange of `T₁` is a step
    have hyw : sbtw (D.src j) w (D.tgt j) := by
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
      have b1 := hbot u
      have b2 := hbot v
      have b3 := hbot w
      have b4 := hbot (D.tgt j)
      simp only [hL] at q1 q2 hxuy hyvx hy ⊢
      grind
    have hm : D.Missing T₁ j := fun he =>
      he.not_crosses (T₁.isEdge_of_label_eq_some l1) (crosses_iff.mpr (Or.inl ⟨hyw, hyvx⟩))
    have hst : D.IsStage T₁ j := hj.of_isFlip h₁ hk hft.crosses hm
    obtain ⟨P, hP⟩ := D.exists_step T₁ ⟨j, hm⟩
    have e1_vx : T₁.IsEdge s(v, D.src j) := h₁.isEdge_of_label_ne e_vx k4
    have e1_xw : T₁.IsEdge s(D.src j, w) := T₁.isEdge_of_label_eq_some d1
    have hft₁ : T₁.IsFirstTriangle (D.src j) (D.tgt j) w v :=
      ⟨hyw, hyvx, T₁.isEdge_of_label_eq_some l1, e1_xw, by rw [Sym2.eq_swap]; exact e1_vx⟩
    have hPf : T₁.IsFlip P i := hP.isFlip hst hft₁ l1
    have hq₁ : T₁.IsLiftedSquare (D.src j) w w' v :=
      ⟨r3, r2, e1_xw, h₁.isEdge_of_label_ne e_ww' k5, h₁.isEdge_of_label_ne e_w'v k6,
        e1_vx, T₁.isEdge_of_label_eq_some l1⟩
    have d2 : P.label s(D.src j, w') = some i := hPf.label_diagonal hq₁ l1
    have d3 : P.label s(D.src j, w) = some k := (hPf.2 _ k hki).mp d1
    have hne : P.label s(u, w') ≠ some k := by
      intro h
      refine (P.isEdge_of_label_eq_some d3).not_crosses (P.isEdge_of_label_eq_some h) ?_
      exact crosses_iff.mpr (Or.inl ⟨q1, r4⟩)
    exact ⟨P, v, D.src j, u, w, w', hpent, hPf,
      isFlip_reindex_swap hf h₁ h₁' hki hPf d2 d1' l1' hne, Or.inr hP⟩
  · -- the end of the geodesic is `w` or lies behind `u w`: the diagonal exchange of `T₁'` is
    -- a step
    have hyw : sbtw (D.tgt j) w' (D.src j) := by
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.src j)
      have b1 := hbot u
      have b2 := hbot v
      have b3 := hbot w
      have b4 := hbot (D.tgt j)
      have b5 := hbot w'
      rcases hy with hy | rfl
      · simp only [hL] at q1 q2 hxuy hyvx hy r1 r2 r3 r4 ⊢
        grind
      · exact r4
    have e1'_uw' : T₁'.IsEdge s(u, w') := T₁'.isEdge_of_label_eq_some l1'
    have hm : D.Missing T₁' j := fun he =>
      he.not_crosses e1'_uw' (crosses_iff.mpr (Or.inl ⟨hxuy, hyw⟩))
    have hst : D.IsStage T₁' j := hj'.of_isFlip h₁' hk' hft.crosses hm
    obtain ⟨P', hP'⟩ := D.exists_step T₁' ⟨j, hm⟩
    have e1'_xw' : T₁'.IsEdge s(D.src j, w') := T₁'.isEdge_of_label_eq_some d1'
    have k1' : T'.label s(D.src j, u) ≠ some k := fun h => k1 ((hf.2 _ k hki).mpr h)
    have e1'_xu : T₁'.IsEdge s(D.src j, u) := h₁'.isEdge_of_label_ne e'_xu k1'
    have hft₁ : T₁'.IsFirstTriangle (D.src j) (D.tgt j) u w' :=
      ⟨hxuy, hyw, e1'_uw', e1'_xu, e1'_xw'⟩
    have hPf : T₁'.IsFlip P' i := hP'.isFlip hst hft₁ l1'
    have e'_uw : T'.IsEdge s(u, w) := hf.isEdge_of_label_ne e_uw i1
    have e'_ww' : T'.IsEdge s(w, w') := hf.isEdge_of_label_ne e_ww' i2
    have k2' : T'.label s(u, w) ≠ some k := fun h => k2 ((hf.2 _ k hki).mpr h)
    have k5' : T'.label s(w, w') ≠ some k := fun h => k5 ((hf.2 _ k hki).mpr h)
    have hq₁ : T₁'.IsLiftedSquare (D.src j) u w w' :=
      ⟨q1, r4, e1'_xu, h₁'.isEdge_of_label_ne e'_uw k2', h₁'.isEdge_of_label_ne e'_ww' k5',
        by rw [Sym2.eq_swap]; exact e1'_xw', e1'_uw'⟩
    have d2 : P'.label s(D.src j, w) = some i := hPf.label_diagonal hq₁ l1'
    have d3 : P'.label s(D.src j, w') = some k := (hPf.2 _ k hki).mp d1'
    have hne : P'.label s(w, v) ≠ some k := by
      intro h
      refine (P'.isEdge_of_label_eq_some d3).not_crosses (P'.isEdge_of_label_eq_some h) ?_
      exact crosses_iff.mpr (Or.inl ⟨r3, r2⟩)
    have hfl := isFlip_reindex_swap hf.symm h₁' h₁ hki hPf d2 d1 l1 hne
    have hPP : (P'.reindex (Equiv.swap i k)).reindex (Equiv.swap i k) = P' := by
      rw [reindex_reindex, Equiv.swap_mul_self, reindex_one]
    refine ⟨P'.reindex (Equiv.swap i k), v, D.src j, u, w, w', hpent, hfl, ?_, Or.inl ?_⟩
    · rw [hPP]
      exact hPf
    · rw [hPP]
      exact hP'

/-- Local confluence of the combing. Two triangulations that differ by a diagonal exchange are
one the step of the other, or form with their steps a square, or form with their steps a
pentagon. -/
theorem local_confluence [DecidableEq ι] (hf : T.IsFlip T' i) :
    D.Step T T' ∨ D.Step T' T ∨ D.IsSquareMove T T' i ∨ D.IsPentagonMove T T' i := by
  by_cases hT : ∃ j, D.Missing T j
  swap
  · -- `T` has all the edges of the base
    have hT0 : ∀ j, ¬ D.Missing T j := fun j hj => hT ⟨j, hj⟩
    obtain ⟨j', hj'⟩ := exists_isStage (exists_missing_of_isFlip hf hT0)
    exact Or.inr (Or.inl (step_of_not_missing hf.symm hj' (hT0 j')))
  obtain ⟨j, hj⟩ := exists_isStage hT
  by_cases hm : D.Missing T' j
  swap
  · exact Or.inl (step_of_not_missing hf hj hm)
  by_cases hj' : D.IsStage T' j
  swap
  · -- the first missing edge of `T'` comes earlier, and is an edge of `T`
    obtain ⟨j', hj'2⟩ := exists_isStage ⟨j, hm⟩
    have hlt : D.rank j' < D.rank j := by
      by_contra hge
      exact hj' ⟨hm, fun l hl => hj'2.2 l (lt_of_lt_of_le hl (not_lt.mp hge))⟩
    exact Or.inr (Or.inl (step_of_not_missing hf.symm hj'2 (hj.2 j' hlt)))
  -- the two triangulations have the same first missing edge
  obtain ⟨u, v, hft⟩ := T.exists_isFirstTriangle (D.src_ne_tgt j) hj.1
  obtain ⟨k, hk⟩ := T.isEdge_iff_exists.mp hft.2.2.1
  by_cases hki : k = i
  · subst hki
    exact Or.inl ⟨j, u, v, k, hj, hft, hk, hf⟩
  by_cases hxu : T.label s(D.src j, u) = some i
  · exact Or.inr (Or.inl (step_of_near_left hf hj' hft hxu))
  by_cases hxv : T.label s(D.src j, v) = some i
  · exact Or.inr (Or.inl (step_of_near_right hf hj' hft hxv))
  have hk_ne : T.label s(u, v) ≠ some i := by
    rw [hk]
    exact fun h => hki (Option.some.inj h)
  have hft' : T'.IsFirstTriangle (D.src j) (D.tgt j) u v := hft.of_isFlip hf hk_ne hxu hxv
  have hk' : T'.label s(u, v) = some k := (hf.2 _ k hki).mp hk
  obtain ⟨T₁, hs₁⟩ := D.exists_step T hT
  obtain ⟨T₁', hs₁'⟩ := D.exists_step T' ⟨j, hm⟩
  have h₁ : T.IsFlip T₁ k := hs₁.isFlip hj hft hk
  have h₁' : T'.IsFlip T₁' k := hs₁'.isFlip hj' hft' hk'
  obtain ⟨w, hq, hy⟩ := hft.exists_isLiftedSquare
  by_cases huw : T.label s(u, w) = some i
  · obtain ⟨P, p₁, p₂, p₃, p₄, p₅, hp, hP, hP', hstep⟩ :=
      pentagon_left hf hki hj hj' hft hk hq hy hxu hxv huw h₁ h₁'
    exact Or.inr (Or.inr (Or.inr
      ⟨k, T₁, T₁', P, p₁, p₂, p₃, p₄, p₅, hki, hp, hs₁, hs₁', h₁, h₁', hP, hP', hstep⟩))
  by_cases hwv : T.label s(w, v) = some i
  · obtain ⟨P, p₁, p₂, p₃, p₄, p₅, hp, hP, hP', hstep⟩ :=
      pentagon_right hf hki hj hj' hft hk hq hy hxu hxv hwv h₁ h₁'
    exact Or.inr (Or.inr (Or.inr
      ⟨k, T₁, T₁', P, p₁, p₂, p₃, p₄, p₅, hki, hp, hs₁, hs₁', h₁, h₁', hP, hP', hstep⟩))
  · -- the exchanged edge is distant from the first crossed edge
    have hvx : T.label s(v, D.src j) ≠ some i := fun h => hxv (by rw [Sym2.eq_swap]; exact h)
    have hdist : T.Distant i k := hq.distant hk hxu huw hwv hvx
    have hq' : T'.IsLiftedSquare (D.src j) u w v := by
      obtain ⟨q1, q2, e1, e2, e3, e4, e5⟩ := hq
      exact ⟨q1, q2, hf.isEdge_of_label_ne e1 hxu, hf.isEdge_of_label_ne e2 huw,
        hf.isEdge_of_label_ne e3 hwv, hf.isEdge_of_label_ne e4 hvx,
        hf.isEdge_of_label_ne e5 hk_ne⟩
    have d1 := h₁.label_diagonal hq hk
    have d1' := h₁'.label_diagonal hq' hk'
    exact Or.inr (Or.inr (Or.inl
      ⟨k, T₁, T₁', hki, hdist, hs₁, hs₁', h₁, h₁', isFlip_of_square hf h₁ h₁' hki d1 d1'⟩))

end Combing

end IdealTriangulation

end FareySet
