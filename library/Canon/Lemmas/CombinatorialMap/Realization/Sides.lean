/-
Points of the surface of a combinatorial map over the sides of its faces.
-/
import Canon.Lemmas.CombinatorialMap.Realization.Surface
import Canon.Lemmas.Tangle.EndTurn

/-!
# Polar coordinates of the faces of a combinatorial map

The closed face of the surface of a combinatorial map is a cone over its sides. A point of it is
given by a side, a part of this side and the height over it, and the points of two faces that are
equal in the surface are found from the vertices and the edges.

## Main definitions and results

* `CombinatorialMapB.sideDart`, `CombinatorialMapB.sidePart`: the side below a triangle, and the
  part of it below a point of the triangle.
* `CombinatorialMapB.mk_eq_of_sidePart`, `CombinatorialMapB.mk_eq_of_face`,
  `CombinatorialMapB.mk_eq_of_vert`: points with the same coordinates are equal.
-/

open Set

namespace CombinatorialMapB

/-- The part of the edge below a point of a triangle, from the vertex. -/
noncomputable def edgePart (t : stdSimplex ℝ (Fin 3)) : ℝ :=
  t.1 1 / (2 * (t.1 0 + t.1 1))

theorem edgePart_mem (t : stdSimplex ℝ (Fin 3)) : edgePart t ∈ Icc (0 : ℝ) (1 / 2) := by
  have h0 := t.2.1 0
  have h1 := t.2.1 1
  refine ⟨div_nonneg h1 (by positivity), ?_⟩
  rcases (add_nonneg h0 h1).eq_or_lt with h | h
  · rw [edgePart, ← h]
    norm_num
  · rw [edgePart, div_le_div_iff₀ (by positivity) two_pos]
    linarith

theorem coord_add (t : stdSimplex ℝ (Fin 3)) : t.1 0 + t.1 1 = 1 - t.1 2 := by
  have : t.1 0 + t.1 1 + t.1 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact t.2.2
  linarith

theorem coord_two_mem (t : stdSimplex ℝ (Fin 3)) : t.1 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨t.2.1 2, by linarith [coord_add t, t.2.1 0, t.2.1 1]⟩

theorem coord_one_eq_zero {t : stdSimplex ℝ (Fin 3)} (h : edgePart t = 0) : t.1 1 = 0 := by
  rw [edgePart, div_eq_zero_iff] at h
  rcases h with h | h
  · exact h
  · linarith [t.2.1 0, t.2.1 1]

theorem coord_zero_eq_zero {t : stdSimplex ℝ (Fin 3)} (h : edgePart t = 1 / 2) : t.1 0 = 0 := by
  have hne : 2 * (t.1 0 + t.1 1) ≠ 0 := fun h0 => by
    rw [edgePart, h0, div_zero] at h
    norm_num at h
  rw [edgePart, div_eq_iff hne] at h
  linarith

/-- A point of a triangle is given by its height and by the part of the edge below it. -/
theorem eq_of_edgePart {t t' : stdSimplex ℝ (Fin 3)} (h : edgePart t = edgePart t')
    (h2 : t.1 2 = t'.1 2) (h1 : t.1 2 ≠ 1) : t = t' := by
  have h3 : t.1 1 = t'.1 1 := by
    rw [edgePart, edgePart, coord_add, coord_add, ← h2] at h
    exact (div_left_inj' (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1.symm))).1 h
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · change t.1 0 = t'.1 0
    linarith [coord_add t, coord_add t']
  · exact h3
  · exact h2

variable {D V E F : Type*}

/-- The part of the side of the face of a triangle below a point of it. -/
noncomputable def sidePart (x : D × Bool) (t : stdSimplex ℝ (Fin 3)) : ℝ :=
  if x.2 then edgePart t else 1 - edgePart t

theorem sidePart_mem (x : D × Bool) (t : stdSimplex ℝ (Fin 3)) : sidePart x t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := edgePart_mem t
  obtain ⟨d, _ | _⟩ := x
  · exact ⟨show 0 ≤ 1 - edgePart t by linarith, show 1 - edgePart t ≤ 1 by linarith⟩
  · exact ⟨h0, show edgePart t ≤ 1 by linarith⟩

theorem sidePart_eq_one {x : D × Bool} {t : stdSimplex ℝ (Fin 3)} (h : sidePart x t = 1) :
    x.2 = false ∧ t.1 1 = 0 := by
  obtain ⟨d, _ | _⟩ := x
  · exact ⟨rfl, coord_one_eq_zero (sub_eq_self.1 h)⟩
  · have h1 : edgePart t = 1 := h
    linarith [(edgePart_mem t).2]

theorem sidePart_eq_zero {x : D × Bool} {t : stdSimplex ℝ (Fin 3)} (h : sidePart x t = 0) :
    x.2 = true ∧ t.1 1 = 0 := by
  obtain ⟨d, _ | _⟩ := x
  · have h1 : 1 - edgePart t = 0 := h
    linarith [(edgePart_mem t).2]
  · exact ⟨rfl, coord_one_eq_zero h⟩

variable [Finite D] {M : CombinatorialMapB D V E F}

/-- The side of the face of a triangle on which it stands. -/
def sideDart (M : CombinatorialMapB D V E F) (x : D × Bool) : D :=
  if x.2 then x.1 else M.flip x.1

theorem face_sideDart (x : D × Bool) : M.face (sideDart M x) = M.flagFace x := by
  obtain ⟨d, _ | _⟩ := x <;> rfl

/-- A triangle over a given part of a side, and a point of it with given height. -/
theorem exists_sidePart_eq (M : CombinatorialMapB D V E F) (d : D) {u r : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ (x : D × Bool) (t : stdSimplex ℝ (Fin 3)), sideDart M x = d ∧ t.1 2 = r ∧
      (r ≠ 1 → sidePart x t = u) := by
  have key (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) :
      ∃ t : stdSimplex ℝ (Fin 3), t.1 2 = r ∧ (r ≠ 1 → edgePart t = v) := by
    refine ⟨⟨![(1 - r) * (1 - 2 * v), (1 - r) * (2 * v), r], fun i => ?_, ?_⟩, rfl, fun hr1 => ?_⟩
    · fin_cases i
      · exact mul_nonneg (sub_nonneg.2 hr.2) (by linarith)
      · exact mul_nonneg (sub_nonneg.2 hr.2) (by linarith)
      · exact hr.1
    · rw [Fin.sum_univ_three]
      change (1 - r) * (1 - 2 * v) + (1 - r) * (2 * v) + r = 1
      ring
    · change (1 - r) * (2 * v) / (2 * ((1 - r) * (1 - 2 * v) + (1 - r) * (2 * v))) = v
      have : 1 - r ≠ 0 := fun h => hr1 (by linarith)
      field_simp
      ring
  by_cases h : u ≤ 1 / 2
  · obtain ⟨t, h1, h2⟩ := key u hu.1 h
    exact ⟨(d, true), t, rfl, h1, h2⟩
  · obtain ⟨t, h1, h2⟩ := key (1 - u) (by linarith [hu.2]) (by linarith)
    refine ⟨(M.flip d, false), t, M.flip_flip d, h1, fun hr1 => ?_⟩
    change 1 - edgePart t = u
    rw [h2 hr1, sub_sub_cancel]

/-- Every point lies in a triangle where the part of the side below it is not the end. -/
theorem exists_mk_sidePart_lt (p : M.Realization) :
    ∃ x t, FlagSpace.mk M.flagChange x t = p ∧ sidePart x t < 1 := by
  obtain ⟨x, t, rfl⟩ := FlagSpace.exists_mk p
  rcases (sidePart_mem x t).2.lt_or_eq with h | h
  · exact ⟨x, t, rfl, h⟩
  · obtain ⟨h1, h2⟩ := sidePart_eq_one h
    refine ⟨M.flagChange 1 x, t, FlagSpace.mk_apply x h2, ?_⟩
    obtain ⟨d, b⟩ := x
    obtain rfl : b = false := h1
    exact (show edgePart t < 1 by linarith [(edgePart_mem t).2])

/-- On the same side, points of the same part and height are equal. -/
theorem mk_eq_of_sidePart {x y : D × Bool} {t t' : stdSimplex ℝ (Fin 3)}
    (he : sideDart M x = sideDart M y) (h : sidePart x t = sidePart y t') (h2 : t.1 2 = t'.1 2)
    (h1 : t.1 2 ≠ 1) : FlagSpace.mk M.flagChange x t = FlagSpace.mk M.flagChange y t' := by
  have key : ∀ {d e : D} {t t' : stdSimplex ℝ (Fin 3)}, d = M.flip e →
      edgePart t = 1 - edgePart t' → t.1 2 = t'.1 2 → t.1 2 ≠ 1 →
      FlagSpace.mk M.flagChange (d, true) t = FlagSpace.mk M.flagChange (e, false) t' := by
    intro d e t t' hde h h2 h1
    have h3 : edgePart t = 1 / 2 := by linarith [(edgePart_mem t).2, (edgePart_mem t').2]
    have h4 : t = t' := eq_of_edgePart (by linarith) h2 h1
    subst h4 hde
    exact FlagSpace.mk_apply (σ := M.flagChange) (i := 0) (e, false) (coord_zero_eq_zero h3)
  obtain ⟨d, b⟩ := x
  obtain ⟨e, b'⟩ := y
  cases b <;> cases b'
  · have hde : d = e := M.flip.injective he
    rw [hde, eq_of_edgePart (sub_right_injective h) h2 h1]
  · exact (key he.symm h.symm h2.symm (h2 ▸ h1)).symm
  · exact key he h h2 h1
  · have hde : d = e := he
    rw [hde, eq_of_edgePart h h2 h1]

/-- The points over a side and over the opposite side are the same. -/
theorem exists_mk_flip (x : D × Bool) {t : stdSimplex ℝ (Fin 3)} (h : t.1 2 = 0) :
    ∃ y, FlagSpace.mk M.flagChange y t = FlagSpace.mk M.flagChange x t ∧
      sideDart M y = M.flip (sideDart M x) ∧ sidePart y t = 1 - sidePart x t := by
  refine ⟨M.flagChange 2 x, FlagSpace.mk_apply x h, ?_⟩
  obtain ⟨d, _ | _⟩ := x
  · exact ⟨(M.flip_flip d).symm, (sub_sub_cancel _ _).symm⟩
  · exact ⟨rfl, rfl⟩

/-- The centre of a face is one point. -/
theorem mk_eq_of_face {x y : D × Bool} {t t' : stdSimplex ℝ (Fin 3)}
    (he : M.flagFace x = M.flagFace y) (h : t.1 2 = 1) (h' : t'.1 2 = 1) :
    FlagSpace.mk M.flagChange x t = FlagSpace.mk M.flagChange y t' := by
  have hs (t : stdSimplex ℝ (Fin 3)) (h : t.1 2 = 1) : t.1 0 = 0 ∧ t.1 1 = 0 := by
    constructor <;> linarith [t.2.1 0, t.2.1 1, coord_add t]
  obtain rfl : t = t' := Subtype.ext (funext fun i => by
    fin_cases i
    · exact (hs t h).1.trans (hs t' h').1.symm
    · exact (hs t h).2.trans (hs t' h').2.symm
    · exact h.trans h'.symm)
  obtain ⟨h0, h1⟩ := hs t h
  have key (x : D × Bool) : FlagSpace.mk M.flagChange (sideDart M x, true) t =
      FlagSpace.mk M.flagChange x t := by
    obtain ⟨d, _ | _⟩ := x
    · exact FlagSpace.mk_apply (d, false) h0
    · rfl
  rw [← key x, ← key y]
  rw [← face_sideDart, ← face_sideDart, M.face_eq_iff] at he
  refine he.apply_eq_of_invariant (u := fun d => FlagSpace.mk M.flagChange (d, true) t) fun d => ?_
  refine (FlagSpace.mk_apply (σ := M.flagChange) (i := 1) (M.flip d, false) h1).trans
    ((key (M.flip d, false)).symm.trans ?_)
  simp [sideDart, M.flip_flip]

/-- A vertex is one point. -/
theorem mk_eq_of_vert {x y : D × Bool} {t t' : stdSimplex ℝ (Fin 3)}
    (he : M.vert (sideDart M x) = M.vert (sideDart M y)) (h : sidePart x t = 0)
    (h' : sidePart y t' = 0) (h2 : t.1 2 = 0) (h2' : t'.1 2 = 0) :
    FlagSpace.mk M.flagChange x t = FlagSpace.mk M.flagChange y t' := by
  obtain ⟨d, b⟩ := x
  obtain ⟨e, b'⟩ := y
  obtain ⟨hb, h1⟩ := sidePart_eq_zero h
  obtain rfl : b = true := hb
  obtain rfl : b' = true := (sidePart_eq_zero h').1
  obtain rfl : t = t' := eq_of_edgePart (h.trans h'.symm) (h2.trans h2'.symm) (by rw [h2]; simp)
  refine ((M.vert_eq_iff _ _).1 he).apply_eq_of_invariant
    (u := fun d => FlagSpace.mk M.flagChange (d, true) t) fun d => ?_
  exact (FlagSpace.mk_apply (σ := M.flagChange) (i := 2) (M.rot d, false) h2).trans
    (FlagSpace.mk_apply (σ := M.flagChange) (i := 1) (d, true) h1)

end CombinatorialMapB
