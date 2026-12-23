/-
The cusps, the edges and the corners of the unfolding of a table of glued triangles into the
Farey triangulation.
-/
import Canon.Lemmas.FareySet.Development.Torsion

/-!
# The unfolding of a table of glued triangles into the Farey triangulation

Let `side : F → Fin 3 → ι` be a table of glued triangles in which no label is used three times,
and let `a₀` be a corner.  A walk from `a₀` to a corner `b` with matrix `g`
(`FareySet.Development.Walk`) unfolds the triangle of `b` onto the triangle of the Farey
triangulation with the cusps `g • ∞`, `g • 0`, `g • 1`, the corner `b` at `g • ∞` and its side
from `g • ∞` to `g • 0`.  This file describes the cusps, the edges and the corners that are
reached in this way; they are the cusps, the lifted edges and the lifted corners of the
universal cover of the surface glued from the table.

## Main definitions and statements

* `FareySet.Development.IsCusp`, `FareySet.Development.IsEdge`,
  `FareySet.Development.IsCornerOver`: the cusps, the edges with their labels, and the corners
  with the corners of the table under them.
* `FareySet.Development.IsEdge.unique`, `FareySet.Development.IsCornerOver.unique`: an edge has
  one label and a corner lies over one corner of the table.
* `FareySet.Development.IsEdge.exists_walk_smul`: two edges with the same label differ by the
  matrix of a closed walk.
* `FareySet.Development.not_sbtw_of_forall_not_glued`: no cusp lies beyond a side that is not
  glued.
* `FareySet.Development.exists_isCornerOver`: three cusps in counterclockwise order joined by
  edges are the cusps of a corner.
* `FareySet.Development.exists_isEdge_sbtw`: two different cusps that are not joined by an edge
  are separated by an edge.

This file contains lemmas only; its definitions are auxiliary notions for them.
-/

open scoped MatrixGroups

namespace FareySet

namespace Development

open Modular

variable {F ι : Type*} {side : F → Fin 3 → ι}

/-! ### The action of the two matrices on the cusps -/

/-- The cusp at infinity has the homogeneous coordinates `(1, 0)`. -/
theorem infty_eq_ofVec : infty = ofVec (1, 0) :=
  (ofVec_of_eq_zero rfl).symm

/-- The cusp `0` has the homogeneous coordinates `(0, 1)`. -/
theorem ofRat_zero_eq_ofVec : ofRat 0 = ofVec (0, 1) := by
  rw [ofVec_of_ne_zero (by norm_num)]
  simp

/-- The cusp `1` has the homogeneous coordinates `(1, 1)`. -/
theorem ofRat_one_eq_ofVec : ofRat 1 = ofVec (1, 1) := by
  rw [ofVec_of_ne_zero (by norm_num)]
  simp

/-- The image of the cusp at infinity under a matrix is the cusp of its first column. -/
theorem smul_infty (g : SL(2, ℤ)) : g • infty = ofVec (g 0 0, g 1 0) := by
  rw [infty_eq_ofVec, smul_ofVec g (by simp)]
  simp [act]

/-- The image of the cusp `0` under a matrix is the cusp of its second column. -/
theorem smul_ofRat_zero (g : SL(2, ℤ)) : g • ofRat 0 = ofVec (g 0 1, g 1 1) := by
  rw [ofRat_zero_eq_ofVec, smul_ofVec g (by simp)]
  simp [act]

/-- The image of the cusp `1` under a matrix is the cusp of the sum of its columns. -/
theorem smul_ofRat_one (g : SL(2, ℤ)) :
    g • ofRat 1 = ofVec (g 0 0 + g 0 1, g 1 0 + g 1 1) := by
  rw [ofRat_one_eq_ofVec, smul_ofVec g (by simp)]
  simp [act]

/-- A matrix and its opposite act in the same way on the cusps. -/
theorem neg_smul_cusp (g : SL(2, ℤ)) (x : Cusp) : (-g) • x = g • x := by
  have h : act (-g) (vec x) = -act g (vec x) := by
    ext <;> simp [act] <;> ring
  rw [smul_def, smul_def, h, ofVec_neg]

/-- Two matrices equal up to sign act in the same way on the cusps. -/
theorem EqSign.smul_eq {g g' : SL(2, ℤ)} (h : EqSign g g') (x : Cusp) : g • x = g' • x := by
  rcases h with rfl | rfl
  · rfl
  · exact neg_smul_cusp _ x

/-- The matrix `turn` maps the cusp at infinity to the cusp `0`. -/
theorem turn_smul_infty : turn • infty = ofRat 0 := by
  rw [smul_infty, ofRat_zero_eq_ofVec, ofVec_eq_ofVec_iff (by decide) (by decide)]
  decide

/-- The matrix `turn` maps the cusp `0` to the cusp `1`. -/
theorem turn_smul_ofRat_zero : turn • ofRat 0 = ofRat 1 := by
  rw [smul_ofRat_zero, ofRat_one_eq_ofVec, ofVec_eq_ofVec_iff (by decide) (by decide)]
  decide

/-- The matrix `turn` maps the cusp `1` to the cusp at infinity. -/
theorem turn_smul_ofRat_one : turn • ofRat 1 = infty := by
  rw [smul_ofRat_one, infty_eq_ofVec, ofVec_eq_ofVec_iff (by decide) (by decide)]
  decide

/-- The matrix `cross` maps the cusp at infinity to the cusp `0`. -/
theorem cross_smul_infty : cross • infty = ofRat 0 := by
  rw [smul_infty, ofRat_zero_eq_ofVec, ofVec_eq_ofVec_iff (by decide) (by decide)]
  decide

/-- The matrix `cross` maps the cusp `0` to the cusp at infinity. -/
theorem cross_smul_ofRat_zero : cross • ofRat 0 = infty := by
  rw [smul_ofRat_zero, infty_eq_ofVec, ofVec_eq_ofVec_iff (by decide) (by decide)]
  decide

/-- After one turn a corner stands at the second cusp of its triangle. -/
theorem mul_turn_smul_infty (g : SL(2, ℤ)) : (g * turn) • infty = g • ofRat 0 := by
  rw [mul_smul, turn_smul_infty]

/-- After one turn the side of a corner ends at the third cusp of its triangle. -/
theorem mul_turn_smul_ofRat_zero (g : SL(2, ℤ)) : (g * turn) • ofRat 0 = g • ofRat 1 := by
  rw [mul_smul, turn_smul_ofRat_zero]

/-- After two turns a corner stands at the third cusp of its triangle. -/
theorem mul_turn_turn_smul_infty (g : SL(2, ℤ)) : (g * turn * turn) • infty = g • ofRat 1 := by
  rw [mul_turn_smul_infty, mul_turn_smul_ofRat_zero]

/-- After two turns the side of a corner ends at the first cusp of its triangle. -/
theorem mul_turn_turn_smul_ofRat_zero (g : SL(2, ℤ)) :
    (g * turn * turn) • ofRat 0 = g • infty := by
  rw [mul_turn_smul_ofRat_zero, mul_smul, turn_smul_ofRat_one]

/-- The cusps `∞`, `0`, `1` are in counterclockwise order. -/
theorem sbtw_infty_zero_one : sbtw infty (ofRat 0) (ofRat 1) := by
  rw [infty_eq_ofVec, ofRat_zero_eq_ofVec, ofRat_one_eq_ofVec,
    sbtw_ofVec_iff (by decide) (by decide) (by decide)]
  decide

/-- The cusps `∞` and `0` are different. -/
theorem infty_ne_ofRat_zero : infty ≠ ofRat 0 :=
  (ofRat_ne_infty 0).symm

/-- A matrix that fixes two different cusps is the identity up to sign. -/
theorem eqSign_one_of_smul_eq_of_ne {g : SL(2, ℤ)} {a b : Cusp} (hab : a ≠ b)
    (h1 : g • a = a) (h2 : g • b = b) : EqSign g 1 := by
  obtain ⟨hd, h01, h10⟩ := eq_one_or_eq_neg_one_of_smul_eq g hab h1 h2
  rcases hd with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · exact Or.inl (ext_apply (by simpa using h00) (by simpa using h01) (by simpa using h10)
      (by simpa using h11))
  · exact Or.inr (ext_apply (by simpa using h00) (by simpa using h01) (by simpa using h10)
      (by simpa using h11))

/-- A matrix that fixes the cusps `∞` and `0` is the identity up to sign. -/
theorem eqSign_one_of_smul_eq {g : SL(2, ℤ)} (h1 : g • infty = infty)
    (h2 : g • ofRat 0 = ofRat 0) : EqSign g 1 :=
  eqSign_one_of_smul_eq_of_ne infty_ne_ofRat_zero h1 h2

/-- A matrix that exchanges the cusps `∞` and `0` is the matrix `cross` up to sign. -/
theorem eqSign_cross_of_smul_eq {g : SL(2, ℤ)} (h1 : g • infty = ofRat 0)
    (h2 : g • ofRat 0 = infty) : EqSign g cross := by
  have h : EqSign (g * cross) 1 := by
    refine eqSign_one_of_smul_eq ?_ ?_
    · rw [mul_smul, cross_smul_infty, h2]
    · rw [mul_smul, cross_smul_ofRat_zero, h1]
  have h' := h.mul_right cross⁻¹
  rw [mul_inv_cancel_right, one_mul, cross_inv] at h'
  exact h'.trans (.of_eq_neg rfl)

/-! ### Cusps, edges and corners of the unfolding -/

/-- The cusp `x` is reached by the unfolding of the table `side` from the corner `a₀`: it is the
cusp `g • ∞` at which a walk with matrix `g` stands. -/
def IsCusp (side : F → Fin 3 → ι) (a₀ : F × Fin 3) (x : Cusp) : Prop :=
  ∃ (b : F × Fin 3) (g : SL(2, ℤ)), Walk side a₀ b g ∧ g • infty = x

/-- The cusps `x` and `y` are joined by an edge of the unfolding with the label `e`: they are
the ends `g • ∞` and `g • 0` of the side at which a walk with matrix `g` stands, and `e` is the
label of the side of the corner of the table that the walk has reached. -/
def IsEdge (side : F → Fin 3 → ι) (a₀ : F × Fin 3) (x y : Cusp) (e : ι) : Prop :=
  ∃ (b : F × Fin 3) (g : SL(2, ℤ)), Walk side a₀ b g ∧ side b.1 b.2 = e ∧
    ((g • infty = x ∧ g • ofRat 0 = y) ∨ (g • infty = y ∧ g • ofRat 0 = x))

/-- The cusps `v`, `x`, `y` are the cusps of a corner of the unfolding that lies over the corner
`b` of the table: they are `g • ∞`, `g • 0`, `g • 1` for the matrix `g` of a walk to `b`. -/
def IsCornerOver (side : F → Fin 3 → ι) (a₀ : F × Fin 3) (v x y : Cusp) (b : F × Fin 3) :
    Prop :=
  ∃ g : SL(2, ℤ), Walk side a₀ b g ∧ g • infty = v ∧ g • ofRat 0 = x ∧ g • ofRat 1 = y

variable {a₀ : F × Fin 3}

/-- The corner at which a walk stands is a corner of the unfolding. -/
theorem Walk.isCornerOver {b : F × Fin 3} {g : SL(2, ℤ)} (h : Walk side a₀ b g) :
    IsCornerOver side a₀ (g • infty) (g • ofRat 0) (g • ofRat 1) b :=
  ⟨g, h, rfl, rfl, rfl⟩

/-- The cusp at which a walk stands is a cusp of the unfolding. -/
theorem Walk.isCusp {b : F × Fin 3} {g : SL(2, ℤ)} (h : Walk side a₀ b g) :
    IsCusp side a₀ (g • infty) :=
  ⟨b, g, h, rfl⟩

/-- The other end of the side at which a walk stands is a cusp of the unfolding. -/
theorem Walk.isCusp_zero {b : F × Fin 3} {g : SL(2, ℤ)} (h : Walk side a₀ b g) :
    IsCusp side a₀ (g • ofRat 0) :=
  ⟨next b, g * turn, h.rot, mul_turn_smul_infty g⟩

/-- The side at which a walk stands is an edge of the unfolding. -/
theorem Walk.isEdge {b : F × Fin 3} {g : SL(2, ℤ)} (h : Walk side a₀ b g) :
    IsEdge side a₀ (g • infty) (g • ofRat 0) (side b.1 b.2) :=
  ⟨b, g, h, rfl, Or.inl ⟨rfl, rfl⟩⟩

namespace IsEdge

/-- An edge can be read from either end. -/
theorem symm {x y : Cusp} {e : ι} (h : IsEdge side a₀ x y e) : IsEdge side a₀ y x e := by
  obtain ⟨b, g, hw, he, h⟩ := h
  exact ⟨b, g, hw, he, h.symm⟩

/-- The first end of an edge of the unfolding is a cusp of the unfolding. -/
theorem isCusp_left {x y : Cusp} {e : ι} (h : IsEdge side a₀ x y e) : IsCusp side a₀ x := by
  obtain ⟨b, g, hw, -, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩ := h
  · exact hw.isCusp
  · exact hw.isCusp_zero

/-- The second end of an edge of the unfolding is a cusp of the unfolding. -/
theorem isCusp_right {x y : Cusp} {e : ι} (h : IsEdge side a₀ x y e) : IsCusp side a₀ y :=
  h.symm.isCusp_left

/-- The ends of an edge of the unfolding are joined by an edge of the Farey triangulation. -/
theorem abs_det {x y : Cusp} {e : ι} (h : IsEdge side a₀ x y e) :
    |det (vec x) (vec y)| = 1 := by
  have h0 : ∀ g : SL(2, ℤ), |det (vec (g • infty)) (vec (g • ofRat 0))| = 1 := by
    intro g
    rw [abs_det_vec_smul, vec_infty, vec_ofRat]
    simp [det]
  obtain ⟨b, g, hw, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact h0 g
  · rw [det_swap, abs_neg]
    exact h0 g

/-- The two ends of an edge of the unfolding are different cusps. -/
theorem ne {x y : Cusp} {e : ι} (h : IsEdge side a₀ x y e) : x ≠ y := by
  rintro rfl
  have := h.abs_det
  rw [det_self, abs_zero] at this
  exact zero_ne_one this

/-- **An edge of the unfolding has one label.** -/
theorem unique (hs : Surface.SideLeTwo side) {x y : Cusp} {e e' : ι}
    (h : IsEdge side a₀ x y e) (h' : IsEdge side a₀ x y e') : e = e' := by
  obtain ⟨b, g, hw, rfl, h⟩ := h
  obtain ⟨b', g', hw', rfl, h'⟩ := h'
  have hm : Walk side b b' (g⁻¹ * g') := hw.symm.trans hw'
  have key : ∀ c d : Cusp, g • c = g' • d → (g⁻¹ * g') • d = c := by
    intro c d hcd
    rw [mul_smul, ← hcd, inv_smul_smul]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · have e1 := eqSign_one_of_smul_eq (key _ _ (h1.trans h1'.symm)) (key _ _ (h2.trans h2'.symm))
    rw [hm.eq_of_eqSign_one hs e1]
  · have e1 := eqSign_cross_of_smul_eq (key _ _ (h2.trans h1'.symm))
      (key _ _ (h1.trans h2'.symm))
    exact (hm.glued_of_eqSign_cross hs e1).1
  · have e1 := eqSign_cross_of_smul_eq (key _ _ (h2.trans h1'.symm))
      (key _ _ (h1.trans h2'.symm))
    exact (hm.glued_of_eqSign_cross hs e1).1
  · have e1 := eqSign_one_of_smul_eq (key _ _ (h1.trans h1'.symm)) (key _ _ (h2.trans h2'.symm))
    rw [hm.eq_of_eqSign_one hs e1]

/-- The image of an edge of the unfolding under the matrix of a closed walk is an edge with the
same label. -/
theorem smul {x y : Cusp} {e : ι} (h : IsEdge side a₀ x y e) {m : SL(2, ℤ)}
    (hm : Walk side a₀ a₀ m) : IsEdge side a₀ (m • x) (m • y) e := by
  obtain ⟨b, g, hw, he, h⟩ := h
  refine ⟨b, m * g, hm.trans hw, he, ?_⟩
  rw [mul_smul, mul_smul]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- An edge of the unfolding is the side at which a walk stands at any given corner of the table
whose side has the label of the edge, as soon as it is so at one of them. -/
theorem exists_walk {x y : Cusp} {e : ι} (h : IsEdge side a₀ x y e) {b' : F × Fin 3}
    (hb' : side b'.1 b'.2 = e) (hr : ∃ g', Walk side a₀ b' g') :
    ∃ g : SL(2, ℤ), Walk side a₀ b' g ∧
      ((g • infty = x ∧ g • ofRat 0 = y) ∨ (g • infty = y ∧ g • ofRat 0 = x)) := by
  obtain ⟨b, g, hw, he, h⟩ := h
  by_cases hbb : b = b'
  · subst hbb
    exact ⟨g, hw, h⟩
  · have hg : Glued side b b' := ⟨he.trans hb'.symm, hbb⟩
    refine ⟨g * cross, hw.flip hg, ?_⟩
    rw [mul_smul, mul_smul, cross_smul_infty, cross_smul_ofRat_zero]
    exact h.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩

/-- **Two edges of the unfolding with the same label differ by the matrix of a closed
walk.** -/
theorem exists_walk_smul {x y x' y' : Cusp} {e : ι} (h : IsEdge side a₀ x y e)
    (h' : IsEdge side a₀ x' y' e) :
    ∃ m : SL(2, ℤ), Walk side a₀ a₀ m ∧
      ((m • x = x' ∧ m • y = y') ∨ (m • x = y' ∧ m • y = x')) := by
  obtain ⟨b', g', hw', he', h'⟩ := h'
  obtain ⟨g, hw, h⟩ := h.exists_walk he' ⟨g', hw'⟩
  refine ⟨g' * g⁻¹, hw'.trans hw.symm, ?_⟩
  have key : ∀ c : Cusp, (g' * g⁻¹) • (g • c) = g' • c := fun c => by
    rw [mul_smul, inv_smul_smul]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [key, key]
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

end IsEdge

namespace IsCornerOver

/-- The first side of a corner of the unfolding is an edge, with the label of the side of the
corner of the table under it. -/
theorem isEdge {v x y : Cusp} {b : F × Fin 3} (h : IsCornerOver side a₀ v x y b) :
    IsEdge side a₀ v x (side b.1 b.2) := by
  obtain ⟨g, hw, rfl, rfl, -⟩ := h
  exact hw.isEdge

/-- The next corner of the same triangle of the unfolding lies over the next corner of the
table. -/
theorem next {v x y : Cusp} {b : F × Fin 3} (h : IsCornerOver side a₀ v x y b) :
    IsCornerOver side a₀ x y v (next b) := by
  obtain ⟨g, hw, rfl, rfl, rfl⟩ := h
  refine ⟨g * turn, hw.rot, ?_, ?_, ?_⟩
  · rw [mul_smul, turn_smul_infty]
  · rw [mul_smul, turn_smul_ofRat_zero]
  · rw [mul_smul, turn_smul_ofRat_one]

/-- The cusps of a corner of the unfolding are in counterclockwise order. -/
theorem sbtw {v x y : Cusp} {b : F × Fin 3} (h : IsCornerOver side a₀ v x y b) :
    sbtw v x y := by
  obtain ⟨g, hw, rfl, rfl, rfl⟩ := h
  exact (Modular.sbtw_smul_iff g _ _ _).mpr sbtw_infty_zero_one

/-- **A corner of the unfolding lies over one corner of the table.** -/
theorem unique (hs : Surface.SideLeTwo side) {v x y : Cusp} {b b' : F × Fin 3}
    (h : IsCornerOver side a₀ v x y b) (h' : IsCornerOver side a₀ v x y b') : b = b' := by
  obtain ⟨g, hw, h1, h2, -⟩ := h
  obtain ⟨g', hw', h1', h2', -⟩ := h'
  have hm : Walk side b b' (g⁻¹ * g') := hw.symm.trans hw'
  have key : ∀ c d : Cusp, g • c = g' • d → (g⁻¹ * g') • d = c := by
    intro c d hcd
    rw [mul_smul, ← hcd, inv_smul_smul]
  exact (hm.eq_of_eqSign_one hs (eqSign_one_of_smul_eq (key _ _ (h1.trans h1'.symm))
    (key _ _ (h2.trans h2'.symm)))).symm

/-- The image of a corner of the unfolding under the matrix of a closed walk is a corner over
the same corner of the table. -/
theorem smul {v x y : Cusp} {b : F × Fin 3} (h : IsCornerOver side a₀ v x y b)
    {m : SL(2, ℤ)} (hm : Walk side a₀ a₀ m) :
    IsCornerOver side a₀ (m • v) (m • x) (m • y) b := by
  obtain ⟨g, hw, rfl, rfl, rfl⟩ := h
  exact ⟨m * g, hm.trans hw, mul_smul _ _ _, mul_smul _ _ _, mul_smul _ _ _⟩

/-- Two corners of the unfolding over the same corner of the table differ by the matrix of a
closed walk. -/
theorem exists_walk_smul {v x y v' x' y' : Cusp} {b : F × Fin 3}
    (h : IsCornerOver side a₀ v x y b) (h' : IsCornerOver side a₀ v' x' y' b) :
    ∃ m : SL(2, ℤ), Walk side a₀ a₀ m ∧ m • v = v' ∧ m • x = x' ∧ m • y = y' := by
  obtain ⟨g, hw, rfl, rfl, rfl⟩ := h
  obtain ⟨g', hw', rfl, rfl, rfl⟩ := h'
  have key : ∀ c : Cusp, (g' * g⁻¹) • (g • c) = g' • c := fun c => by
    rw [mul_smul, inv_smul_smul]
  exact ⟨g' * g⁻¹, hw'.trans hw.symm, key _, key _, key _⟩

end IsCornerOver

/-- The image of a cusp of the unfolding under the matrix of a closed walk is a cusp of the
unfolding. -/
theorem IsCusp.smul {x : Cusp} (h : IsCusp side a₀ x) {m : SL(2, ℤ)}
    (hm : Walk side a₀ a₀ m) : IsCusp side a₀ (m • x) := by
  obtain ⟨b, g, hw, rfl⟩ := h
  exact ⟨b, m * g, hm.trans hw, mul_smul _ _ _⟩

/-! ### Sides that are not glued, and corners -/

/-- **No cusp of the unfolding lies beyond a side that is not glued**: if a walk with matrix `g`
stands at a corner whose side is not glued, no cusp of the unfolding lies strictly between
`g • 0` and `g • ∞` in the counterclockwise order. -/
theorem not_sbtw_of_forall_not_glued (hs : Surface.SideLeTwo side) {b : F × Fin 3}
    {g : SL(2, ℤ)} (hw : Walk side a₀ b g) (hb : ∀ c, ¬ Glued side b c) {z : Cusp}
    (hz : IsCusp side a₀ z) : ¬ sbtw (g • ofRat 0) (g • infty) z := by
  obtain ⟨b', g', hw', rfl⟩ := hz
  have hm : Walk side b b' (g⁻¹ * g') := hw.symm.trans hw'
  have h0 := hm.mul_nonneg_of_forall_not_glued hs hb
  have e : g' • infty = g • ((g⁻¹ * g') • infty) := by rw [mul_smul, smul_inv_smul]
  have hd := det_apply (g⁻¹ * g')
  have hne : (((g⁻¹ * g') 0 0, (g⁻¹ * g') 1 0) : ℤ × ℤ) ≠ 0 := by
    intro h
    rw [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at hd
    simp at hd
  rw [e, Modular.sbtw_smul_iff, smul_infty, ofRat_zero_eq_ofVec, infty_eq_ofVec,
    sbtw_ofVec_iff (by decide) (by decide) hne]
  simp only [det]
  nlinarith

/-- The third cusp of the triangle of the Farey triangulation on the left of the side at which
a corner stands: a cusp `y` that follows `g • ∞` and `g • 0` counterclockwise and is joined to
both by edges of the Farey triangulation is `g • 1`. -/
theorem eq_smul_ofRat_one {g : SL(2, ℤ)} {y : Cusp}
    (hy : sbtw (g • infty) (g • ofRat 0) y)
    (h2 : |det (vec (g • ofRat 0)) (vec y)| = 1) (h3 : |det (vec y) (vec (g • infty))| = 1) :
    y = g • ofRat 1 := by
  obtain ⟨y', rfl⟩ : ∃ y', y = g • y' := ⟨g⁻¹ • y, (smul_inv_smul g y).symm⟩
  have hv0 : vec (ofRat 0) = (0, 1) := by
    rw [vec_ofRat]
    simp
  rw [Modular.sbtw_smul_iff, sbtw_iff_det, vec_infty, hv0] at hy
  rw [abs_det_vec_smul, hv0] at h2
  rw [abs_det_vec_smul, vec_infty] at h3
  simp only [det] at hy h2 h3
  have hp : (vec y').1 = 1 ∨ (vec y').1 = -1 := by
    rcases abs_eq (zero_le_one' ℤ) |>.mp h2 with h | h
    · right; omega
    · left; omega
  have hq : (vec y').2 = 1 ∨ (vec y').2 = -1 := by
    rcases abs_eq (zero_le_one' ℤ) |>.mp h3 with h | h
    · right; omega
    · left; omega
  congr 1
  rw [← ofVec_vec y', ofRat_one_eq_ofVec, ofVec_eq_ofVec_iff (vec_ne_zero _) (by decide)]
  simp only [det]
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at hy ⊢ <;>
    first | rfl | (exfalso; revert hy; decide)

/-- **Three cusps in counterclockwise order joined by edges of the unfolding are the cusps of a
corner of the unfolding.** -/
theorem exists_isCornerOver (hs : Surface.SideLeTwo side) {v x y : Cusp} {e₁ e₂ e₃ : ι}
    (h1 : IsEdge side a₀ v x e₁) (h2 : IsEdge side a₀ x y e₂) (h3 : IsEdge side a₀ y v e₃)
    (hvxy : sbtw v x y) : ∃ b, IsCornerOver side a₀ v x y b := by
  obtain ⟨b, g, hw, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h1
  · exact ⟨b, g, hw, rfl, rfl, (eq_smul_ofRat_one hvxy h2.abs_det h3.abs_det).symm⟩
  · by_cases hb : ∃ c, Glued side b c
    · obtain ⟨c, hc⟩ := hb
      have e1 : (g * cross) • infty = g • ofRat 0 := by rw [mul_smul, cross_smul_infty]
      have e2 : (g * cross) • ofRat 0 = g • infty := by rw [mul_smul, cross_smul_ofRat_zero]
      refine ⟨c, g * cross, hw.flip hc, e1, e2, (eq_smul_ofRat_one ?_ ?_ ?_).symm⟩
      · rw [e1, e2]
        exact hvxy
      · rw [e2]
        exact h2.abs_det
      · rw [e1]
        exact h3.abs_det
    · exact absurd hvxy
        (not_sbtw_of_forall_not_glued hs hw (fun c hc => hb ⟨c, hc⟩) h2.isCusp_right)

/-! ### The fan of the corners at a cusp -/

/-- Two turns followed by the crossing of a side bring a corner to the next corner
counterclockwise at the same cusp. -/
theorem turn_turn_cross_smul_infty (g : SL(2, ℤ)) :
    (g * turn * turn * cross) • infty = g • infty := by
  have h : (turn * (turn * cross)) • infty = infty := by
    rw [smul_infty, infty_eq_ofVec, ofVec_eq_ofVec_iff (by decide) (by decide)]
    decide
  rw [mul_assoc, mul_assoc, mul_smul, h]

/-- Two turns followed by the crossing of a side translate the cusps by `1`. -/
theorem turn_turn_cross_smul_ofVec (g : SL(2, ℤ)) {p q : ℤ} (hq : q ≠ 0) :
    (g * turn * turn * cross) • ofVec (p - q, q) = g • ofVec (p, q) := by
  have hT : turn * (turn * cross) = Modular.mk 1 1 0 1 (by norm_num) := by decide
  have hne : ((p - q, q) : ℤ × ℤ) ≠ 0 := fun h => hq (Prod.mk_eq_zero.mp h).2
  rw [mul_assoc, mul_assoc, mul_smul, hT, smul_ofVec _ hne]
  congr 2
  simp [act, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]

/-- The crossing of a side followed by a turn brings a corner to the next corner clockwise at
the same cusp. -/
theorem cross_turn_smul_infty (g : SL(2, ℤ)) : (g * cross * turn) • infty = g • infty := by
  have h : (cross * turn) • infty = infty := by
    rw [smul_infty, infty_eq_ofVec, ofVec_eq_ofVec_iff (by decide) (by decide)]
    decide
  rw [mul_assoc, mul_smul, h]

/-- The crossing of a side followed by a turn translates the cusps by `-1`. -/
theorem cross_turn_smul_ofVec (g : SL(2, ℤ)) {p q : ℤ} (hq : q ≠ 0) :
    (g * cross * turn) • ofVec (p + q, q) = g • ofVec (p, q) := by
  have hT : cross * turn = Modular.mk 1 (-1) 0 1 (by norm_num) := by decide
  have hne : ((p + q, q) : ℤ × ℤ) ≠ 0 := fun h => hq (Prod.mk_eq_zero.mp h).2
  rw [mul_assoc, mul_smul, hT, smul_ofVec _ hne]
  congr 2
  simp [act, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]

/-- A positive cusp follows `∞` and `0` counterclockwise. -/
theorem sbtw_infty_zero_ofVec {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    sbtw infty (ofRat 0) (ofVec (p, q)) := by
  have hne : ((p, q) : ℤ × ℤ) ≠ 0 := fun h => hq.ne' (Prod.mk_eq_zero.mp h).2
  rw [infty_eq_ofVec, ofRat_zero_eq_ofVec, sbtw_ofVec_iff (by decide) (by decide) hne]
  simp only [det]
  nlinarith

/-- The cusp `1` lies between a cusp smaller than `1` and `∞`. -/
theorem sbtw_ofVec_one_infty {p q : ℤ} (hpq : p < q) (hq : 0 < q) :
    sbtw (ofVec (p, q)) (ofRat 1) infty := by
  have hne : ((p, q) : ℤ × ℤ) ≠ 0 := fun h => hq.ne' (Prod.mk_eq_zero.mp h).2
  rw [infty_eq_ofVec, ofRat_one_eq_ofVec, sbtw_ofVec_iff hne (by decide) (by decide)]
  simp only [det]
  nlinarith

/-- A cusp greater than `1` follows `∞` and `1` counterclockwise. -/
theorem sbtw_infty_one_ofVec {p q : ℤ} (hpq : q < p) (hq : 0 < q) :
    sbtw infty (ofRat 1) (ofVec (p, q)) := by
  have hne : ((p, q) : ℤ × ℤ) ≠ 0 := fun h => hq.ne' (Prod.mk_eq_zero.mp h).2
  rw [infty_eq_ofVec, ofRat_one_eq_ofVec, sbtw_ofVec_iff (by decide) (by decide) hne]
  simp only [det]
  nlinarith

/-- A negative cusp follows `0` and `∞` counterclockwise. -/
theorem sbtw_zero_infty_ofVec {p q : ℤ} (hp : p < 0) (hq : 0 < q) :
    sbtw (ofRat 0) infty (ofVec (p, q)) := by
  have hne : ((p, q) : ℤ × ℤ) ≠ 0 := fun h => hq.ne' (Prod.mk_eq_zero.mp h).2
  rw [infty_eq_ofVec, ofRat_zero_eq_ofVec, sbtw_ofVec_iff (by decide) (by decide) hne]
  simp only [det]
  nlinarith

/-- The fan at a cusp, on the side of the nonnegative cusps: a cusp `g • (p / q)` of the
unfolding with `0 ≤ p` is joined to `g • ∞` by an edge of the unfolding or separated from it by
one.  The corners at `g • ∞` are followed counterclockwise; when the next side is not glued, no
cusp lies beyond it. -/
theorem isEdge_or_sbtw_of_nonneg (hs : Surface.SideLeTwo side) (n : ℕ) :
    ∀ (b : F × Fin 3) (g : SL(2, ℤ)) (p q : ℤ), Walk side a₀ b g → 0 < q → 0 ≤ p →
      p.toNat ≤ n → IsCoprime p q → IsCusp side a₀ (g • ofVec (p, q)) →
      (∃ e, IsEdge side a₀ (g • infty) (g • ofVec (p, q)) e) ∨
        ∃ c d e, IsEdge side a₀ c d e ∧ sbtw (g • infty) c (g • ofVec (p, q)) ∧
          sbtw (g • ofVec (p, q)) d (g • infty) := by
  induction n with
  | zero =>
    intro b g p q hw hq hp hn hpq hz
    have hp0 : p = 0 := by omega
    subst hp0
    have hq1 : q = 1 := by
      rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hpq) with h | h <;> omega
    subst hq1
    exact Or.inl ⟨_, by rw [← ofRat_zero_eq_ofVec]; exact hw.isEdge⟩
  | succ n ih =>
    intro b g p q hw hq hp hn hpq hz
    rcases lt_trichotomy p q with hlt | heq | hgt
    · rcases hp.eq_or_lt with hp0 | hp0
      · exact ih b g p q hw hq hp (by omega) hpq hz
      · refine Or.inr ⟨g • ofRat 0, g • ofRat 1, side (next b).1 (next b).2, ?_, ?_, ?_⟩
        · have h := hw.rot.isEdge
          rwa [mul_turn_smul_infty, mul_turn_smul_ofRat_zero] at h
        · exact (Modular.sbtw_smul_iff g _ _ _).mpr (sbtw_infty_zero_ofVec hp0 hq)
        · exact (Modular.sbtw_smul_iff g _ _ _).mpr (sbtw_ofVec_one_infty hlt hq)
    · subst heq
      have hp1 : p = 1 := by
        rcases Int.isUnit_iff.mp (isCoprime_self.mp hpq) with h | h <;> omega
      subst hp1
      refine Or.inl ⟨side (next (next b)).1 (next (next b)).2, ?_⟩
      have h := hw.rot.rot.isEdge.symm
      rwa [mul_turn_turn_smul_infty, mul_turn_turn_smul_ofRat_zero, ofRat_one_eq_ofVec] at h
    · by_cases hgl : ∃ c, Glued side (next (next b)) c
      · obtain ⟨c, hc⟩ := hgl
        have hw' : Walk side a₀ c (g * turn * turn * cross) := hw.rot.rot.flip hc
        have e1 := turn_turn_cross_smul_infty g
        have e2 := turn_turn_cross_smul_ofVec g (p := p) hq.ne'
        have h := ih c (g * turn * turn * cross) (p - q) q hw' hq (by omega) (by omega)
          (by rw [sub_eq_add_neg]; simpa using hpq.add_mul_right_left (-1))
          (by rw [e2]; exact hz)
        rwa [e1, e2] at h
      · exfalso
        refine not_sbtw_of_forall_not_glued hs hw.rot.rot (fun c hc => hgl ⟨c, hc⟩) hz ?_
        rw [mul_turn_turn_smul_infty, mul_turn_turn_smul_ofRat_zero]
        exact (Modular.sbtw_smul_iff g _ _ _).mpr (sbtw_infty_one_ofVec hgt hq)

/-- The fan at a cusp, on the side of the negative cusps: a cusp `g • (p / q)` of the unfolding
with `p < 0` is joined to `g • ∞` by an edge of the unfolding or separated from it by one.  The
corners at `g • ∞` are followed clockwise. -/
theorem isEdge_or_sbtw_of_neg (hs : Surface.SideLeTwo side) (n : ℕ) :
    ∀ (b : F × Fin 3) (g : SL(2, ℤ)) (p q : ℤ), Walk side a₀ b g → 0 < q → p < 0 →
      (-p).toNat ≤ n → IsCoprime p q → IsCusp side a₀ (g • ofVec (p, q)) →
      (∃ e, IsEdge side a₀ (g • infty) (g • ofVec (p, q)) e) ∨
        ∃ c d e, IsEdge side a₀ c d e ∧ sbtw (g • infty) c (g • ofVec (p, q)) ∧
          sbtw (g • ofVec (p, q)) d (g • infty) := by
  induction n with
  | zero =>
    intro b g p q hw hq hp hn hpq hz
    omega
  | succ n ih =>
    intro b g p q hw hq hp hn hpq hz
    by_cases hgl : ∃ c, Glued side b c
    · obtain ⟨c, hc⟩ := hgl
      have hw' : Walk side a₀ (next c) (g * cross * turn) := (hw.flip hc).rot
      have e1 := cross_turn_smul_infty g
      have e2 := cross_turn_smul_ofVec g (p := p) hq.ne'
      have hco : IsCoprime (p + q) q := by simpa using hpq.add_mul_right_left 1
      have hz' : IsCusp side a₀ ((g * cross * turn) • ofVec (p + q, q)) := by
        rw [e2]
        exact hz
      rcases lt_or_ge (p + q) 0 with hneg | hnn
      · have h := ih (next c) (g * cross * turn) (p + q) q hw' hq hneg (by omega) hco hz'
        rwa [e1, e2] at h
      · have h := isEdge_or_sbtw_of_nonneg hs (p + q).toNat (next c) (g * cross * turn) (p + q) q
          hw' hq hnn le_rfl hco hz'
        rwa [e1, e2] at h
    · exfalso
      refine not_sbtw_of_forall_not_glued hs hw (fun c hc => hgl ⟨c, hc⟩) hz ?_
      exact (Modular.sbtw_smul_iff g _ _ _).mpr (sbtw_zero_infty_ofVec hp hq)

/-- **Two different cusps of the unfolding that are not joined by an edge of the unfolding are
separated by one.** -/
theorem exists_isEdge_sbtw (hs : Surface.SideLeTwo side) {x y : Cusp}
    (hx : IsCusp side a₀ x) (hy : IsCusp side a₀ y) (hxy : x ≠ y)
    (hno : ∀ e, ¬ IsEdge side a₀ x y e) :
    ∃ c d e, IsEdge side a₀ c d e ∧ sbtw x c y ∧ sbtw y d x := by
  obtain ⟨b, g, hw, rfl⟩ := hx
  obtain ⟨y', rfl⟩ : ∃ y', y = g • y' := ⟨g⁻¹ • y, (smul_inv_smul g y).symm⟩
  have hy' : y' ≠ infty := fun h => hxy (by rw [h])
  obtain ⟨p, q, hq, hpq, rfl⟩ : ∃ p q : ℤ, 0 < q ∧ IsCoprime p q ∧ y' = ofVec (p, q) := by
    induction y' using cusp_cases with
    | hp => exact absurd rfl hy'
    | hv r =>
      refine ⟨r.num, r.den, by exact_mod_cast r.den_pos, ?_, ?_⟩
      · have := isCoprime_vec (ofRat r)
        rwa [vec_ofRat] at this
      · rw [← vec_ofRat, ofVec_vec]
  have key := if hp : 0 ≤ p then
      isEdge_or_sbtw_of_nonneg hs p.toNat b g p q hw hq hp le_rfl hpq hy
    else isEdge_or_sbtw_of_neg hs (-p).toNat b g p q hw hq (not_le.mp hp) le_rfl hpq hy
  rcases key with ⟨e, he⟩ | h
  · exact absurd he (hno e)
  · exact h

end Development

end FareySet
