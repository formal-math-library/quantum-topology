/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.PositiveCone
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Int.Cast.Lemmas

/-!
# The development of a triangulation along the Farey tessellation

A triangulation without boundary is given by its darts: the sides of its triangles, with the
counterclockwise rotation of the sides of each triangle and the gluing of the sides.  Each dart
carries the variable `x` and the coefficient `y` of its edge.  A word in the two moves acts on
the universal cover of the triangulation, the Farey tessellation, and it carries the frame of a
lifted dart, the pair of vectors at its two ends, to the frame of another.  This file defines
that action on vectors in the coordinates of the starting frame, together with its value at
`x = y = 1`, where it is the action of the modular group on integer vectors, and proves the
relations of the two moves: up to monomials in the coefficients the cube of the rotation is `-1`
and the square of the gluing is `-1`.

## Main definitions

* `Cluster.Farey.Chart`: darts, moves, variables, coefficients, a positive cone, monomials.
* `Cluster.Farey.Chart.dest`, `act`, `actInt`: the dart at the end of a word and the action of
  the word on vectors, generic and at `x = y = 1`.
* `Cluster.Farey.Chart.Sim`: two words lead to the same lifted dart up to a monomial.
-/

namespace Cluster.Farey

/-- The two moves between the darts of a triangulation: to the next side of the same triangle,
or to the side glued to the present one. -/
inductive Move
  /-- The rotation to the next side of the triangle. -/
  | rot
  /-- The passage to the glued side. -/
  | glue

/-- The variables and coefficients on the darts of a triangulation without boundary, together
with a cone of positive elements and a group of monomials inside it that contains the
coefficients. -/
structure Chart (D L : Type*) [Field L] where
  /-- The next side of the same triangle, counterclockwise. -/
  rot : D → D
  /-- The glued side. -/
  glue : D → D
  /-- The variable of the edge of a dart. -/
  x : D → L
  /-- The coefficient of the edge of a dart. -/
  y : D → L
  /-- The positive elements. -/
  pos : PositiveCone L
  /-- The monomials in the coefficients. -/
  mono : Submonoid L
  rot_rot_rot : ∀ d, rot (rot (rot d)) = d
  glue_glue : ∀ d, glue (glue d) = d
  x_glue : ∀ d, x (glue d) = x d
  y_glue : ∀ d, y (glue d) = y d
  x_mem : ∀ d, x d ∈ pos
  y_mem : ∀ d, y d ∈ mono
  mono_le : ∀ {m}, m ∈ mono → m ∈ pos
  mono_inv : ∀ {m}, m ∈ mono → m⁻¹ ∈ mono
  value_x : ∀ d, pos.value (x d) = 1
  value_mono : ∀ {m}, m ∈ mono → pos.value m = 1

/-- The determinant of two vectors of the plane. -/
def det₂ {R : Type*} [CommRing R] (v w : R × R) : R :=
  v.1 * w.2 - v.2 * w.1

/-- The action of a word on integer vectors, the value of the development at `x = y = 1`. -/
def actInt : List Move → ℤ × ℤ → ℤ × ℤ
  | [], v => v
  | .rot :: w, v => (-(actInt w v).2, (actInt w v).1 + (actInt w v).2)
  | .glue :: w, v => (-(actInt w v).2, (actInt w v).1)

/-- The integer action of a concatenation is the composite. -/
theorem actInt_append (w w' : List Move) (v : ℤ × ℤ) :
    actInt (w ++ w') v = actInt w (actInt w' v) := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp only [List.cons_append, actInt, ih]

/-- The integer action is linear. -/
theorem actInt_linear (w : List Move) (a b : ℤ) (v v' : ℤ × ℤ) :
    actInt w (a * v.1 + b * v'.1, a * v.2 + b * v'.2) =
      (a * (actInt w v).1 + b * (actInt w v').1, a * (actInt w v).2 + b * (actInt w v').2) := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp only [actInt, ih] <;> ext <;> simp <;> ring

/-- The integer action has determinant one. -/
theorem det₂_actInt (w : List Move) (v v' : ℤ × ℤ) :
    det₂ (actInt w v) (actInt w v') = det₂ v v' := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp only [actInt, det₂] at * <;> linarith [ih]

namespace Chart

variable {D L : Type*} [Field L] (C : Chart D L)

/-- The dart reached from `d` by a word, read from the left. -/
def dest : D → List Move → D
  | d, [] => d
  | d, .rot :: w => dest (C.rot d) w
  | d, .glue :: w => dest (C.glue d) w

/-- The first coefficient of the rotation at a dart: the quotient of the variable of the next
side by that of the side. -/
def cornerA (d : D) : L :=
  C.x (C.rot d) / C.x d

/-- The second coefficient of the rotation at a dart: the quotient of the variable of the side
before by that of the side. -/
def cornerB (d : D) : L :=
  C.x (C.rot (C.rot d)) / C.x d

/-- The action of a word that starts at the dart `d`: it takes the coordinates of a vector in the
frame of the lifted dart at the end of the word to its coordinates in the frame of `d`. -/
def act : D → List Move → L × L → L × L
  | _, [], v => v
  | d, .rot :: w, v =>
    let u := act (C.rot d) w v
    (-(C.cornerA d * u.2), u.1 + C.cornerB d * u.2)
  | d, .glue :: w, v =>
    let u := act (C.glue d) w v
    (-u.2, C.y d * u.1)

/-- The determinant of the action of a word, apart from the variables at its two ends: the
product of the coefficients of the gluings in it. -/
def weight : D → List Move → L
  | _, [] => 1
  | d, .rot :: w => weight (C.rot d) w
  | d, .glue :: w => C.y d * weight (C.glue d) w

/-- The dart at the end of a concatenation. -/
theorem dest_append (d : D) (w w' : List Move) :
    C.dest d (w ++ w') = C.dest (C.dest d w) w' := by
  induction w generalizing d with
  | nil => rfl
  | cons l w ih => cases l <;> simp only [List.cons_append, dest, ih]

/-- The action of a concatenation is the composite. -/
theorem act_append (d : D) (w w' : List Move) (v : L × L) :
    C.act d (w ++ w') v = C.act d w (C.act (C.dest d w) w' v) := by
  induction w generalizing d with
  | nil => rfl
  | cons l w ih => cases l <;> simp only [List.cons_append, act, dest, ih]

/-- The weight of a word is a monomial. -/
theorem weight_mem (d : D) (w : List Move) : C.weight d w ∈ C.mono := by
  induction w generalizing d with
  | nil => exact C.mono.one_mem
  | cons l w ih =>
    cases l
    · exact ih _
    · exact C.mono.mul_mem (C.y_mem d) (ih _)

/-- The variable of a dart is not zero. -/
theorem x_ne_zero (d : D) : C.x d ≠ 0 :=
  C.pos.ne_zero (C.x_mem d)

/-- A monomial is not zero. -/
theorem mono_ne_zero {m : L} (hm : m ∈ C.mono) : m ≠ 0 :=
  C.pos.ne_zero (C.mono_le hm)

/-- A quotient of two variables of darts is positive of value one. -/
theorem x_div_x_mem (d e : D) : C.x d / C.x e ∈ C.pos ∧ C.pos.value (C.x d / C.x e) = 1 :=
  ⟨C.pos.div_mem (C.x_mem _) (C.x_mem _),
    C.pos.value_div_eq_one (C.x_mem _) (C.x_mem _) (C.value_x _) (C.value_x _)⟩

/-- A monomial is positive of value one. -/
theorem mono_mem_pos {m : L} (hm : m ∈ C.mono) : m ∈ C.pos ∧ C.pos.value m = 1 :=
  ⟨C.mono_le hm, C.value_mono hm⟩

/-- A product of two positive elements of value one is positive of value one. -/
theorem mul_mem_one {a b : L} (ha : a ∈ C.pos ∧ C.pos.value a = 1)
    (hb : b ∈ C.pos ∧ C.pos.value b = 1) : a * b ∈ C.pos ∧ C.pos.value (a * b) = 1 :=
  ⟨C.pos.mul_mem ha.1 hb.1, by rw [C.pos.value_mul ha.1 hb.1, ha.2, hb.2, mul_one]⟩

/-- The first corner coefficient is positive of value one. -/
theorem cornerA_mem (d : D) : C.cornerA d ∈ C.pos ∧ C.pos.value (C.cornerA d) = 1 :=
  C.x_div_x_mem _ _

/-- The second corner coefficient is positive of value one. -/
theorem cornerB_mem (d : D) : C.cornerB d ∈ C.pos ∧ C.pos.value (C.cornerB d) = 1 :=
  C.x_div_x_mem _ _

/-- The action is linear. -/
theorem act_linear (d : D) (w : List Move) (a b : L) (v v' : L × L) :
    C.act d w (a * v.1 + b * v'.1, a * v.2 + b * v'.2) =
      (a * (C.act d w v).1 + b * (C.act d w v').1,
        a * (C.act d w v).2 + b * (C.act d w v').2) := by
  induction w generalizing d with
  | nil => rfl
  | cons l w ih => cases l <;> simp only [act, ih] <;> ext <;> simp <;> ring

/-- The action commutes with scalars. -/
theorem act_smul (d : D) (w : List Move) (a : L) (v : L × L) :
    C.act d w (a * v.1, a * v.2) = (a * (C.act d w v).1, a * (C.act d w v).2) := by
  simpa using C.act_linear d w a 0 v v

/-- The determinant of the action: the variable at the end over that at the start, times the
weight. -/
theorem det₂_act (d : D) (w : List Move) (v v' : L × L) :
    det₂ (C.act d w v) (C.act d w v') =
      C.x (C.dest d w) / C.x d * C.weight d w * det₂ v v' := by
  induction w generalizing d with
  | nil => simp [act, dest, weight, C.x_ne_zero d]
  | cons l w ih =>
    cases l
    · simp only [act, dest, weight]
      have h := ih (C.rot d)
      simp only [det₂] at h ⊢
      have hd := C.x_ne_zero d
      have hr := C.x_ne_zero (C.rot d)
      simp only [cornerA]
      field_simp at h ⊢
      linear_combination h
    · simp only [act, dest, weight]
      have h := ih (C.glue d)
      rw [C.x_glue] at h
      simp only [det₂] at h ⊢
      linear_combination C.y d * h

/-- Two words from the dart `d` lead to the same lifted dart up to a monomial: they end at the
same dart, and their actions, generic and integer, differ by one sign and the generic one by a
monomial. -/
def Sim (d : D) (w w' : List Move) : Prop :=
  C.dest d w = C.dest d w' ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ C.mono,
    (∀ v, C.act d w v = ((ε : L) * m * (C.act d w' v).1, (ε : L) * m * (C.act d w' v).2)) ∧
      ∀ v, actInt w v = (ε * (actInt w' v).1, ε * (actInt w' v).2)

namespace Sim

variable {C} {d : D} {w w' w'' : List Move}

/-- Every word is similar to itself. -/
theorem refl (d : D) (w : List Move) : C.Sim d w w :=
  ⟨rfl, 1, Or.inl rfl, 1, C.mono.one_mem, fun v => by simp, fun v => by simp⟩

/-- Similarity is symmetric. -/
theorem symm (h : C.Sim d w w') : C.Sim d w' w := by
  obtain ⟨hd, ε, hε, m, hm, ha, hi⟩ := h
  refine ⟨hd.symm, ε, hε, m⁻¹, C.mono_inv hm, fun v => ?_, fun v => ?_⟩
  · have hm0 := C.mono_ne_zero hm
    rw [ha v]
    rcases hε with rfl | rfl <;> ext <;> simp <;> field_simp
  · rw [hi v]
    rcases hε with rfl | rfl <;> simp

/-- Similarity is transitive. -/
theorem trans (h : C.Sim d w w') (h' : C.Sim d w' w'') : C.Sim d w w'' := by
  obtain ⟨hd, ε, hε, m, hm, ha, hi⟩ := h
  obtain ⟨hd', ε', hε', m', hm', ha', hi'⟩ := h'
  refine ⟨hd.trans hd', ε * ε', ?_, m * m', C.mono.mul_mem hm hm', fun v => ?_, fun v => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
  · rw [ha v, ha' v]
    ext <;> push_cast <;> ring
  · rw [hi v, hi' v]
    ext <;> ring

/-- Similar words stay similar after a common continuation. -/
theorem append_right (h : C.Sim d w w') (u : List Move) : C.Sim d (w ++ u) (w' ++ u) := by
  obtain ⟨hd, ε, hε, m, hm, ha, hi⟩ := h
  refine ⟨by rw [dest_append, dest_append, hd], ε, hε, m, hm, fun v => ?_, fun v => ?_⟩
  · rw [act_append, act_append, ha, hd]
  · rw [actInt_append, actInt_append, hi]

/-- Similar words stay similar after a common beginning. -/
theorem append_left (u : List Move) (h : C.Sim (C.dest d u) w w') :
    C.Sim d (u ++ w) (u ++ w') := by
  obtain ⟨hd, ε, hε, m, hm, ha, hi⟩ := h
  refine ⟨by rw [dest_append, dest_append, hd], ε, hε, m, hm, fun v => ?_, fun v => ?_⟩
  · rw [act_append, act_append, ha, act_smul]
  · rw [actInt_append, actInt_append, hi]
    simpa using actInt_linear u ε 0 (actInt w' v) (actInt w' v)

end Sim

/-- Three rotations act as `-1`. -/
theorem sim_rot_rot_rot (d : D) : C.Sim d [.rot, .rot, .rot] [] := by
  refine ⟨C.rot_rot_rot d, -1, Or.inr rfl, 1, C.mono.one_mem, fun v => ?_, fun v => ?_⟩
  · have h1 := C.x_ne_zero d
    have h2 := C.x_ne_zero (C.rot d)
    have h3 := C.x_ne_zero (C.rot (C.rot d))
    simp only [act, cornerA, cornerB, C.rot_rot_rot]
    ext <;> push_cast <;> field_simp <;> ring
  · ext <;> simp [actInt]

/-- Two gluings act as minus a monomial. -/
theorem sim_glue_glue (d : D) : C.Sim d [.glue, .glue] [] := by
  refine ⟨C.glue_glue d, -1, Or.inr rfl, C.y d, C.y_mem d, fun v => ?_, fun v => ?_⟩
  · simp only [act, C.y_glue]
    ext <;> push_cast <;> ring
  · ext <;> simp [actInt]

end Chart

end Cluster.Farey
