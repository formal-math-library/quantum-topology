/-
A space glued from ideal triangles whose vertices are named by a cyclically ordered set is drawn
in the disc, with its cusps on the boundary circle in their cyclic order.
-/
import Canon.Lemmas.FareySet.AngleOrder
import Canon.Lemmas.Surface.IdealRealization.DiscMap

/-!
# The disc chart of a glued space of ideal triangles with cyclically ordered cusps

Let `side` label the sides of a family of ideal triangles, and let `vert` name their missing
vertices by the points of a countable cyclically ordered set `C`, compatibly with the gluing.
Suppose that the three vertices of every triangle follow each other counterclockwise in `C`,
that any two different triangles are separated by a side of the first (the vertices of the
second lie on the closed arc from the first end of that side to its second end), and that two
sides with the same ends, in opposite orders, are glued.

Then the glued space is drawn in the open unit disc: the cyclic order of `C` is the order of
points `e ^ (i θ c)` of the unit circle (`FareySet.exists_angle_sbtw_iff`), and the straight map
that sends every triangle onto the triangle inscribed in the circle with the corresponding
vertices (`Surface.IdealRealization.IsVertexLabelling.discMap`) is continuous and injective,
takes its values in the open disc, and runs into the point `e ^ (i θ c)` along the
neighbourhoods of the cusp `c`.

## Main statements

* `FareySet.cross_angle_pos_of_sbtw`, `FareySet.cross_angle_neg_of_sbtw`: the side of a chord
  of the circle on which a point of the circle lies.
* `FareySet.exists_disc_of_sbtw`: the disc chart.
-/

open Filter Topology Surface Surface.IdealRealization

namespace FareySet

/-- The cross product of two vectors of the plane is the imaginary part of the product of the
conjugate of the first with the second. -/
theorem cross_eq_im (w z : ℂ) : cross w z = ((starRingEnd ℂ) w * z).im := by
  simp only [cross, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The cross product changes sign when its arguments are exchanged. -/
theorem cross_comm_neg (w z : ℂ) : cross w z = -cross z w := by
  simp only [cross]
  ring

/-- Three points of the unit circle in strict cyclic order: the third lies on the left of the
chord from the first to the second. -/
theorem cross_angle_pos_of_sbtw {α β γ : Real.Angle} (h : sbtw α β γ) :
    0 < cross ((β.toCircle : ℂ) - α.toCircle) ((γ.toCircle : ℂ) - α.toCircle) := by
  rw [cross_eq_im]
  exact cross_pos_of_sbtw h

/-- A point of the unit circle strictly between the ends of a chord, counterclockwise from the
first end, lies on the right of the chord. -/
theorem cross_angle_neg_of_sbtw {α β γ : Real.Angle} (h : sbtw α γ β) :
    cross ((β.toCircle : ℂ) - α.toCircle) ((γ.toCircle : ℂ) - α.toCircle) < 0 := by
  rw [cross_comm_neg]
  exact neg_lt_zero.mpr (cross_angle_pos_of_sbtw h)

variable {F E C : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}

/-- **The disc chart.**  Let the vertices of a family of glued ideal triangles be named by the
points of a countable cyclically ordered set, the three vertices of every triangle following
each other counterclockwise; let any two different triangles be separated by a side of the
first, and let two sides with the same ends in opposite orders be glued.  Then there are a
continuous injective map `d` of the glued space into the open unit disc and an angle `θ c` for
every cusp `c`, such that `d` runs into the point `e ^ (i θ c)` of the unit circle along the
neighbourhoods of the cusp `c`, and the cyclic order of the cusps is the cyclic order of their
angles. -/
theorem exists_disc_of_sbtw [CircularOrder C] [Countable C] (h : IsVertexLabelling side vert)
    (hpos : ∀ f k, sbtw (vert f k) (vert f (k + 1)) (vert f (k + 2)))
    (hsep : ∀ f g, f ≠ g → ∃ k, ∀ j, vert g j = vert f k ∨ vert g j = vert f (k + 1) ∨
      sbtw (vert f k) (vert g j) (vert f (k + 1)))
    (hside : ∀ f g k l, vert f k = vert g (l + 1) → vert f (k + 1) = vert g l →
      side f k = side g l) :
    ∃ (d : IdealRealization side → ℂ) (θ : C → Real.Angle), Continuous d ∧
      Function.Injective d ∧ (∀ e, ‖d e‖ < 1) ∧
      (∀ c, Tendsto d (h.cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
      ∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c) := by
  obtain ⟨θ, hθ⟩ := exists_angle_sbtw_iff (C := C)
  set u : C → ℂ := fun c => ((θ c).toCircle : ℂ) with hu
  have hnorm : ∀ c, ‖u c‖ = 1 := fun c => Circle.norm_coe _
  have hpos' : ∀ f k, 0 < cross (u (vert f (k + 1)) - u (vert f k))
      (u (vert f (k + 2)) - u (vert f k)) := fun f k =>
    cross_angle_pos_of_sbtw ((hθ _ _ _).1 (hpos f k))
  have hinj : ∀ f, Function.Injective fun k => u (vert f k) := by
    intro f j k e
    by_contra hjk
    rcases fin_three_cases j k with rfl | rfl | rfl
    · exact hjk rfl
    · have := hpos' f j
      simp only at e
      rw [← e, sub_self, cross_zero_left] at this
      exact lt_irrefl _ this
    · have := hpos' f j
      simp only at e
      rw [← e, sub_self, cross_zero_right] at this
      exact lt_irrefl _ this
  refine ⟨h.discMap u, θ, h.continuous_discMap u, ?_, h.norm_discMap_lt_one hnorm hinj,
    fun c => h.tendsto_discMap_cusp hnorm c, hθ⟩
  refine h.injective_discMap u hpos' (fun f g hfg => ?_) hside
  obtain ⟨k, hk⟩ := hsep f g hfg
  refine ⟨k, fun j => ?_⟩
  rcases hk j with e | e | e
  · rw [e, sub_self, cross_zero_right]
    exact ⟨le_rfl, fun _ => Or.inl rfl⟩
  · rw [e, cross_self]
    exact ⟨le_rfl, fun _ => Or.inr rfl⟩
  · have hneg := cross_angle_neg_of_sbtw ((hθ _ _ _).1 e)
    exact ⟨hneg.le, fun h0 => absurd h0 hneg.ne⟩

end FareySet
