/-
The vertices of the triangulation of a triangle by parallels to its sides.
-/
import Canon.Cluster.TriangulationQuiver

/-!
# The vertices of the `m`-triangulation

The `m`-triangulation of a triangle is drawn in the plane `x + y + z = m`: the triangle
`x, y, z ≥ 0` is cut by the lines on which one of the coordinates is an integer `p`, `0 < p < m`.
The points where two lines of this picture meet, the sides `x = 0`, `y = 0`, `z = 0` among them, are
the three corners and the vertices `Cluster.TriangleVertex m` of the quiver.

## Main result

* `Checks.TriangleVertices.existsUnique_vertex_iff`: a point of the triangle, no corner, is a
  vertex exactly when two lines of the picture meet there.
-/

open Cluster

namespace Checks.TriangleVertices

variable {m : ℕ}

/-- The point `P` lies on a line of the picture parallel to the `i`-th side, or on that side: its
`i`-th coordinate is an integer `p` with `0 ≤ p < m`. -/
def OnLine (m : ℕ) (P : Fin 3 → ℝ) (i : Fin 3) : Prop :=
  ∃ p : ℕ, p < m ∧ P i = p

/-- The vertices of the quiver are the points of the triangle `x + y + z = m`, `x, y, z ≥ 0`, other
than its corners, in which two lines of the picture meet. -/
theorem existsUnique_vertex_iff {P : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ P i) (hm : ∑ i, P i = m) :
    (∃! v : TriangleVertex m, P = ![(v.x : ℝ), v.y, v.z]) ↔
      (∀ i, P i ≠ m) ∧ ∃ i j, i ≠ j ∧ OnLine m P i ∧ OnLine m P j := by
  rw [Fin.sum_univ_three] at hm
  constructor
  · rintro ⟨v, rfl, -⟩
    refine ⟨fun i => ?_, 0, 1, by decide, ⟨v.x, v.x_lt, rfl⟩, ⟨v.y, v.y_lt, rfl⟩⟩
    have hx := v.x_lt.ne
    have hy := v.y_lt.ne
    have hz := v.z_lt.ne
    fin_cases i <;> simpa
  · rintro ⟨hc, i, j, hij, ⟨p, hp, hpi⟩, q, hq, hqj⟩
    -- the third coordinate is an integer as well
    have key : ∃ a b c : ℕ, P 0 = a ∧ P 1 = b ∧ P 2 = c := by
      have h1 : ∀ x y z : ℝ, 0 ≤ z → x + y + z = m → x = p → y = q → ∃ c : ℕ, z = c := by
        intro x y z hz hs hx hy
        have h2 : ((p + q : ℕ) : ℝ) ≤ m := by
          push_cast
          linarith
        refine ⟨m - (p + q), ?_⟩
        rw [Nat.cast_sub (by exact_mod_cast h2)]
        push_cast
        linarith
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hpi hqj
      · exact absurd rfl hij
      · obtain ⟨c, hc⟩ := h1 _ _ _ (h0 2) hm hpi hqj
        exact ⟨p, q, c, hpi, hqj, hc⟩
      · obtain ⟨c, hc⟩ := h1 _ _ _ (h0 1) (by linarith) hpi hqj
        exact ⟨p, c, q, hpi, hc, hqj⟩
      · obtain ⟨c, hc⟩ := h1 _ _ _ (h0 2) (by linarith) hpi hqj
        exact ⟨q, p, c, hqj, hpi, hc⟩
      · exact absurd rfl hij
      · obtain ⟨c, hc⟩ := h1 _ _ _ (h0 0) (by linarith) hpi hqj
        exact ⟨c, p, q, hc, hpi, hqj⟩
      · obtain ⟨c, hc⟩ := h1 _ _ _ (h0 1) (by linarith) hpi hqj
        exact ⟨q, c, p, hqj, hc, hpi⟩
      · obtain ⟨c, hc⟩ := h1 _ _ _ (h0 0) (by linarith) hpi hqj
        exact ⟨c, q, p, hc, hqj, hpi⟩
      · exact absurd rfl hij
    obtain ⟨a, b, c, ha, hb, hc'⟩ := key
    have hs : a + b + c = m := by
      rw [ha, hb, hc'] at hm
      exact_mod_cast hm
    have h0' := hc 0
    have h1' := hc 1
    have h2' := hc 2
    rw [ha] at h0'
    rw [hb] at h1'
    rw [hc'] at h2'
    have ha' : a ≠ m := by exact_mod_cast h0'
    have hb' : b ≠ m := by exact_mod_cast h1'
    have hc'' : c ≠ m := by exact_mod_cast h2'
    refine ⟨.of a b c ⟨hs, by omega, by omega, by omega⟩, ?_, fun v hv => ?_⟩
    · funext i
      fin_cases i <;> simpa
    · have e0 := congrFun hv 0
      have e1 := congrFun hv 1
      have e2 := congrFun hv 2
      rw [ha] at e0
      rw [hb] at e1
      rw [hc'] at e2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.cast_inj] at e0 e1 e2
      exact TriangleVertex.ext e0.symm e1.symm e2.symm

end Checks.TriangleVertices
