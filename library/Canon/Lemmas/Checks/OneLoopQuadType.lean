import Canon.KnotResurgence.OneLoopInvariant
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.Renumber

/-!
# The one-loop invariant and the quad types

Dimofte and Garoufalidis choose in every tetrahedron the pair of opposite edges that has the
parameter `z`, and their invariant depends on this choice only by its sign.  In the library the
pair is `{0,1}`, `{2,3}`, and the other choices are even renumberings of the vertices.

## Main results

* `Checks.OneLoopQuadType.oneLoopInvariant_turn`: the invariant with the quad types turned.
* `Checks.OneLoopQuadType.oneLoopInvariant_turn_sq`: it is the same up to its sign.
-/

noncomputable section

open Finset Matrix TuraevViro TuraevViro.GluedTetrahedra
open FurtherTheory.QuadType (edgeCount_turn cornerCount_turn)
open TuraevViro.GluedTetrahedra.FigureEightQuads (shift)
open UpperHalfSpace (edgeParameters)

namespace Checks.OneLoopQuadType

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {ι : Type*}

/-- The factor of a column of the matrix when the quad type is turned by `k`. -/
def columnFactor (z : ℂ) (k : Fin 3) : ℂ :=
  ![1, -z, -(1 - 1 / z)⁻¹] k

/-- The exponents in the row of a loop. -/
theorem gluingMatrix_apply_embedding (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop)
    (j : Fin 3) (a : ι) (t : T.Tet) :
    T.gluingMatrix e r L j (r a) t = (L a).cornerCount t j :=
  congrFun (r.injective.extend_apply _ _ a) t

/-- The exponents in the row of an edge. -/
theorem gluingMatrix_apply_edge (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop)
    (j : Fin 3) {i : T.Tet} (hi : ¬ ∃ a, r a = i) (t : T.Tet) :
    T.gluingMatrix e r L j i t = (T.edgeCount (e i) t j : ℤ) :=
  congrFun (Function.extend_apply' _ _ _ hi) t

/-- The turned exponents. -/
theorem gluingMatrix_turn (k : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) (j : Fin 3) (i t : T.Tet) :
    (T.relabel 1 fun t => shift (k t)).gluingMatrix (e.trans (T.relabelEdge 1 _)) r
        (fun i => (L i).relabel 1 fun t => shift (k t)) j i t =
      T.gluingMatrix e r L (j + k t) i t := by
  by_cases h : ∃ a, r a = i
  · obtain ⟨a, rfl⟩ := h
    rw [gluingMatrix_apply_embedding e r L]
    exact (gluingMatrix_apply_embedding (T := T.relabel 1 fun t => shift (k t)) _ r _ j a t).trans
      (cornerCount_turn k (L a) t j)
  · rw [gluingMatrix_apply_edge e r L _ h]
    exact (gluingMatrix_apply_edge (T := T.relabel 1 fun t => shift (k t)) _ r _ j h t).trans
      (congrArg Nat.cast (edgeCount_turn k (e i) t j))

/-- A column of the matrix after the turn. -/
theorem column_turn {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (G : Fin 3 → ℂ) (k : Fin 3) :
    (G (2 + k) - G (1 + k)) * (edgeParameters z k)⁻¹ +
        (G (0 + k) - G (1 + k)) * (1 - 1 / edgeParameters z k) =
      ((G 2 - G 1) * z⁻¹ + (G 0 - G 1) * (1 - 1 / z)) * columnFactor z k := by
  have h0 := h.1
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 h.2.symm
  have h2 : z - 1 ≠ 0 := sub_ne_zero.2 h.2
  fin_cases k
  · simp [edgeParameters, columnFactor]
  · simp [edgeParameters, columnFactor]
    field_simp
    ring
  · simp [edgeParameters, columnFactor]
    field_simp
    ring

/-- The monomial of a tetrahedron after the turn. -/
theorem monomial_turn {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) {f : Fin 3 → ℤ} (hf : ∑ j, f j = 1)
    (k : Fin 3) :
    columnFactor z k * (edgeParameters z k ^ f (2 + k) *
        (1 - 1 / edgeParameters z k) ^ (-f (0 + k))) =
      ![1, -(-1) ^ f 0, -(-1) ^ f 2] k * (z ^ f 2 * (1 - 1 / z) ^ (-f 0)) := by
  have h0 := h.1
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 h.2.symm
  have hs (n : ℤ) : ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := by rw [← inv_zpow, inv_neg_one]
  have hss (n : ℤ) : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; simp
  have e1 : 1 - 1 / z = -1 * ((1 - z) * z⁻¹) := by field_simp; ring
  have hf1 : f 1 = 1 - f 0 - f 2 := by rw [Fin.sum_univ_three] at hf; omega
  fin_cases k
  · simp [edgeParameters, columnFactor]
  · have e2 : 1 - 1 / (1 / (1 - z)) = z := by simp
    have e3 : z ^ (-(1 - f 0 - f 2)) = z ^ f 0 * z ^ f 2 * z⁻¹ := by
      rw [← zpow_add₀ h0, ← zpow_neg_one, ← zpow_add₀ h0]
      congr 1
      ring
    change -z * ((1 / (1 - z)) ^ f 0 * (1 - 1 / (1 / (1 - z))) ^ (-f 1)) =
      -(-1) ^ f 0 * (z ^ f 2 * (1 - 1 / z) ^ (-f 0))
    rw [e2, e1, hf1, e3, mul_zpow, mul_zpow, zpow_neg (-1 : ℂ), hs, one_div, inv_zpow', inv_zpow',
      neg_neg]
    field_simp
    linear_combination hss (f 0)
  · have e2 : 1 - 1 / (1 - 1 / z) = (1 - z)⁻¹ := by
      have : z - 1 ≠ 0 := sub_ne_zero.2 h.2
      field_simp
      ring
    change -(1 - 1 / z)⁻¹ * ((1 - 1 / z) ^ f 1 * (1 - 1 / (1 - 1 / z)) ^ (-f 2)) =
      -(-1) ^ f 2 * (z ^ f 2 * (1 - 1 / z) ^ (-f 0))
    have hu : 1 - 1 / z ≠ 0 := by rw [e1]; simp [h0, h1]
    have e3 : (1 - 1 / z) ^ (1 - f 0 - f 2) =
        (1 - 1 / z) * (1 - 1 / z) ^ (-f 0) * (1 - 1 / z) ^ (-f 2) := by
      rw [← zpow_one_add₀ hu, ← zpow_add₀ hu]
      congr 1
    have e4 : (1 - 1 / z) ^ (-f 2) = (-1) ^ f 2 * ((1 - z) ^ (-f 2) * z ^ f 2) := by
      rw [e1, mul_zpow, mul_zpow, zpow_neg (-1 : ℂ), hs, inv_zpow', neg_neg]
    have e5 : (1 - z) ^ f 2 * (1 - z) ^ (-f 2) = 1 := by
      rw [← zpow_add₀ h1]
      simp
    rw [e2, hf1, e3, e4, inv_zpow', neg_neg]
    linear_combination (-(1 - 1 / z) ^ (-f 0) * (-1) ^ f 2 * z ^ f 2 *
      ((1 - z) ^ f 2 * (1 - z) ^ (-f 2))) * inv_mul_cancel₀ hu +
        (-(1 - 1 / z) ^ (-f 0) * (-1) ^ f 2 * z ^ f 2) * e5

open Classical in
/-- The invariant with the matrix written entry by entry. -/
theorem oneLoopInvariant_eq (T : GluedTetrahedra M) (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) (z : T.Tet → ℂ) (f : T.Tet → Fin 3 → ℤ) :
    T.oneLoopInvariant e r L z f =
      (Matrix.of fun i t =>
          ((T.gluingMatrix e r L 2 i t : ℂ) - T.gluingMatrix e r L 1 i t) * (z t)⁻¹ +
            ((T.gluingMatrix e r L 0 i t : ℂ) - T.gluingMatrix e r L 1 i t) *
              (1 - 1 / z t)).det *
        (∏ t, z t ^ f t 2 * (1 - 1 / z t) ^ (-f t 0)) / 2 := by
  rw [oneLoopInvariant]
  congr 3
  ext i t
  simp [Matrix.mul_diagonal]

/-- **Independence of the quad type.**  With the pair of edges that has the parameter `z` turned by
`k t` in every tetrahedron `t`, and the shapes and the flattening turned along, the one-loop
invariant changes by the sign at most. -/
theorem oneLoopInvariant_turn (k : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) {f : T.Tet → Fin 3 → ℤ}
    (hf : ∀ t, ∑ j, f t j = 1) :
    (T.relabel 1 fun t => shift (k t)).oneLoopInvariant (e.trans (T.relabelEdge 1 _)) r
        (fun i => (L i).relabel 1 fun t => shift (k t)) (fun t => edgeParameters (z t) (k t))
        (fun t j => f t (j + k t)) =
      (∏ t, ![1, -(-1) ^ f t 0, -(-1) ^ f t 2] (k t)) * T.oneLoopInvariant e r L z f := by
  classical
  let W : Matrix T.Tet T.Tet ℂ := Matrix.of fun i t =>
    ((T.gluingMatrix e r L 2 i t : ℂ) - T.gluingMatrix e r L 1 i t) * (z t)⁻¹ +
      ((T.gluingMatrix e r L 0 i t : ℂ) - T.gluingMatrix e r L 1 i t) * (1 - 1 / z t)
  have hW : (Matrix.of fun i t : T.Tet =>
      (((T.relabel 1 fun t => shift (k t)).gluingMatrix (e.trans (T.relabelEdge 1 _)) r
          (fun i => (L i).relabel 1 fun t => shift (k t)) 2 i t : ℂ) -
        (T.relabel 1 fun t => shift (k t)).gluingMatrix (e.trans (T.relabelEdge 1 _)) r
          (fun i => (L i).relabel 1 fun t => shift (k t)) 1 i t) * (edgeParameters (z t) (k t))⁻¹ +
      (((T.relabel 1 fun t => shift (k t)).gluingMatrix (e.trans (T.relabelEdge 1 _)) r
          (fun i => (L i).relabel 1 fun t => shift (k t)) 0 i t : ℂ) -
        (T.relabel 1 fun t => shift (k t)).gluingMatrix (e.trans (T.relabelEdge 1 _)) r
          (fun i => (L i).relabel 1 fun t => shift (k t)) 1 i t) *
        (1 - 1 / edgeParameters (z t) (k t))) =
      W * diagonal fun t => columnFactor (z t) (k t) := by
    ext i t
    rw [Matrix.mul_diagonal]
    simp only [gluingMatrix_turn, Matrix.of_apply]
    exact column_turn (hz t) (fun j => (T.gluingMatrix e r L j i t : ℂ)) (k t)
  refine (oneLoopInvariant_eq (T.relabel 1 fun t => shift (k t)) _ r _ _ _).trans ?_
  refine (congrArg (fun A : Matrix T.Tet T.Tet ℂ => A.det * _ / 2) hW).trans ?_
  rw [det_mul, det_diagonal, oneLoopInvariant_eq T e r L z f]
  have hm : (∏ t, columnFactor (z t) (k t)) * ∏ t, edgeParameters (z t) (k t) ^ f t (2 + k t) *
        (1 - 1 / edgeParameters (z t) (k t)) ^ (-f t (0 + k t)) =
      (∏ t, ![1, -(-1) ^ f t 0, -(-1) ^ f t 2] (k t)) *
        ∏ t, z t ^ f t 2 * (1 - 1 / z t) ^ (-f t 0) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun t _ => monomial_turn (hz t) (hf t) (k t)
  change W.det * (∏ t, columnFactor (z t) (k t)) *
    (∏ t, edgeParameters (z t) (k t) ^ f t (2 + k t) *
      (1 - 1 / edgeParameters (z t) (k t)) ^ (-f t (0 + k t))) / 2 = _ * (W.det * _ / 2)
  rw [mul_assoc W.det, hm]
  ring

/-- So the value is the same up to its sign. -/
theorem oneLoopInvariant_turn_sq (k : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) {f : T.Tet → Fin 3 → ℤ}
    (hf : ∀ t, ∑ j, f t j = 1) :
    (T.relabel 1 fun t => shift (k t)).oneLoopInvariant (e.trans (T.relabelEdge 1 _)) r
        (fun i => (L i).relabel 1 fun t => shift (k t)) (fun t => edgeParameters (z t) (k t))
        (fun t j => f t (j + k t)) ^ 2 =
      T.oneLoopInvariant e r L z f ^ 2 := by
  have hs (n : ℤ) : (-(-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [neg_sq, sq, ← mul_zpow]
    simp
  rw [oneLoopInvariant_turn k e r L hz hf, mul_pow, ← prod_pow, prod_eq_one, one_mul]
  intro t _
  generalize k t = j
  fin_cases j
  · exact one_pow 2
  · exact hs _
  · exact hs _

end Checks.OneLoopQuadType
