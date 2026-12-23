/-
Frames of three-space and their signs.
-/
import Canon.Lemmas.BareCurves.Nodes

/-!
# Frames of three-space

## Main results

* `BareCurves.HasFrameSign.det_pos`: the sign of a frame is the sign of its determinant.
* `BareCurves.exists_eq_of_det`: the last coordinate of a vector in a frame.
-/

open Manifold SkeinCount

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sign of a frame of a thickened surface is the sign of its determinant. -/
theorem HasFrameSign.det_pos {F : Set ℂ} {m : thickening F} {x y z : R3} {c : ℤˣ}
    (h : HasFrameSign (thickeningOrientation F) m x y z c) :
    0 < ((c : ℤ) : ℝ) * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, y, z] := by
  obtain ⟨b, hb, h⟩ := h
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let b' := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex e.symm
  have h1 : b.orientation = b'.orientation := hb.trans (Module.Basis.orientation_reindex _ _).symm
  have h2 := (b.orientation_eq_iff_det_pos b').1 h1
  have h3 : b.det (![x, y, z] ∘ e) =
      b.det b' * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, y, z] := by
    refine (DFunLike.congr_fun (b.det.eq_smul_basis_det b') _).trans (congrArg (b.det b' * ·) ?_)
    simp [b', Module.Basis.det_reindex, Function.comp_assoc]
  have h4 : 0 < b.det b' * (((c : ℤ) : ℝ) *
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, y, z]) := by
    refine h.trans_eq ?_
    rw [show b.det (![x, y, z] ∘ finCongr finrank_euclideanSpace_fin) = _ from h3]
    ring
  exact pos_of_mul_pos_right h4 h2.le

/-- The determinant of a frame whose vectors are stretched, and exchanged. -/
theorem det_smul_smul (x y z : R3) (b b' : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![b • x, b' • y, z] =
      b * b' * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, y, z] ∧
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![b • y, b' • x, -z] =
      b * b' * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, y, z] := by
  constructor <;> simp only [Module.Basis.det_apply, Matrix.det_fin_three,
    Module.Basis.toMatrix_apply] <;> simp <;> ring

/-- A vector in a frame: its last coordinate has the sign of a determinant. -/
theorem exists_eq_of_det {p q V v : R3} {s s' : ℝ}
    (h : 0 < s * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![p, q, V])
    (h' : 0 < s' * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![p, q, v]) :
    ∃ a b b' : ℝ, 0 < s * s' * a ∧ v = a • V + b • p + b' • q := by
  let D := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
  have h1 : IsUnit (D ![p, q, V]) := (right_ne_zero_of_mul h.ne').isUnit
  have h2 : LinearIndependent ℝ ![p, q, V] ∧ ⊤ ≤ Submodule.span ℝ (Set.range ![p, q, V]) := by
    have := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).2 h1
    exact ⟨this.1, this.2.ge⟩
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (h2.2 (Submodule.mem_top (x := v)))
  rw [Fin.sum_univ_three] at hg
  have hg : g 0 • p + g 1 • q + g 2 • V = v := hg
  have h3 (w : R3) : D.toMultilinearMap.toLinearMap ![p, q, V] 2 w = D ![p, q, w] :=
    congrArg D (by
      ext k
      fin_cases k <;> simp)
  have h4 : D ![p, q, v] = g 2 * D ![p, q, V] := by
    rw [← h3, ← h3, ← hg, map_add, map_add, map_smul, map_smul, map_smul, h3 p, h3 q,
      D.map_eq_zero_of_eq ![p, q, p] (i := 0) (j := 2) rfl (by decide),
      D.map_eq_zero_of_eq ![p, q, q] (i := 1) (j := 2) rfl (by decide)]
    simp
  refine ⟨g 2, g 0, g 1, ?_, ?_⟩
  · have h5 := mul_pos h h'
    rw [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![p, q, v] = g 2 * D ![p, q, V] from
      h4] at h5
    have h6 : 0 < (s * s' * g 2) * D ![p, q, V] ^ 2 := by
      refine h5.trans_eq ?_
      ring
    exact pos_of_mul_pos_left h6 (sq_nonneg _)
  · rw [← hg]
    abel

/-- The vectors of a frame in other orders. -/
theorem linearIndependent_rotate {p q V : R3} (h : LinearIndependent ℝ ![p, q, V]) {t : ℝ}
    (ht : t ≠ 0) : LinearIndependent ℝ ![t • V, p, q] ∧ LinearIndependent ℝ ![t • V, q, p] := by
  rw [Fintype.linearIndependent_iff] at h
  constructor <;> refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  · rw [Fin.sum_univ_three] at hg
    have hg : g 0 • t • V + g 1 • p + g 2 • q = 0 := hg
    have h1 := h ![g 1, g 2, g 0 * t] (by
      rw [Fin.sum_univ_three]
      show g 1 • p + g 2 • q + (g 0 * t) • V = 0
      linear_combination (norm := module) hg)
    intro k
    fin_cases k
    exacts [(mul_eq_zero.1 (h1 2)).resolve_right ht, h1 0, h1 1]
  · rw [Fin.sum_univ_three] at hg
    have hg : g 0 • t • V + g 1 • q + g 2 • p = 0 := hg
    have h1 := h ![g 2, g 1, g 0 * t] (by
      rw [Fin.sum_univ_three]
      show g 2 • p + g 1 • q + (g 0 * t) • V = 0
      linear_combination (norm := module) hg)
    intro k
    fin_cases k
    exacts [(mul_eq_zero.1 (h1 2)).resolve_right ht, h1 1, h1 0]

/-- Vectors of three-space are a frame if stretched images of them are independent. -/
theorem linearIndependent_of_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : R3 →L[ℝ] E) {p q v : R3} {x y : E} {b b' : ℝ} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hp : D p = b • x) (hq : D q = b' • y) (h : LinearIndependent ℝ ![x, y, D v]) :
    LinearIndependent ℝ ![p, q, v] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h1 := congrArg D (show g 0 • p + g 1 • q + g 2 • v = 0 from hg)
  rw [map_add, map_add, map_smul, map_smul, map_smul, hp, hq, map_zero] at h1
  have h2 := h ![g 0 * b, g 1 * b', g 2] (by
    rw [Fin.sum_univ_three]
    show (g 0 * b) • x + (g 1 * b') • y + g 2 • D v = 0
    rw [← h1, smul_smul, smul_smul])
  intro k
  fin_cases k
  exacts [(mul_eq_zero.1 (h2 0)).resolve_right hb, (mul_eq_zero.1 (h2 1)).resolve_right hb', h2 2]

/-- Two vectors of three-space are independent if stretched images of them are. -/
theorem linearIndependent_pair_of_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : R3 →L[ℝ] E) {p v : R3} {x : E} {b : ℝ} (hb : b ≠ 0) (hp : D p = b • x)
    (h : LinearIndependent ℝ ![x, D v]) : LinearIndependent ℝ ![p, v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have h1 := congrArg D hst
  rw [map_add, map_smul, map_smul, hp, map_zero, smul_smul] at h1
  obtain ⟨h2, h3⟩ := h _ _ h1
  exact ⟨(mul_eq_zero.1 h2).resolve_right hb, h3⟩

end BareCurves
