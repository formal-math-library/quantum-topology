import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Orientation

open Module

namespace PositiveNormalBasis

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace Y] [ChartedSpace H' Y] {n : ℕ}

/-- A vector `w ∈ T_{ι y} M` is a positive normal to `ι : Y → M` at `y` iff some basis `e` of
`T_y Y` has `(dι e₁, …, dι eₙ, w)` a basis `c` of `T_{ι y} M`, and for every such pair `(e, c)`
the basis `c` is positive for `o` exactly when `e` is positive for `σ`. So the one basis that the
definition asks for may be any: whether `w` is a positive normal does not depend on it.
Catalogue: qt-def-positive-normal-vector. -/
theorem isPositiveNormal_iff_forall (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace J y) (Fin n)) (ι : Y → M) (y : Y)
    (w : TangentSpace I (ι y)) :
    IsPositiveNormal I J o σ ι y w ↔
      (∃ (e : Basis (Fin n) ℝ (TangentSpace J y))
          (c : Basis (Fin (n + 1)) ℝ (TangentSpace I (ι y))),
        (∀ i, c i.castSucc = mfderiv J I ι y (e i)) ∧ c (Fin.last n) = w) ∧
        ∀ (e : Basis (Fin n) ℝ (TangentSpace J y))
          (c : Basis (Fin (n + 1)) ℝ (TangentSpace I (ι y))),
          (∀ i, c i.castSucc = mfderiv J I ι y (e i)) → c (Fin.last n) = w →
            (c.orientation = o (ι y) ↔ e.orientation = σ y) := by
  have hdet : ∀ (e e' : Basis (Fin n) ℝ (TangentSpace J y))
      (c c' : Basis (Fin (n + 1)) ℝ (TangentSpace I (ι y))),
      (∀ i, c i.castSucc = mfderiv J I ι y (e i)) →
      (∀ i, c' i.castSucc = mfderiv J I ι y (e' i)) →
      c' (Fin.last n) = c (Fin.last n) → c.det c' = e.det e' := by
    intro e e' c c' hc hc' hl
    have hrepr : ∀ u, c.repr (mfderiv J I ι y u) =
        ∑ j, Finsupp.single j.castSucc (e.repr u j) := by
      intro u
      conv_lhs => rw [← e.sum_repr u]
      simp only [map_sum, map_smul, ← hc, Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    have h0 : ∀ j : Fin n, c.toMatrix c' (Fin.last n) j.castSucc = 0 := fun j => by
      rw [Basis.toMatrix_apply, hc' j, hrepr, Finsupp.finsetSum_apply]
      simp [Fin.castSucc_ne_last]
    have hsub : (c.toMatrix c').submatrix Fin.castSucc Fin.castSucc = e.toMatrix e' := by
      ext i j
      rw [Matrix.submatrix_apply, Basis.toMatrix_apply, Basis.toMatrix_apply, hc' j, hrepr,
        Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply, Fin.castSucc_inj]
    have hll : c.toMatrix c' (Fin.last n) (Fin.last n) = 1 := by
      rw [Basis.toMatrix_apply, hl, Basis.repr_self, Finsupp.single_eq_same]
    rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_row _ (Fin.last n),
      Fin.sum_univ_castSucc]
    simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.succAbove_last, hsub,
      hll, Fin.val_last]
    rw [(Even.neg_one_pow ⟨n, rfl⟩ : (-1 : ℝ) ^ (n + n) = 1), one_mul, one_mul]
  constructor
  · rintro ⟨e₀, c₀, hc₀, hw₀, hor₀⟩
    refine ⟨⟨e₀, c₀, hc₀, hw₀⟩, fun e c hc hw => ?_⟩
    have hV : ∀ x x' p : Orientation ℝ (TangentSpace I (ι y)) (Fin (n + 1)),
        x = x' ↔ (x = p ↔ x' = p) := by
      have := Module.Finite.of_basis c
      have h : Fintype.card (Fin (n + 1)) = finrank ℝ (TangentSpace I (ι y)) :=
        (Module.finrank_eq_card_basis c).symm
      intro x x' p
      have h1 : p ≠ -p := Module.Ray.ne_neg_self p
      have h2 : -p ≠ p := h1.symm
      rcases x.eq_or_eq_neg p h with hx | hx <;> rcases x'.eq_or_eq_neg p h with hy | hy <;>
        rw [hx, hy] <;> simp [h1, h2]
    have hU : ∀ x x' p : Orientation ℝ (TangentSpace J y) (Fin n),
        x = x' ↔ (x = p ↔ x' = p) := by
      have := Module.Finite.of_basis e
      have h : Fintype.card (Fin n) = finrank ℝ (TangentSpace J y) :=
        (Module.finrank_eq_card_basis e).symm
      intro x x' p
      have h1 : p ≠ -p := Module.Ray.ne_neg_self p
      have h2 : -p ≠ p := h1.symm
      rcases x.eq_or_eq_neg p h with hx | hx <;> rcases x'.eq_or_eq_neg p h with hy | hy <;>
        rw [hx, hy] <;> simp [h1, h2]
    have hd := hdet e e₀ c c₀ hc hc₀ (hw₀.trans hw.symm)
    have hcc : c.orientation = c₀.orientation ↔ e.orientation = e₀.orientation := by
      rw [Basis.orientation_eq_iff_det_pos, Basis.orientation_eq_iff_det_pos, hd]
    have h1 := hV c.orientation c₀.orientation (o (ι y))
    have h2 := hU e.orientation e₀.orientation (σ y)
    tauto
  · rintro ⟨⟨e, c, hc, hw⟩, h⟩
    exact ⟨e, c, hc, hw, h e c hc hw⟩

end PositiveNormalBasis
