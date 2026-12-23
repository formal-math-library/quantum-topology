/-
Subspaces of a coordinate space as row spans of frames.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Scheme
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The point of a subspace

Over a field a subspace of `K^ι` is the span of the rows of a matrix with a non-zero maximal
minor; two such matrices differ by an invertible matrix, and so give the same point of the
Grassmannian.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace Grassmannian

variable {K : Type u} [Field K] {ι : Type u} [Fintype ι]

theorem exists_minor_isUnit {d : ℕ} {M : Matrix (Fin d) ι K}
    (hM : LinearIndependent K M.row) :
    ∃ J : Fin d → ι, IsUnit (M.submatrix id J).det := by
  classical
  have hr : Submodule.span K (Set.range M.col) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank_eq_finrank_span_cols, hM.rank_matrix, Fintype.card_fin,
      Module.finrank_fin_fun]
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' K M.col
  rw [hr] at hspan
  let B : Module.Basis κ K (Fin d → K) := Module.Basis.mk hli hspan.ge
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex B
  let e : Fin d ≃ κ := (Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun])).symm
  refine ⟨a ∘ e, ?_⟩
  have h : LinearIndependent K (M.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 h)

/-- A subspace is the row span of a matrix with a non-zero maximal minor. -/
theorem exists_frame (W : Submodule K (ι → K)) :
    ∃ (M : Matrix (Fin (Module.finrank K W)) ι K) (J : Fin (Module.finrank K W) → ι),
      IsUnit (M.submatrix id J).det ∧ Submodule.span K (Set.range M.row) = W := by
  let B := Module.finBasis K W
  let M : Matrix (Fin (Module.finrank K W)) ι K := Matrix.of fun i ↦ (B i : ι → K)
  have hli : LinearIndependent K M.row :=
    B.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨J, hJ⟩ := exists_minor_isUnit hli
  refine ⟨M, J, hJ, ?_⟩
  have : Set.range M.row = W.subtype '' Set.range B := (Set.range_comp _ B).symm ▸ rfl
  rw [this, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]

variable {k : Type u} [CommRing k] [Algebra k K]

omit [Fintype ι] in
/-- Frames with the same row span give the same point. -/
theorem chartPoint_eq_of_span_eq {d : ℕ} {M M' : Matrix (Fin d) ι K} {J J' : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) (h' : IsUnit (M'.submatrix id J').det)
    (hspan : Submodule.span K (Set.range M.row) = Submodule.span K (Set.range M'.row)) :
    chartPoint (k := k) M J h = chartPoint M' J' h' := by
  classical
  have hmem : ∀ i, M' i ∈ Submodule.span K (Set.range M.row) := fun i ↦
    hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  choose g hg using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).1 (hmem i)
  have hM' : M' = Matrix.of g * M := by
    ext i j
    rw [← hg i]
    simp [Matrix.mul_apply, Matrix.row]
  subst hM'
  rw [Matrix.submatrix_mul _ _ id id J' Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.det_mul] at h'
  have hg' : IsUnit (Matrix.of g).det := isUnit_of_mul_isUnit_left h'
  have h'' : IsUnit (M.submatrix id J').det := isUnit_of_mul_isUnit_right h'
  rw [chartPoint_mul M hg' J' h'']
  exact point_eq_point M _ _ _ _ _ _

end Grassmannian
