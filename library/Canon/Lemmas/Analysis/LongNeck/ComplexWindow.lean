/-
Windows of complex linear operators on a piece.
-/
import Canon.Lemmas.Analysis.LongNeck.GluedFlow
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Windows of complex linear operators

All windows of an operator with the same interval have the same dimension.  If the operator and
the inclusion commute with a complex structure which is orthogonal on the target, the projection
of the structure to the image of a window is skew and injective, so the dimension is even and a
flow of such operators has even parity on the piece.

## Main results

* `SpectralFlow.HasWindow.finrank_eq`: the dimension of a window.
* `SpectralFlow.HasWindow.even_finrank`: it is even for a complex linear operator.
* `LongNeck.negOnePow_pieceFlow_eq_one`: a complex linear path has parity one.
-/

open Module
open scoped RealInnerProductSpace
open SpectralFlow (HasWindow)

noncomputable section

namespace LongNeck

/-- A space with an injective skew map has even dimension. -/
theorem even_finrank_of_skew {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] (A : K →ₗ[ℝ] K) (hA : Function.Injective A)
    (hskew : ∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫) : Even (finrank ℝ K) := by
  set e := stdOrthonormalBasis ℝ K
  set N := LinearMap.toMatrix e.toBasis e.toBasis A
  have hN : N.transpose = -N := by
    ext i j
    simp only [N, Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rw [real_inner_comm, hskew]
  have hne : N.det ≠ 0 := by
    rw [LinearMap.det_toMatrix]
    exact fun h => (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.2 hA)
  by_contra hodd
  have h := Matrix.det_transpose N
  rw [hN, Matrix.det_neg, Fintype.card_fin, (Nat.not_even_iff_odd.1 hodd).neg_one_pow] at h
  exact hne (by linarith)

variable {Z M : Type*} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  {k t : Z →ₗ[ℝ] M} {c r η η' : ℝ} {W W' : Submodule ℝ Z}

/-- A vector of the lower side orthogonal to a window is zero. -/
theorem _root_.SpectralFlow.HasWindow.eq_zero_of_le (h : HasWindow k t c r η W) (h' : η + η' > 0) {z : Z}
    (hz : k z ∈ (W.map k)ᗮ) (hle : ‖t z - c • k z‖ ≤ (r - η') * ‖k z‖) : k z = 0 := by
  have := h.le_outer z hz
  exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (k z)]) (norm_nonneg _))

/-- A window is at most as big as another one with the same interval. -/
theorem _root_.SpectralFlow.HasWindow.finrank_le (h : HasWindow k t c r η W) (h' : HasWindow k t c r η' W')
    (hη : η + η' > 0) : finrank ℝ W ≤ finrank ℝ W' := by
  have := h.finite
  have := h'.finite
  let P : W →ₗ[ℝ] W'.map k :=
    ((W'.map k).orthogonalProjectionOnto : M →ₗ[ℝ] W'.map k) ∘ₗ k ∘ₗ W.subtype
  have hP : Function.Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun z hz => Subtype.ext ?_
    have h0 := h'.eq_zero_of_le (η' := η) (by linarith)
      (Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hz) (h.inner_le z z.2)
    exact h.injOn z z.2 h0
  exact (LinearMap.finrank_le_finrank_of_injective hP).trans (Submodule.finrank_map_le k W')

/-- **The dimension of a window** depends only on the operator and the interval. -/
theorem _root_.SpectralFlow.HasWindow.finrank_eq (h : HasWindow k t c r η W) (h' : HasWindow k t c r η' W')
    (hη : η + η' > 0) : finrank ℝ W = finrank ℝ W' :=
  le_antisymm (h.finrank_le h' hη) (h'.finrank_le h (by linarith))

/-- **A window of a complex linear operator has even dimension.** -/
theorem _root_.SpectralFlow.HasWindow.even_finrank (h : HasWindow k t c r η W) (hη : 0 < η) (JZ : Z →ₗ[ℝ] Z)
    (J : M →ₗᵢ[ℝ] M) (hJ : ∀ x, J (J x) = -x) (hk : ∀ z, k (JZ z) = J (k z))
    (ht : ∀ z, t (JZ z) = J (t z)) : Even (finrank ℝ W) := by
  have := h.finite
  set A : W.map k →ₗ[ℝ] W.map k :=
    ((W.map k).orthogonalProjectionOnto : M →ₗ[ℝ] W.map k) ∘ₗ J.toLinearMap ∘ₗ (W.map k).subtype
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun x hx => Subtype.ext ?_
    obtain ⟨z, hz, hzx⟩ := x.2
    have horth : k (JZ z) ∈ (W.map k)ᗮ := by
      rw [hk, hzx]
      exact Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hx
    have hle : ‖t (JZ z) - c • k (JZ z)‖ ≤ (r - η) * ‖k (JZ z)‖ := by
      rw [ht, hk, ← map_smul, ← map_sub, J.norm_map, J.norm_map]
      exact h.inner_le z hz
    have h0 := h.eq_zero_of_le (η' := η) (by linarith) horth hle
    rw [hk, hzx] at h0
    exact J.injective (h0.trans J.map_zero.symm)
  have he := even_finrank_of_skew A hA fun x y => by
    simp only [A, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      LinearIsometry.coe_toLinearMap, Submodule.coe_subtype]
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← J.inner_map_map (x : M) (J y), hJ,
      inner_neg_right, neg_neg]
  have hinj : Function.Injective (k ∘ₗ W.subtype) :=
    (injective_iff_map_eq_zero _).2 fun z hz => Subtype.ext (h.injOn z z.2 hz)
  have hr : LinearMap.range (k ∘ₗ W.subtype) = W.map k := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rwa [← hr, LinearMap.finrank_range_of_inj hinj] at he

/-- **A complex linear path has parity one**, whatever its windows. -/
theorem negOnePow_pieceFlow_eq_one {n : ℕ} {c r η c' r' η' : ℕ → ℝ}
    {t t' : ℕ → Z →ₗ[ℝ] M} {W₀ W₁ : ℕ → Submodule ℝ Z} (JZ : Z →ₗ[ℝ] Z) (J : M →ₗᵢ[ℝ] M)
    (hJ : ∀ x, J (J x) = -x) (hk : ∀ z, k (JZ z) = J (k z))
    (ht : ∀ m < n, ∀ z, t m (JZ z) = J (t m z)) (ht' : ∀ m < n, ∀ z, t' m (JZ z) = J (t' m z))
    (hleft : ∀ m < n, 0 < η m ∧ HasWindow k (t m) (c m) (r m) (η m) (W₀ m))
    (hright : ∀ m < n, 0 < η' m ∧ HasWindow k (t' m) (c' m) (r' m) (η' m) (W₁ m)) :
    (pieceFlow n W₀ W₁).negOnePow = 1 := by
  refine Int.negOnePow_even _ ?_
  unfold pieceFlow
  refine Finset.even_sum _ fun m hm => Even.sub ?_ ?_
  · exact_mod_cast (hright m (Finset.mem_range.1 hm)).2.even_finrank
      (hright m (Finset.mem_range.1 hm)).1 JZ J hJ hk (ht' m (Finset.mem_range.1 hm))
  · exact_mod_cast (hleft m (Finset.mem_range.1 hm)).2.even_finrank
      (hleft m (Finset.mem_range.1 hm)).1 JZ J hJ hk (ht m (Finset.mem_range.1 hm))

end LongNeck

end
