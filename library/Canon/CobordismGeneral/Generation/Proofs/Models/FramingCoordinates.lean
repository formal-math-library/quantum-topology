import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Canon.Lemmas.CobordismGeneral.Sites.ProjectionTransport
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coordinates adapted to a family of framings

Over a simplex of framings of `k` vectors in `n` coordinates there are linear coordinates, moving
continuously, in which the first `k` coordinates are the products with the vectors and span their
span, and the others span what is orthogonal to it: on the span the inverse Gram matrix gives
them, off it a constant complement is transported along the family of projections.

## Main results

* `CobordismGeneral.Generation.exists_framing_coordinates`: the coordinates.
-/

open Matrix Function Set

noncomputable section

namespace CobordismGeneral.Generation

variable {k n l : ℕ}

/-- **Coordinates adapted to framings.** -/
theorem exists_framing_coordinates (B : C(Canon.TopologicalSimplex l, FramingSpace k n))
    (hk : k ≤ n) :
    ∃ M : Canon.TopologicalSimplex l → Coord n →L[ℝ] Coord n, Continuous M ∧ ∀ s,
      Bijective (M s) ∧ (∀ w a, (B s).1 a ⬝ᵥ M s w = w (Fin.castLE hk a)) ∧
        (∀ w, (∀ a, w (Fin.castLE hk a) = 0) → frameProjection (B s).1 (M s w) = 0) ∧
        ∀ w, (∀ i : Fin n, k ≤ (i : ℕ) → w i = 0) →
          frameProjection (B s).1 (M s w) = M s w := by
  have hB : Continuous fun s ↦ (B s).1 := continuous_subtype_val.comp B.continuous
  -- the complements of the spans, transported from a base point
  let P : Canon.TopologicalSimplex l → Coord n →L[ℝ] Coord n := fun s ↦
    LinearMap.toContinuousLinearMap (frameProjection (B s).1)
  have hP : ∀ s u, P s u = frameProjection (B s).1 u := fun _ _ ↦ rfl
  have hPc : Continuous P := continuous_clm_apply.2 fun u ↦
    continuous_frameProjection hB (fun s ↦ (B s).2) continuous_const
  obtain ⟨U, hU, hU'⟩ := exists_transport_projection (convex_stdSimplex ℝ (Fin (l + 1)))
    (isCompact_stdSimplex ℝ (Fin (l + 1))) (stdSimplex.vertex 0) hPc fun s ↦
      ContinuousLinearMap.ext fun u ↦ frameProjection_idempotent (B s).2 u
  set K : Submodule ℝ (Coord n) := LinearMap.ker (frameProjection (B (stdSimplex.vertex 0)).1)
  have hdim : Module.finrank ℝ K = n - k := by
    have h₁ := (frameProjection (B (stdSimplex.vertex 0)).1).finrank_range_add_finrank_ker
    rw [finrank_range_frameProjection (B _).2, Module.finrank_fin_fun] at h₁
    change k + Module.finrank ℝ K = n at h₁
    omega
  let head : Coord n →L[ℝ] Coord k :=
    LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ (Fin.castLE hk))
  let tail : Coord n →L[ℝ] Coord n := LinearMap.toContinuousLinearMap <|
    (K.subtype ∘ₗ ((Module.finBasisOfFinrankEq ℝ K hdim).equivFun.symm : _ →ₗ[ℝ] K)) ∘ₗ
      LinearMap.funLeft ℝ ℝ fun i : Fin (n - k) ↦ (⟨k + i, by omega⟩ : Fin n)
  have htail : ∀ w, frameProjection (B (stdSimplex.vertex 0)).1 (tail w) = 0 := fun w ↦
    LinearMap.mem_ker.1 (Subtype.property _)
  -- the combinations with given values
  let S : Canon.TopologicalSimplex l → Coord k →L[ℝ] Coord n := fun s ↦
    LinearMap.toContinuousLinearMap
      ((Matrix.of (B s).1)ᵀ * (gramMatrix (B s).1)⁻¹).mulVecLin
  have hSc : Continuous S := continuous_clm_apply.2 fun x ↦
    (hB.matrixOf.matrix_transpose.matrix_mul
      (continuous_inv_gramMatrix hB fun s ↦ (B s).2)).matrix_mulVec continuous_const
  have hS : ∀ s x, framingRows (B s).1 (S s x) = x ∧
      frameProjection (B s).1 (S s x) = S s x := fun s x ↦ by
    have hx : S s x = ((Matrix.of (B s).1)ᵀ * (gramMatrix (B s).1)⁻¹) *ᵥ x := rfl
    have h₁ : framingRows (B s).1 (S s x) = x := by
      rw [framingRows, hx, mulVec_mulVec, ← Matrix.mul_assoc, ← gramMatrix,
        mul_nonsing_inv _ (isUnit_det_gramMatrix (B s).2), one_mulVec]
    refine ⟨h₁, ?_⟩
    conv_rhs => rw [hx, ← h₁, framingRows, mulVec_mulVec]
    rfl
  have hzero : ∀ s w, frameProjection (B s).1 (U s (tail w)) = 0 := fun s w ↦
    (DFunLike.congr_fun (hU' s).2 (tail w)).trans (by
      change U s (P _ (tail w)) = 0
      rw [hP, htail, map_zero])
  refine ⟨fun s ↦ (S s).comp head + (U s).comp tail,
    (hSc.clm_comp continuous_const).add (hU.clm_comp continuous_const), fun s ↦ ?_⟩
  have hrow : ∀ w a, (B s).1 a ⬝ᵥ (S s (head w) + U s (tail w)) = w (Fin.castLE hk a) :=
      fun w a ↦ by
    rw [dotProduct_add, ← framingRows_apply, ← framingRows_apply, (hS s _).1,
      (frameProjection_eq_zero_iff (B s).2).1 (hzero s w), Pi.zero_apply, add_zero]
    rfl
  have hinj : Injective ((S s).comp head + (U s).comp tail) :=
    (injective_iff_map_eq_zero _).2 fun w hw ↦ by
    have hh : ∀ a, w (Fin.castLE hk a) = 0 := fun a ↦ by
      rw [← hrow w a]
      change _ ⬝ᵥ ((S s).comp head + (U s).comp tail) w = 0
      rw [hw, dotProduct_zero]
    have ht : U s (tail w) = 0 := by
      have e : S s (head w) + U s (tail w) = 0 := hw
      rwa [show head w = 0 from funext hh, map_zero, zero_add] at e
    obtain ⟨u, hu⟩ := (hU' s).1
    have ht' : tail w = 0 := by
      have e : (↑u⁻¹ : Coord n →L[ℝ] Coord n) (U s (tail w)) = tail w := by
        rw [← hu]
        exact DFunLike.congr_fun u.inv_mul (tail w)
      rw [← e, ht, map_zero]
    refine funext fun i ↦ ?_
    by_cases hi : (i : ℕ) < k
    · exact hh ⟨i, hi⟩
    · have e : LinearMap.funLeft ℝ ℝ (fun i : Fin (n - k) ↦ (⟨k + i, by omega⟩ : Fin n)) w = 0 :=
        (Module.finBasisOfFinrankEq ℝ K hdim).equivFun.symm.map_eq_zero_iff.1 (Subtype.ext ht')
      have e' := congrFun e ⟨(i : ℕ) - k, by omega⟩
      rw [LinearMap.funLeft_apply, Pi.zero_apply] at e'
      rwa [show (⟨k + ((i : ℕ) - k), by omega⟩ : Fin n) = i from Fin.ext (by simp; omega)] at e'
  refine ⟨⟨hinj, (LinearMap.injective_iff_surjective (f := (((S s).comp head + (U s).comp tail :
    Coord n →L[ℝ] Coord n) : Coord n →ₗ[ℝ] Coord n))).1 hinj⟩, hrow, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · change frameProjection (B s).1 (S s (head w) + U s (tail w)) = 0
    rw [show head w = 0 from funext hw, map_zero, zero_add, hzero]
  · have ht : tail w = 0 := by
      have e : LinearMap.funLeft ℝ ℝ (fun i : Fin (n - k) ↦ (⟨k + i, by omega⟩ : Fin n)) w = 0 :=
        funext fun i ↦ hw _ (by simp)
      simp only [tail, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, e, map_zero]
    change frameProjection (B s).1 (S s (head w) + U s (tail w)) = S s (head w) + U s (tail w)
    rw [ht, map_zero, add_zero, (hS s _).2]

end CobordismGeneral.Generation
