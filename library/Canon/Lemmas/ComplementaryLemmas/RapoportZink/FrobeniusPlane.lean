import Canon.Lemmas.FoundationalLemmas.Isocrystal.SlopeSubspace
import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The Frobenius on a plane

The field `K` is the subfield of `L = W(k)[1/p]` fixed by the Frobenius `σ`.

* `FrobeniusPlane.eq_zero_of_frobenius`: if `σ(x) = pᵐx` with `m ≠ 0`, then `x = 0`.
* `FrobeniusPlane.coords`: the coordinates of `L ⊗ K²`.
* `FrobeniusPlane.eq_zero_of_rTensor`: if `σ(x) = pᵐx` in `L ⊗ K²` with `m ≠ 0`, then `x = 0`.
-/

noncomputable section

open TensorProduct WittVector
open scoped Isocrystal

namespace ComplementaryLemmas.FrobeniusPlane

open FoundationalLemmas.Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

/-- If `σ(x) = pᵐx` with `m ≠ 0`, then `x = 0`. -/
theorem eq_zero_of_frobenius {m : ℤ} (hm : m ≠ 0) {x : K(p, k)}
    (h : φ(p, k) x = (p : K(p, k)) ^ m * x) : x = 0 := by
  by_contra hx
  obtain ⟨a, w, rfl⟩ := exists_eq_zpow_mul_unitImage hx
  obtain ⟨w', hw'⟩ := (exists_frobenius_unitImage w).1
  have hp := FractionRing.p_nonzero p k
  rw [map_mul, map_zpow₀, map_natCast, hw', mul_left_comm] at h
  have h' := mul_left_cancel₀ (zpow_ne_zero a hp) h
  rcases hm.lt_or_gt with hm | hm
  · exact prime_zpow_mul_unitImage_ne hm w (w' : WittVector p k) h'.symm
  · refine prime_zpow_mul_unitImage_ne (neg_lt_zero.2 hm) w' (w : WittVector p k) ?_
    rw [h', zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero m hp)]
    rfl

variable (p k) in
/-- The coordinates of `L ⊗ K²`. -/
def coords : (K(p, k) × K(p, k)) ≃ₗ[K(p, k)] K(p, k) ⊗[FractionRing.frobeniusFixedField p k]
    (FractionRing.frobeniusFixedField p k × FractionRing.frobeniusFixedField p k) :=
  (LinearEquiv.prodCongr (Algebra.TensorProduct.rid _ _ _).toLinearEquiv.symm
    (Algebra.TensorProduct.rid _ _ _).toLinearEquiv.symm).trans
    (TensorProduct.prodRight (FractionRing.frobeniusFixedField p k) K(p, k) K(p, k)
      (FractionRing.frobeniusFixedField p k) (FractionRing.frobeniusFixedField p k)).symm

theorem coords_apply (x : K(p, k) × K(p, k)) : coords p k x = x.1 ⊗ₜ (1, 0) + x.2 ⊗ₜ (0, 1) := by
  refine (TensorProduct.prodRight (FractionRing.frobeniusFixedField p k) K(p, k) K(p, k)
    (FractionRing.frobeniusFixedField p k) (FractionRing.frobeniusFixedField p k)).injective ?_
  simp [coords]

theorem rTensor_coords (x : K(p, k) × K(p, k)) :
    (FractionRing.frobeniusAlgEquiv p k).toAlgHom.toLinearMap.rTensor _ (coords p k x) =
      coords p k (φ(p, k) x.1, φ(p, k) x.2) := by
  rw [coords_apply, coords_apply, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
  rfl

/-- If `σ(x) = pᵐx` in `L ⊗ K²` with `m ≠ 0`, then `x = 0`. -/
theorem eq_zero_of_rTensor {m : ℤ} (hm : m ≠ 0)
    {x : K(p, k) ⊗[FractionRing.frobeniusFixedField p k]
      (FractionRing.frobeniusFixedField p k × FractionRing.frobeniusFixedField p k)}
    (h : (FractionRing.frobeniusAlgEquiv p k).toAlgHom.toLinearMap.rTensor _ x =
      (p : K(p, k)) ^ m • x) : x = 0 := by
  obtain ⟨z, rfl⟩ := (coords p k).surjective x
  rw [rTensor_coords, ← map_smul] at h
  have h' := (coords p k).injective h
  have h1 : z = 0 := Prod.ext (eq_zero_of_frobenius hm (congrArg Prod.fst h'))
    (eq_zero_of_frobenius hm (congrArg Prod.snd h'))
  rw [h1]
  exact (coords p k).toLinearMap.map_zero

end ComplementaryLemmas.FrobeniusPlane
