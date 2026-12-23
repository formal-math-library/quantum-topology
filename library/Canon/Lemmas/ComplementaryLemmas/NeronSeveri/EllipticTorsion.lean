/-
Points of order two on elliptic curves, and their Tate modules.
-/
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.EllipticCurve
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.CompatibleSystem
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Nondegenerate

/-!
# Elliptic curves have points of order two

An elliptic curve over a field of characteristic zero has a geometric point of order two. So its
rational Tate module is not zero.

## Main results

* `ComplementaryLemmas.NeronSeveri.exists_sq_eq_one`: the point of order two.
* `ComplementaryLemmas.NeronSeveri.nontrivial_rationalAdelicTateModule_ellipticCurve`: `V_f E` is not zero.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open FurtherNotions.WeierstrassScheme Polynomial
open scoped TensorProduct WeierstrassCurve.Projective

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

variable {K : Type u} [Field K] [CharZero K]

/-- An elliptic curve over an algebraically closed field of characteristic zero has a point of
order two. -/
theorem exists_point_add_self [IsAlgClosed K] (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    ∃ P : W.Point, P ≠ 0 ∧ P + P = 0 := by
  classical
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ : K[X]) (by
      rw [show degree (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ : K[X]) = 3 by
        compute_degree!]
      exact three_ne_zero)
  simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
  have h : W.toAffine.Equation x (-(W.a₁ * x + W.a₃) / 2) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hx
    field_simp
    linear_combination -hx
  have h' := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).1 h
  let P : W.toAffine.Point := .some _ _ h'
  have hP : P + P = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by
    rw [WeierstrassCurve.Affine.negY]
    ring)
  refine ⟨(WeierstrassCurve.Projective.Point.toAffineAddEquiv W).symm P, ?_, ?_⟩
  · rw [ne_eq, EmbeddingLike.map_eq_zero_iff]
    exact WeierstrassCurve.Affine.Point.some_ne_zero h'
  · rw [← map_add, hP, map_zero]

/-- An elliptic curve has a geometric point of order two. -/
theorem exists_sq_eq_one (R : Type v) [CommRing R] (W : WeierstrassCurve.Projective K)
    [W.IsElliptic] :
    ∃ x : geometricPointOver K ⟶ (ellipticCurve R W).toOver, x ≠ 1 ∧ x ^ 2 = 1 := by
  obtain ⟨P, hP, hP'⟩ := exists_point_add_self (W⁄(AlgebraicClosure K))
  obtain ⟨x, hx⟩ := toPoint_surjective (W := W) P
  have h1 : toPoint (W := W) (K := AlgebraicClosure K)
      (1 : geometricPointOver K ⟶ (ellipticCurve R W).toOver) = 0 :=
    toPoint_zeroSection W (toUnit _)
  refine ⟨x, ?_, toPoint_injective ?_⟩
  · rintro rfl
    exact hP (hx.symm.trans h1)
  · refine ((congrArg toPoint (pow_two (M := geometricPointOver K ⟶ (ellipticCurve R W).toOver)
      x)).trans (toPoint_add W (lift x x))).trans ?_
    rw [lift_fst, lift_snd, hx, hP', h1]

variable [IsAlgClosed K]

/-- The rational Tate module of an elliptic curve is not zero. -/
theorem nontrivial_rationalAdelicTateModule_ellipticCurve (R : Type v) [CommRing R]
    (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    Nontrivial (rationalAdelicTateModule (ellipticCurve R W).toOver) := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (ellipticCurve R W).toOver.hom
  have : IsAbelianVariety (ellipticCurve R W).toOver := { connectedSpace := inferInstance }
  obtain ⟨x, hx, hx2⟩ := exists_sq_eq_one R W
  obtain ⟨y, hy₁, hy, h⟩ := WeilPairing.exists_compatible_system (m := 2)
    (fun n hn e => WeilPairing.exists_geometricPoint_pow_eq hn e) hx2
  let t : adelicTateModule (ellipticCurve R W).toOver := ⟨y, hy₁, hy⟩
  refine ⟨(1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul t, 0, fun h0 => hx ?_⟩
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ)
    (f := TensorProduct.mk ℤ ℚ (Additive (adelicTateModule (ellipticCurve R W).toOver)) 1)
    (h0.trans (TensorProduct.tmul_zero _ _).symm)
  let n : ℕ+ := ⟨c.1.natAbs, Int.natAbs_pos.2 (nonZeroDivisors.ne_zero c.2)⟩
  have h1 : (n : ℕ) • Additive.ofMul t = 0 := by
    rw [PNat.mk_coe, natAbs_nsmul_eq_zero]
    exact hc.trans (smul_zero c)
  rw [← h, ← hy 2 n]
  exact congrFun (congrArg (fun s => s.toMul.1) h1) (2 * n)

end ComplementaryLemmas.NeronSeveri

end
