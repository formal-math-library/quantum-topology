import Canon.Lemmas.ComplementaryLemmas.DualPoissonGL2.Bracket
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The linear part of the Poisson bracket

The Poisson bracket on the pairs of triangular matrices is zero at the unit, and its linear part
there is a Lie bracket on the differentials of functions, given by those of the coordinates.

## Main results

* `ComplementaryLemmas.BorelPair.map_bracket`.
-/

namespace ComplementaryLemmas.BorelPair

variable {Q : Type} [CommRing Q] [Algebra ℚ Q] (X : BorelPair Q) {B : PoissonAlgebra ℚ Q}
  {ε : Q →ₐ[ℚ] ℚ}

/-- The bracket is zero at the unit. -/
theorem counit_bracket (hB : X.IsStandard B.bracket) (ha : ε X.a = 1) (hd : ε X.d = 1)
    (hb : ε X.b = 0) (hc : ε X.c = 0) (x y : Q) : ε (B.bracket x y) = 0 := by
  have ha' : ε X.a' = 1 := by simpa [ha] using congrArg ε X.a_mul
  have hd' : ε X.d' = 1 := by simpa [hd] using congrArg ε X.d_mul
  have h := X.bracket_eq_zero ε (B := B.bracket.compr₂ ε.toLinearMap)
    (fun x y => by simp [B.bracket_skew_and_leibniz.1 x y])
    (fun x y z => by simp [B.leibniz]; ring) (by simp [hB.a_d]) (by simp [hB.a_b, hb])
    (by simp [hB.a_c, hc]) (by simp [hB.d_b, hb]) (by simp [hB.d_c, hc])
    (by simp [hB.b_c, ha, hd, ha', hd'])
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- **The linear part of the bracket** is a Lie bracket if it is so on the coordinates. -/
theorem map_bracket (hB : X.IsStandard B.bracket) (ha : ε X.a = 1) (hd : ε X.d = 1)
    (hb : ε X.b = 0) (hc : ε X.c = 0) {L : Type*} [LieRing L] [LieAlgebra ℚ L] (δ : Q →ₗ[ℚ] L)
    (hδ : ∀ x y, δ (x * y) = ε x • δ y + ε y • δ x) (had : ⁅δ X.a, δ X.d⁆ = 0)
    (hab : ⁅δ X.a, δ X.b⁆ = -(1 / 2 : ℚ) • δ X.b) (hac : ⁅δ X.a, δ X.c⁆ = (1 / 2 : ℚ) • δ X.c)
    (hdb : ⁅δ X.d, δ X.b⁆ = (1 / 2 : ℚ) • δ X.b) (hdc : ⁅δ X.d, δ X.c⁆ = -(1 / 2 : ℚ) • δ X.c)
    (hbc : ⁅δ X.b, δ X.c⁆ = (2 : ℚ) • (δ X.a - δ X.d)) (x y : Q) :
    δ (B.bracket x y) = ⁅δ x, δ y⁆ := by
  have ha' : ε X.a' = 1 := by simpa [ha] using congrArg ε X.a_mul
  have hd' : ε X.d' = 1 := by simpa [hd] using congrArg ε X.d_mul
  have h1 : δ 1 = 0 := by simpa using hδ 1 1
  have inv : ∀ {z z' : Q}, z * z' = 1 → ε z = 1 → ε z' = 1 → δ z' = -δ z := fun {z z'} h h2 h3 => by
    have h4 := hδ z z'
    rw [h, h1, h2, h3, one_smul, one_smul] at h4
    exact eq_neg_of_add_eq_zero_left h4.symm
  have hk : ∀ (k : ℚ) z, δ (algebraMap ℚ Q k * z) = k • δ z := fun k z => by
    rw [← Algebra.smul_def, map_smul]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro ℓ
  let E : Q →ₗ[ℚ] Q →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ (fun x y => ℓ (δ (B.bracket x y) - ⁅δ x, δ y⁆))
    (fun x x' y => by simp; ring) (fun k x y => by simp; ring) (fun x y y' => by simp; ring)
    (fun k x y => by simp; ring)
  have hE : ∀ x y, E x y = ℓ (δ (B.bracket x y) - ⁅δ x, δ y⁆) := fun x y => rfl
  have h := X.bracket_eq_zero ε (B := E) (fun x y => ?_) (fun x y z => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · exact LinearMap.congr_fun (LinearMap.congr_fun h x) y
  · have h1 : ⁅δ y, δ x⁆ = -⁅δ x, δ y⁆ := (lie_skew _ _).symm
    rw [hE, hE, B.bracket_skew_and_leibniz.1 x y, h1, map_neg δ, ← map_neg ℓ, neg_sub_neg, neg_sub]
  · simp only [hE, B.leibniz, map_add, hδ, X.counit_bracket hB ha hd hb hc, map_sub, lie_add,
      lie_smul, map_smul, smul_eq_mul, zero_mul]
    ring
  · rw [hE, hB.a_d, had, map_zero, sub_zero, map_zero]
  · rw [hE, hB.a_b, hab, map_neg, hk, hδ, ha, hb, one_smul, zero_smul, add_zero, neg_smul, sub_self,
      map_zero]
  · rw [hE, hB.a_c, hac, hk, hδ, ha, hc, one_smul, zero_smul, add_zero, sub_self, map_zero]
  · rw [hE, hB.d_b, hdb, hk, hδ, hd, hb, one_smul, zero_smul, add_zero, sub_self, map_zero]
  · rw [hE, hB.d_c, hdc, map_neg, hk, hδ, hd, hc, one_smul, zero_smul, add_zero, neg_smul, sub_self,
      map_zero]
  · rw [hE, hB.b_c, hbc, map_sub δ, hδ, hδ, ha, hd, ha', hd', inv X.a_mul ha ha',
      inv X.d_mul hd hd', one_smul, one_smul, one_smul, one_smul, two_smul, sub_eq_zero.2, map_zero]
    abel

end ComplementaryLemmas.BorelPair
