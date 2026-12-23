/-
Tests of the condition that short loops vanish.
-/
import Canon.FieldTheory.BVBFV.LieTheory.Sanity
import Canon.Lemmas.FurtherNotions.BVBFV.ShortLoopKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Model
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.ShortLoop
import Canon.FieldTheoryResults.BVBFV.ShortLoop

/-!
# Tests of the condition that short loops vanish
-/

namespace FieldTheoryResults.BVBFV.ResidualSpace

noncomputable section

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV Manifold Manifold.LocalCohomology

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **BF theory of a unimodular Lie algebra** has no short loops, whatever the residual fields. -/
theorem shortLoopsVanish_bf [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (b : Module.Basis ι ℝ 𝔤) (h : ∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0) :
    W.ShortLoopsVanish (BFLikeTheory.bf n P.M b) := by
  classical
  exact Or.inl ((BFLikeTheory.isUnimodular_toInteraction _).1 (isUnimodular_bf b h))

variable {W} in
/-- If short loops vanish, a vertex with an edge to itself **adds nothing to the master equation**:
the contraction of the theory by which it enters a graph is zero wherever the differential of the
form of such an edge is not. -/
theorem ShortLoopsVanish.smul_eq_zero (h : W.ShortLoopsVanish V) (w : List (ι ⊕ ι)) (x : P.M) :
    V.loopCoefficient w x ![] • W.shortLoopDifferential x = 0 := by
  rcases h with h | h
  · rw [h, zero_smul]
  · rw [h]
    exact smul_zero _

/-- **If the Euler characteristic `χ(M, ∂₁M)` is not zero**, only unimodular theories have no short
loops. -/
theorem shortLoopsVanish_iff_isUnimodular (h : ∑ r, (-1 : ℝ) ^ W.deg r ≠ 0) :
    W.ShortLoopsVanish V ↔ V.IsUnimodular := by
  refine ⟨fun hV => hV.resolve_right fun h0 => h ?_, Or.inl⟩
  have h1 : integral (𝓡∂ (n + 1)) P.orientation W.shortLoopDifferential =
      (-1) ^ n * ∑ r, (-1) ^ W.deg r := by
    refine (W.integral_sum_wedge _).trans ((Finset.sum_congr rfl fun r _ => ?_).trans
      (Finset.mul_sum ..).symm)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (W.deg_le r)
    rw [hm, Nat.add_sub_cancel_left, ← pow_add, ← pow_add]
    exact neg_one_pow_congr (by simp only [Nat.even_add, Nat.even_mul]; tauto)
  have h2 : integral (𝓡∂ (n + 1)) P.orientation
      (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ) = 0 := by
    rw [← zero_smul ℝ (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ),
      integral_smul_form _ _ _ (by simp), zero_mul]
  rw [← h0] at h2
  exact (mul_eq_zero.1 (h1.symm.trans h2)).resolve_left (pow_ne_zero _ (by norm_num))

/-- The Lie algebra of dimension two with `⁅e₀, e₁⁆ = e₁`. -/
@[reducible]
def affineLie : LieRing (Fin 2 → ℝ) where
  bracket x y := ![0, x 0 * y 1 - x 1 * y 0]
  add_lie x y z := by ext i; fin_cases i <;> simp; ring
  lie_add x y z := by ext i; fin_cases i <;> simp; ring
  lie_self x := by ext i; fin_cases i <;> simp; ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp; ring

/-- **On an interval with one end in each representation** there are no residual fields, and no
theory has short loops: not even BF theory of a Lie algebra that is not unimodular. -/
theorem exists_shortLoopsVanish_not_isUnimodular :
    ∃ V : BFLikeTheory 0 TwoVertexNeeded.space.M (1 : Fin 2 → ℤ), ¬ V.IsUnimodular ∧
      (ofBases TwoVertexNeeded.coordinates).ShortLoopsVanish V := by
  let := affineLie
  have hl : ∀ x y : Fin 2 → ℝ, ⁅x, y⁆ = ![0, x 0 * y 1 - x 1 * y 0] := fun _ _ => rfl
  let : LieAlgebra ℝ (Fin 2 → ℝ) := ⟨fun t x y => by ext i; fin_cases i <;> simp [hl]; ring⟩
  have : IsEmpty (ofBases TwoVertexNeeded.coordinates).Res :=
    inferInstanceAs (IsEmpty TwoVertexNeeded.data.Res)
  have : Nonempty TwoVertexNeeded.space.M := inferInstanceAs (Nonempty unitInterval)
  refine ⟨BFLikeTheory.bf 0 _ (Pi.basisFun ℝ (Fin 2)), fun h => ?_,
    Or.inr (Finset.sum_of_isEmpty _)⟩
  have := (LieTheory.isUnimodular_bf_iff (Pi.basisFun ℝ (Fin 2))).1 h ![1, 0]
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2))] at this
  simp [Matrix.trace, hl] at this

/-- **On the 3-sphere**, although its Euler characteristic is zero, split Chern–Simons theory of the
two by two matrices has short loops for some gauge fixing. -/
theorem exists_not_shortLoopsVanish :
    ∃ (g : GaugeFixing threeSphere) (c : ResidualBases g)
      (V : BFLikeTheory 2 threeSphere.M (1 : Fin 2 → ℤ)), ¬ (ofBases c).ShortLoopsVanish V := by
  have : Nonempty threeSphere.M := BordismB.nonempty_sphere_carrier 2
  have : IsEmpty threeSphere.N := inferInstanceAs
    (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨g, c, x, u, hu⟩ := FurtherNotions.BVBFV.exists_shortLoopDifferential_ne_zero threeSphere
  obtain ⟨B, e, hB, he, -, -, -, hV⟩ :=
    LieTheory.exists_splitChernSimons_matrices (M := threeSphere.M)
  refine ⟨g, c, _, not_or.2 ⟨hV, fun h => hu ?_⟩⟩
  refine ((ofBases c).shortLoopDifferential_apply x u).symm.trans ?_
  rw [h]
  rfl

end

end FieldTheoryResults.BVBFV.ResidualSpace
