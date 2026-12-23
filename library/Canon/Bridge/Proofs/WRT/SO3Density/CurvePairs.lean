/-
The curve operators of a splitting in an orthonormal basis as curve operators of the density
argument.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.UnitaryTwist
import Canon.Bridge.Proofs.WRT.SO3Implementers.Twist
import Canon.Bridge.Proofs.WRT.SO3Implementers.TwistColours
import Canon.Lemmas.WRT.LarsenWang.ChainShift
import Canon.Lemmas.WRT.LarsenWang.TorusDensity

/-!
# Curves as operators of the density argument

In a basis orthonormal for a Hermitian form of the skein theory, the matrix of a simple closed
curve gives a curve operator, two curves crossing once give a torus pair and disjoint curves
commute.

## Main results

* `WRT.HeegaardSplitting.isCurveOperator_curve`, `WRT.HeegaardSplitting.isTorusPair_crossOnce`,
  `WRT.HeegaardSplitting.commute_curve_of_disjoint`: single curves and pairs.
-/

noncomputable section

open Set Function Polynomial Finset
open scoped Manifold ContDiff

namespace WRT.HeegaardSplitting

open Skein
open WRT.LarsenWang (IsCurveOperator IsTorusPair IsCommutingPair colourValue
  powerValue powerDiff SerreRelation)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} {s : HeegaardSplitting o g} {A : ℂˣ} {n m : ℕ}
  {b : Module.Basis (Fin n) ℂ (BHMVSpace s ℂ A)}
  {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)}
  (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) (hm : 1 ≤ m)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))

/-- The operator on the coordinates of an element of the skein algebra. -/
def coordinateOperator (b : Module.Basis (Fin n) ℂ (BHMVSpace s ℂ A))
    (ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)) :
    Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n)) :=
  ((Matrix.toLpLinAlgEquiv 2).toAlgHom.comp (LinearMap.toMatrixAlgEquiv b).toAlgHom).comp ρ

omit [CompactSpace S] in
/-- The operator on the coordinates is that of the matrix. -/
theorem coordinateOperator_apply (x : Skein.SkeinAlgebra o ℂ A) :
    coordinateOperator b ρ x =
      Matrix.toEuclideanLin (LinearMap.toMatrixAlgEquiv b (ρ x)) := rfl

include hρ hm hA in
/-- A polynomial vanishing at the colours kills a curve. -/
theorem aeval_curve_eq_zero (a : Canon.SimpleClosedCurve (𝓡 2) S) {Q : ℂ[X]}
    (hQ : ∀ k < m, Q.eval (colourValue A k) = 0) :
    aeval (ρ (curveClass o ℂ A a.range)) Q = 0 := by
  obtain ⟨hS, hC⟩ := s.aeval_skeinOperator_curveClass_eq_zero hm hA ρ hρ a
  refine Canon.Skein.aeval_eq_zero_of_eval_loopEigen_of_odd (IsPrimitiveRoot.coe_units_iff.1 hA)
    hS hC fun j hj => ?_
  have h := hQ (m - 1 - j) (by omega)
  rwa [Canon.Skein.colourValue_eq_loopEigen hA (by omega),
    show m - 1 - (m - 1 - j) = j by omega] at h

variable {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
  (hB : IsMirrorForm s A B) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

include hρ hm hA hB hb in
/-- **A curve gives a curve operator.** -/
theorem isCurveOperator_curve (a : Canon.SimpleClosedCurve (𝓡 2) S) :
    IsCurveOperator A m (coordinateOperator b ρ (curveClass o ℂ A a.range)) := by
  refine ⟨?_, fun Q hQ => ?_⟩
  · rw [coordinateOperator_apply, Matrix.isSymmetric_toEuclideanLin_iff, hρ]
    exact isHermitian_toMatrix_curveClass hB hb a
  · rw [coordinateOperator, AlgHom.comp_apply, aeval_algHom_apply,
      aeval_curve_eq_zero hρ hm hA a hQ, map_zero]

omit [T2Space S] [CompactSpace S] in
/-- The relations of a twist give the q-Serre relation. -/
theorem serreRelation_of_twist {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    {x y z : Module.End ℂ R}
    (h₁ : (A : ℂ) • (x * y) - (↑A⁻¹ : ℂ) • (y * x) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • z)
    (h₃ : (A : ℂ) • (z * x) - (↑A⁻¹ : ℂ) • (x * z) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • y) :
    SerreRelation A x y := by
  set a : ℂ := (A : ℂ)
  set a' : ℂ := ((A⁻¹ : ℂˣ) : ℂ)
  have haa : a * a' = 1 := A.mul_inv
  have ha'a : a' * a = 1 := A.inv_mul
  have e : (a ^ 2 - a' ^ 2) • (x * z) = a • (x * x * y) - a' • (x * y * x) := by
    rw [← mul_smul_comm, ← h₁, mul_sub, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc]
  have e' : (a ^ 2 - a' ^ 2) • (z * x) = a • (x * y * x) - a' • (y * x * x) := by
    rw [← smul_mul_assoc, ← h₁, sub_mul, smul_mul_assoc, smul_mul_assoc]
  have h3 := congrArg (fun t => (a ^ 2 - a' ^ 2) • t) h₃
  simp only [smul_sub, smul_comm (a ^ 2 - a' ^ 2) a, smul_comm (a ^ 2 - a' ^ 2) a', e, e',
    smul_smul, haa, ha'a, one_smul] at h3
  rw [show a' = a⁻¹ from Units.val_inv_eq_inv_val A] at h3
  rw [SerreRelation, powerValue, powerDiff, zpow_ofNat]
  linear_combination (norm := module) -h3

include hA in
/-- The twist about a curve gives the q-Serre relation with a curve crossing it once. -/
theorem serreRelation_crossOnce (hm : 1 ≤ m) {a a' : Canon.SimpleClosedCurve (𝓡 2) S}
    (h : Surface.CrossOnce a.range a'.range) {φ : Surface.Mod o (∅ : Set S)}
    (hφ : Surface.IsDehnTwist o ∅ a.range φ) :
    SerreRelation A (coordinateOperator b ρ (curveClass o ℂ A a.range))
      (coordinateOperator b ρ (curveClass o ℂ A a'.range)) := by
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨e₁, e₃⟩ := diffeoAct_twist_crossOnce (R := ℂ) (A := A) h (isUnit_sq_sub_inv_sq hm hA)
    hφ hf
  have e₁' := congrArg (coordinateOperator b ρ) e₁
  have e₃' := congrArg (coordinateOperator b ρ) e₃
  simp only [map_sub, map_smul, map_mul] at e₁' e₃'
  exact serreRelation_of_twist e₁' e₃'

include hρ hm hA hB hb in
/-- **Two curves crossing once give a torus pair.** -/
theorem isTorusPair_crossOnce {a a' : Canon.SimpleClosedCurve (𝓡 2) S}
    (h : Surface.CrossOnce a.range a'.range) {φ φ' : Surface.Mod o (∅ : Set S)}
    (hφ : Surface.IsDehnTwist o ∅ a.range φ) (hφ' : Surface.IsDehnTwist o ∅ a'.range φ') :
    IsTorusPair A m (coordinateOperator b ρ (curveClass o ℂ A a.range))
      (coordinateOperator b ρ (curveClass o ℂ A a'.range)) :=
  ⟨isCurveOperator_curve hρ hm hA hB hb a, isCurveOperator_curve hρ hm hA hB hb a',
    serreRelation_crossOnce hA hm h hφ, serreRelation_crossOnce hA hm h.symm hφ'⟩

omit [CompactSpace S] in
/-- **Disjoint curves commute.** -/
theorem commute_curve_of_disjoint {a a' : Canon.SimpleClosedCurve (𝓡 2) S}
    (h : Disjoint a.range a'.range) :
    Commute (coordinateOperator b ρ (curveClass o ℂ A a.range))
      (coordinateOperator b ρ (curveClass o ℂ A a'.range)) := by
  obtain ⟨L, hL⟩ := exists_framedLink_curve a'
  rw [curveClass_eq_mk_of_coe_eq (o := o) (R := ℂ) (A := A) hL]
  refine (KCF.commute_curveClass_mk_of_disjoint_fst o A
    (fun _ _ => BoundarylessManifold.isInteriorPoint) L (h.mono_right ?_)).map _
  rw [hL, fst_image_prod _ (Set.nonempty_Icc.2 (by norm_num))]

end WRT.HeegaardSplitting

end
