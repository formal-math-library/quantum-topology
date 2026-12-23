/-
The symmetries of the curvature of a Levi-Civita connection.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CurvatureExamples
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CurvatureForm
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Riemannian.Curvature
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# The curvature of a Levi-Civita connection

The curvature `R` of a connection which is compatible with a Riemannian metric has skew values, and
for a connection without torsion it satisfies the first Bianchi identity.  In coordinates the
curvature of the Levi-Civita connection is the Riemann curvature tensor.

## Main results

* `ComparisonTheorems.FramingNumber.IsCurvature.inner_apply`: `⟪R(u, v) w, z⟫ = -⟪w, R(u, v) z⟫`.
* `ComparisonTheorems.FramingNumber.IsCurvature.add_add_eq_zero`:
  `R(u, v) w + R(v, w) u + R(w, u) v = 0`.
* `ComparisonTheorems.FramingNumber.isCurvature_christoffel_iff`: the Riemann curvature tensor.
-/

open Manifold Set VectorField
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  {cov : CovariantDerivative I E (fun x : M => TangentSpace I x)}
  {R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] in
/-- The derivative of a smooth field along a smooth field is smooth, for a smooth connection. -/
theorem contMDiff_cov_apply (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {X Y : (x : M) → TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun x => cov Y x (X x))) :=
  (contMDiffOn_univ.1 (hcov.contMDiff.contMDiff (contMDiffOn_univ.2 hY))).clm_bundle_apply hX

omit [BoundarylessManifold I M] in
/-- **The first Bianchi identity**, for a connection without torsion. -/
theorem IsCurvature.add_add_eq_zero (ht : cov.torsion = 0) (hR : IsCurvature cov R) (x : M)
    (u v w : TangentSpace I x) : R x ![u, v] w + R x ![v, w] u + R x ![w, u] v = 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_apply_eq x u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_apply_eq x v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_vectorField_apply_eq x w
  have h1 {A B : (x : M) → TangentSpace I x} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (y : M) :
      cov B y (A y) = cov A y (B y) + mlieBracket I A B y :=
    sub_eq_iff_eq_add'.1 (cov.torsion_eq_zero_iff.1 ht (hA.mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (by simp)))
  have h2 {A B C : (x : M) → TangentSpace I x} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (hC : CMDiff ∞ (T% C)) : cov (fun y => cov C y (B y)) x (A x) =
        cov (fun y => cov B y (C y)) x (A x) +
          (cov A x (mlieBracket I B C x) + mlieBracket I A (mlieBracket I B C) x) := by
    have hBC := contMDiff_mlieBracket hB hC
    have h3 := cov.isCovariantDerivativeOn.add ((contMDiff_cov_apply hR.1 hC hB).mdifferentiableAt
      (by simp) (x := x)) (hBC.mdifferentiableAt (by simp)) (mem_univ x)
    rw [← h1 hA hBC x, funext fun y => h1 hB hC y]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (A x)) h3
  have h3 {k : WithTop ℕ∞} [ENat.LEInfty k] : minSmoothness ℝ k ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 3) M := .of_le (n := ∞) h3
  have h4 := leibniz_identity_mlieBracket_apply (hX.contMDiffAt.of_le h3 (x := x))
    (hY.contMDiffAt.of_le h3) (hZ.contMDiffAt.of_le h3)
  rw [hR.2 x X Y Z hX.contMDiffAt hY.contMDiffAt hZ.contMDiffAt,
    hR.2 x Y Z X hY.contMDiffAt hZ.contMDiffAt hX.contMDiffAt,
    hR.2 x Z X Y hZ.contMDiffAt hX.contMDiffAt hY.contMDiffAt, h2 hX hY hZ, h2 hY hX hZ,
    h2 hZ hX hY, h4, mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := Z) (W := mlieBracket I X Y), map_neg]
  abel

section Metric

open Bundle

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- **The curvature of a metric connection is skew.** -/
theorem IsCurvature.inner_apply (hm : CovariantDerivative.IsMetricCompatible
      (V := fun x : M => TangentSpace I x) cov) (hR : IsCurvature cov R) (x : M)
    (u v w z : TangentSpace I x) :
    inner ℝ (R x ![u, v] w) z = -inner ℝ w (R x ![u, v] z) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_apply_eq x u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_apply_eq x v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_vectorField_apply_eq x w
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_vectorField_apply_eq x z
  set f : M → ℝ := fun y => inner ℝ (Z y) (W y)
  have hi {A B : (x : M) → TangentSpace I x} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      ContMDiff I 𝓘(ℝ) ∞ fun y => (inner ℝ (A y) (B y) : ℝ) :=
    ContMDiff.inner_bundle (E := fun x : M => TangentSpace I x) (F := E) hA hB
  have hd {A B : (x : M) → TangentSpace I x} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (y : M) (c : TangentSpace I y) : mvfderiv I (fun y => (inner ℝ (A y) (B y) : ℝ)) y c =
        inner ℝ (cov A y c) (B y) + inner ℝ (A y) (cov B y c) :=
    hm.mvfderiv_inner_eq (fun _ => c) (hA.mdifferentiableAt (by simp) (x := y))
      (hB.mdifferentiableAt (by simp) (x := y))
  have h2 {A B : (x : M) → TangentSpace I x} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      mvfderiv I (fun y => mvfderiv I f y (B y)) x (A x) =
        inner ℝ (cov (fun y => cov Z y (B y)) x (A x)) (W x) +
          inner ℝ (cov Z x (B x)) (cov W x (A x)) + (inner ℝ (cov Z x (A x)) (cov W x (B x)) +
          inner ℝ (Z x) (cov (fun y => cov W y (B y)) x (A x))) := by
    have hZB := contMDiff_cov_apply hR.1 hB hZ
    have hWB := contMDiff_cov_apply hR.1 hB hW
    rw [funext fun y => hd hZ hW y (B y), mvfderiv_fun_add ((hi hZB hW).mdifferentiableAt (by simp))
      ((hi hZ hWB).mdifferentiableAt (by simp))]
    exact congrArg₂ (· + ·) (hd hZB hW x (A x)) (hd hZ hWB x (A x))
  have h3 : mvfderiv I f x (mlieBracket I X Y x) =
      mvfderiv I (fun y => mvfderiv I f y (Y y)) x (X x) -
        mvfderiv I (fun y => mvfderiv I f y (X y)) x (Y x) :=
    mfderiv_mlieBracket_apply (X := ![X, Y]) (fun i => by fin_cases i <;> assumption) 0 1
      (hi hZ hW) x
  rw [hd hZ hW, h2 hX hY, h2 hY hX] at h3
  rw [hR.2 x X Y Z hX.contMDiffAt hY.contMDiffAt hZ.contMDiffAt,
    hR.2 x X Y W hX.contMDiffAt hY.contMDiffAt hW.contMDiffAt]
  simp only [inner_sub_left, inner_sub_right]
  linarith

end Metric

/-- **The Riemann curvature tensor** is the curvature of the Levi-Civita connection, in coordinates:
the connection `d + A` with the Christoffel symbols `A` of the metric. -/
theorem isCurvature_christoffel_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {A : E → E →L[ℝ] E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    (hg : ∀ y u v, A y u v = Riemannian.christoffel g y u v)
    (R : E → E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)) :
    IsCurvature (spaceConnection A) R ↔
      ∀ y u v w, R y ![u, v] w = Riemannian.curvature g y u v w := by
  have hd (y p q r : E) : fderiv ℝ (fun z => Riemannian.christoffel g z q r) y p =
      fderiv ℝ A y p q r := by
    simp only [← hg]
    have h := ((hA.differentiable (by simp) y).hasFDerivAt.clm_apply
      (hasFDerivAt_const q y)).clm_apply (hasFDerivAt_const r y)
    rw [h.fderiv]
    simp
  have h1 (y u v w : E) : Riemannian.curvature g y u v w = spaceCurvature A y ![u, v] w := by
    refine Eq.trans ?_ (spaceCurvature_apply A y u v w).symm
    rw [Riemannian.curvature, hd, hd, add_sub_assoc, ← hg, ← hg, ← hg, ← hg]
  refine (isCurvature_spaceConnection_iff hA).trans ⟨fun h y u v w => h ▸ (h1 y u v w).symm,
    fun h => funext fun y => ContinuousAlternatingMap.ext fun v =>
      ContinuousLinearMap.ext fun w => ?_⟩
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact (h y _ _ w).trans (h1 y _ _ w)

end ComparisonTheorems.FramingNumber
