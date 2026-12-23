/-
The curvature of the spin-c connections.
-/
import Canon.Geometry.Manifold.VectorBundle.CurvatureTensor
import Canon.Lemmas.Checks.SeibergWitten.SpincConnection
import Canon.Lemmas.SeibergWitten.Compactness.BaseRemainder

/-!
# The curvature of a spin-c connection

A connection which makes the spinor bundle `S` a Dirac bundle induces a connection on the
determinant line bundle of `S`, whose curvature `F_A` is the complex trace of its own curvature.
In the frame model this trace is `i` times `SeibergWitten.curvature`.

## Main results

* `Checks.SeibergWitten.IsFrameModel.trace_clifford`: vectors act with trace zero.
* `Checks.SeibergWitten.IsGaugeField.trace_curvature`: the curvature `F_A`.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

/-- The curvature of the connection `(1/2) S` on the left and `P` on the right. -/
theorem leftCurvature_mul_add (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (S P : Fin 3 → ℍ[ℝ])
    (dS dP : Fin 3 → Fin 3 → ℍ[ℝ]) (q : ℍ[ℝ]) (k : Fin 3) :
    ((1 / 2 : ℝ) • (dS (k + 1) (k + 2) * q) + q * dP (k + 1) (k + 2) +
        (1 / 2 : ℝ) • (S (k + 1) * ((1 / 2 : ℝ) • (S (k + 2) * q) + q * P (k + 2))) +
          ((1 / 2 : ℝ) • (S (k + 2) * q) + q * P (k + 2)) * P (k + 1)) -
      ((1 / 2 : ℝ) • (dS (k + 2) (k + 1) * q) + q * dP (k + 2) (k + 1) +
        (1 / 2 : ℝ) • (S (k + 2) * ((1 / 2 : ℝ) • (S (k + 1) * q) + q * P (k + 1))) +
          ((1 / 2 : ℝ) • (S (k + 1) * q) + q * P (k + 1)) * P (k + 2)) -
      ∑ m, c (k + 1) (k + 2) m • ((1 / 2 : ℝ) • (S m * q) + q * P m) =
    leftCurvature c S dS k * q + q * rightCurvature c P dP k := by
  simp only [leftCurvature, rightCurvature, Fin.sum_univ_three, mul_add, add_mul, mul_sub, sub_mul,
    smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x} {cov : ComplexVectorBundle.Connection I F S}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

omit [FiniteDimensional ℝ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F S]
  [VectorBundle ℂ F S] [ContMDiffVectorBundle ∞ F S I] in
/-- Clifford multiplication has trace zero. -/
theorem IsFrameModel.trace_clifford (h : IsFrameModel F he c u Φ) (x : M)
    (v : TangentSpace I x) : LinearMap.trace ℂ (S x) (c x v) = 0 := by
  have h0 : ∀ i, LinearMap.trace ℂ (S x) (c x (e i x)) = 0 := fun i => by
    set A : Module.End ℂ (S x) := c x (e i x) with hA
    set B : Module.End ℂ (S x) := c x (e (i + 1) x) with hB
    have hBB : B * B = -1 := LinearMap.ext fun s => by
      obtain ⟨q, rfl⟩ := (Φ x).surjective s
      rw [Module.End.mul_apply, hB, h.clifford_frame, h.clifford_frame, ← mul_assoc]
      have h1 : imQ (Pi.single (i + 1) 1) * imQ (Pi.single (i + 1) 1) = -1 := by
        fin_cases i <;> ext <;>
          simp [re_mul, imI_mul, imJ_mul, imK_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      rw [h1]
      simp
    have hAB : B * A = -(A * B) := LinearMap.ext fun s => by
      obtain ⟨q, rfl⟩ := (Φ x).surjective s
      have h1 : imQ (Pi.single (i + 1) 1) * imQ (Pi.single i 1) =
          -(imQ (Pi.single i 1) * imQ (Pi.single (i + 1) 1)) := by
        fin_cases i <;> ext <;>
          simp [re_mul, imI_mul, imJ_mul, imK_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      rw [LinearMap.neg_apply, Module.End.mul_apply, Module.End.mul_apply, hA, hB,
        h.clifford_frame, h.clifford_frame, h.clifford_frame, h.clifford_frame, ← mul_assoc, h1,
        neg_mul, map_neg, mul_assoc]
    have h1 := LinearMap.trace_mul_comm ℂ B (A * B)
    rw [← mul_assoc, hAB, neg_mul, mul_assoc, hBB, mul_neg, neg_neg, mul_one, map_neg] at h1
    exact self_eq_neg.1 h1
  rw [he.coeff_sum_eq (fun _ => v) (mem_univ x), map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, ← algebraMap_smul ℂ, map_smul, h0, smul_zero]

/-- The derivative of the factor `s_j` of the covariant derivative. -/
theorem frameDeriv_gaugeTerm [BoundarylessManifold I M] (hu : CMDiff ∞ (T% u)) (hu0 : ∀ x, u x ≠ 0)
    {a : M → Fin 3 → ℝ} (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (i j : Fin 3) (x : M) :
    frameDeriv e i (fun y => gaugeTerm he u (a y) j y) x = frameDeriv e i (baseConnection he u j) x
      - ((a x j / 2) • frameDeriv e i (fun y => imQ (direction he u y)) x
        + (frameDeriv e i a x j / 2) • imQ (direction he u x)) := by
  have hdir := contMDiff_direction he u hu hu0
  have hB : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (baseConnection he u j) x :=
    (contMDiff_baseConnection hdir j x).mdifferentiableAt (by simp)
  have hn : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    (imQCLM.contMDiff.comp hdir x).mdifferentiableAt (by simp)
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := (-(1 / 2) : ℝ) • ContinuousLinearMap.proj j
  have hax : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) a x := (ha x).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt I 𝓘(ℝ) (fun y => L (a y)) x := L.mdifferentiableAt.comp x hax
  have hLn : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => L (a y) • imQ (direction he u y)) x :=
    hL.smul hn
  have h1 : (fun y => gaugeTerm he u (a y) j y) =
      fun y => baseConnection he u j y + L (a y) • imQ (direction he u y) := funext fun y => by
    simp only [gaugeTerm, L, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    module
  rw [h1, frameDeriv_fun_add e i hB hLn, frameDeriv_fun_smul e i hL hn,
    frameDeriv_clm_apply e i L hax]
  simp only [L, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  module

/-- **The curvature of a spin-c connection.** -/
theorem IsGaugeField.exists_curvature_eq [BoundarylessManifold I M]
    (h : IsFrameModel F he c u Φ)
    {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (S x →L[ℂ] S x)} (hK : cov.IsCurvatureTensor K)
    {a : M → Fin 3 → ℝ} (ha : IsGaugeField he u Φ cov a) (k : Fin 3) (x : M) :
    ∃ w : TangentSpace I x, ∀ s : S x, K x ![e (k + 1) x, e (k + 2) x] s = c x w s +
      (Complex.I * (curvature he u x (a x) (fun i => frameDeriv e i a x) (k + 1) (k + 2) / 2 : ℝ)) •
        s := by
  have hE : ∀ j, CMDiff ∞ (T% (e j)) := fun j => contMDiffOn_univ.1 (he.contMDiffOn j)
  have hσ : ∀ q : ℍ[ℝ], CMDiff ∞ (T% fun y => Φ y q) := fun q =>
    (h.contMDiff_iff fun _ => q).2 contMDiff_const
  set W : ℍ[ℝ] → Fin 3 → M → ℍ[ℝ] := fun q j y =>
    (1 / 2 : ℝ) • (spinCoeff he j y * q) + q * gaugeTerm he u (a y) j y with hW
  have hcov1 : ∀ q j y, cov.toFun (fun y => Φ y q) y (e j y) = Φ y (W q j y) := fun q j y => by
    rw [ha.apply_frame (fun _ => q) contMDiff_const, spinorDeriv_eq_add_gaugeTerm,
      frameDeriv_fun_const, zero_add]
  have hWs : ∀ q j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (W q j) := fun q j =>
    (contMDiff_spinorDeriv h ha.contMDiff (contMDiff_const (c := q)) j).congr fun y => by
      rw [spinorDeriv_eq_add_gaugeTerm, frameDeriv_fun_const, zero_add]
  have hcov2 : ∀ q i j, cov.toFun (fun y => cov.toFun (fun y => Φ y q) y (e j y)) x (e i x) =
      Φ x (frameDeriv e i (W q j) x + (1 / 2 : ℝ) • (spinCoeff he i x * W q j x) +
        W q j x * gaugeTerm he u (a x) i x) := fun q i j => by
    simp only [hcov1]
    rw [ha.apply_frame (W q j) (hWs q j), spinorDeriv_eq_add_gaugeTerm]
  have hKe : ∀ q i j, K x ![e i x, e j x] (Φ x q) = Φ x (
      (frameDeriv e i (W q j) x + (1 / 2 : ℝ) • (spinCoeff he i x * W q j x) +
        W q j x * gaugeTerm he u (a x) i x) -
      (frameDeriv e j (W q i) x + (1 / 2 : ℝ) • (spinCoeff he j x * W q i x) +
        W q i x * gaugeTerm he u (a x) j x) -
      ∑ m, structureFunction he i j m x • W q m x) := fun q i j => by
    have h1 := (hK ⊤ (e i) (e j) (fun y => Φ y q) (hE i).contMDiffOn (hE j).contMDiffOn
      (hσ q).contMDiffOn).2 x trivial
    rw [h1, CovariantDerivative.extDerivOneForm, map_sub, map_sub, ← hcov2, ← hcov2,
      he.coeff_sum_eq (fun y => VectorField.mlieBracket I (e i) (e j) y) (mem_univ x), map_sum,
      map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    rw [map_smul, map_smul, ← hcov1]
    rfl
  set A : ℍ[ℝ] := leftCurvature (fun i j m => structureFunction he i j m x)
    (fun i => spinCoeff he i x) (fun i j => frameDeriv e i (spinCoeff he j) x) k with hA
  have hdir := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn : ∀ y, direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 :=
    fun y => by
      simpa [dotProduct, Fin.sum_univ_three, sq] using dotProduct_direction_self he u
        (h.field_ne_zero y)
  have hS : ∀ j, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (spinCoeff he j) x := fun j =>
    (contMDiff_spinCoeff j x).mdifferentiableAt (by simp)
  have hG : ∀ j, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => gaugeTerm he u (a y) j y) x := fun j => by
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (1 / 2 : ℝ) • spinCoeff he j y) x :=
      (hS j).const_smul (1 / 2 : ℝ)
    refine (((hWs 1 j x).mdifferentiableAt (by simp)).sub h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    simp [hW]
  have hdW : ∀ q i j, frameDeriv e i (W q j) x =
      (1 / 2 : ℝ) • (frameDeriv e i (spinCoeff he j) x * q) +
        q * frameDeriv e i (fun y => gaugeTerm he u (a y) j y) x := fun q i j => by
    let L₁ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (1 / 2 : ℝ) • (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip q
    let L₂ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ] q
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => L₁ (spinCoeff he j y)) x :=
      L₁.mdifferentiableAt.comp x (hS j)
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => L₂ (gaugeTerm he u (a y) j y)) x :=
      L₂.mdifferentiableAt.comp x (hG j)
    have h3 := frameDeriv_fun_add e i h1 h2
    rwa [frameDeriv_clm_apply e i L₁ (hS j), frameDeriv_clm_apply e i L₂ (hG j)] at h3
  have hKq : ∀ q, K x ![e (k + 1) x, e (k + 2) x] (Φ x q) = Φ x (A * q + q *
      -((1 / 2 : ℝ) • (curvature he u x (a x) (fun i => frameDeriv e i a x) (k + 1) (k + 2) •
        imQ (direction he u x)))) := fun q => by
    have h1 := rightCurvature_eq (he := he) hdir hn x (a x) (fun i => frameDeriv e i a x) k
    rw [baseRemainder_eq_zero hdir hn, zero_sub] at h1
    rw [hKe, hdW, hdW, ← h1]
    refine congrArg (Φ x) ((leftCurvature_mul_add (fun i j m => structureFunction he i j m x)
      (fun i => spinCoeff he i x) (fun i => gaugeTerm he u (a x) i x)
      (fun i j => frameDeriv e i (spinCoeff he j) x)
      (fun i j => frameDeriv e i (fun y => gaugeTerm he u (a y) j y) x) q k).trans ?_)
    simp only [frameDeriv_gaugeTerm h.contMDiff_field h.field_ne_zero ha.contMDiff]
    rfl
  have hAre : A.re = 0 := by
    have hd : ∀ i j, (frameDeriv e i (spinCoeff he j) x).re = 0 := fun i j => by
      let R : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ _ _ _)
      have h1 := frameDeriv_clm_apply e i R (hS j)
      exact h1.symm.trans (frameDeriv_fun_const e i (0 : ℝ) x)
    have h0 : ∀ j, (spinCoeff he j x).re = 0 := fun j => rfl
    simp only [hA, leftCurvature, re_add, re_sub, re_smul, re_mul, Fin.sum_univ_three, hd, h0,
      smul_eq_mul]
    ring
  refine ⟨∑ m, ![A.imI, A.imJ, A.imK] m • e m x, fun s => ?_⟩
  obtain ⟨q, rfl⟩ := (Φ x).surjective s
  have h1 : clifford ![A.imI, A.imJ, A.imK] q = A * q := by
    rw [clifford]
    congr 1
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, hAre]
  rw [hKq, map_add, ← h.map_clifford, h1]
  refine congrArg (Φ x (A * q) + ·) ?_
  rw [← h.map_spinorSMul, spinorSMul]
  refine congrArg (Φ x) ?_
  simp [smul_smul, div_eq_inv_mul]

/-- The complex trace of the curvature of a spin-c connection, that is the curvature `F_A` of the
connection on the determinant line bundle, is `i` times the curvature in the frame model. -/
theorem IsGaugeField.trace_curvature [BoundarylessManifold I M]
    (h : IsFrameModel F he c u Φ)
    {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (S x →L[ℂ] S x)} (hK : cov.IsCurvatureTensor K)
    {a : M → Fin 3 → ℝ} (ha : IsGaugeField he u Φ cov a) (k : Fin 3) (x : M) :
    LinearMap.trace ℂ (S x) (K x ![e (k + 1) x, e (k + 2) x] : S x →L[ℂ] S x) =
      Complex.I * curvature he u x (a x) (fun i => frameDeriv e i a x) (k + 1) (k + 2) := by
  obtain ⟨w, hw⟩ := ha.exists_curvature_eq h hK k x
  set F' := curvature he u x (a x) (fun i => frameDeriv e i a x) (k + 1) (k + 2) with hF'
  have h2 : finrank ℂ (S x) = 2 := by
    have h3 := finrank_mul_finrank ℝ ℂ (S x)
    rw [Complex.finrank_real_complex, ← (Φ x).finrank_eq, Quaternion.finrank_eq_four] at h3
    omega
  have := FiniteDimensional.of_finrank_pos (K := ℂ) (V := S x) (by omega)
  have h1 : (K x ![e (k + 1) x, e (k + 2) x] : S x →ₗ[ℂ] S x) =
      c x w + (Complex.I * (F' / 2 : ℝ)) • LinearMap.id := LinearMap.ext hw
  rw [h1, map_add, h.trace_clifford, map_smul, LinearMap.trace_id, h2, zero_add]
  push_cast
  rw [smul_eq_mul]
  ring

end Checks.SeibergWitten
