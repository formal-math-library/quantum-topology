import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil
import Mathlib.LinearAlgebra.CliffordAlgebra.Even


open Bundle
open scoped Manifold ContDiff IsMulCommutative

noncomputable section

namespace ChernWeilAgreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  [IsManifold I 1 M] [FiniteDimensional ℝ E] (cov : CovariantDerivative I F V)
  {ι K : Type*} [Field K] [Algebra ℝ K] [∀ x, Module K (V x)]
  [∀ x, IsScalarTower ℝ K (V x)]

theorem curvatureForm_mem_curvatureAlgebra (b : ∀ x, Module.Basis ι K (V x)) (x : M) (i j : ι) :
    cov.curvatureForm b x i j ∈ cov.curvatureAlgebra b x :=
  Algebra.subset_adjoin ⟨(i, j), rfl⟩

theorem curvatureAlgebra_le_even (b : ∀ x, Module.Basis ι K (V x)) (x : M) :
    cov.curvatureAlgebra b x ≤ CliffordAlgebra.even (0 : QuadraticForm K (E →ₗ[ℝ] K)) := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨ij, rfl⟩
  rw [SetLike.mem_coe, ← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
  simp only [CovariantDerivative.curvatureForm, Matrix.of_apply]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _)

theorem decompose_odd_eq_zero_of_mem_curvatureAlgebra (b : ∀ x, Module.Basis ι K (V x)) (x : M)
    {w : ExteriorAlgebra K (E →ₗ[ℝ] K)} (hw : w ∈ cov.curvatureAlgebra b x) {n : ℕ}
    (hn : Odd n) :
    DirectSum.decompose (fun i : ℕ => ⋀[K]^i (E →ₗ[ℝ] K)) w n = 0 := by
  have h := curvatureAlgebra_le_even cov b x hw
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule,
    CliffordAlgebra.evenOdd] at h
  refine Submodule.iSup_induction _
    (motive := fun w => DirectSum.decompose (fun i : ℕ => ⋀[K]^i (E →ₗ[ℝ] K)) w n = 0) h
    ?_ ?_ ?_
  · intro m y hy
    have hne : (m : ℕ) ≠ n := by
      intro heq
      have he : Even (m : ℕ) := ZMod.natCast_eq_zero_iff_even.mp m.2
      rw [heq] at he
      exact (Nat.not_even_iff_odd.mpr hn) he
    exact Subtype.ext (DirectSum.decompose_of_mem_ne (fun i : ℕ => ⋀[K]^i (E →ₗ[ℝ] K)) hy hne)
  · rw [DirectSum.decompose_zero, DirectSum.zero_apply]
  · intro y z hy hz
    rw [DirectSum.decompose_add, DirectSum.add_apply, hy, hz, add_zero]

theorem curvatureAlgebra_eq_bot_of_curvatureForm_eq_zero (b : ∀ x, Module.Basis ι K (V x))
    (x : M) (h : ∀ i j, cov.curvatureForm b x i j = 0) : cov.curvatureAlgebra b x = ⊥ := by
  refine eq_bot_iff.mpr (Algebra.adjoin_le ?_)
  rintro _ ⟨ij, rfl⟩
  simp only [h, SetLike.mem_coe, zero_mem]

end ChernWeilAgreement
