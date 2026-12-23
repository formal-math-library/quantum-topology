import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.OrbitSum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Dirichlet's principle on the quotient of the upper half plane

Among the functions with given periods we look for one with the smallest energy. The gradients of
the functions with periods zero span a subspace of a space of square integrable functions, and the
orthogonal projection of a gradient to the complement of its closure is a limit of gradients of
functions with the given periods.

## Main results

* `ComplementaryLemmas.EichlerShimura.exists_orthogonal_limit`
-/

open UpperHalfPlane hiding I
open Complex MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate MatrixGroups

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

variable {Γ : Subgroup SL(2, ℤ)} {u u' : SL(2, ℤ) → ℝ} {w φ : ℂ → ℝ} {ν : Measure ℍ}

/-- The sum of functions with constant periods. -/
theorem HasPeriods.add (hw : HasPeriods Γ u w) (hφ : HasPeriods Γ u' φ) :
    HasPeriods Γ (u + u') fun z ↦ w z + φ z where
  contDiffOn := hw.contDiffOn.add hφ.contDiffOn
  smul γ hγ z := by
    rw [hw.smul γ hγ, hφ.smul γ hγ, Pi.add_apply]
    ring

/-- A real multiple of a function with constant periods. -/
theorem HasPeriods.const_mul (c : ℝ) (hw : HasPeriods Γ u w) :
    HasPeriods Γ (fun γ ↦ c * u γ) fun z ↦ c * w z where
  contDiffOn := contDiffOn_const.mul hw.contDiffOn
  smul γ hγ z := by
    rw [hw.smul γ hγ]
    ring

/-- The hyperbolic gradient of a sum. -/
theorem HasPeriods.hgrad_add (hw : HasPeriods Γ u w) (hφ : HasPeriods Γ u' φ) (z : ℍ) :
    hgrad (fun z ↦ w z + φ z) z = hgrad w z + hgrad φ z := by
  rw [hgrad, grad_add (hw.differentiableAt z) (hφ.differentiableAt z), mul_add]
  rfl

/-- The hyperbolic gradient of a multiple. -/
theorem HasPeriods.hgrad_const_mul (c : ℝ) (hw : HasPeriods Γ u w) (z : ℍ) :
    hgrad (fun z ↦ c * w z) z = c * hgrad w z := by
  have h : grad (fun z ↦ c * w z) z = c * grad w z := by
    refine grad_eq_of_forall fun v ↦ ?_
    rw [fderiv_const_mul (hw.differentiableAt z), smul_apply, fderiv_apply_eq_re, smul_eq_mul,
      mul_assoc, re_ofReal_mul]
  rw [hgrad, hgrad, h]
  ring

variable (Γ ν) in
/-- The square integrable gradients of the invariant functions. -/
def invariantGradients : Submodule ℝ (Lp ℂ 2 ν) where
  carrier := {x | ∃ φ, HasPeriods Γ 0 φ ∧ x =ᵐ[ν] hgrad φ}
  zero_mem' := by
    refine ⟨fun _ ↦ 0, ⟨contDiffOn_const, fun γ _ z ↦ by simp⟩, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with z hz
    rw [hz, hgrad, grad_eq_of_forall (a := 0) (by simp)]
    simp
  add_mem' := by
    rintro x y ⟨φ, hφ, hx⟩ ⟨ψ, hψ, hy⟩
    refine ⟨_, by simpa using hφ.add hψ, ?_⟩
    filter_upwards [hx, hy, Lp.coeFn_add x y] with z hx hy h
    rw [h, Pi.add_apply, hx, hy, hφ.hgrad_add hψ]
  smul_mem' := by
    rintro c x ⟨φ, hφ, hx⟩
    have h0 := hφ.const_mul c
    simp only [Pi.zero_apply, mul_zero] at h0
    refine ⟨_, h0, ?_⟩
    filter_upwards [hx, Lp.coeFn_smul c x] with z hx h
    rw [h, Pi.smul_apply, hx, hφ.hgrad_const_mul, real_smul]

/-- **Dirichlet's principle.** If a function with periods `u` has a square integrable gradient,
then gradients of functions with periods `u` converge to a function that is orthogonal to the
gradients of the invariant functions. -/
theorem exists_orthogonal_limit (hw : HasPeriods Γ u w) (h2 : MemLp (hgrad w) 2 ν) :
    ∃ b : ℍ → ℂ, MemLp b 2 ν ∧
      (∀ φ, HasPeriods Γ 0 φ → MemLp (hgrad φ) 2 ν →
        ∫ z, (b z * conj (hgrad φ z)).re ∂ν = 0) ∧
      ∃ w' : ℕ → ℂ → ℝ, (∀ n, HasPeriods Γ u (w' n) ∧ MemLp (hgrad (w' n)) 2 ν) ∧
        Tendsto (fun n ↦ eLpNorm (hgrad (w' n) - b) 2 ν) atTop (𝓝 0) := by
  set K := (invariantGradients Γ ν).topologicalClosure with hK
  set x := h2.toLp with hx
  set p := K.starProjection x with hp
  refine ⟨(x - p : Lp ℂ 2 ν), Lp.memLp _, fun φ hφ h2φ ↦ ?_, ?_⟩
  · have hy : h2φ.toLp ∈ K := subset_closure ⟨φ, hφ, h2φ.coeFn_toLp⟩
    rw [← K.starProjection_inner_eq_zero x _ hy, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h2φ.coeFn_toLp] with z hz
    rw [hz, Complex.inner, ← conj_re, map_mul, conj_conj, mul_comm]
  · obtain ⟨y, hy, hyp⟩ := mem_closure_iff_seq_limit.1
      (show p ∈ closure (invariantGradients Γ ν : Set (Lp ℂ 2 ν)) from K.starProjection_apply_mem x)
    choose φ hφ hyφ using hy
    have hw' (n : ℕ) := hw.add ((hφ n).const_mul (-1))
    have hgr (n : ℕ) : hgrad (fun z ↦ w z + -1 * φ n z) =ᵐ[ν] (x - y n : Lp ℂ 2 ν) := by
      filter_upwards [h2.coeFn_toLp, hyφ n, Lp.coeFn_sub x (y n)] with z h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2, hw.hgrad_add ((hφ n).const_mul (-1)), (hφ n).hgrad_const_mul]
      push_cast
      ring
    refine ⟨fun n z ↦ w z + -1 * φ n z, fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · have h := hw' n
      simp only [Pi.zero_apply, mul_zero] at h
      exact (add_zero u) ▸ h
    · exact (Lp.memLp _).ae_eq (hgr n).symm
    · have h : Tendsto (fun n ↦ x - y n) atTop (𝓝 (x - p)) := hyp.const_sub x
      refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h).congr fun n ↦ ?_
      exact eLpNorm_congr_ae ((hgr n).symm.sub (ae_eq_refl _))

end ComplementaryLemmas.EichlerShimura
