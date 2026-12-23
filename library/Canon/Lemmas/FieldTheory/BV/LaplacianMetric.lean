/-
The Riemannian metric of a generalised Laplacian.
-/
import Canon.Lemmas.FieldTheory.BV.TransposeExistence
import Canon.Lemmas.StatementNotions.BVBFV.CovectorFunction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The metric of a generalised Laplacian

The inner products on the cotangent spaces that a generalised Laplacian has as its symbol are those
of one Riemannian metric: they are unique and depend smoothly on the point, wherever there are
fields.

* `BVTheory.IsGeneralisedLaplacian.existsUnique_metric`
-/

open scoped Manifold ContDiff Matrix

namespace BVTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {D : FieldOp E}

/-- Where there are fields, the projector to them has a nonzero trace. -/
private theorem trace_proj_ne_zero {x : M} (hE : E.proj x ≠ 0) : (E.proj x).trace ≠ 0 := fun h =>
  hE <| Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 <| by
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, E.proj_transpose, E.proj_mul_proj]

/-- **The metric of a generalised Laplacian.** Where there are fields, the inner products on
covectors that are its symbol are unique, and they are a smooth Riemannian metric. -/
theorem IsGeneralisedLaplacian.existsUnique_metric [T2Space M] [IsManifold (𝓡 n) ∞ M]
    (hD : IsGeneralisedLaplacian D) (hE : ∀ x, E.proj x ≠ 0) :
    ∃! g : ∀ x : M, QuadraticForm ℝ (TangentSpace (𝓡 n) x →L[ℝ] ℝ),
      (∀ x, (g x).PosDef) ∧
      (∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => g x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x)) ∧
      ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ x v,
        D.symbol 2 f x v = (-2 * g x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x)) • (E.proj x).mulVec v := by
  have key : ∀ (g : ∀ x : M, QuadraticForm ℝ (TangentSpace (𝓡 n) x →L[ℝ] ℝ)) (f : M → ℝ) (x : M),
      (∀ v, D.symbol 2 f x v =
        (-2 * g x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x)) • (E.proj x).mulVec v) →
      g x (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x) =
        (∑ a, D.symbol 2 f x (Pi.single a 1) a) / (-2 * (E.proj x).trace) := fun g f x h => by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (trace_proj_ne_zero (hE x)))]
    simp only [h, Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul, ← Finset.mul_sum,
      Matrix.trace, Matrix.diag, Matrix.col_apply]
    ring
  choose g hg h using hD.exists_metric
  refine ⟨g, ⟨hg, fun f hf => ?_, fun f hf x => h x f hf⟩, fun g' ⟨_, _, h'⟩ => ?_⟩
  · simp only [fun x => key g f x (h x f hf)]
    have hs (v : Fin E.size → ℝ) := contMDiff_pi_space.1 (contMDiff_iteratedCommutator
      hD.isDiffOp.contMDiff_apply (List.replicate 2 f) (fun _ h => List.eq_of_mem_replicate h ▸ hf)
        (fun _ => v) contMDiff_const).1
    exact (contMDiff_finsetSum fun a _ => hs _ a).div₀ (contMDiff_const.mul
      (contMDiff_finsetSum fun a _ => E.contMDiff_proj a a)) fun x =>
        mul_ne_zero (by norm_num) (trace_proj_ne_zero (hE x))
  · funext x
    ext φ
    obtain ⟨f, hf, -, hφ⟩ := StatementNotions.BVBFV.exists_contMDiff_mfderiv_eq (I := 𝓡 n) x φ
    obtain rfl : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = φ := ContinuousLinearMap.ext hφ
    rw [key g f x (h x f hf), key g' f x (h' f hf x)]

end BVTheory
