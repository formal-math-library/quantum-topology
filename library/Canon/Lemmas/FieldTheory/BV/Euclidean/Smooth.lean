/-
Smooth arrays on powers of Euclidean space as smooth maps of a normed space.
-/
import Canon.Lemmas.FieldTheory.BV.Power
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi

/-!
# Smooth arrays on powers of Euclidean space

On `M = ℝⁿ` the power `M^k` is a normed space, and smoothness for its product manifold structure
is smoothness of maps between normed spaces.

## Main results

* `BVTheory.isSmoothKernel_iff_contDiff`: smooth arrays.
* `BVTheory.contMDiff_family_iff_contDiff`: smooth families of arrays.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVTheory

variable {n k m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The identity is smooth from a power of Euclidean space to the same normed space. -/
theorem contMDiff_pow_id : ContMDiff (powModel n k) 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) ∞
    fun x : Fin k → EuclideanSpace ℝ (Fin n) => x :=
  contMDiff_pi_space.2 fun i => contMDiff_pow_apply i

/-- The identity is smooth from the normed space to the power of Euclidean space. -/
theorem contMDiff_id_pow : ContMDiff 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) (powModel n k) ∞
    fun x : Fin k → EuclideanSpace ℝ (Fin n) => x :=
  contMDiff_pow_iff.2 fun i => (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) i).contMDiff

/-- Smooth maps on a power of Euclidean space are the smooth maps of the normed space. -/
theorem contMDiff_pow_iff_contDiff {f : (Fin k → EuclideanSpace ℝ (Fin n)) → V} :
    ContMDiff (powModel n k) 𝓘(ℝ, V) ∞ f ↔ ContDiff ℝ ∞ f :=
  ⟨fun h => contMDiff_iff_contDiff.1 (h.comp contMDiff_id_pow),
    fun h => h.contMDiff.comp contMDiff_pow_id⟩

/-- Smooth arrays on a power of Euclidean space are the smooth maps. -/
theorem isSmoothKernel_iff_contDiff {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
    {s : Kernel E k} : IsSmoothKernel s ↔ ContDiff ℝ ∞ s :=
  contMDiff_pow_iff_contDiff

/-- Smooth families of arrays on a power of Euclidean space are the smooth maps on the product. -/
theorem contMDiff_family_iff_contDiff
    {f : EuclideanSpace ℝ (Fin m) × (Fin k → EuclideanSpace ℝ (Fin n)) → V} :
    ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, V) ∞ f ↔ ContDiff ℝ ∞ f := by
  refine ⟨fun h => contMDiff_iff_contDiff.1 (h.comp ?_), fun h => h.contMDiff.comp ?_⟩
  · exact contDiff_fst.contMDiff.prodMk (contMDiff_id_pow.comp contDiff_snd.contMDiff)
  · exact contMDiff_fst.prodMk_space (contMDiff_pow_id.comp contMDiff_snd)

end BVTheory
