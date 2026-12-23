/-
BF-like theories on the pieces of a manifold.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.GluingStokes

/-!
# Restricting a theory to a piece

The coefficients of a BF-like theory on a manifold are forms, which are pulled back along a smooth
map from a manifold of the same dimension.  If a manifold is cut into two pieces, this restricts a
theory to each of them.

## Main definitions

* `FieldTheoryResults.BVBFV.restrictTheory`: the restriction of a theory.

## Main results

* `FieldTheoryResults.BVBFV.restrictTheory_bf`, `FieldTheoryResults.BVBFV.restrictTheory_splitChernSimons`: non-abelian
  BF theory and split Chern–Simons theory restrict to themselves.
-/

open scoped Manifold ContDiff
open Manifold BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {ι : Type} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) ∞ N]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The master equation is natural in the coefficients. -/
theorem masterCoefficient_comp {T : Type} [Fintype T] (k : ι → ℤ) (arity : T → ℕ)
    (field : (t : T) → Fin (arity t) → ι ⊕ ι) (c : T → HomForm (EuclideanSpace ℝ (Fin (n + 1))))
    (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (w : List (ι ⊕ ι))
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    masterCoefficient k arity field (fun t => (c t).comp A) w v =
      masterCoefficient k arity field c w (A ∘ v) := by
  unfold masterCoefficient
  simp only [← wedgeValue_map_comp, List.map_cons, List.map_nil]
  rfl

/-- The **restriction** of a BF-like theory along a smooth map `f`: the coefficients are pulled
back. -/
def restrictTheory {k : ι → ℤ} (V : BFLikeTheory n M k) {f : N → M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) : BFLikeTheory n N k where
  Monomial := V.Monomial
  arity := V.arity
  field := V.field
  coeffDegree := V.coeffDegree
  coeff t := pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (V.coeff t)
  degree_eq := V.degree_eq
  isSmooth t := (V.isSmooth t).pullback hf
  closed t := by rw [extDeriv_pullback (V.isSmooth t) hf, V.closed, pullback_zero]
  masterEquation w x q v := (masterCoefficient_comp k V.arity V.field (V.coeffAt · (f x))
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x) w v).trans (V.masterEquation w (f x) q _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ N] in
/-- Constants are pulled back to constants. -/
theorem pullback_constantForm (f : N → M) (a : ℝ) :
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (constantForm (n := n) a) = constantForm a := by
  funext x
  ext v
  rfl

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]

/-- **Non-abelian BF theory restricts to non-abelian BF theory.** -/
theorem restrictTheory_bf (b : Module.Basis ι ℝ 𝔤) {f : N → M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) :
    restrictTheory (BFLikeTheory.bf n M b) hf = BFLikeTheory.bf n N b := by
  simp only [restrictTheory, BFLikeTheory.bf, pullback_constantForm]

/-- **Split Chern–Simons theory restricts to split Chern–Simons theory.** -/
theorem restrictTheory_splitChernSimons [DecidableEq ι] {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (2 + 1)) N]
    [IsManifold (𝓡∂ (2 + 1)) ∞ N] (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hB : B.lieInvariant 𝔤) (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0)
    {f : N → M} (hf : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f) :
    restrictTheory (BFLikeTheory.splitChernSimons M B e hB he) hf =
      BFLikeTheory.splitChernSimons N B e hB he := by
  simp only [restrictTheory, BFLikeTheory.splitChernSimons, pullback_constantForm]

end FieldTheoryResults.BVBFV
