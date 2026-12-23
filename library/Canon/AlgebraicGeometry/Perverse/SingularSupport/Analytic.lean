import Canon.AlgebraicGeometry.Perverse.CotangentVector
import Canon.AlgebraicGeometry.Perverse.SingularSupport.AllSheaves
import Canon.MicrolocalSheaf.MicroSupport
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The singular support of a sheaf on the complex points of a scheme

The micro-support of Kashiwara and Schapira for a complex of sheaves on the complex points of a
scheme over `ℂ`, which may be singular: a set of algebraic cotangent vectors. The test functions are
the real `C¹` functions of finitely many regular functions.

## Main definitions

* `ComplementaryLemmas.AllSheaves.singSupp`: the singular support of a sheaf on the complex points.
-/

universe w

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Topology

noncomputable section

namespace ComplementaryLemmas

variable {X : Over (Spec (.of ℂ))}

/-- The complex point at which a rational point of a scheme over `ℂ` lies. -/
def RationalPoint.toComplexPoint (x : RationalPoint X) :
    Scheme.ComplexPoints (R := ℂ) X.left X.hom :=
  ⟨x.left, (Over.w x).trans (Spec.map_id _).symm⟩

/-- The point `(a₁(x), …, aₙ(x))` of `ℂⁿ`, for functions `aᵢ` on an open subscheme `U` and a complex
point `x` of `U`. -/
def evalTuple {U : X.left.Opens} {n : ℕ} (a : Fin n → Γ(X.left, U))
    (x : Scheme.ComplexPoints (R := ℂ) X.left X.hom) (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) : Fin n → ℂ :=
  fun i => x.eval (a i) hx

variable {e : Type} [Field e] [HasDerivedCategory.{w}
  (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))]

/-- The singular support of a sheaf `F` on the complex points of a scheme `X`, after Kashiwara and
Schapira. A cotangent vector at `y` belongs to it if it can be written as `∑ cᵢ daᵢ(y)`, for
functions `a₁, …, aₙ` on a neighbourhood of `y`, such that there are complex points `x` arbitrarily
close to `y` and real `C¹` functions `φ` on `ℂⁿ` with `φ(a(x)) = 0` and with differential at `a(x)`
arbitrarily close to the real part of `∑ cᵢ dzᵢ` for which the stalk at `x` of the sections of `F`
supported on `φ ∘ a ≥ 0` is not zero. -/
def AllSheaves.singSupp (F : Scheme.AllSheaves.{w} e X.left X.hom) : Set (CotangentVector X) :=
  {v | ∃ (U : X.left.Opens) (hv : v.point.image ∈ U) (n : ℕ) (a : Fin n → Γ(X.left, U))
    (c : Fin n → ℂ), v.covector = ∑ i, c i • differentialAt (a i) v.point hv ∧
    ∀ W ∈ 𝓝 v.point.toComplexPoint, ∀ ε > 0, ∃ x ∈ W, ∃ (hx : ⊤ ≤ x.1 ⁻¹ᵁ U)
      (φ : (Fin n → ℂ) → ℝ)
      (Ω : Opens (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom))),
      ContDiffAt ℝ 1 φ (evalTuple a x hx) ∧ φ (evalTuple a x hx) = 0 ∧
      (∀ z, |fderiv ℝ φ (evalTuple a x hx) z - (∑ i, c i * z i).re| ≤ ε * ‖z‖) ∧
      (Ω : Set (Scheme.ComplexPoints (R := ℂ) X.left X.hom)) =ᶠ[𝓝 x]
        {x' | ∃ hx' : ⊤ ≤ x'.1 ⁻¹ᵁ U, φ (evalTuple a x' hx') < 0} ∧
      ¬ MicrolocalSheaf.SupportStalkVanishes Ω x F}

end ComplementaryLemmas
