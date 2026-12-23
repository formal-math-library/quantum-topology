/-
The relative first Pontryagin number of a framing of the boundary of a four-manifold, and the
Hirzebruch defect of a framing of a three-manifold.
-/
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.FurtherNotions.FramingNumber.CollapsedBundle
import Canon.FurtherNotions.PontryaginClass

/-!
# The Hirzebruch defect of a framing

Let `τ` be a framing of a closed oriented three-manifold `M` and `W` a compact oriented
four-manifold bounded by `M`.  The outward normal and `τ` trivialise the tangent bundle `TW` along
`M`, so that it descends to a vector bundle `E` over `W/M`.  The first Pontryagin class of `E` comes
from a class of `W/M` relative to the base point, and the pull-back of this class to `H^4(W, M; ℤ)`
is the first Pontryagin class of `TW` relative to the trivialisation.  Its value on the fundamental
class of `W` is the number `p₁(TW; τ)`, and the Hirzebruch defect of the framing is
`h(τ) = p₁(TW; τ) - 3 sign W`.

## Main definitions

* `ComparisonTheorems.FramingNumber.IsRelativePontryaginClass W τ c`: the class `c` of `H^4(W, M; ℤ)` is
  the relative first Pontryagin class.
* `ComparisonTheorems.FramingNumber.IsRelativePontryaginNumber W τ n`: the integer `n` is `p₁(TW; τ)`.
* `ComparisonTheorems.FramingNumber.IsHirzebruchDefect W τ h`: the integer `h` is `h(τ)`, computed with
  `W`.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The class `c` of `H^4(W, M; ℤ)` is the **relative first Pontryagin class** of the tangent bundle
of the compact oriented four-manifold `W` bounded by `M`, for its trivialisation along `M` by the
outward normal and the framing `τ`: it is the pull-back, along `W → W/M`, of a class of `W/M`
relative to the base point whose absolute class is the first Pontryagin class `p₁(E)` of the bundle
`E` over `W/M` to which the tangent bundle descends.

See more: Kirby and Melvin, Canonical framings for 3-manifolds (1999), §1
Convention: a relation, as existence and uniqueness are theorems. -/
def IsRelativePontryaginClass (W : BordismB.Bounding (𝓡 3) M o)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4) : Prop :=
  ∃ (X : CollapsedTangentBundle W τ)
    (e : relativeCohomology ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4),
    IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 4)) X.E
        (relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4 e) ∧
      relativeCohomology.map ℤ ℤ 4 (collapse W)
        (fun _ hx => KTheory.collapseIncl_of_mem hx) e = c

/-- The integer `n` is the **relative first Pontryagin number** `p₁(TW; τ)` of the compact oriented
four-manifold `W` bounded by `M`, for the trivialisation of its tangent bundle along `M` by the
outward normal and the framing `τ`: the value of the relative first Pontryagin class on the
fundamental class `[W, M]`. It is also the relative first Pontryagin number of the p₁-structure that
the framing gives (`BordismB.isRelativeP1Number_ofFraming`).

See more: Kirby and Melvin, Canonical framings for 3-manifolds (1999), §1 -/
def IsRelativePontryaginNumber (W : BordismB.Bounding (𝓡 3) M o)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (n : ℤ) : Prop :=
  ∃ (c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4)
    (z : singularChain W.carrier 4) (hz : Manifold.IsFundamentalCycle W.orientation z),
    IsRelativePontryaginClass W τ c ∧ relativeCohomology.evalChain ℤ ℤ z hz.2.1 c = n

/-- The integer `h` is the **Hirzebruch defect** `h(τ) = p₁(TW; τ) - 3 sign W` of the framing `τ` of
a closed oriented three-manifold, computed with a compact oriented four-manifold `W` that it bounds.

See more: Kirby and Melvin, Canonical framings for 3-manifolds (1999), §1
Convention: for a given `W`, as it is a theorem that all give the same number; `sign W` is that of the form on `H²(W, M; ℝ)`. -/
def IsHirzebruchDefect (W : BordismB.Bounding (𝓡 3) M o)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : ℤ) : Prop :=
  ∃ n s : ℤ,
    IsRelativePontryaginNumber W τ n ∧ Manifold.IsSignature 1 W.orientation s ∧ h = n - 3 * s

end ComparisonTheorems.FramingNumber
