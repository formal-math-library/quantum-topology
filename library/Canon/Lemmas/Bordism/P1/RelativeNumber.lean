/-
The relative first Pontryagin number of a four-manifold whose boundary has a p₁-structure.
-/
import Canon.Bordism.HirzebruchDefect
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.FurtherNotions.FramingNumber.CollapsedBundle
import Canon.FurtherNotions.IntegralChernClass

/-!
# The first Pontryagin number relative to a p₁-structure

Let `α` be a p₁-structure on a closed oriented three-manifold `M`, that is, a trivialisation of the
complexified tangent bundle of `M`, and let `W` be a compact oriented four-manifold bounded by `M`.
The outward normal and `α` trivialise `TW ⊗ ℂ` along `M`.  When `M` is collapsed to a point, this
trivialisation identifies the fibres over the points of `M` with one another, and `TW ⊗ ℂ` descends
to a complex vector bundle `E` over `W/M`.  The class `-c₂(E)` comes from a class of `W/M` relative
to the base point, and the pull-back of this class to `H^4(W, M; ℤ)` is the first Pontryagin class
of `TW` relative to `α`.

## Main definitions

* `BordismB.CollapsedComplexTangentBundle W α`: the bundle `E` over `W/M` to which `TW ⊗ ℂ`
  descends, with the map `TW ⊗ ℂ → E`.
* `BordismB.IsRelativeP1Class W α c`: the class `c` of `H^4(W, M; ℤ)` is `p₁(TW; α)`.
* `BordismB.IsRelativeP1Number W α n`: the integer `n` is the value of `p₁(TW; α)` on `[W, M]`.
-/

open AlgebraicTopology Bundle Manifold
open ComparisonTheorems.FramingNumber (CollapsedSpace Complexified IsChernClass collapse realVector)
open scoped ContDiff

noncomputable section

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A complex vector bundle `E` of rank four over `W/M` to which the complexified tangent bundle
`TW ⊗ ℂ` of the compact oriented four-manifold `W` **descends**, when its boundary `M` is collapsed
to a point, by the trivialisation of `TW ⊗ ℂ` along `M` with the outward normal and the
p₁-structure `α`.  It comes with complex linear isomorphisms of the spaces `T_x W ⊗ ℂ` onto the
fibres of `E` which form a continuous map over `W → W/M`, and with a complex linear isomorphism of
`ℂ⁴` onto the fibre over the base point.  At the points of `M`, the image in `E` of a vector tangent
to `W` is the vector of this fibre with the coordinates given by the outward normal and `α`.

See more: standard textbooks
Convention: `W/M` is pointed: if `M` is empty, it is `W` with an isolated base point; the outward normal is that of the collar of `W`; continuity is asked of the vectors `v ⊗ 1`, which span `TW ⊗ ℂ`. -/
structure CollapsedComplexTangentBundle (W : Bounding (𝓡 3) M o) (α : P1Lift o 0) extends
    VectorBundleOfRank ℂ (CollapsedSpace W) 4 where
  /-- The isomorphism of `T_x W ⊗ ℂ` onto the fibre of `E` over the image of `x`. -/
  fiberEquiv : ∀ x : W.carrier,
    Complexified (TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x) ≃ₗ[ℂ] E (collapse W x)
  /-- The map `TW → E` is continuous. -/
  continuous_fiberEquiv : Continuous fun v : TangentBundle ((𝓡∂ 1).prod (𝓡 3)) W.carrier =>
    TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) (collapse W v.proj)
      (fiberEquiv v.proj (realVector v.2))
  /-- The isomorphism of `ℂ⁴` onto the fibre over the base point. -/
  framePoint : (Fin 4 → ℂ) ≃ₗ[ℂ] E (KTheory.collapsePoint _)
  /-- At the points of `M` the map `TW → E` is given by the outward normal and `α`. -/
  fiberEquiv_collar : ∀ (p : M)
    (w : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (W.collar (halfLineMk 0, p))),
    TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) _ (fiberEquiv _ (realVector w)) =
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) _ (framePoint (collarValue W α (halfLineMk 0, p) w))

/-- The class `c` of `H^4(W, M; ℤ)` is the **relative first Pontryagin class** `p₁(TW; α)` of the
compact oriented four-manifold `W` bounded by `M`, for the trivialisation of `TW ⊗ ℂ` along `M` by
the outward normal and the p₁-structure `α`: it is the pull-back, along `W → W/M`, of a class of
`W/M` relative to the base point whose absolute class is `-c₂(E)`, for the complex bundle `E` over
`W/M` to which `TW ⊗ ℂ` descends.

See more: standard textbooks
Convention: `p₁ = -c₂` of the complexification, as in Milnor and Stasheff; a relation, as existence and uniqueness are theorems. -/
def IsRelativeP1Class (W : Bounding (𝓡 3) M o) (α : P1Lift o 0)
    (c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4) : Prop :=
  ∃ (X : CollapsedComplexTangentBundle W α)
    (e : relativeCohomology ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4),
    IsChernClass (EuclideanSpace ℂ (Fin 4)) X.E 2
        (-relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4 e) ∧
      relativeCohomology.map ℤ ℤ 4 (collapse W)
        (fun _ hx => KTheory.collapseIncl_of_mem hx) e = c

/-- The integer `n` is the **relative first Pontryagin number** of the compact oriented
four-manifold `W` bounded by `M`, for the p₁-structure `α` on `M`: the value of the relative first
Pontryagin class `p₁(TW; α)` on the fundamental class `[W, M]`.

See more: standard textbooks -/
def IsRelativeP1Number (W : Bounding (𝓡 3) M o) (α : P1Lift o 0) (n : ℤ) : Prop :=
  ∃ (c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4)
    (z : singularChain W.carrier 4) (hz : IsFundamentalCycle W.orientation z),
    IsRelativeP1Class W α c ∧ relativeCohomology.evalChain ℤ ℤ z hz.2.1 c = n

end BordismB
