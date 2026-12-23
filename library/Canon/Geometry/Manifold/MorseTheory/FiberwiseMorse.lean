import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Fiberwise Morse functions

A smooth real function on the total space of a smooth fibre bundle is *fiberwise Morse* if its
restriction to every fibre is a Morse function: all critical points of the restriction are
non-degenerate.

The bundle is a map `π : E → B` of smooth manifolds that is locally trivial with fibre a real
normed space `F` (the space `ℝ⁴` in the source).  A *fibred chart* of `π` is a diffeomorphism
between an open subset of `E` and an open subset of `B × F` that carries `π` to the first
projection; the map `π` is a smooth fibre bundle with fibre `F` when every point of `B` has a
neighbourhood `U` with a fibred chart from `π⁻¹(U)` onto `U × F`.  The restriction of a function
to a fibre is read through the fibred charts, as a function of the fibre variable.

## Main definition

* `Manifold.IsFiberwiseMorseFunction IB IE F π f`: the map `π` is a smooth fibre bundle with
  fibre `F`, the function `f : E → ℝ` is smooth and, in every fibred chart of `π`, the function
  of the fibre variable obtained from `f` has only non-degenerate critical points.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  {HE : Type*} [TopologicalSpace HE] (IE : ModelWithCorners ℝ EE HE)
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A **fibred chart** of the map `π : E → B` with fibre `F`: a diffeomorphism `Φ` between an
open subset of `E` and an open subset of `B × F` that carries `π` to the first projection. -/
def IsFibredChart (π : E → B) (Φ : OpenPartialHomeomorph E (B × F)) : Prop :=
  ContMDiffOn IE (IB.prod 𝓘(ℝ, F)) ∞ Φ Φ.source ∧
    ContMDiffOn (IB.prod 𝓘(ℝ, F)) IE ∞ Φ.symm Φ.target ∧ ∀ x ∈ Φ.source, (Φ x).1 = π x

/-- The map `π : E → B` is a **smooth fibre bundle with fibre `F`**: every point `b` of `B` has
a neighbourhood `U` over which `π` is trivial, by a fibred chart from `π⁻¹(U)` onto `U × F`. -/
def IsSmoothFiberBundle (π : E → B) : Prop :=
  ∀ b : B, ∃ U ∈ 𝓝 b, ∃ Φ : OpenPartialHomeomorph E (B × F),
    IsFibredChart IB IE F π Φ ∧ Φ.source = π ⁻¹' U ∧ Φ.target = U ×ˢ Set.univ

/-- The function `f : E → ℝ` on the total space of the smooth fibre bundle `π : E → B` with
fibre `F` is a **fiberwise Morse function**: it is smooth, and its restriction to each fibre of
`π` is a Morse function.  Here `E` and `B` are smooth manifolds and `π` is locally trivial with
fibre the real normed space `F`.  The restriction to a fibre is read in fibred charts: for every
diffeomorphism `Φ` between an open subset of `E` and an open subset of `B × F` that carries `π`
to the first projection, and every point `(b, w)` of the image of `Φ`, if `w` is a critical
point of the function `w' ↦ f (Φ⁻¹ (b, w'))` of the fibre variable, then it is a non-degenerate
critical point of that function.  Only the values of this function near `w` are used, and there
`(b, w')` stays in the image of `Φ`, which is open.

See more: watanabe-smale-conjecture-disproof p.17
Convention: the bundle is any smooth fibre bundle π : E → B with finite-dimensional normed fibre F (ℝ⁴ in the source), part of the condition; its structure group, standard outside a compact part of each fibre, is not asked; the base need not be closed or oriented and no metric is used. -/
def IsFiberwiseMorseFunction [FiniteDimensional ℝ F] [IsManifold IB ∞ B] [IsManifold IE ∞ E]
    (π : E → B) (f : E → ℝ) :
    Prop :=
  IsSmoothFiberBundle IB IE F π ∧ ContMDiff IE 𝓘(ℝ) ∞ f ∧
    ∀ Φ : OpenPartialHomeomorph E (B × F), IsFibredChart IB IE F π Φ →
      ∀ p ∈ Φ.target, IsCriticalPoint 𝓘(ℝ, F) (fun w => f (Φ.symm (p.1, w))) p.2 →
        IsNondegenerateCriticalPointB 𝓘(ℝ, F) (fun w => f (Φ.symm (p.1, w))) p.2

end Manifold
