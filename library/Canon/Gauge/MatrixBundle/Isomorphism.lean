/-
Isomorphisms of bundles given by transition functions over an open part of the base, and
convergence of connections under them.
-/
import Canon.Gauge.MatrixBundle

/-!
# Isomorphisms of bundles over a part of the base

Let `P` and `P'` be bundles of the group `G` over `M`, each with its cover and local sections
`s i`, `s' a`.  An isomorphism of `P'` with `P` over a subset `U` of `M` is given by the functions
`h i a` with `Φ (s' a) = s i * h i a` over `U`, and it pulls a connection `A` on `P` back to the
forms `(h i a)⁻¹ A i (h i a) + (h i a)⁻¹ d(h i a)`.

## Main definitions

* `Gauge.MatrixBundle.IsomorphismOn P' P U`: an isomorphism of `P'` with `P` over `U`.
* `Gauge.MatrixBundle.IsomorphismOn.ConvergesSmoothly`: the pull-backs of a sequence of
  connections converge with all derivatives on compact subsets of `U`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe w w'

namespace Gauge.MatrixBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- An isomorphism of the bundle `P'` with the bundle `P` over the subset `U` of the base: for a
member `i` of the cover of `P` and a member `a` of the cover of `P'` the smooth map `h i a` on
their intersection with `U`, with invertible values in `G` and inverses in `G`, that expresses
the image of the section `a` in the section `i`; so `h j b = g j i * h i a * g' a b`.

See more: standard textbooks
Convention: isomorphisms are smooth and cover the identity of `U`, which is meant to be open; values outside the overlaps are not used; inverses are `Ring.inverse`, taken only at invertible values. -/
structure IsomorphismOn (P' : MatrixBundle.{w'} I M G) (P : MatrixBundle.{w} I M G)
    (U : Set M) where
  /-- The local maps. -/
  toFun : P.ι → P'.ι → M → 𝔸
  /-- The local maps are smooth. -/
  smoothOn : ∀ i a,
    ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (toFun i a) (P.baseSet i ∩ P'.baseSet a ∩ U)
  /-- The values lie in the group. -/
  mem : ∀ i a, ∀ x ∈ P.baseSet i ∩ P'.baseSet a ∩ U, toFun i a x ∈ G
  /-- The values are invertible in the algebra. -/
  isUnit : ∀ i a, ∀ x ∈ P.baseSet i ∩ P'.baseSet a ∩ U, IsUnit (toFun i a x)
  /-- The inverses of the values lie in the group. -/
  inverse_mem : ∀ i a, ∀ x ∈ P.baseSet i ∩ P'.baseSet a ∩ U, Ring.inverse (toFun i a x) ∈ G
  /-- The rule of change between overlapping members of the two covers. -/
  compatible : ∀ i j a b, ∀ x ∈ P.baseSet i ∩ P.baseSet j ∩ (P'.baseSet a ∩ P'.baseSet b) ∩ U,
    toFun j b x = P.transition j i x * toFun i a x * P'.transition a b x

namespace IsomorphismOn

variable {P : MatrixBundle.{w} I M G} {P' : MatrixBundle.{w'} I M G} {U : Set M}

/-- The local form `h⁻¹ A i h + h⁻¹ dh`, `h = h i a`, of the pull-back of the connection `A` on
`P` in the section `a` of `P'`, meant on the intersection of the members `i` and `a` with `U`. -/
def pullbackForm (Φ : IsomorphismOn P' P U) (A : P.Connection) (i : P.ι) (a : P'.ι) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 := fun x =>
  show E [⋀^Fin 1]→L[ℝ] 𝔸 from
    ((ContinuousLinearMap.mul ℝ 𝔸 (Ring.inverse (Φ.toFun i a x))).comp
        ((ContinuousLinearMap.mul ℝ 𝔸).flip (Φ.toFun i a x))).compContinuousAlternatingMap
      (show E [⋀^Fin 1]→L[ℝ] 𝔸 from A.form i x) +
    ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)
      ((ContinuousLinearMap.mul ℝ 𝔸 (Ring.inverse (Φ.toFun i a x))).comp
        (show E →L[ℝ] 𝔸 from mfderiv I 𝓘(ℝ, 𝔸) (Φ.toFun i a) x))

/-- Under the isomorphisms `Φ n` the connections `A n` on `P` **converge smoothly on compact
subsets of `U`** to the connection `A'` on `P'`: on every compact piece of every chart inside `U`
and a member of each cover, every derivative of the difference between the pull-back of `A n` and
`A'` tends to zero uniformly.

See more: standard textbooks
Convention: derivatives are those of the coordinate expressions, which on compact pieces define the same convergence as any metrics and connections would; `U` is meant to be open. -/
def ConvergesSmoothly (Φ : ℕ → IsomorphismOn P' P U) (A : ℕ → P.Connection)
    (A' : P'.Connection) : Prop :=
  ∀ i a x₀ (m : ℕ) (K : Set E), IsCompact K →
    K ⊆ P.chartDomain i x₀ ∩ P'.chartDomain a x₀ ∩ (extChartAt I x₀).symm ⁻¹' U →
    TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ m
        (fun z => Manifold.formInChartB I x₀ ((Φ n).pullbackForm (A n) i a) z -
          Manifold.formInChartB I x₀ (A'.form a) z)
        (P.chartDomain i x₀ ∩ P'.chartDomain a x₀ ∩ (extChartAt I x₀).symm ⁻¹' U))
      0 atTop K

end IsomorphismOn

end Gauge.MatrixBundle
