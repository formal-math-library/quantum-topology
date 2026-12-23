import Mathlib.Geometry.Manifold.MFDeriv.Defs

open Set
open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]

/-- A point `y : N` is a *regular value* of `f : M → N` (equivalently, `f` is *transverse to
`y`*) if for each `x ∈ f⁻¹(y)` the map `f` is differentiable at `x` and its differential
`mfderiv I J f x : T_x M → T_y N` is surjective. A value with empty fibre is regular.
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §5.10; Friedl, Algebraic
topology I-VI; Michor, Topics in Differential Geometry, 1.18.
Catalogue: ht-def-regular-value-transversality. -/
def IsRegularValue (f : M → N) (y : N) : Prop :=
  ∀ x, f x = y → MDifferentiableAt I J f x ∧ Function.Surjective (mfderiv I J f x)

/-- A map `f : M → N` is *transverse throughout `X ⊆ M`* to the submanifold given by
`ι : Y → N` if for every `x ∈ X` and `p : Y` with `f x = ι p`, both `f` (at `x`) and `ι` (at `p`)
are differentiable and the image of `df_x` together with the tangent space `dι_p (T_p Y)` spans
`T_{f x} N`; equivalently, `df_x` followed by the projection `T_{f x} N → T_{f x} N / T_{f x} Y`
onto the normal space is surjective. Intended for `ι` a smooth embedding (`ι(Y)` the submanifold);
stated for any `ι`.
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 8.1;
Robbin–Salamon, Introduction to Differential Topology; Cohen, Bundles, Homotopy, and Manifolds.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), Definition 1.1.
Catalogue: ht-def-transversality-2. -/
def IsTransverseOn (f : M → N) (ι : Y → N) (X : Set M) : Prop :=
  ∀ x ∈ X, ∀ p, f x = ι p → MDifferentiableAt I J f x ∧ MDifferentiableAt K J ι p ∧
    (LinearMap.range (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) :
        Submodule ℝ E') ⊔
      LinearMap.range (mfderiv K J ι p : TangentSpace K p →ₗ[ℝ] TangentSpace J (ι p)) = ⊤

/-- A map `f : M → N` is *transverse* to the submanifold given by `ι : Y → N`, written `f ⋔ Y`:
transverse throughout all of `M`, i.e. at every `x : M`, `p : Y` with `f x = ι p`,
`df_x (T_x M) + dι_p (T_p Y) = T_{f x} N`.
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 8.1;
Robbin–Salamon, Introduction to Differential Topology; Cohen, Bundles, Homotopy, and Manifolds.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), Definition 1.1.
Catalogue: ht-def-transversality-2. -/
def IsTransverse (f : M → N) (ι : Y → N) : Prop :=
  IsTransverseOn I J K f ι univ

end Manifold
