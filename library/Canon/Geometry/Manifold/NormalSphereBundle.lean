import Canon.Geometry.Manifold.QuotientNormalBundle
import Mathlib.LinearAlgebra.Ray

/-!
# The normal sphere bundle of a submanifold

For a submanifold `Σ` of a smooth manifold `X`, with inclusion `ι : Y → X`, the points of the normal
sphere bundle over `p` are the rays of the fibre `T_{ι p}X / dι_p(T_p Y)` of the normal bundle.

## Main definitions

* `ComplementaryLemmas.NormalSphereBundle I K ι`: the normal sphere bundle, with the quotient topology of
  the nonzero vectors of the normal bundle.
-/

open Manifold

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
  [TopologicalSpace G] (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace G Y] (ι : Y → X)

/-- The *normal sphere bundle* of a submanifold of `X` with the inclusion `ι : Y → X`: the pairs of
a point of the submanifold and a ray of the fibre of the normal bundle there. It is defined for all
maps `ι`, whose derivative is `0` where they are not differentiable. -/
def NormalSphereBundle : Type _ :=
  Σ p : Y, Module.Ray ℝ (TangentSpace I (ι p) ⧸ (quotientNormalBundle K I ι).1 p)

/-- The nonzero vectors of the normal bundle of a submanifold. -/
abbrev NonzeroNormalVector : Type _ :=
  {v : quotientNormalBundle.Space I ι (quotientNormalBundle K I ι).1 // v.2 ≠ 0}

/-- The ray of a nonzero vector of the normal bundle. -/
def NormalSphereBundle.ofVector (v : NonzeroNormalVector I K ι) : NormalSphereBundle I K ι :=
  ⟨v.1.1, rayOfNeZero ℝ v.1.2 v.2⟩

/-- The normal sphere bundle has the quotient topology of the nonzero vectors of the normal
bundle. -/
instance : TopologicalSpace (NormalSphereBundle I K ι) :=
  .coinduced (NormalSphereBundle.ofVector I K ι) inferInstance

end ComplementaryLemmas
