/-
Source, target and the jet of a map, for jets of maps defined near a point.
-/
import Canon.Geometry.Manifold.Jet.Space
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Source, target and jet of a map

## Main definitions

* `RJet.source`, `RJet.target`: the source point and the target point of a jet.
* `RJet.ofMap r f x`: the `r`-jet `j^r f (x)` of a smooth map `f : M → N` at `x`.

The multijet space is `Manifold.MultijetSpace`, over the jet space `Manifold.JetSpace`.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') (N : Type*) [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold I' ∞ N]

namespace RJet

variable {I M I' N}

/-- The source point of a jet: the point `x` shared by all the triples `(x, U, f)` of its
class. -/
def source {r : ℕ} : RJet I M I' N r → M :=
  Quotient.lift JetTriple.point fun _ _ h => congrArg Sigma.fst h

/-- The target point of a jet: the value `f x` shared by all the triples `(x, U, f)` of its
class. -/
def target {r : ℕ} : RJet I M I' N r → N :=
  Quotient.lift JetTriple.value fun _ _ h => congrArg (fun d => d.2.1) h

/-- The `r`-jet `j^r f (x)` at `x` of a smooth map `f : M → N` defined on all of `M`: the class
of the triple `(x, M, f)`. -/
def ofMap (r : ℕ) (f : C^∞⟮I, M; I', N⟯) (x : M) : RJet I M I' N r :=
  RJet.mk r ⟨⊤, ⟨x, trivial⟩, fun u => f u, f.contMDiff.comp contMDiff_subtype_val⟩

end RJet
