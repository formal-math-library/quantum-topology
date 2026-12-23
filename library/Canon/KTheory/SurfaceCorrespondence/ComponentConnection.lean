/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Restriction
import Canon.KTheory.SurfaceCorrespondence.SurfaceType

/-!
# Flat connections of a surface with several components

A flat connection of a surface is one of each component, and the gauge transformations at the base
points of the outgoing circles of a component act on the connection of this component.

## Main definitions

* `KTheory.ConjugationTwisting.SurfaceType.Connection`: the flat connections of a surface.
* `KTheory.ConjugationTwisting.SurfaceType.gaugeAction`: the action of the gauge transformations at
  the base points.
-/

noncomputable section

namespace KTheory.ConjugationTwisting.SurfaceType

variable {p q : ℕ} (T : SurfaceType p q) (G : Type*)

/-- **Flat connections of a surface** of type `T`, which may have several components: a flat
connection of each component. On a surface `W` of type `T` they are the parallel transports along
the paths of `W` between base points on its outgoing circles
(`KTheory.ConjugationTwisting.SurfaceType.exists_parallelTransport`).

See more: teleman-five-lectures-tft p.11
Convention: each component has an outgoing circle, as in Theorem 2.16 (ii); a flat connection of a closed surface is one of the surface without a disc that is trivial around this disc. -/
def Connection : Type _ :=
  ∀ i, SurfaceConnection G (T.genus i) (T.incoming i) (T.outgoing i)

instance [TopologicalSpace G] : TopologicalSpace (T.Connection G) :=
  Pi.topologicalSpace

instance [TopologicalSpace G] [CompactSpace G] : CompactSpace (T.Connection G) :=
  Pi.compactSpace

variable [Group G]

instance [TopologicalSpace G] [T2Space G] : T2Space (T.Connection G) :=
  Pi.t2Space

/-- **The gauge action** of `G^q` on the flat connections of a surface with `q` outgoing circles:
the values of a gauge transformation at the base points of a component act on the connection of this
component, that is, on its parallel transports at the ends of a path
(`KTheory.ConjugationTwisting.SurfaceType.exists_parallelTransport`).

See more: teleman-five-lectures-tft p.11 -/
instance gaugeAction : MulAction (Fin q → G) (T.Connection G) where
  smul u x i := (fun k => u (T.outCircle ⟨i, k⟩)) • x i
  one_smul x := funext fun i => one_smul (Fin (T.outgoing i + 1) → G) (x i)
  mul_smul u v x := funext fun i =>
    mul_smul (fun k => u (T.outCircle ⟨i, k⟩)) (fun k => v (T.outCircle ⟨i, k⟩)) (x i)

instance [TopologicalSpace G] [IsTopologicalGroup G] :
    ContinuousSMul (Fin q → G) (T.Connection G) :=
  ⟨continuous_pi fun i => (continuous_pi fun k =>
    (continuous_apply (T.outCircle ⟨i, k⟩)).comp continuous_fst).smul
      ((continuous_apply i).comp continuous_snd)⟩

end KTheory.ConjugationTwisting.SurfaceType

end
