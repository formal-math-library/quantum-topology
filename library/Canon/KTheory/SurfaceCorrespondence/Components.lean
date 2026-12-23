/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.ComponentConnection

/-!
# The correspondence of flat connections of a surface with several components

The restrictions of flat connections to the incoming and to the outgoing circles are those of the
components of the surface.

## Main definitions

* `KTheory.ConjugationTwisting.SurfaceType.inHom`: the restriction of gauge transformations to the
  incoming circles.
* `KTheory.ConjugationTwisting.SurfaceType.inMap`: the restriction to the incoming circles.
* `KTheory.ConjugationTwisting.SurfaceType.outMap`: the restriction to the outgoing circles.
-/

noncomputable section

namespace KTheory.ConjugationTwisting.SurfaceType

variable {p q : ℕ} (T : SurfaceType p q) (G : Type*) [Group G] [TopologicalSpace G]

/-- **The restriction of gauge transformations to the incoming circles**, each of which is
transported to the base point of its component, that on the first outgoing circle of the component.
With a base point inside every component and one on every circle, as in the source, it is the
restriction to the incoming circles up to a natural isomorphism (`SurfaceType.exists_inMap_reduce`).

See more: teleman-five-lectures-tft p.11 -/
abbrev inHom : (Fin q → G) →ₜ* (Fin p → G) :=
  powerHom G fun j => T.outCircle ⟨(T.inCircle.symm j).1, 0⟩

variable [IsTopologicalGroup G]

/-- **The restriction `π₋` to the incoming circles** of the flat connections of a surface of type
`T`: that of the component on which a circle lies.
For connections with a base point inside every component and one on every circle, as in the source,
it keeps their holonomies there up to a natural isomorphism (`SurfaceType.exists_inMap_reduce`).

See more: teleman-five-lectures-tft p.11
Convention: it is a map to `(G/G)^p` over the restriction `inHom` of gauge transformations. -/
def inMap : EquivariantMap (Fin q → G) (T.Connection G)
    (Along (T.inHom G) (Fin p → Conjugation G)) :=
  ⟨⟨fun x j => ((SurfaceConnection.inMap G _ _ _).1 (x (T.inCircle.symm j).1)).out
      (T.inCircle.symm j).2, continuous_pi fun _ => (continuous_apply _).comp
        ((SurfaceConnection.inMap G _ _ _).1.continuous.comp (continuous_apply _))⟩,
    fun _ _ => rfl⟩

/-- **The restriction `π₊` to the outgoing circles** of the flat connections of a surface of type
`T`: that of the component on which a circle lies.
For connections with a base point inside every component and one on every circle, as in the source,
it keeps exactly their holonomies there (`SurfaceType.outMap_reduce`).

See more: teleman-five-lectures-tft p.11 -/
def outMap : EquivariantMap (Fin q → G) (T.Connection G) (Fin q → Conjugation G) :=
  ⟨⟨fun x k => (SurfaceConnection.outMap G _ _ _).1 (x (T.outCircle.symm k).1)
      (T.outCircle.symm k).2, continuous_pi fun _ => (continuous_apply _).comp
        ((SurfaceConnection.outMap G _ _ _).1.continuous.comp (continuous_apply _))⟩,
    fun u x => funext fun k => (congrFun ((SurfaceConnection.outMap G _ _ _).2 (fun l =>
      u (T.outCircle ⟨(T.outCircle.symm k).1, l⟩)) (x (T.outCircle.symm k).1)) _).trans <|
        congrArg (fun a => u a • (SurfaceConnection.outMap G _ _ _).1 (x (T.outCircle.symm k).1)
          (T.outCircle.symm k).2) (T.outCircle.apply_symm_apply k)⟩

end KTheory.ConjugationTwisting.SurfaceType

end
