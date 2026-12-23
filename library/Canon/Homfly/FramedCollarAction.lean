/-
The action of the framed HOMFLYPT skein algebra of a boundary surface on the skein of a
3-manifold.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Skein.CollarAction

/-!
# Framed HOMFLYPT skeins along a collar of an end

Let `e : F × ℝ → M` be an end collar of an oriented 3-manifold `M`, parametrised by an oriented
surface `F`.  A link of `F × ℝ` placed in the collar outside a link of `M` gives a bilinear map
of framed HOMFLYPT skeins.

## Main definitions

* `Homfly.FramedSkein.collarAction a z δ h`: that map, with values in the endomorphisms of the
  skein of `M`.
-/

noncomputable section

namespace Homfly.FramedSkein

open scoped Manifold ContDiff
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M} {e : F × ℝ → M}
  {R : Type*} [CommRing R]

/-- Gluing into a collar: the linear map which sends an element `x` of the framed HOMFLYPT skein
algebra of the surface `F` to the endomorphism `c ↦ x · c` of the skein of `M`, where for links
`x` and `c` the link `x · c` is `x` placed in the part of the end collar `e` above the height `1`,
by `(p, t) ↦ e (p, 1 + exp t)`, together with `c` moved below that height by the shrinking of `M`
along `e`.

See more: morton-samuelson-homflypt-skein-algebra p.17
Convention: the manifold is taken without its boundary and the collar of the boundary component is an end collar, heights increasing towards the boundary; any oriented surface and manifold, any ring and three scalars; that this is an action of the algebra is not part of the definition.
-/
def collarAction (a z δ : R) (h : IsCollarOfEnd oF o e) :
    FramedSkein (thickenedOrientation oF) a z δ →ₗ[R] Module.End R (FramedSkein o a z δ) :=
  pushUnion (j := Collar.outer e) (j' := Collar.shrink e) a z δ
    (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
    (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
    (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
    (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2) (Collar.injective_shrink h.2.1)
    (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
    (Collar.disjoint_range_outer_shrink h.2.1)

end Homfly.FramedSkein
