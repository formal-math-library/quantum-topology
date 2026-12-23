import Canon.InfinityCat.CoCartesian
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Locally coCartesian edges

An edge `e` of `X` lying over the edge `f` of `S` gives an edge of the pullback `X ×_S Δ[1]` of
`X` along `f`, over the edge `0 ⟶ 1`.  It is *locally coCartesian* when this edge is coCartesian
over `Δ[1]`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}}

/-- The edge of the pullback of `p` along the image of an edge `e` that is `e` over `0 ⟶ 1`. -/
def edgeOverImage (p : X ⟶ S) (e : X _⦋1⦌) :
    (pullback p (SSet.yonedaEquiv.symm (p.app _ e))) _⦋1⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e) (𝟙 _)
    (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp]))

/-- An edge `e` of `X` is *locally `p`-coCartesian*, for a map `p : X ⟶ S`, if it is coCartesian
for the projection to `Δ[1]` of the pullback of `p` along the image of `e`.

See more: lurie-htt p.138
Convention: the dual of the source's locally Cartesian edges; no inner fibration is assumed. -/
def IsLocallyCoCartesianEdge (p : X ⟶ S) (e : X _⦋1⦌) : Prop :=
  IsCoCartesianEdge (pullback.snd p (SSet.yonedaEquiv.symm (p.app _ e))) (edgeOverImage p e)

end InfinityCat
